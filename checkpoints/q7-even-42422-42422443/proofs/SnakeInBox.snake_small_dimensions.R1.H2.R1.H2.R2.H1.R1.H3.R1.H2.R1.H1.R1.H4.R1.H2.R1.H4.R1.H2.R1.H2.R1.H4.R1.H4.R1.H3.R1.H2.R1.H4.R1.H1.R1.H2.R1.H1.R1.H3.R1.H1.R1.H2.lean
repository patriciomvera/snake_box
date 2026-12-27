import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s25106 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150512881256066826256) (lf 57349) (lf 57349)) (node (lf 10773348927598900822020) (lf 119860190216282) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129207314800843) (lf 891816085010481172) (lf 129207314800843) (lf 129207314800843)) (lf 2105583)) (node (node (lf 5033271307) (lf 112160655638556) (lf 5033271307) (lf 5033271307)) (node (lf 133603213615283) (lf 1004400584444756004) (lf 133603213615283) (lf 133603213615283)) (node (lf 1108007568553951430) (lf 1098969576328790054) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3326245)) (node (node (lf 5570453523) (lf 131953610063926) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558581) (lf 1099000917242314812) (lf 35737953558581) (lf 35737953558581)) (node (lf 16040911015) (lf 9003002003250161090620) (lf 16040911015) (lf 16040911015)) (lf 3178857)) (node (node (lf 85837127663781805736280076) (lf 117661166649388) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 106115557187765) (lf 846753699786293260) (lf 106115557187765) (lf 106115557187765)) (lf 13724936103172250681396) (lf 981886984287633466))) (node (node (node (lf 872488965) (lf 13423018008) (lf 872488965) (lf 872488965)) (node (lf 1035927981061849222) (lf 981902374833176662) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14832738507) (lf 1098999263142838292) (lf 14832738507) (lf 14832738507)) (lf 1056889)) (node (node (lf 42334217707533) (lf 900822190524940316) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325524299827) (lf 860285396503117862) (lf 64325524299827) (lf 64325524299827)) (node (lf 9224371956382669815962) (lf 93465468338218) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3424567)) (node (node (lf 5838675991) (lf 13691846732) (lf 5838675991) (lf 5838675991)) (node (lf 136901614297241) (lf 14965997648) (lf 136901614297241) (lf 136901614297241)) (node (lf 1925323) (lf 134148204068944) (lf 1925323) (lf 1925323)) (lf 3375481)) (node (node (lf 221207) (lf 6863008549512073887796) (lf 221207) (lf 221207)) (node (lf 1564847) (lf 8117333081340843999244) (lf 1564847) (lf 1564847)) (lf 16712130743) (lf 684626316519211024))) (node (node (node (lf 4764917767) (lf 900825488791437336) (lf 4764917767) (lf 4764917767)) (node (lf 33538124898317) (lf 122604674154504) (lf 33538124898317) (lf 33538124898317)) (node (lf 5436465229) (lf 6936804524210208047140) (lf 5436465229) (lf 5436465229)) (lf 3326211)) (node (node (lf 918820095555379332) (lf 981870488995971100) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 134702591025331) (lf 105014501376038) (lf 134702591025331) (lf 134702591025331)) (node (lf 1827031) (lf 1098976173398622258) (lf 1827031) (lf 1827031)) (lf 3162439)) (node (node (lf 48932092846089) (lf 136353804124246) (lf 48932092846089) (lf 48932092846089)) (node (lf 138001394393267) (lf 122610311299164) (lf 138001394393267) (lf 138001394393267)) (lf 16175194343) (lf 734172510832263184)) (node (node (lf 1826959) (lf 963880283634581558) (lf 1826959) (lf 1826959)) (node (lf 13758963845) (lf 891789697402585100) (lf 13758963845) (lf 13758963845)) (lf 136905775554745) (lf 109960826814480))) (node (node (node (lf 1188963496839159812) (lf 8855364980474223640600) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 16174817425) (lf 122607492284436) (lf 16174817425) (lf 16174817425)) (node (lf 16309215443) (lf 1098968476817162276) (lf 16309215443) (lf 16309215443)) (lf 3293461)) (node (node (lf 44531361882121) (lf 13423198254) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730988573316399126) (lf 1004423675128807474) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 106994141370981130044981282) (lf 1098979471933505592) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277145)) (node (node (lf 10537361547) (lf 837769590141796396) (lf 10537361547) (lf 10537361547)) (node (lf 33539064504365) (lf 6272631650169745866760) (lf 33539064504365) (lf 33539064504365)) (lf 7852679251) (lf 12483584058)) (node (node (lf 12953329809) (lf 9150548936441364922432) (lf 12953329809) (lf 12953329809)) (node (lf 963883583378350214) (lf 846767993437601812) (lf 963883583378350214) (lf 963883583378350214)) (lf 16846119099) (lf 864770301614358544)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85772107743256) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 98967120789636) (lf 7896134317226884448332) (lf 98967120789636) (lf 98967120789636)) (node (lf 981897982156300426) (lf 103359999082516) (lf 981897982156300426) (lf 981897982156300426)) (lf 2056431)) (node (node (lf 10403029131) (lf 810733698323677212) (lf 10403029131) (lf 10403029131)) (node (lf 6863008549520194945170) (lf 1004406082002976804) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8120901719) (lf 828755795293700138) (lf 8120901719) (lf 8120901719)) (lf 3326247)) (node (node (lf 14161240211) (lf 13423296570) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023607) (lf 108864469663814) (lf 66524816023607) (lf 66524816023607)) (node (lf 1108016365720617126) (lf 990900775847395398) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342697)) (node (node (lf 103914654638221) (lf 927853678659469356) (lf 103914654638221) (lf 103914654638221)) (node (lf 105565801365684) (lf 1098955282677137420) (lf 105565801365684) (lf 105565801365684)) (lf 16712114419) (lf 1080969474624847936))) (node (node (node (lf 2483134469) (lf 119856968712216) (lf 2483134469) (lf 2483134469)) (node (lf 58827026571307) (lf 122610311200831) (lf 58827026571307) (lf 58827026571307)) (node (lf 1679501) (lf 747687703466000420) (lf 1679501) (lf 1679501)) (lf 1056833)) (node (node (lf 81000834017446539126980612) (lf 927851484870721564) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538930286629) (lf 860290894061338662) (lf 33538930286629) (lf 33538930286629)) (node (lf 6241869853) (lf 828760193877082162) (lf 6241869853) (lf 6241869853)) (lf 3359035)) (node (node (lf 12282175639) (lf 16107765872) (lf 12282175639) (lf 12282175639)) (node (lf 136902151184537) (lf 115461539430482) (lf 136902151184537) (lf 136902151184537)) (node (lf 16846250155) (lf 1098999263142936668) (lf 16846250155) (lf 16846250155)) (lf 3539321)) (node (node (lf 1319063) (lf 900825490670485556) (lf 1319063) (lf 1319063)) (node (lf 96718788228421268288241696) (lf 828739302619283468) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16577781943) (lf 9664036880))) (node (node (node (lf 11208302727) (lf 927851484602286104) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 1004393985764278284) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5436465169) (lf 828752498369429540) (lf 5436465169) (lf 5436465169)) (lf 3211529)) (node (node (lf 5301985295) (lf 12482723884) (lf 5301985295) (lf 5301985295)) (node (lf 134702859493557) (lf 860288695306485802) (lf 134702859493557) (lf 134702859493557)) (node (lf 5973352481) (lf 846777890921480248) (lf 5973352481) (lf 5973352481)) (lf 3162443)) (node (node (lf 101715631349897) (lf 14630748250) (lf 101715631349897) (lf 101715631349897)) (node (lf 138001260109995) (lf 630578715964833800) (lf 138001260109995) (lf 138001260109995)) (lf 16040943791) (lf 963859940656201752)) (node (node (lf 4362346525) (lf 7600923351756606799930) (lf 4362346525) (lf 4362346525)) (node (lf 1630279) (lf 990868890010124300) (lf 1630279) (lf 1630279)) (lf 1153058410315284664) (lf 6862999522521609830416))) (node (node (node (lf 84122371432581) (lf 8855401009271242670104) (lf 84122371432581) (lf 84122371432581)) (node (lf 131954281660560) (lf 122609103093780) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089990970954113170) (lf 9003001990056021557284) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 3375389)) (node (node (lf 10035389081661512728584) (lf 105565196386356) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 101717107859607) (lf 860290895269298232) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990891) (lf 891816086218522684) (lf 1990891) (lf 1990891)) (lf 3318163)) (node (node (lf 14698111123) (lf 864793387331960876) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860077) (lf 6789167505832317108232) (lf 68723570860077) (lf 68723570860077)) (lf 16577896691) (lf 13691543628)) (node (node (lf 319523) (lf 1080976074177642572) (lf 319523) (lf 319523)) (node (lf 13490512009) (lf 846770192460890132) (lf 13490512009) (lf 13490512009)) (lf 68727329235005) (lf 981894679593959440)))) (node (node (node (node (lf 1335429) (lf 9150287705672744402968) (lf 1335429) (lf 1335429)) (node (lf 56628540137479) (lf 8043744298613848326220) (lf 56628540137479) (lf 56628540137479)) (node (lf 1679437) (lf 1098987168514752532) (lf 1679437) (lf 1679437)) (lf 2023647)) (node (node (lf 13624270987) (lf 85770228826140) (lf 13624270987) (lf 13624270987)) (node (lf 8929061901273685835922) (lf 105014367027236) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1549304248486510616) (lf 7453331375972059414570) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 3391789)) (node (node (lf 29138736029701) (lf 12483264570) (lf 29138736029701) (lf 29138736029701)) (node (lf 66524279119897) (lf 1099000917913403462) (lf 66524279119897) (lf 66524279119897)) (node (lf 1621357445551800420) (lf 990902974870650954) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3482023)) (node (node (lf 846764701413228684) (lf 112158508154924) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564735) (lf 738667310608580620) (lf 1564735) (lf 1564735)) (lf 136355885498548) (lf 1117010366271782998))) (node (node (node (lf 1122437) (lf 810731499300421656) (lf 1122437) (lf 1122437)) (node (lf 129205167055019) (lf 1004393985495842824) (lf 129205167055019) (lf 129205167055019)) (node (lf 12322920481182758551566) (lf 8117333094534983532580) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 141303889133760)) (node (node (lf 86321394720901) (lf 109961632776220) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325255864357) (lf 105014501179430) (lf 64325255864357) (lf 64325255864357)) (node (lf 6241755165) (lf 846774592386596914) (lf 6241755165) (lf 6241755165)) (lf 3522875)) (node (node (lf 12282159239) (lf 117661435084876) (lf 12282159239) (lf 12282159239)) (node (lf 1116998273120780440) (lf 1099000918718709842) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 16108044492) (lf 3391869)) (node (node (lf 1269911) (lf 109963243388980) (lf 1269911) (lf 1269911)) (node (lf 12953559201) (lf 9002839847275296391180) (lf 12953559201) (lf 12953559201)) (lf 66528440393833) (lf 13422952464))) (node (node (node (lf 11208417415) (lf 1117002668952191000) (lf 11208417415) (lf 11208417415)) (node (lf 11745419407) (lf 105012756414476) (lf 11745419407) (lf 11745419407)) (node (lf 62127843418129) (lf 8117414159328276348964) (lf 62127843418129) (lf 62127843418129)) (lf 3244301)) (node (node (lf 13892722831) (lf 13825065004) (lf 13892722831) (lf 13892722831)) (node (lf 9002857885867424759972) (lf 122606955724842) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1585337443484827680) (lf 891813887195267128) (lf 1585337443484827680) (lf 1585337443484827680)) (lf 3211601)) (node (node (lf 101165338640520) (lf 864786790262095916) (lf 101165338640520) (lf 101165338640520)) (node (lf 9224227824150620029082) (lf 6936606350433440595976) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 8855513644349823500462) (lf 864780749122306076)) (node (node (lf 4362346513) (lf 927843786141843514) (lf 4362346513) (lf 4362346513)) (node (lf 12027736550504384708614) (lf 76972793987084) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 2056315) (lf 8043591143241168617488))) (node (node (node (lf 684626317392527492) (lf 981868289972715544) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 32439284441139) (lf 14965997588) (lf 32439284441139) (lf 32439284441139)) (node (lf 2007261) (lf 828753596807315494) (lf 2007261) (lf 2007261)) (lf 3359007)) (node (node (lf 88520417976457) (lf 117659824472116) (lf 88520417976457) (lf 88520417976457)) (node (lf 135801968418983) (lf 105015709335608) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852597349) (lf 990895278289190972) (lf 7852597349) (lf 7852597349)) (lf 3473761)) (node (node (lf 8043618171440365453450) (lf 102262903357484) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311925) (lf 6936804508817045258248) (lf 68723839311925) (lf 68723839311925)) (lf 16577880275) (lf 16107462768)) (node (node (lf 1368227) (lf 1080977173689270350) (lf 1368227) (lf 1368227)) (node (lf 50033081278475) (lf 97861903990804) (lf 50033081278475) (lf 50033081278475)) (lf 14020102025499227422780) (lf 7600977371862391160848)))) (node (node (node (node (lf 1204363) (lf 98966247473176) (lf 1204363) (lf 1204363)) (node (lf 127005875364007) (lf 981896877275037772) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132727140365) (lf 6979977236) (lf 51132727140365) (lf 51132727140365)) (lf 8658067569)) (node (node (lf 7453250302387237781643) (lf 7527082315773431414812) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638579221) (lf 122606553202724) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956933029675210) (lf 846770195413827626) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162419)) (node (node (lf 10182836931262867980292) (lf 117660629778496) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101717107974297) (lf 1004423676739420234) (lf 101717107974297) (lf 101717107974297)) (node (lf 1925227) (lf 6980042832) (lf 1925227) (lf 1925227)) (lf 3277173)) (node (node (lf 990895282651873420) (lf 1117010363385823276) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516143) (lf 6936723446222775697420) (lf 516143) (lf 516143)) (lf 7986667575) (lf 900803498021683216))) (node (node (node (lf 1105927) (lf 918817891967926296) (lf 1105927) (lf 1105927)) (node (lf 1053937981793255562) (lf 122604673957896) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 999912930287337614) (lf 801730898994544676) (lf 999912930287337614) (lf 999912930287337614)) (lf 3219847)) (node (node (lf 702640716170477700) (lf 918820094212669468) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325524299797) (lf 105014501244966) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733389981) (lf 9002920932959310135346) (lf 121510733389981) (lf 121510733389981)) (lf 3440961)) (node (node (lf 1253401) (lf 13691224140) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 14966128728) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7584211023) (lf 3359103)) (node (node (lf 1237135) (lf 981883683135504436) (lf 1237135) (lf 1237135)) (node (lf 581699) (lf 846753701665669132) (lf 581699) (lf 581699)) (lf 66528305946681) (lf 131951059927056))) (node (node (node (lf 1122313) (lf 8855355973274968883224) (lf 1122313) (lf 1122313)) (node (lf 8781505959233624260750) (lf 122606552645652) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470404365078690807826) (lf 945846087204864036) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3522833)) (node (node (lf 13892706439) (lf 16643981356) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 122607492530226) (lf 1499191) (lf 1499191)) (node (lf 942183) (lf 1098979471933440056) (lf 942183) (lf 942183)) (lf 3359063)) (node (node (lf 3959660571) (lf 109963242799148) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026805) (lf 765686706262409224) (lf 35738222026805) (lf 35738222026805)) (lf 1657395039200723024) (lf 1335340)) (node (node (lf 10805813393) (lf 109964048695360) (lf 10805813393) (lf 10805813393)) (node (lf 127008023060679) (lf 90165322481684) (lf 127008023060679) (lf 127008023060679)) (lf 16846315739) (lf 837748703850086416))) (node (node (node (lf 900803498022609030) (lf 100066027552796) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 92487031319405306755432466) (lf 134153237331988) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12617969311018801217558) (lf 9002857875967457067046) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3195173)) (node (node (lf 720655664502898824) (lf 12080611380) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651925142) (lf 105015977639996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047274567) (lf 990895278289256508) (lf 7047274567) (lf 7047274567)) (lf 3162467)) (node (node (lf 51129237020685) (lf 963875879145439276) (lf 51129237020685) (lf 51129237020685)) (node (lf 33538661785629) (lf 74772696924168) (lf 33538661785629) (lf 33538661785629)) (lf 16309182643) (lf 105557613084716)) (node (node (lf 29140078338053) (lf 1080981571735781462) (lf 29140078338053) (lf 29140078338053)) (node (lf 129206509478091) (lf 101160438923284) (lf 129206509478091) (lf 129206509478091)) (lf 974959) (lf 9150503874056812068880))))) (node (node (node (node (node (lf 155653) (lf 8855401004873196158992) (lf 155653) (lf 155653)) (node (lf 88255274414894044026257412) (lf 1117024662405972080) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 129206509461643) (lf 909830483788398612) (lf 129206509461643) (lf 129206509461643)) (lf 2105567)) (node (node (lf 5033287691) (lf 131951865233436) (lf 5033287691) (lf 5033287691)) (node (lf 102816619585683) (lf 860288694903832612) (lf 102816619585683) (lf 102816619585683)) (node (lf 999917328870719638) (lf 6936777505910978658346) (lf 999917328870719638) (lf 999917328870719638)) (lf 3162407)) (node (node (lf 12013723795) (lf 136351656640566) (lf 12013723795) (lf 12013723795)) (node (lf 31339772813337) (lf 1004413780866187334) (lf 31339772813337) (lf 31339772813337)) (node (lf 16577781959) (lf 1098981670956892220) (lf 16577781959) (lf 16577781959)) (lf 3211625)) (node (node (lf 103914386186381) (lf 131954818023468) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187741) (lf 76971182817292) (lf 106115557187741) (lf 106115557187741)) (lf 13724918087124272316468) (lf 102265521143866))) (node (node (node (lf 1409359877) (lf 112160387203096) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 1117010363654537302) (lf 1400875) (lf 1400875)) (node (lf 13758980237) (lf 134148204068884) (lf 13758980237) (lf 13758980237)) (lf 8658034753)) (node (node (lf 42334217805837) (lf 837755300919853084) (lf 42334217805837) (lf 42334217805837)) (node (lf 29140480991253) (lf 1004400584578973734) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810525) (lf 1098971775352045610) (lf 1810525) (lf 1810525)) (lf 3506487)) (node (node (lf 5838921751) (lf 13826064462) (lf 5838921751) (lf 5838921751)) (node (lf 106115288703129) (lf 122610311200848) (lf 106115288703129) (lf 106115288703129)) (node (lf 1925291) (lf 990907372917162066) (lf 1925291) (lf 1925291)) (lf 3424633)) (node (node (lf 221199) (lf 7084387492795500675124) (lf 221199) (lf 221199)) (node (lf 1581121) (lf 765688909446594572) (lf 1581121) (lf 1581121)) (lf 16577880279) (lf 7084252365015470014480))) (node (node (node (lf 4765048839) (lf 7896071238244798824472) (lf 4765048839) (lf 4765048839)) (node (lf 33538124849165) (lf 1099000913752653832) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843434573) (lf 828752496758816804) (lf 62127843434573) (lf 62127843434573)) (lf 3350935)) (node (node (lf 1171471) (lf 11677319212) (lf 1171471) (lf 1171471)) (node (lf 134702859460787) (lf 122606687420454) (lf 134702859460787) (lf 134702859460787)) (node (lf 1827023) (lf 9003001997752602951730) (lf 1827023) (lf 1827023)) (lf 3260743)) (node (node (lf 84628054252200188107210772) (lf 14362312790) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103916399583387) (lf 1099000919389798492) (lf 103916399583387) (lf 103916399583387)) (lf 16175194319) (lf 10939924496)) (node (node (lf 8191210140627507527822) (lf 8043699250522946633782) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1646725) (lf 909804095912099852) (lf 1646725) (lf 1646725)) (lf 141303956283577) (lf 918813493921415184))) (node (node (node (lf 84122371432583) (lf 9150512885654113337368) (lf 84122371432583) (lf 84122371432583)) (node (lf 12886327440) (lf 122607894986772) (lf 12886327440) (lf 12886327440)) (node (lf 14430134419) (lf 990882084149723172) (lf 14430134419) (lf 14430134419)) (lf 3326229)) (node (node (lf 10035172900632860393480) (lf 136351119769646) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101717107957927) (lf 122607492726834) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925351) (lf 990893080071340088) (lf 1925351) (lf 1925351)) (lf 3359067)) (node (node (lf 12550643867) (lf 864791188308672556) (lf 12550643867) (lf 12550643867)) (node (lf 33539064504349) (lf 6789140484234552836104) (lf 33539064504349) (lf 33539064504349)) (lf 7852679219) (lf 12886237248)) (node (node (lf 864779649611399312) (lf 981890280205271104) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1035941177416278150) (lf 91264834125844) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1130536563082215610) (lf 918844284810657808)))) (node (node (node (node (lf 1106053) (lf 6715317487938654404632) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 8043708269816829296716) (lf 1368103) (lf 1368103)) (node (lf 1053955576194228362) (lf 990895278289027092) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 2056415)) (node (node (lf 11476770955) (lf 864776894657429532) (lf 11476770955) (lf 11476770955)) (node (lf 8929061901273753084066) (lf 1004411579561197604) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5973401625) (lf 828755795830571050) (lf 5973401625) (lf 5973401625)) (lf 3162411)) (node (node (lf 14161436819) (lf 119859250413626) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136281) (lf 122608834773062) (lf 66524279136281) (lf 66524279136281)) (node (lf 66528037642341) (lf 111056580640842) (lf 66528037642341) (lf 66528037642341)) (lf 3285391)) (node (node (lf 121506840682637) (lf 963882476215304236) (lf 121506840682637) (lf 121506840682637)) (node (lf 105565801365660) (lf 6125057699778824273932) (lf 105565801365660) (lf 105565801365660)) (lf 136905641320629) (lf 105564056027200))) (node (node (node (lf 2483200005) (lf 131951596797976) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 122604673466376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832738445) (lf 6936741473815424745508) (lf 14832738445) (lf 14832738445)) (lf 17249018097)) (node (node (lf 86321394720907) (lf 963880281889751068) (lf 86321394720907) (lf 86321394720907)) (node (lf 33538930286613) (lf 1004406082137194534) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725718605901) (lf 8117396152626348228658) (lf 68725718605901) (lf 68725718605901)) (lf 3391803)) (node (node (lf 14429659287) (lf 16644636792) (lf 14429659287) (lf 14429659287)) (node (lf 864792845495992472) (lf 122609640079442) (lf 864792845495992472) (lf 864792845495992472)) (lf 15772246187) (lf 3187075)) (node (node (lf 1319055) (lf 864790092823658548) (lf 1319055) (lf 1319055)) (node (lf 11806492703664705601568) (lf 828739303156154380) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16577650871) (lf 98965710602256))) (node (node (node (lf 13355786375) (lf 963880281621315608) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594819598) (lf 860290892316508172) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62127843434513) (lf 9002839860469435924516) (lf 62127843434513) (lf 62127843434513)) (lf 3293449)) (node (node (lf 9731956875) (lf 12885426220) (lf 9731956875) (lf 9731956875)) (node (lf 134702591025317) (lf 860290894329774122) (lf 134702591025317) (lf 134702591025317)) (node (lf 1585337443753328720) (lf 8117414170323392626744) (lf 1585337443753328720) (lf 1585337443753328720)) (lf 3195211)) (node (node (lf 828750302635278472) (lf 136355548954736) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 138001260109979) (lf 6051162634893771505672) (lf 138001260109979) (lf 138001260109979)) (lf 16040911055) (lf 1116982327987077144)) (node (node (lf 270365) (lf 864793391358541882) (lf 270365) (lf 270365)) (node (lf 56630687883271) (lf 76972793921548) (lf 56630687883271) (lf 56630687883271)) (lf 136905708437688) (lf 7527082309176361648144))) (node (node (node (lf 110510650499205) (lf 9150548914451132366872) (lf 110510650499205) (lf 110510650499205)) (node (lf 131954281660560) (lf 14965932052) (lf 131954281660560) (lf 131954281660560)) (node (lf 1810643) (lf 6936741474914936373286) (lf 1810643) (lf 1810643)) (lf 3391773)) (node (node (lf 10035389081661512712200) (lf 13423247412) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 135802102669479) (lf 1004411580903374904) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925283) (lf 8117459208518689669180) (lf 1925283) (lf 1925283)) (lf 3375457)) (node (node (lf 12550627467) (lf 109963645501484) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860061) (lf 6936741458422261956616) (lf 68723570860061) (lf 68723570860061)) (lf 16846332147) (lf 13825761358)) (node (node (lf 352291) (lf 112163608821836) (lf 352291) (lf 352291)) (node (lf 13490503816) (lf 1098971775351734292) (lf 13490503816) (lf 13490503816)) (lf 14020102025499227619420) (lf 1080973871396290576)))) (node (node (node (node (lf 1138823) (lf 702645113075236888) (lf 1138823) (lf 1138823)) (node (lf 10847144907794593103878) (lf 8855401037858544992332) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 51132727140427) (lf 1098989367538040852) (lf 51132727140427) (lf 51132727140427)) (lf 2023615)) (node (node (lf 11476885643) (lf 6862999529118679597084) (lf 11476885643) (lf 11476885643)) (node (lf 1482805) (lf 122606553071652) (lf 1482805) (lf 1482805)) (node (lf 51133398278219) (lf 846770193803214890) (lf 51133398278219) (lf 51133398278219)) (lf 3359023)) (node (node (lf 10182728842672787832836) (lf 13423345728) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524816023577) (lf 122609103142986) (lf 66524816023577) (lf 66524816023577)) (node (lf 1621361843598311524) (lf 115454627168336) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3506545)) (node (node (lf 990879889489084556) (lf 963883575726948396) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 532543) (lf 8117306059743079727116) (lf 532543) (lf 532543)) (lf 2023543) (lf 83572547584016))) (node (node (node (lf 11074117765) (lf 819738698689380376) (lf 11074117765) (lf 11074117765)) (node (lf 129205167022219) (lf 860288693024784392) (lf 129205167022219) (lf 129205167022219)) (node (lf 12322920481182758518798) (lf 765702103586127908) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 3162371)) (node (node (lf 112709673787525) (lf 7896125283639350624284) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325255864341) (lf 122606687223846) (lf 64325255864341) (lf 64325255864341)) (node (lf 8389369885) (lf 8117414167024857743410) (lf 8389369885) (lf 8389369885)) (lf 3350935)) (node (node (lf 14429642887) (lf 119860458373196) (lf 14429642887) (lf 14429642887)) (node (lf 1116998273120764056) (lf 120959097602136) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 1917132) (lf 3416479)) (node (node (lf 1269903) (lf 7600977391653600460852) (lf 1269903) (lf 1269903)) (node (lf 17248559293) (lf 7305757406889440149516) (lf 17248559293) (lf 17248559293)) (lf 70926621122665) (lf 112159850332176))) (node (node (node (lf 13355901063) (lf 109961364340760) (lf 13355901063) (lf 13355901063)) (node (lf 16040452263) (lf 122604942458892) (lf 16040452263) (lf 16040452263)) (node (lf 7583965201) (lf 846766896878944292) (lf 7583965201) (lf 7583965201)) (lf 3293453)) (node (node (lf 11745222795) (lf 14362001452) (lf 11745222795) (lf 11745222795)) (node (lf 1098979476296319140) (lf 1004423674591936554) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 843877) (lf 909828285704781880) (lf 843877) (lf 843877)) (lf 3162451)) (node (node (lf 828750302635278472) (lf 819754091852234796) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9224227824150619963546) (lf 630578719991365640) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1974385) (lf 927831143905607708)) (node (node (lf 270353) (lf 927851487286640704) (lf 270353) (lf 270353)) (node (lf 118211393167559) (lf 801730896981164052) (lf 118211393167559) (lf 118211393167559)) (lf 8389615707) (lf 810727106085814288))) (node (node (node (lf 7379382255801213173892) (lf 1116976278794076184) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 30240126951443) (lf 120959097602068) (lf 30240126951443) (lf 30240126951443)) (node (lf 16376365266) (lf 846767994779959334) (lf 16376365266) (lf 16376365266)) (lf 3440927)) (node (node (lf 9731940489) (lf 119858847760436) (lf 9731940489) (lf 9731940489)) (node (lf 135801968320663) (lf 1098983324787834936) (lf 135801968320663) (lf 135801968320663)) (node (lf 7047258149) (lf 103361072988220) (lf 7047258149) (lf 7047258149)) (lf 3490145)) (node (node (lf 1286173) (lf 109964048203820) (lf 1286173) (lf 1286173)) (node (lf 35738221912093) (lf 828737103596027912) (lf 35738221912093) (lf 35738221912093)) (lf 16577880243) (lf 16644333688)) (node (node (lf 1400995) (lf 1117005970708299854) (lf 1400995) (lf 1400995)) (node (lf 99740291179273090748661770) (lf 97862440861716) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 14020102025498824769596) (lf 7896125277042280857616)))) (node (node (node (node (lf 1335435) (lf 100065759117336) (lf 1335435) (lf 1335435)) (node (lf 819750800901554310) (lf 8855401038958056620110) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14832738507) (lf 134148203872276) (lf 14832738507) (lf 14832738507)) (lf 1056893)) (node (node (lf 1155085) (lf 810733703155580956) (lf 1155085) (lf 1155085)) (node (lf 64325255864371) (lf 1099000915631702052) (lf 64325255864371) (lf 64325255864371)) (node (lf 8191345281055680184474) (lf 9002857878166480322602) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3309875)) (node (node (lf 10182836931263069331460) (lf 131954281152576) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 136901614297269) (lf 122609103339594) (lf 136901614297269) (lf 136901614297269)) (node (lf 7181262891) (lf 134148203937872) (lf 7181262891) (lf 7181262891)) (lf 3309941)) (node (node (lf 990895282853224588) (lf 119855089664044) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1581247) (lf 747674509863337996) (lf 1581247) (lf 1581247)) (lf 16712130803) (lf 7526956208386795044880))) (node (node (node (lf 2617319431) (lf 963853888912719896) (lf 2617319431) (lf 2617319431)) (node (lf 1053944578863022218) (lf 105012487979016) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1071978770998050958) (lf 801730899531415588) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 3227907)) (node (node (lf 918813498284261508) (lf 7896134290838605381660) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64324987297813) (lf 122606687289382) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832738461) (lf 97862441107506) (lf 14832738461) (lf 14832738461)) (lf 3506497)) (node (node (lf 31337759285257) (lf 131955220676686) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550600218) (lf 134153237332056) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7584210991) (lf 3383707)) (node (node (lf 1564823) (lf 7084387493895012302902) (lf 1564823) (lf 1564823)) (node (lf 614467) (lf 8117414146134136815628) (lf 614467) (lf 614467)) (lf 66527500640313) (lf 136349106503696))) (node (node (node (lf 9739988966106397196292) (lf 9150503878454858579992) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12953444497) (lf 105014500835348) (lf 12953444497) (lf 12953444497)) (node (lf 12470512451469747699730) (lf 90165859713060) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 3178773)) (node (node (lf 13892968591) (lf 1015852) (lf 13892968591) (lf 13892968591)) (node (lf 31339772796967) (lf 105015306551346) (lf 31339772796967) (lf 31339772796967)) (node (lf 843843) (lf 945857082723811384) (lf 843843) (lf 843843)) (lf 3424599)) (node (node (lf 6107144219) (lf 918833285130780716) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026797) (lf 846751500763037704) (lf 35738222026797) (lf 35738222026797)) (lf 1974511) (lf 11678277678)) (node (node (lf 12953329821) (lf 7600977398250670227520) (lf 12953329821) (lf 12953329821)) (node (lf 118210990497927) (lf 90165859352596) (lf 118210990497927) (lf 118210990497927)) (lf 16846315707) (lf 900825488254566416))) (node (node (node (lf 900803498022609028) (lf 102265050841116) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 102816619602099) (lf 134155384815636) (lf 102816619602099) (lf 102816619602099)) (node (lf 12618104419557713690646) (lf 891803991053746214) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3227941)) (node (node (lf 1204243) (lf 105565330604086) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 122608163684412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047274535) (lf 103361073053756) (lf 7047274535) (lf 7047274535)) (lf 3195235)) (node (node (lf 51131384569877) (lf 1116998268757737516) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810925) (lf 990866690986868744) (lf 68723570810925) (lf 68723570810925)) (lf 2007157) (lf 837768497676632116)) (node (node (lf 55528894341157) (lf 1117010368754810966) (lf 55528894341157) (lf 55528894341157)) (node (lf 113813212455051) (lf 101160975794196) (lf 113813212455051) (lf 113813212455051)) (lf 14093889000144529899582) (lf 918813497142902800))))) (node (node (node (node (node (lf 155655) (lf 9150548910053085855760) (lf 155655) (lf 155655)) (node (lf 11074289796) (lf 131954818121840) (lf 11074289796) (lf 11074289796)) (node (lf 129207314768011) (lf 103359462211604) (lf 129207314768011) (lf 129207314768011)) (lf 2105535)) (node (node (lf 5033517067) (lf 136349911810076) (lf 5033517067) (lf 5033517067)) (node (lf 133603213631667) (lf 1004403882979688484) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108007568553951382) (lf 9002812842170206535722) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3211559)) (node (node (lf 14161207443) (lf 12214829110) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136309) (lf 122608834707526) (lf 66524279136309) (lf 66524279136309)) (node (lf 16577781927) (lf 909835982286176326) (lf 16577781927) (lf 16577781927)) (lf 3260777)) (node (node (lf 121506572230797) (lf 136352864600108) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916399665309) (lf 76971719688204) (lf 103916399665309) (lf 103916399665309)) (lf 13724936101522781798452) (lf 927847087293972544))) (node (node (node (lf 2483101701) (lf 113259898847256) (lf 2483101701) (lf 2483101701)) (node (lf 32438747504683) (lf 1117012562677792858) (lf 32438747504683) (lf 32438747504683)) (node (lf 1810637) (lf 6272640672762163413028) (lf 1810637) (lf 1810637)) (lf 1056881)) (node (node (lf 80999653353768227677749252) (lf 900825489059872796) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 64324987412517) (lf 860288695038050342) (lf 64324987412517) (lf 64324987412517)) (node (lf 6241869901) (lf 6936804531906789441586) (lf 6241869901) (lf 6241869901)) (lf 3522871)) (node (node (lf 10268893331) (lf 14362935382) (lf 10268893331) (lf 10268893331)) (node (lf 136902151184565) (lf 14966128720) (lf 136902151184565) (lf 136902151184565)) (node (lf 16040943819) (lf 120953259130968) (lf 16040943819) (lf 16040943819)) (lf 3449251)) (node (node (lf 10551816850932691550222) (lf 7527109350565335220276) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 11806208975238779568160) (lf 9002812825677532119052) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16577880247) (lf 7895909104260166680592))) (node (node (node (lf 9597689991) (lf 9150449835259330035736) (lf 9597689991) (lf 9597689991)) (node (lf 1351112876580225036) (lf 122604941901836) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 44535523155985) (lf 828752497295687716) (lf 44535523155985) (lf 44535523155985)) (lf 3482023)) (node (node (lf 3154255887) (lf 12080021548) (lf 3154255887) (lf 3154255887)) (node (lf 134702322573477) (lf 1098983323579875366) (lf 134702322573477) (lf 134702322573477)) (node (lf 6241853521) (lf 1098976173398753330) (lf 6241853521) (lf 6241853521)) (lf 3293511)) (node (node (lf 84628054252200188107210760) (lf 131956025983066) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001394393259) (lf 134153237332072) (lf 138001394393259) (lf 138001394393259)) (lf 16175194287) (lf 864780748316999696)) (node (node (lf 2214830105) (lf 900825491073138746) (lf 2214830105) (lf 2214830105)) (node (lf 1679493) (lf 945832893065330700) (lf 1679493) (lf 1679493)) (lf 140754200477940) (lf 927820693310373904))) (node (node (node (lf 110510650499207) (lf 927825094444171288) (lf 110510650499207) (lf 110510650499207)) (node (lf 16107700398) (lf 122608163454996) (lf 16107700398) (lf 16107700398)) (node (lf 16309248211) (lf 90166933520420) (lf 16309248211) (lf 16309248211)) (lf 3424537)) (node (node (lf 10035389073414974177288) (lf 100067638165556) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101717107957911) (lf 1098983324385181746) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990887) (lf 9003002001051137835064) (lf 1990887) (lf 1990887)) (lf 3391835)) (node (node (lf 14698127515) (lf 1116992771199516716) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860085) (lf 6936714436824497684488) (lf 68723570860085) (lf 68723570860085)) (lf 8255332435) (lf 1638563)) (node (node (lf 1335331) (lf 1116998269026631744) (lf 1335331) (lf 1335331)) (node (lf 1035945575462789254) (lf 1098969576328445972) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 68727732084797) (lf 927851484065415184)))) (node (node (node (node (lf 1138821) (lf 7084252369413516525592) (lf 1138821) (lf 1138821)) (node (lf 30239724199943) (lf 8855365009061525962828) (lf 30239724199943) (lf 30239724199943)) (node (lf 1053962173263995018) (lf 103361072824340) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 2056383)) (node (node (lf 13624254603) (lf 109961632120860) (lf 13624254603) (lf 13624254603)) (node (lf 8929043885775664726162) (lf 122606553006116) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526426882073) (lf 828755796904312874) (lf 66526426882073) (lf 66526426882073)) (lf 3309867)) (node (node (lf 945853788618670227) (lf 131953878499386) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 35737953542169) (lf 1004423676470984774) (lf 35737953542169) (lf 35737953542169)) (node (lf 13282196226605860044900) (lf 990902974870585418) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3375473)) (node (node (lf 121508719763613) (lf 1080976068271767596) (lf 121508719763613) (lf 121508719763613)) (node (lf 103916332548252) (lf 6936714439023520940044) (lf 103916332548252) (lf 103916332548252)) (lf 16443662517) (lf 117661167280214))) (node (node (node (lf 9463472261) (lf 136349643374616) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 1004392885984198664) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 765702101975515172) (lf 1695823) (lf 1695823)) (lf 17249018049)) (node (node (lf 112709673787531) (lf 981894680399265820) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325524332597) (lf 1004411579695415334) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725718605853) (lf 9002839868166017318962) (lf 68725718605853) (lf 68725718605853)) (lf 3473723)) (node (node (lf 12282159251) (lf 1638524) (lf 12282159251) (lf 12282159251)) (node (lf 1116998273120780468) (lf 1004423677276291154) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 16175161549) (lf 3219847)) (node (node (lf 1564833) (lf 927851486481334324) (lf 1564833) (lf 1564833)) (node (lf 11806492703664705568800) (lf 8117396131735627300876) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 9150697582724241866934) (lf 100065222246416))) (node (node (node (lf 11208351879) (lf 981894680130830360) (lf 11208351879) (lf 11208351879)) (node (lf 11745452199) (lf 1004411577950584844) (lf 11745452199) (lf 11745452199)) (node (lf 7583965261) (lf 846766895268331556) (lf 7583965261) (lf 7583965261)) (lf 3326217)) (node (node (lf 9731956871) (lf 1638444) (lf 9731956871) (lf 9731956871)) (node (lf 134702859460773) (lf 1004411579963850794) (lf 134702859460773) (lf 134702859460773)) (node (lf 1585337443753328672) (lf 846777891995222072) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3359055)) (node (node (lf 87971199107208) (lf 16107143280) (lf 87971199107208) (lf 87971199107208)) (node (lf 7010609527555859234970) (lf 6272523563778688778248) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16040911023) (lf 10940022812)) (node (node (lf 4362346521) (lf 109963646042170) (lf 4362346521) (lf 4362346521)) (node (lf 12027736550504854511682) (lf 1098955282677628940) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 140754200477880) (lf 7600869285471334072336))) (node (node (node (lf 110511187370117) (lf 963853891463200792) (lf 110511187370117) (lf 110511187370117)) (node (lf 16107700368) (lf 122609640030228) (lf 16107700368) (lf 16107700368)) (node (lf 16443482323) (lf 9002812839971183280166) (lf 16443482323) (lf 16443482323)) (lf 3490077)) (node (node (lf 9731956877) (lf 112162266251316) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669463) (lf 105015709204536) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990819) (lf 945859281344397372) (lf 1990819) (lf 1990819)) (lf 3408225)) (node (node (lf 14698111115) (lf 918836583665713196) (lf 14698111115) (lf 14698111115)) (node (lf 35738221977645) (lf 765686708812726280) (lf 35738221977645) (lf 35738221977645)) (lf 16443662547) (lf 14362632278)) (node (node (lf 417827) (lf 963883583377424462) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 828760191729549332) (lf 1663051) (lf 1663051)) (lf 14020102025499227619388) (lf 1117002668415320080)))) (node (node (node (node (lf 1204359) (lf 10200907800) (lf 1204359) (lf 1204359)) (node (lf 10847144912192639614982) (lf 9150548943038434689100) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535388921869) (lf 5906235412) (lf 44535388921869) (lf 44535388921869)) (lf 9445859000902036996286)) (node (node (lf 13624369291) (lf 7084360458003596869660) (lf 13624369291) (lf 13624369291)) (node (lf 33538930286643) (lf 990896932388569124) (lf 33538930286643) (lf 33538930286643)) (node (lf 12765696388745191374874) (lf 846770194340085802) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3408175)) (node (node (lf 10182836931263069331474) (lf 112163071557696) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 11511308769138242387992) (lf 111063492919370) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1621361844068098150) (lf 115455700910160) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3539313)) (node (node (lf 990895282853224602) (lf 1080977167783411756) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 516155) (lf 738667311682322444) (lf 516155) (lf 516155)) (lf 8121147479) (lf 6641512492847125954576))) (node (node (node (lf 1155205) (lf 864774695634173976) (lf 1155205) (lf 1155205)) (node (lf 837765199679471754) (lf 1004411577682149384) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 113813078204559) (lf 6789203550022498926628) (lf 113813078204559) (lf 113813078204559)) (lf 3187075)) (node (node (lf 112710479126669) (lf 8043699236229295472668) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538661720085) (lf 945860936248999974) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832853197) (lf 9002857882564526833714) (lf 14832853197) (lf 14832853197)) (lf 3375425)) (node (node (lf 14429905047) (lf 131955086458956) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 122610311200856) (lf 1531963) (lf 1531963)) (lf 1966284) (lf 3506557)) (node (node (lf 1564827) (lf 8043699249423435006004) (lf 1564827) (lf 1564827)) (node (lf 12953526433) (lf 7453331359479384997900) (lf 12953526433) (lf 12953526433)) (lf 66528306077785) (lf 113259361976336))) (node (node (node (lf 13356032135) (lf 7600977376260437671960) (lf 13356032135) (lf 13356032135)) (node (lf 16040452239) (lf 1004423672578670604) (lf 16040452239) (lf 16040452239)) (node (lf 12396716465226540220432) (lf 9002857874867945439268) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3457297)) (node (node (lf 13892706443) (lf 14630469676) (lf 13892706443) (lf 13892706443)) (node (lf 1098981675319574692) (lf 1004403883919212594) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 942181) (lf 101160975990840) (lf 942181) (lf 942181)) (lf 3277139)) (node (node (lf 101165808427144) (lf 837768490630152236) (lf 101165808427144) (lf 101165808427144)) (node (lf 9224227823600260169882) (lf 630578720528236552) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 70926084153425) (lf 981874339434151964)) (node (node (lf 532513) (lf 963880284305670208) (lf 532513) (lf 532513)) (node (lf 127007486189767) (lf 828752495148040212) (lf 127007486189767) (lf 127007486189767)) (lf 8389615675) (lf 7527091316375616405520))) (node (node (node (lf 900799099506311300) (lf 10469343260) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 63225610018867) (lf 122610311200788) (lf 63225610018867) (lf 63225610018867)) (node (lf 1761367) (lf 846767995316830246) (lf 1761367) (lf 1761367)) (lf 3490079)) (node (node (lf 10805715085) (lf 131953475846196) (lf 10805715085) (lf 10805715085)) (node (lf 7010591510958326464662) (lf 1099000916973879352) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852564517) (lf 1098981670956695612) (lf 7852564517) (lf 7852564517)) (lf 3514795)) (node (node (lf 15944730714125) (lf 918839882200645676) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311917) (lf 828737104132898824) (lf 68723839311917) (lf 68723839311917)) (lf 16846315731) (lf 1335420)) (node (node (lf 1466531) (lf 113263120449614) (lf 1466531) (lf 1466531)) (node (lf 99740291233316286277107722) (lf 1098976173398310932) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 1007735) (lf 8043699229632225706000)))) (node (node (node (node (lf 729663413244969092) (lf 102264782405656) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1035927981531652258) (lf 9150548944137946316878) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1679563) (lf 120952453791764) (lf 1679563) (lf 1679563)) (lf 8658067521)) (node (node (lf 24740957921293) (lf 9150404801462079504412) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538661834789) (lf 860280998456541222) (lf 33538661834789) (lf 33538661834789)) (node (lf 9224371956933029675162) (lf 93464394596394) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326259)) (node (node (lf 1237015) (lf 136352327729216) (lf 1237015) (lf 1237015)) (node (lf 106115288719513) (lf 122609640030288) (lf 106115288719513) (lf 106115288719513)) (node (lf 1958123) (lf 120953259130960) (lf 1958123) (lf 1958123)) (lf 3342709)) (node (node (lf 270363) (lf 6715425586424339398702) (lf 270363) (lf 270363)) (node (lf 1564859) (lf 765688907835981836) (lf 1564859) (lf 1564859)) (lf 16712130791) (lf 7895891089861657165840))) (node (node (node (lf 4764803079) (lf 1116976278525018136) (lf 4764803079) (lf 4764803079)) (node (lf 33538124898341) (lf 122604674023432) (lf 33538124898341) (lf 33538124898341)) (node (lf 1071978770998018190) (lf 8117369123332002562084) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 3285391)) (node (node (lf 918820095555379338) (lf 8043708243428550230044) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 103916265447603) (lf 990896932522786854) (lf 103916265447603) (lf 103916265447603)) (node (lf 121510666272924) (lf 1098976173398556722) (lf 121510666272924) (lf 121510666272924)) (lf 3522881)) (node (node (lf 48929945329673) (lf 136353267253326) (lf 48929945329673) (lf 48929945329673)) (node (lf 103916399648939) (lf 134155384815704) (lf 103916399648939) (lf 103916399648939)) (lf 7449731119) (lf 3441023)) (node (node (lf 1826967) (lf 837769594571014198) (lf 1826967) (lf 1826967)) (node (lf 680003) (lf 846753702739410956) (lf 680003) (lf 680003)) (lf 113643749955258445950812216) (lf 9664692240))) (node (node (node (lf 1188959098322862084) (lf 918817895189413912) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16174817455) (lf 122606686879764) (lf 16174817455) (lf 16174817455)) (node (lf 12470512453668770955282) (lf 990882084149657636) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 3227925)) (node (node (lf 7600842263877932630150) (lf 98967723868206) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407855638) (lf 122607492595762) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 843811) (lf 990893079266000952) (lf 843811) (lf 843811)) (lf 3490135)) (node (node (lf 6107389979) (lf 963869282075574316) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026781) (lf 74772159561736) (lf 35738222026781) (lf 35738222026781)) (lf 2105585) (lf 12080930868)) (node (node (lf 10805780625) (lf 918839885421969472) (lf 10805780625) (lf 10805780625)) (node (lf 127008023109831) (lf 990882084149297172) (lf 127008023109831) (lf 127008023109831)) (lf 16846250203) (lf 7527136352371890192400))) (node (node (node (lf 1138699) (lf 105563585773596) (lf 1138699) (lf 1138699)) (node (lf 100617462112403) (lf 860278799299035172) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804116164807) (lf 91265371340838) (lf 135804116164807) (lf 135804116164807)) (lf 3260709)) (node (node (lf 3422724115) (lf 13423263798) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 990896933999181884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6912794663) (lf 1098981670956761148) (lf 6912794663) (lf 6912794663)) (lf 3309923)) (node (node (lf 51131384569869) (lf 105561438289964) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810909) (lf 738667307118788620) (lf 68723570810909) (lf 68723570810909)) (lf 68727597867061) (lf 864793393975787578)) (node (node (lf 10773132750418740527108) (lf 117661166960726) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 129207314784459) (lf 990893079265738772) (lf 129207314784459) (lf 129207314784459)) (lf 2105595) (lf 7896134284241535614992))))) (node (node (node (node (node (lf 155659) (lf 981863891926204432) (lf 155659) (lf 155659)) (node (lf 98967120789636) (lf 136352864632952) (lf 98967120789636) (lf 98967120789636)) (node (lf 1053962173398221003) (lf 945859281344233492) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 2056439)) (node (node (lf 9597722763) (lf 10469998620) (lf 9597722763) (lf 9597722763)) (node (lf 133603213598867) (lf 860290893927120932) (lf 133603213598867) (lf 133603213598867)) (node (lf 1108007568553853078) (lf 6936804527508742930474) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3309863)) (node (node (lf 12013756563) (lf 105565599039546) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558553) (lf 1004418178912763974) (lf 35737953558553) (lf 35737953558553)) (node (lf 15503777959) (lf 945864779305205830) (lf 15503777959) (lf 15503777959)) (lf 3309929)) (node (node (lf 121508719730843) (lf 13422788652) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557138589) (lf 990868890009632780) (lf 106115557138589) (lf 106115557138589)) (lf 13724936103172250566708) (lf 981890282822516800))) (node (node (node (lf 1409392645) (lf 117657945423896) (lf 1409392645) (lf 1409392645)) (node (lf 25841543503883) (lf 1117024657305698416) (lf 25841543503883) (lf 25841543503883)) (node (lf 14832738445) (lf 6936723459416915230756) (lf 14832738445) (lf 14832738445)) (lf 8657969217)) (node (node (lf 81000833945388945089052676) (lf 864776898684125212) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64324987412501) (lf 1004403883113906214) (lf 64324987412501) (lf 64324987412501)) (node (lf 8389369947) (lf 828760193340211250) (lf 8389369947) (lf 8389369947)) (lf 3211577)) (node (node (lf 10268893319) (lf 14631370842) (lf 10268893319) (lf 10268893319)) (node (lf 136901614280857) (lf 134155384815696) (lf 136901614280857) (lf 136901614280857)) (node (lf 16040943787) (lf 1098999263142838360) (lf 16040943787) (lf 16040943787)) (lf 3506553)) (node (node (lf 1319067) (lf 837768495059386420) (lf 1319067) (lf 1319067)) (node (lf 11806492703664705601592) (lf 6936804511016068513804) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16577781975) (lf 702640715028725776))) (node (node (node (lf 10134560903) (lf 864774699660869656) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 860278797688422412) (lf 1433647) (lf 1433647)) (node (lf 7583965263) (lf 8117396144929766834212) (lf 7583965263) (lf 7583965263)) (lf 3178761)) (node (node (lf 5301739535) (lf 12214255660) (lf 5301739535) (lf 5301739535)) (node (lf 103916265447589) (lf 1099000915765919782) (lf 103916265447589) (lf 103916265447589)) (node (lf 8657772625) (lf 846777890384609336) (lf 8657772625) (lf 8657772625)) (lf 3342663)) (node (node (lf 101715094462601) (lf 136354072559706) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001394393243) (lf 134155384815720) (lf 138001394393243) (lf 138001394393243)) (lf 16040943823) (lf 10939990040)) (node (node (lf 2214830097) (lf 7527136375461634375738) (lf 2214830097) (lf 2214830097)) (node (lf 13691846788) (lf 76971720179724) (lf 13691846788) (lf 13691846788)) (lf 1153058410315284664) (lf 79173159059472))) (node (node (node (lf 110511187370119) (lf 8043744270026546003992) (lf 110511187370119) (lf 110511187370119)) (node (lf 16107552912) (lf 122608834625556) (lf 16107552912) (lf 16107552912)) (node (lf 14698569875) (lf 1098968476817227812) (lf 14698569875) (lf 14698569875)) (lf 3490073)) (node (node (lf 10035389081661512728588) (lf 102266661453876) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 135802102669491) (lf 1099000916571226162) (lf 135802102669491) (lf 135802102669491)) (node (lf 1892515) (lf 891816085681651772) (lf 1892515) (lf 1892515)) (lf 3490139)) (node (node (lf 12550627475) (lf 100063880069164) (lf 12550627475) (lf 12550627475)) (node (lf 33539064438813) (lf 738665111048454152) (lf 33539064438813) (lf 33539064438813)) (lf 7718199347) (lf 1638467)) (node (node (lf 303139) (lf 927853686846767180) (lf 303139) (lf 303139)) (node (lf 1035945575865442438) (lf 828755793682972692) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 70926889558077) (lf 963880281084444688)))) (node (node (node (node (lf 1204357) (lf 8043483061248158040088) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 9150512914241415659596) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053962173398212746) (lf 1098981670956531732) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 2023663)) (node (node (lf 11476787339) (lf 981870486713892892) (lf 11476787339) (lf 11476787339)) (node (lf 8929061900174174208146) (lf 1004418176631062564) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8120901657) (lf 9002839863767970807850) (lf 8120901657) (lf 8120901657)) (lf 3326251)) (node (node (lf 29139004497941) (lf 136351925076026) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524816023605) (lf 122608834904134) (lf 66524816023605) (lf 66524816023605)) (node (lf 13282196226605860044900) (lf 111057654382666) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3457393)) (node (node (lf 121508719730829) (lf 1117004865827602476) (lf 121508719730829) (lf 121508719730829)) (node (lf 105565801316508) (lf 738667310071709708) (lf 105565801316508) (lf 105565801316508)) (lf 16712114357) (lf 136352864952440))) (node (node (node (lf 11074084997) (lf 10201563160) (lf 11074084997) (lf 11074084997)) (node (lf 102816082649227) (lf 860278797419986952) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535523139655) (lf 765702102512386084) (lf 44535523139655) (lf 44535523139655)) (lf 17248952513)) (node (node (lf 112710479093899) (lf 1117002669220626460) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339638464533) (lf 1004413778718703654) (lf 31339638464533) (lf 31339638464533)) (node (lf 8389369933) (lf 846774591849726002) (lf 8389369933) (lf 8389369933)) (lf 3506491)) (node (node (lf 14429642899) (lf 113263388508236) (lf 14429642899) (lf 14429642899)) (node (lf 1116994424628740248) (lf 122609640210514) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 1966314) (lf 3375485)) (node (node (lf 1826977) (lf 1080973873812209716) (lf 1826977) (lf 1826977)) (node (lf 12953559225) (lf 828739304229896204) (lf 12953559225) (lf 12953559225)) (lf 2039929) (lf 105562780467216))) (node (node (node (lf 13355835527) (lf 1080973871933161496) (lf 13355835527) (lf 13355835527)) (node (lf 11745452175) (lf 122604942393356) (lf 11745452175) (lf 11745452175)) (node (lf 5436448785) (lf 846766895805202468) (lf 5436448785) (lf 5436448785)) (lf 3178765)) (node (node (lf 11745239183) (lf 13690830892) (lf 11745239183) (lf 11745239183)) (node (lf 846777897163571364) (lf 105014769680426) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1585337443753263136) (lf 9002857885863061717048) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 3408207)) (node (node (lf 101165808427158) (lf 16644014200) (lf 101165808427158) (lf 101165808427158)) (node (lf 9224227824150620029098) (lf 6789032397843495747592) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16040714415) (lf 837759151358033948)) (node (node (lf 270361) (lf 918836586887086138) (lf 270361) (lf 270361)) (node (lf 12027736546106338197510) (lf 990868890010189836) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 140754200461496) (lf 7896017190651223769104))) (node (node (node (lf 110511187435657) (lf 9150566928849641881624) (lf 110511187435657) (lf 110511187435657)) (node (lf 1466419) (lf 12818513940) (lf 1466419) (lf 1466419)) (node (lf 2007251) (lf 6936804525309719674918) (lf 2007251) (lf 2007251)) (lf 3522845)) (node (node (lf 9731956873) (lf 113261777895476) (lf 9731956873) (lf 9731956873)) (node (lf 100617327796375) (lf 122607895248952) (lf 100617327796375) (lf 100617327796375)) (node (lf 133056612319394) (lf 103359999246396) (lf 133056612319394) (lf 133056612319394)) (lf 3440993)) (node (node (lf 14698373275) (lf 927843783054671916) (lf 14698373275) (lf 14698373275)) (node (lf 35738221977629) (lf 9002812823478508863496) (lf 35738221977629) (lf 35738221977629)) (lf 16443662515) (lf 14631067738)) (node (node (lf 1351843) (lf 981897981886939214) (lf 1351843) (lf 1351843)) (node (lf 50033081294923) (lf 846774590507466772) (lf 50033081294923) (lf 50033081294923)) (lf 114852675792889672658288700) (lf 109960827469840)))) (node (node (node (node (lf 1335431) (lf 95667712540696) (lf 1335431) (lf 1335431)) (node (lf 100617059360903) (lf 9150566957436944203852) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132458688525) (lf 120952453726228) (lf 51132458688525) (lf 51132458688525)) (lf 8658067577)) (node (node (lf 13624500363) (lf 900818891990007836) (lf 13624500363) (lf 13624500363)) (node (lf 31339638579237) (lf 1004423674189283364) (lf 31339638579237) (lf 31339638579237)) (node (lf 12765696388745191309338) (lf 8117414162626811232298) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3457327)) (node (node (lf 10182836929063844724740) (lf 113262583201856) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 106115288719541) (lf 122609103208522) (lf 106115288719541) (lf 106115288719541)) (node (lf 1621361844068098148) (lf 120952453791824) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3178869)) (node (node (lf 8117414157133615939724) (lf 113258019799084) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516151) (lf 6272640659568023879692) (lf 516151) (lf 516151)) (lf 8121147447) (lf 7084234350616960499728))) (node (node (node (lf 1351813) (lf 109961363685400) (lf 1351813) (lf 1351813)) (node (lf 1053944579064422562) (lf 1004413776705437704) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071978770998051014) (lf 6936777502612443775012) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3195139)) (node (node (lf 112710479093893) (lf 9150503880653881835548) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325524299813) (lf 1004418176765280294) (lf 64325524299813) (lf 64325524299813)) (node (lf 14832853149) (lf 9002902918560800620594) (lf 14832853149) (lf 14832853149)) (lf 3408193)) (node (node (lf 7896026202252887867526) (lf 136353133035596) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33539064487979) (lf 12818645080) (lf 33539064487979) (lf 33539064487979)) (lf 1957999) (lf 3539325)) (node (node (lf 1826971) (lf 918833288352202804) (lf 1826971) (lf 1826971)) (node (lf 9445602264933595545760) (lf 846753701128798220) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 66528306077753) (lf 117657408552976))) (node (node (node (lf 7305658333200028598407) (lf 7896125281440327368728) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384971407) (lf 122604942589964) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728595) (lf 909817290051633188) (lf 1728595) (lf 1728595)) (lf 3490065)) (node (node (lf 11745222791) (lf 16107044908) (lf 11745222791) (lf 11745222791)) (node (lf 1098981675520925860) (lf 1004411580500721714) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 876647) (lf 101162049732664) (lf 876647) (lf 876647)) (lf 3342675)) (node (node (lf 1269787) (lf 864790088797028396) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 738665108095533064) (lf 1548349) (lf 1548349)) (lf 1657395039200723048) (lf 1080953531236483100)) (node (node (lf 10805813401) (lf 1117002671636545600) (lf 10805813401) (lf 10805813401)) (node (lf 113812943986823) (lf 846766893925957652) (lf 113812943986823) (lf 113812943986823)) (lf 8255135803) (lf 7084387473004291375120))) (node (node (node (lf 900803497552822404) (lf 98966515908636) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 92487031301390908245950482) (lf 14966128660) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48934106587207) (lf 8117414160427787976742) (lf 48934106587207) (lf 48934106587207)) (lf 3178789)) (node (node (lf 10805715081) (lf 136351522422836) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651925158) (lf 1004411581171810364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892455) (lf 8117513251714218213436) (lf 1892455) (lf 1892455)) (lf 3539297)) (node (node (lf 33537050976269) (lf 927847081589604396) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311901) (lf 846751502642413576) (lf 68723839311901) (lf 68723839311901)) (lf 16846315699) (lf 105564055535660)) (node (node (lf 1351717) (lf 981902379933450326) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 846777889042399252) (lf 120410416455883) (lf 120410416455883)) (lf 1007727) (lf 8855355968876922372112)))) (node (node (node (node (lf 1089541) (lf 105563317338136) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 9150566962934502342742) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980237) (lf 134148203937812) (lf 13758980237) (lf 13758980237)) (lf 8658034801)) (node (node (lf 42333143965709) (lf 7084387479601361141788) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538661834773) (lf 1004396186532397094) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956933029609626) (lf 990885382684540970) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3359031)) (node (node (lf 3691192343) (lf 12885917760) (lf 3691192343) (lf 3691192343)) (node (lf 136902151184567) (lf 12818514000) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056427) (lf 1098999263142838352) (lf 2056427) (lf 2056427)) (lf 3252619)) (node (node (lf 270351) (lf 7084387489496965791790) (lf 270351) (lf 270351)) (node (lf 1564855) (lf 765688908372852748) (lf 1564855) (lf 1564855)) (lf 16712130775) (lf 9150269686876188377104))) (node (node (node (lf 4764852231) (lf 7896017195049270280216) (lf 4764852231) (lf 4764852231)) (node (lf 24741897609229) (lf 1004423672310235144) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092016033906830) (lf 9002812838871671652388) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3293443)) (node (node (lf 918820095354028164) (lf 8043744272225569259548) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101716973740197) (lf 1004423674323501094) (lf 101716973740197) (lf 101716973740197)) (node (lf 1827035) (lf 990889780731117618) (lf 1827035) (lf 1827035)) (lf 3547567)) (node (node (lf 48932092846101) (lf 131955757547606) (lf 48932092846101) (lf 48932092846101)) (node (lf 103916399648923) (lf 120959097700444) (lf 103916399648923) (lf 103916399648923)) (lf 16175194347) (lf 1335363)) (node (node (lf 1564815) (lf 864791192335286326) (lf 1564815) (lf 1564815)) (node (lf 1679561) (lf 9002857861673805905932) (lf 1679561) (lf 1679561)) (lf 113643749955258445145505848) (lf 864770297587662864))) (node (node (node (lf 1188963496369373188) (lf 7896134288639582126104) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 16174669969) (lf 122606955347988) (lf 16174669969) (lf 16174669969)) (node (lf 14698602707) (lf 90166933454884) (lf 14698602707) (lf 14698602707)) (lf 3277077)) (node (node (lf 1187857) (lf 105564793733166) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 990896933328093234) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942187) (lf 101162049798200) (lf 942187) (lf 942187)) (lf 3539287)) (node (node (lf 10537361555) (lf 98964368425004) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311931) (lf 1098953083653881864) (lf 68723839311931) (lf 68723839311931)) (lf 1990771) (lf 12215148598)) (node (node (lf 12953329817) (lf 927847084676726848) (lf 12953329817) (lf 12953329817)) (node (lf 1035945575865450695) (lf 1098968476816801812) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 16846250171) (lf 7600923328666862616592))) (node (node (node (lf 2885787659) (lf 13423050780) (lf 2885787659) (lf 2885787659)) (node (lf 133602945179827) (lf 1004393987374891044) (lf 133602945179827) (lf 133602945179827)) (node (lf 135804116066455) (lf 990883183661285414) (lf 135804116066455) (lf 135804116066455)) (lf 3309861)) (node (node (lf 5570207763) (lf 112162400469046) (lf 5570207763) (lf 5570207763)) (node (lf 1515577) (lf 1004423675799896124) (lf 1515577) (lf 1515577)) (node (lf 16040911047) (lf 990895279094595644) (lf 16040911047) (lf 16040911047)) (lf 3342691)) (node (node (lf 85837127663781805736280084) (lf 113263120072748) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570745373) (lf 828739301008375820) (lf 68723570745373) (lf 68723570745373)) (lf 66528306044981) (lf 927843788759089210)) (node (node (lf 10773348923200854310916) (lf 1117012567778066522) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410282221707) (lf 1098979471933243412) (lf 120410282221707) (lf 120410282221707)) (lf 2105591) (lf 8855364976076177129488))))))
set_option maxRecDepth 524288 in
private def p25106 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x922116c1eb045908ae0f5822a879b0ee41e643d187720f4216fc39705bd08560f48214842707a4109424b8732092a1f9c3bb07e50b861cb82e08403079c100420383ce080a13cc1ed04f10ea61c983a8874f0e4c1d343a587260e9222dc3bd08b50f3e1dc83ce88b30ef422c46bd8d7e1af2358c6bf0d611a9635f86a48cb31afc32c41a58dea0692336c6f50cd91ace37a86e68caf1bd432b46678dea199a004c6b300111a0635986808c9b1acc326469d8d661a7231fc6e90c7d194e37486528e171c4438746978e221a5a36dc7250db51bfe39987308dcb1ccc37246ab8e661aaa348c7330d211bee39d86fa8c831cec32046e38e761b8a36cc73b0db11b3639d86cc8d531cec354469f8e761a7a37ec70b0e311b8638586e08ca31c7c32846d18e5a1b42353c72d0d4d1be639586f88c671cac31946d38e561b4a2fdc73d0bf51bee39c85fa89c31bec27046f98df2138233ac6ff09c119ce37e84e0834b19d40d246718ce60692320c6710349002632080088c7f18fc004463b8c76002231bc637001118ce319800886730e5419c433b872a0cea1fac3bb07e911761de845c9bcf07cc6f34de183aa37826e4c1f11b9136d62608db49b47074c6d14d798c5235e26ccc5791b3135860fa8d609ae30ee46b84d85897e36126a7c39d1a9d09661d08258887f130c21f423583e608d211cc1f3047108de0f98236893312fc24c4439898610e221bc4c3086d10f6261843c85ef0e7c17b42fb873e0bea17ec39f05f90d561ce8354869f0e741a7434d873a0d32110c1f1044108760f8821c847707cc11d428983ea0a22146c1f50519086e0f8821a890f130424344858982121217ac39f05e90be61cf82f8852307d4148428b83ea0a2a147c1f5051d120626084808907130424143b787360eda6f9c5431a65128625f84a0893b12fc24e449b897e126a24fc4bf093d00de0f780369ab713046ad419b83ea066a6b1c39f1ac537c607e82771b3e04626f7c4250a6537b637786658e4a199210fc507043d1b7637a86dc8d431c943504deb809a070a6f4c1630321379e127808f04713796330871a9bc7015428383e681af035c069801c9bc318a42664d91889a36426efc91310420c1c47e4ddd82da032c0e1466f8d7e19ba6e8c1d51ba1376e2a0853f09dd37661cf812905e9375e37787238e4a1c8a6eacdd5103e0c2440d4dd586260c2c47d4dd3849a08da6e7cdcf1059374631484cd1afa34ba1a8c39d06a11a3e359868e9b9f247418389029b9b371c6e44dcb802a01c26e4c0490441371e28285010c2909de0f682769b8b075c0a54dc38a26370602f8dbf8e0e192e374864a9b7b07740a94353873a0d4a6ddc163032d36e630b857d0bdd2f9e2a6854909dd124623b849096ff2f9c0a0813d16fd2f9e5d5813b17092da65b48be7027a322a6dbc6070bfa17326dac12b090936ce0d381b1029908260f78208840f069c0d88152806f00dc1034db181fe00ac15d8d5d1b5f1b2408b46618dd21982104c0330411198e35986629b5b00dc1024dab89c613942f14d358a0e34d26d4c60d0c12181c10c82fd03720962322c53b0c890eae30d839303aa0dd41d54da78a7615626d2c61d0751368e3128453099d36862b180fd022e09dc6cfc6990cb5367626184c107cd024612c809101b6102a6cdc08504551a66395869882ab034407c415182a206a40aa4d99821611a216ec39705b935e61c98d789b2f013c06d83e6843f07c402a8253043d102604684089b2b05940b084089b271304099801d02be070a6c8c453088e1fc26c7c6b50d271cec3494d8d835a06fc07c4d8b8dda19ae399866a818304ac0a940bd817a00340604d8983e2087a6c3c08d081534d60f88d348877130c06d843a881b02342064d858bb2119424e4d838a4214c26c0c1d51af235fe2678d7d8d761bce37a86f29af700cc1024d7983aa0eb26bbc39d0bbe14fc30a4d75897e0e742f08614833715e4085828c833306640d3819a9ae713cc1004d7189fa010c1e84d6f83fe192602e85cf8cf21cb432445cb8b9e17fc2e54d6d866a0e2a6b5c02d01e602ea6b4c1e7056e08f41014d6783ae053a078c18901e202e26b2c2bb17f518f631e87190b09358e2d5813505f135862bb85e1051d357e07f81189abb13d415d82029ab716ac09a84849ab3072c0d284cd0ce21cec3754d5782321b2633e865f8e16197a327c6c90e56193a6aac035078d354e0908595028a16fc03dc6670dea1c9a03cc07b001601e26a8c52b012e102a6a7c5df069d3536045824d0471351623f85ac8d073514341443b8a9e10ea6a5c05300393526094831902951a26261843a8c87190c34446878d0e1b1637486c48d831cac36446358c6a1b026a3c6c11a8b1cac380468b8e561a2a6a1c12b03851b5631e86d48e0713e41e746398c721c0a342c72d0d09187e30f85bc840b07bc1024d418e561a0a69fc1ef041134f626780eb1a771bc432ac7110ca904ce0978133003934e6098812d003934de0938125003934d602a82209a6712fc1fb843a9a631aa439d872e9a5f0e4c1d546458de21914387855881c702740714d2d90b6122c50a4d2b82c2059420641ff83ce07fa14acd2b1a5a0a541548c389a5b32bc14b8c4c9a57329c621829d198d2df66958d2d004200945be4d2d9a562d5c0148b489a57008c013802b1695) (q (ReplayFast.packedGroup 6 0x2aa2135c39d073e03ec07e8289154101865178ac11e2229f4012839f07363c7c19581391e3616bc78983a109e61ba433f86790c9618e4030851701be154c1354f1f9e260e6c5528f1d037606b40a74f1d90320c1c4744f119e2606ec0d68a5b1a7e00bc5178f111e3a2a92788c1bb035a0e7c1cd8f109e3b052c09d88189e373c4c1cf839b11ee0cb4552830911d13c6630286130b893c4e7878aa11e2629f478bc2a314b53c562e2832c9e273c3c55081bb035a0e7c1cd8a5b1a7e0a640178aa51e2305341954f0f873a0e7c14582890ade003c52d8d3f158a0aec53e4f0d873e0e84785c04904353c261b8871e8df70e542ea86fa9e0f1a7c35a4f0583a238e22bbc57708a6111c3f245778fd611244f845738aee15ca781cbf919b20aec6214f01805607f277fc12b02993bf605a81d9032d173e02f85cf0401352e0e181051a953bee0b785e109393a7e30d8e9e9df3032c066801c9def05840af8ef580d2018c00e40e381c63bce70783ac9de316a417e4d0d8c36129c2674599894a0fbc2208d0c85bf166409182de9cbb0dfc1128e5c9ddf09bc776c57b05a938de1b58e368d4b1a9437b4a23891e122c5114eeb9a72007413e82f89407280c22389f29dd3072c2598dfc9dcf0c2c08f859705bd3b960bd817d1709223e25384b3111d3b8e0b4801c9dc33b8424489ff094e281a770c8ab096627f26f6c1cf1bd9204e25388129dbf174c6fe4edd839e051276dcedb13f6123c4254edb8912122c4284e2b839e38aa76cc5950b793b5e0af81909dab123c6964105821204140e1487390e6122443648c1895e12c425288c09da7117c2404ed182c60e140c84ecf839a0dc430e830d07512006227844110013b3630e85d309563952765c39d02c6070a741c0d90a863a0a764c16306a53b1e0b283fd093d3b1643984a710dd3b0e0eb8d7302993b0625d8da71d4a007275fc54f01b610f274cc1231d3138d61ad82251c693af619d8d2f0d561ada75dc08b1d73148c11c4e0d83aa383275bc441089e1f9275ac09f038e113c73f4eb3818e071c2248e7e9d6318940e986589d5f00b405c4ea99d5205a4144421580760852756c1b905f93aa60cd8ea905153aae294823a9d5315dc24e4ea787120652752c15f03253a8e09a84869d4304ac2434e9f899a37742f74dfd8c3637f274ec56f0b213a6e0b181949ae712ec0d88127024a38746d38d729d33166416e4e9782d2070a74ac66f03013a4e25a8e189c6f05642ea8e37030138462298e109d23117c6ad4e6f873a39ba747cdcf00e13a366ee84cc8aaf1c2c2ab4e8b8cd60602744cd3507d53a1e094814e88f3122c09084d108f23a1636d86ee9d070f5c21e4e81979233c41218c5c9cff039c32a86f11cbd382e1bf8e0a9cfb34ec7304e7b8dca1bb273cc6b3092d39de69781810cda1aea32cc539018e19626c9c0b11b25396e0ac8e5a9ceb057c0b0801c9cb70dac72d4e7382ca065a367c6e50d9d39c630e835f1c7114f62d1861488630fbc29e84309cdf176c1a885738ae61852736c53d049136ee0ed8dba9cd7144c734c6390cf1399e35d86f309a139962ef83529cc7117c24e8607090938a61bb8e289c7f071c72f836b1c7d398606280e69cbf12cc30d84ce9c8f0ddc7234e5d82b2396e2ea833a9cb3148c11b4d438982350a72bc61d1cab34bc2f88e538dfe1ada728c2250675393e6f983f701b2035424d84670039387e0b28e1e9c1307547044ded89a237b40a24da7816e064a6d1c6251b4e368a726cd3b09a1175e2eb83ef092d392e1d48dff0289392669c82fa9c1712cc7054e47839212cc71e4e458bc21282705c1cb08a602746d18e0b0de2068c32a80e69c87117c2504e418b32048c23d4e3f8baa12cc30d8da69c7b114c7044e3b82520be271ccd2f1c1e039a143c5db02ce0a1c1aa4e378be219be33787369c6b05742eb833a9c6706ac0dc814c9c6304a417d4e2f80923622716c61b095e37f2715c121028938a630e8d2e9c4f059424f4e2582c60e22711c1b301f1388635987349c3f0fdc24f4e0b8396382a70ec1d70325386e1fb843a9c2318647088da29bf71754398853b044a1c3434986a91bf6092270cc3f71c2f05bc2f0849e9c2b0f4c21e860f090d384637686f10dfe1c2c7084e138c4e34ba708c5f10bee1562707c6570d7538363148d2e9c17368c6c581809c1318a46bf8d2e9c0f03446f94e0582b20602701c08d017d38060c08d8b099d1c5635e87149bff199c35d4dfd9b4e133a6fdc1a3067537e66e780749bef17542f84713899e1bcc389424b8a7a092a24ac5d3092937d62a9826c9bbb1bfc3764dd5875e0e3a347c5d30be119d634786749ba7023c04b86889a7b074c22780a11a79373e02280470385373605a81929b63186c2668da78dda1bfc2f84da58c7e19ca32cc0e70ab2196438a4da18a8610f26cdc01300e136060eb814c9ae702bc00e4d6f818e03a26b4c02f1a7d357630d8d5389661332358c6b10ded35360858579051d1cf60f88dcc8e7707b46d04739804a35ba399c48d1aa51cc630c8da687270e4c6c040e3838e038a396c4bf1bb91cae0f88dd28e4b37546e7471f8726369238cc1e71b611c4628d8d9a8e070ee4381470f8056357237ac4f51ad11ba60f38d7281e300b407846e78b3a171235fc1f31a9907f60f381fc875b0e4c1d642498732) (ReplayFast.packedGroup 6 0x218659c88031f2e2c6c2388860908f12fc4fe83ef108d27f62618a1290c3131c3018611098627f242cc441088e216242ac855089a21824fec5c513fa0fbc509c48910c527f625f84c70c06184459c85c5108d27b630186111672171423a4871967221962628b249007200c592485d898212fc6cc4847891221ba3d0c4bf101e06bc0db84c3094e1294762886510ba18840c98195013602d41ab83870f42211c22481d3018e38e2407c80f095212cc438486d9f2e2c6a434c0c91cd9131e4f68b251f3e131a401c86d1681131e52b84c7164a27b42608b39098a2d0425d87b70982130c2248993013a22ea263c9ed100621a40e084c1035e12fc59282610852295c07c806900de2ce41028a9913ee26044ea89fd098a131c26482431ca927b643484c1142624c40de84c1035e130c7d089ed00de0532509cb250ffb13042618a130fe611043fe4a138982130c224844f1411200e4018a130982130c5928447089a2822509c4c10986286c5098fa188822c92401c869038213040d784c3164a3e847d28a1b089227e47d188029f4b070426081af0986111c22989ed0ffa3e8e03780f89f432c947cfc86d08562d02436c4c5167121a626084c310be20ec4368869088e2c92436c4c10986217c25f8867164a11243ce886d04c2129c42181d506ea3e32729c1d50c52174c25383711e12394c2f74f9d85c60caa7cdc2d904ed3e661638036805f00bc1024a4d85760802524ca4d1bc629227cbc4bf0986101e29084069f2b012c1f04f938c3617ca7c8c06f04d93e3e2f0816f06a53e3630e8e558ba639527c5c48f095e16f46eb84cc9027375c2de480f9026203a7c4c62b0b99367e07e8563054e045c6cf82789c47069c7114805891e20127c3c4f112f53e1619a823a9f07010c1094f498102105c7a4445d89be11727bec5231ef93dce1218f729f030ebc1c44f7f856e090c1014f7d867a08ea7bdc2b902ee357a7bcc5230a653dde29185309eeb093475c4f73856a05dc6ab82029ee339a40ff4f6f82ca12827b6c4f9007a0f3a7b5c2e304413da627d82149ecf13e428946858d0a18da7b2c36b0b093d8e1ce839b05920e2273bc1c91ced3d86080856708b93d7e1ce839b12aa255c1ae88889ebb04f402f4f5b88463d6629085329eaf0d7c4ab4f558d7a1ca2738c1d11ce13d4e1ce839f0ade0b141454f519a82084a7a7c00f003202ea399c013017506961ce839f0ade0b0414540838ac203fc1de806103d20e4433b867f0cfa1b4c33086fd08b611746af81170b06161424685950242174c256815b038a185c2df87330e4e00ec35981a50c66020c24b4f4d8e3a1a041004f4b89d214ca206c42308193d2624983f49e5b13e401e851100ba112c1e740619e5a10a40308f0d1b1a3cf27a3c05d1b7e14427a2c5bb0a253d0e27c85109e830c2c18989629e7f002c1024f3d87420e6c1314f3189c614c2796c061073e0e8410e8f1d89c614ca78dc5530a6936be0908ed900f701ec0a14d878aa61442696c5211b0d239678e88e4968b00ac09d85ce966f13a42c8450f9cd2143a579c07f01512b167348510957b11d476a88569573146c1f9447588ea12246964a9d89e20a9c54e4ab58daa1b0a558c4f31cd61ba2554c4a510dd2016402848b0f3d2a96302839f0c260e6c198832b0b1e1712550c0fd05463c6a54ec56312f529f631f867e94b718340da846f08e21272523ca4714b62cec2db8b3694b716ec2dc8b44948f2bb457885b515e5237e01582af02763c6a206c521081901860308a5a8abf012c1f2426b8a7617ea030cf3d15622af452386770d3219f437e8061052636b453e802b0cfe198408c811704d6157c54e8ac48abf237c0e480610526157c2c2858306ee18741898aa907522a9435c82bd0d422a847738276953b36b453e802b1e7a01841498ab1157a291c33f8661022e046433b869911be2ae409f8aa505920b045548aa106ba09e42b3846d156909ae6d6826b14f9291e5238dad14fa00ac030829304d6080a523cdad14fa0e741cd8f2d1e562aa454e823f148e063c1c54ab195622ae2560cdaf04052ac62628ab0945f063c1ce839b071525ee2da858291bf237c1cd88ca91bf296c6d68a7d1e562a7411f8a4707420e6c7988f3d1b5a29f40158f2b153a3cb45548ac109e6018414983a10736080433b869912f60b2415e8ac51542157c13c822511bd25ee51781bb035a0e6c552814b12f5157e2b1855f15413cf607f80fd156a2a8479dc39d073e3ce6085857905213cde01883c68abf0e741cf855f0ac20a440858ab49e6b07f433d80a89e6710a41e34f2d9b5a29f411e8f2c9e6303cc1314f1f873a0e8478f4f2f801a08124bdc13b103d25964bd830712c93cb654e8f2b873a0e8472c4de59bca045a794c56f051519ee328867a9e4f06440bb8f25912a224c1af889a9e470e741cd83889e4316d447b4f1f811608d278dc1170d921ba21e8c4f9007a0f4278bc02b1e27045c36482009e1f159c080845a933b04fc08b4953933a0802030c95315423c3c03049a1840626762c186fd0cf9254e01b8a7d1e2e01861cf83a100c226741ce89a112a6089472c8a9c9e233c6419640619e2229f4030826b89e62b02030c39f07363c7c1958a5b04d63c4453e802b02723c4c08b865f0cfa080c0308f1114fa0e741d0839b04c603cc52382430712))) (q (q (ReplayFast.packedGroup 6 0x202226dc4fb09f2217458384e101fe211c09e802302020a4c26d84dd09ee13042618aa31bc6367451a886f155600e400a8647149218cc147807f067a2a7a551caad05c60a3400a8f6a90df13ec27c885d160e03fc423813d0046040414984db09ba13dc26084c31bc6367451a8aab007200543238633051e0cf454f80851ec22c0a423c4f909f62b8a3d0c4c10986211a23ac10105620acc23a410189f213ec0808ae28e3700c453b469b859600da26cc2d905c62b5c07e827688eb39b445b410189c21a6c27c84fb0202295c2da8f150c22180c2e2847509ee136438d846b097e21bc3d08a1a8e3706f40d7814d0632200c6e48aac89b31a6c27c84fb0202295c2da84d309b2160c38d8661160e03fc7908117116e009c6bd8a488d3711d427c84fb09ee138409e869b146227fe4018aad107f01247b5469b89f213ec0808a570b6a134c26c85830e2e1a6427b813d1462200c5568ad71b9203f47cd410189f213ec080846f160d040623a84f909f6134c26c84f713fe040401b88b709c204e441f88f701fe00ac09e8a3110062ab46e482d905c60c7c56b827715461a6c33081191ecb05cc1c7410193fe04047b28037116d3d9627d84f91462134c01282010cfe1984325805f000a3d92080c47509f213ec26c84f710062ab46e480491ed60b6401b8ad7116e040413b869b0cc23d962708f218056045a4ffc47509f213ec26982cb059222dc4ff802b01fe3c4c551c02b027204f4518880300622ab457b80491ee601c40798a4890d72bdc6f18aaa88eb138427d84f9098212fc261847501fe03f45838d99108f2b5c6f18aa288eb06f40d7814f09f213ec5718aa7027e184430185cd0b7613044358851097e21bc26984d909860efc23a8847094a2c0c50d840908e2292452b80271bcb37944bd4b078982130c55b8de3160d28d66ce803900bd28c626084c3146a378c5184f158af613e427d86030c2217147908ae295d70b8c1d78f14954f13042618aeb1bc62a9a524c4c10986292245bc4c1098622da799c4290a693cbe045823894d315bc5344dcb8a461afa534c6030c22372a50bcb21142e2c2a4e1c0f300e10b6e16d89c28b9f009401d85ce907f1304244848f107d138627084711eca29d2522c0351e65138653d8f2f097e0704522840d14d20eec0538e6d14b213cc0f389ff006a10a47d084e10c7229c42da8f1b0a193e8625f81c1148a103453485190a36297c04582390a623e7e12f80ba9ecb29c42628a6a9ec312fc261841f08113cbe26084bf0ac2158c5368d9914c13b5623b87010c6a35c2762c30d028637fc1d44e6d838235ec522473980761ce272ac56f1b9717342c841c183822d1e20e8f969683194c33f81fe967310bc2634b2f86c63d92592c4fb0076084a58dc4f303fd299e291823a916f13ec27c879b94fe378c545456783aa18a41d68d7d1bc107062b38a690382029c301861108e229ec53885c50b6a11ac4fd847714d907065348567013607040de81af14ce200c515842514e2053453580f901c210543cd848b0ff9159e04d81af036e159c53a8a69032622da4ffc4c1098613ec27c8a5d1bc6299a45bc41714f6029c301861114e217142da89ff16360efc45b4b1b895222ba4ffc4bf13fd285e25f84c3085e27ba45bc4a9116d27fe50b83bf13fd2c0e26084c309f613e45578de316052c3e22480c703a639340744ae38982130c55d8de3161529de024807694af13042618ac71bc62c42520ca3f10062c324fdc4c1097e130c50f89fb143a0efc1f78a149437130426184fb09f2223e55f8de316191b5e291852e8acf29a42b3846f14ea026c0d781b7032629b424984bf111e266a34ec4f30052080a2b3ca69014e286c33b8a410ace0a4c1668a5900521ba22b3ca75013606bc0db819314820e341c7833508de29b42b38a61067a297c11f803714b1159e24981010ace3d8436b869d04f200dc52c8297075e298a50dca1b14832994120824314be296401b85230c1606dc16283511e5e08ea50dc6d3013606bc0db819314d229d450d82c314c211bc53684931ec1286e36986c1071a11bc53684931e923d8428d8a61067a297a436cb17098a2c4a432c00f1b95029e0538b3908e22192263c04309fa0f3a053cb25014e10442638a57082a21b2263c0a70822131c30184c10c2212fc26184091636104c5a0846b1caa2ce42e28a1b165e29041f78803161e11dc32e40a79672029c26386030c2217142148a76814f2d1c52b8e6d1672184430185c51436029c58d84c7083a29de09c84c11da9029e4018b0f098e029c5a0846b165e11dc53b842f164929de26084c30cbb123c50e40a78102200c58783b90062131c09c84c1097e124c5978d9915c629dc0f682a701fa009c0bc81190cb6197431986510072029c06f8070917b12fc261842f092622f2736c6030c222ce42e28a4114ae131c09c81c1098206bc59280f901c2201272ac4c7167204f453b4e39839e18842668dd70b7d2a662108f968ce31b6c3384a1b898e180c2608611097e2ce42e2848f0916287a509c04b1b39200e26084c3100521c619085909007012c1f483e0898f21c45a0846b165e200c26381bd035e109459c814d08ee3cdc1f48b0e90cb21945a049fd897e130c04b852b081d27b62b7828e90c3004c05c480390c2109440148619006131c430847113d9) (ReplayFast.packedGroup 6 0x3bd425f8e96917712ac2e9868f1d9a1cd40ce8e789167076405a81549157076c1db48718b1e172a433c1d30892343242bc6211db1212e37b86bd1af1211e2358b3484ef158c13b440f897e22b42598a00879b0aec1538a80822f054c0d781b7097e11bc42b811714a62cac0e0847103262cd40bc83cd081e3e5c58b440f8926105c45a43cd83822cd40bc8b21117a107458b411788de219c08b84711659045e0a9847709c203fc23884e10202054c42b8867115611d426081af036e29540c9887102ee2bfc42580490062211c54b840f022e04e41df8076822f009c08b865b083a18d458c8b23085e0f32425c1bd098206bc0a68a3f027a0efc42548ab898206bc0db84c308e2064c45588b31176110459148ab8982130c5048b23085e22aa459ca550982130c0518b230882264a455cf971631219e0a98857035e06dc251886708ee22ac0c988b3098212fc25884a9142122ce26084bf1166129445f48ab88ee128c26081af036e22ac0c98870915711dc26084bf077e12a44fb4871877e22aa433c46f10cd215e237815308e221c42148d5512a6215c433c4c51639215e23784711aaa254c2708f61098212fc23b885711be26745894857837a13040d784bf029a270c51b813d10ae129443349c3898212fc4cec493142225ee2578a2092a72cb423b83c907d62c8c46fc0f30ff921c62388b351ec22c5c2378b2b0926054c1e488df10e22c8246fcf61162e0efc50b4871897e130c2178413141521be160828c90d7111c4bf485b863a053a428c4f301fe3c5a3d0c02b1aae08023cdc2af04011afe2c8868d89d214ba305c02d0092270a23ac47515751176249845d1e91137623785c488eb182c55781530c0618443468abf08e2171423a846b09ba27ea305ca990d7d143e25388b089bb11dc55b4475958e16d455d440f8c06184414982bb056a0abc151840f158e2c0457a8aeb15cd103e20782a3055e0a4c301861108ea395456a447585460ad4149860b036e11c426e856f08ea2aac02482e30516086c126835288eb11c423a80310a1e1afe55f868d898a2aca287c04905c601c410d825b0655137657084c515b111d62b788710ade0a3400a801908e200c41d7847501e601d426cc3bf017511d60d781b703260e3a207c2a3055e0ad4149802b097e130c5778abb15f62b74024885d0ade0b8c7b5821b16560a3414584e3048e03fc00c8335067a103c5688b17075e146c042832b045a04e434686611eca044a0a9c15309e21afc52b415395c61afc52b84d908ea143c73684dd02a628c4011813d006e0a4c6f246bf88ea143c0a98a311cda06f426081af098611c4571814d027a1e6c6f18b0d006e06bc0db84bf0d7d1e6e0a98a3108ea143c7368ae3027a06bc0de814d08e206dc25f8abf006e1afe1668195101d15e61d78f9c8a1f1304261879a88eb138423a8ae289bb03fc07e84dd160e15e43d0447582a628c401284f30982130c09e8aa10f422174583800501fe2a9c23a8f13056a21aa002c4f3055e237c0028b4488eb054c518813d035e06f40a682ff075e180c2608611097e20a4413881f091220b42e2858f0af62064729882e82a711d4524815309c61cea23ac85b0382026c4018475155a1afc57b884715162144024815309ce139427181bd035e06dc30885910a6616bc437850f047e2b34126872b04360cf417c831f071e22de25d819290df06bc0db82a3055e1e8455382e3075e0a341c780191d81143e27981010a1e1a7242dc1c1004e200c23a86bf15ee211c54584f310a204041498ac50401211e1668d688d7f200c35f8a49108e00bc545484782a6139427988468d7f200c556804902a61394271802d1af603cc545807109e604e455684e10d7e00ac26e82b5159a08f4560485182a6154c41f48478382137438e483f89c614ba38ec02b1ee5137626084bf01f603fc2348b0688eb295c26c880308e9136626084bf0ac2158c5838d990f4111d6270802f1516295c278802b057611d455385b712a511d6556804914ae00bc54584dd0d320aec26c821b09e2054c271824d159a2b8c4bd871d0d0211d411f8a490e7710a429944dd8e0213c40808ae30b6a144a23ac1e70e1e13820a9ca1302a636b4545415382a61e844ff8aa709ba0a4c158847489bb13840a987a110ba2c1c4ff8aa7005613cc100867f0cc22b8c07f899c82a7284c5568049037a1844137815305f208820f6c69903da1be413c85191f09054e5098aad1b9238bc270815315161cec52b82a70e76295c27884dc8e770b2c6b444dd955a158c26c86990e2e25ec57144db805a03cc03a415389c200ac15184f3048e2ab40a98a49049a2b3411f807f040619dc34586990456137c26c4153805a00ac15182d9155a012458280f300e204e4571873b14ae11c42628b0c820313dc27d84f902a628c4509810109c111d65348a56820313ec27c81531462040414984f7155a11d46b488b688eb0a8c15787a1107e2a9a0a9c4fb09f2054c3d08101052600dc45b82a309c1054e423805909f213ec0de8603035e184425f84db154e054c2e6814108ea16ec4288a57077e216c2388aa91435136e423805909f213ec0de8603035e1844270813d029a136c52b85c50b6a20b226dc84700b206bc0de84e1029a13ec27c813d02020a4c2b784db056a22dc1048357035e06dc524819102ee)) (q (ReplayFast.packedGroup 6 0x3cd601d8648938b13cc324c0250c9208024b2c07f047e3cd2419c833114a25cc1b389c4907b259441a483390660dcc1ae896a906722341ad88a090232594419883c80f70c2c03d480b9016204281ac6ad0d2e21a2405c313101538f671e8836a06713cc5a043ad8c4e0eb2818c44713cd40be31385589ccf399c6bc502d83620262815c1d50c5213446be8e0ca05302b40598d38968308fc5a04e21835206e407c489d891e20da255c4ab1c4105fe0bf85f09023227418388109cb70a4416a46b195661ac472d502788c213ba31bc6390c6d204e3108812a04b12bc26749718c4212244b88856a04706c40dc80991a6d288651081a1067140860b28e1c9c03074c7004e218c3a0d7c2eb8e211bed380604f84b11c013d567aa8f069aa7185c2478d52a03f0c442478fa886c70d8c1b288a6a03b0ad460d501b99ae16d466c501999aa346c2db8d189d630c4c7584ca597ee32941518c40a01f075426845eb8dfe17aa0f1c18903c51f8e75b87e2a00f09ec8038350900b04e4402480d96f2403c66a480b901a0c244054b8597b600a45c24e8d89663a3280bc4ff07cd40562b7828ca027034421c40cd819a015a808c1d50396073c406500f82763052806ca311db5275627f83de9383048408f89c086b30d641b783711145149624489d4881714942054fd78112021c0e147b59fae1ed422087b2809f013c1f1500b84e23a62804c0930385356624481231ab1401e0d882f8a00b002c00980bea007300c2098c0aa00316dc6934fff896a12627fece5d1a6237da4dac4af094e26d22fac57d0c4217d26acc4a902b6356250bc4b7142d3c5608f85971e293fee0e9844909a101ee08f859700f53fe618688f69fef0be417b81311b113ea630d810f09663ea27f6c61703963fb27fac46f0901119623283f709313fce28e852e9fe312ec0cc4fef83e207d417b4fed86fa3fb27d4c1c5099a1bbc37686650cd63ea40a14fed896615f42fac5f509993fae28e85309e8300943248ac292a7152c4a94a1788ca285a4b2cf4112c93fa60c280be9fcf09fc17c4c3b854e30ea230c4611b693f9623084808997186c2654db982ca064a367c0dd0385132e25784ca8beb1bbc37687230dfe16f42fa8db88cdf023c11c44318bae1b3c218417f8cde05fa7f1c1211c953a367468df69c070c4c7014fe18c3637b27c5c617095e123c0e78e9f0bea3e2a767c4af039e3f4a6bfc629039a12bc6bf8ece80f701ec2de4fdf867a08da7eec62109a13f6e00c801501b93f6609a82fc9faf113c51a4fd5838a185c259848f1fa73a347c94fd18c02183c2e24fcf863e171a4fbc9f718c22f641538c389283122c4a04fcd8dfe3e4a7e5cbcb0b6e2f327e4c04b08713f1e25983771bc13f1608f8a209c0b072c1b38e049f8718a46bf8aac9f83165423d4fbf89f22ac26f2c03d1bca3d0a7dec48f13ad3eee2cb830b0b7d08b6345822c9f730094561803d0c913ede09a82fa9ea33d4433b4f8389fa3e0a7dac48f13313d260838f489f67072438fc3770e3d1b9637286b69f6312ec70e4b4180522d045794faf82b63a543474fad888224d27d5c33d05a53ea60d0817e9f4f188c7254fa58f72111c3da4fa380a20882725c1cd1c9539b60448e6c9f43353417e4f9d9042043c43f4f9b858e35a27c2c16f06a93dee02a8d889cbf014472f4f7389f62c9434185108753188c0e683a88fff1ffc22087f6902715f440984d09ecb05bc0b2838c9e930cfc1474f158cca1a843918a2102860a9c2de4f138c8e0172783c6170afa16f2773c00d002601da76fc049008e0bf2763c621039e123c268486180162182758c4411c053a8e630829b18713a5e18688ca9077122441d4e79862223124ccc83d09162662736c1830171397e17482209bd707546f54e558112060c05f4e3d930a0c4c4b943a99dce3c1c1d44833861220ca714c3430475380e0e68e029c3f0c2c4634e03891e37aa6fdc18f017937866f08d7d155937ae3148e67155937966df805c820b04142344dd7902a122c46949719bae13424b4c96906e20d644b8496992d20d944be4daf811602ea6d3c99112da0d7c4ba47218d3e1c826d0c103051935ce1a98ec902d602fa6abc1d90321342602583e29a0f25341ba891a9a0b041c1464c7b923e0dfc43e47218e4216f25a2c013047122ee30e88ba81c707440714b07891a36ba581c4a71dbd2a860158aa095ef0abc5a24aeb88963ac256ec1a91ae52b661b48dfa8e7b3c3439e4091874202424c9c1cb13251e6e015879a95af009c7bd4431819210c22ebc15d0bad2b3625d8da6958f074c71e4ac3804a2c6a560c4b91d8d2ade0e48e289567072c72f4aaf8972387a388c1eb0e211c3e0f3870e955b18a41d34aab81a2368223ac47515852a9e27c84fb18f52a8e0fa81f3153f0e2452bc38f1493058c1aa4a37806a107c7014a35889224ba518c5ab1d45286e25b8a1a9443165c16e4a1b88be285a4f7c7e9089227ba50bc165093928466848d0709263412505c1b10352064a504c04f038527fe4ff8bf3053a2f6a4ffc2b5053e30ea4fdc1d9019a070a4fbc9f705460aec65e49f798360a945f849c39b8e08840938dea933b130c06881c2932712a426647498e9213ba42bc48910ad1e46245879092a7151c27743938c520e4a45fc6190ab110ce063844b0a7210ca45ec1dd0e5a) (ReplayFast.packedGroup 6 0x7541d686211f8204842df88571dba13c401e8d46800300046d68a968003029c2798041007e07b42618001164610a4226898c808301042a980a7000300fc7b08b1903da040428887010e1218d434081ff1586000451f8803161a1c0c2178b22807f18dc01f804189e6029a01fca55010209e451f8803161a00a40f681e703fe070408a8b43214607b401481ff0cfa1bf433f866101020ee40f38a2921420aec31f8f17023216144d08041007e07140ba86410dd6354a08ac67f10062c341dc8a75214218fc021811484f309e431bcb47163109e613c8b4309ea295404083bb0c6e00a40f681e703fe19dc31990a1038109e613c86378982130c01d803d111d09e652a82790c6e2c6420a8b228c6f10447cb43d188ee0f4213cca550c6e2c644fe8ad300fe11bc59683bd04f118de52a83bb010209e613c90a114e909e601481ed03ce18ec32880a901c22c8a0f6cb2303da11bc59683bd03ce09e452a8029047e2b4c4fe85230a5e2c642a980a7022a070404084f30202144485087010f4218ca13cc1ed08de2cb42148b3504f23c7451f8a13161a11dc46f427983da29d401590a1097e103458c842908de2cb41de81e70a6a3de42a98ad3010a029c08a84f30202144401d863683db2d0c0f68ad3047e295413c82bb09c109e656984bf081a2c6428d83bb16462d0c85184f503ce29142148279147e009485242799686180c30884c301e60fa458680a7166a171421785b51002283a0f6cb4313fa2c6431e8a7503da29540408523057600ac85090a303ce09e438b80a71f0e2cd213cc9fd16320eec34c863304f21cac55f87a1808600ec5204279866a0cf413c8ae083db2d0c53a82bb214218f44fe8b190776428c27a808b214e2b8457f87a103d92bfe15d802b09ea2bfa853c08b057600ac4fe8b190776428c27a81e7067a08ec28c90a58f421be457fc67704011e8608080a68c7b2d0c57f84e1056e428c27a90a1005608043d0867d06fe18f2850c0ff01fa4282851c5630ac24286570885d16593f4e30d8fd2a13f05a40864f5189e62b0c7348f6694433d440ff469f860a09c42ea86170afa1a7c39785ec8d3f1a7c3548a209d3f12cc0e58e9e875b41ac6be83aca13b186c49c509b8b3e1202842c58909dd3ffe164814e9dc705b47714e95805a421239bc7370bd917be74a85ee880317642778401093d3f9619481df076d1cde39b86bd1a5d3b4e83a856d0ad206ec242440588be3f9476984830c0e169c0d8813309de101425043fd87fa3ffa84cc1d902a939160b78e448bb317642ee84eea12f150c344509581a210f2849c24d1ef5424628f85210931423e29084eea11b0fa479b46d18ab61852365c6d10d95422e3158ef2a113012c1f480768d5700c41f486aaa10f108c04680baa10b023400e5083810e02343445081885202f283fc59f1b693f0e0318dbc9ba7189426746758a86374c75c41eb83d619d275bc1d51f851f8e3f18eb70892279a83ec39f0b42185283dc0550a0e0f8a83cc46301ad3aae1a28eaaa0ef15cc14549a189ea26822bac5750ae21852698cd31067541d62b585690c2941ce0e3837f013a0602232c5d908c92bbe0e8824b86ea34ba064c0c904952bb65778aed0385351e35c86bb0db61bcc7e08ffb1e86351c38150718b3a166c277506f8c5a0c9483645598a72112c2ac40e983a203a22dfc595091a16fa779c59f0b8903a677980e89f8304842468fc0a0db0e1c455506b8c4a074c22984d0a0d30c4c6bc5067995233841528c44890f167c2434ec9870a3b22832c0b7033127561ef89d520c7140c30a4fa19b66064a7abc1f104b13af60e88d2e9c2701d4022804b087929f64aa8f5712bd1aae02580748d2b071c1bf809d1f5d189e28f852e823704d45188d5b1ef63e8208bc35b044a189c29d81170492067c0d18ebc822f1a5434986ab0d6a0cec0ce8e12822b045c05340038236000c08a41fd83ce00ec53e81fc90f70d7c43d490790fa247c1b58906a0c3077477b81909fcf16947f34fc586163f127f2c5a31fc93ede01286e8942f176450b44618b4611827dac5ab1f6d3dee2838f7a9583177456049998a9e150c132483b93323ed441d505f8c421332644cc451756322c4b2c02912c91e465d48c89047e310a3a5c00f002a01da3a4c7490f221d2a3a4c48f09121d224c6c989088e263282ec929089a248282dc011002e01da6ffc1470385314e62d8bc7193a40cc68c4bbd98a62ef411f8c98828b05146ff83a4a08f01242805045847e324a612d04711ad2e2e5c5824118493eb67d6844d2089416640a848f11b1415e0ee814c8e2b072438a46758a3619d438847138c4a1c4c2ac5055922624ac18488fc9283244c49583131041209e4a0882d0912209a4a0c48f12811c5638a83ac90d721ac4c15053872625ca828c3931225413e279803d0c91413646588d90612231a825c8cb102a0c4c46c5049872624527d6cfad1275411e22388d0a08b111c49750439246111c4945041922623341b9887ea0631c54709502f83aa072c43e49e9a06227a238ac715205d2ae60428ab8972f090c11e8b96992b2ee4627823f19292d3611e8b4c96c309045b04b59847e2d62498c9310916208a81fc74709161db2280c5011b1140f627d8ab08e7313cc39c503b9256122449250399ba2232a4f8c44113e140de495848f1041)))) (q (q (ReplayFast.packedGroup 6 0x35f60fa81f3069a0d3c0d986090c75358606d854f0c7535662538e568a7314e40ea90309a8f41145db4d0183ea07bc6808c51054a32ca698c2610a5d17b630c85ec9a5b07d40f782d2968f05bc5a34c8f8a920962634cb430b96168419545f5891e17d2632c31720d92a5e30385ff07022a5c1a84c3d87063e3a5f9ce23016239d25f7c0f320c12f6e2cb86a10e463f1477785bc8817153c2054bb186a20d342948f2e972f13ec2798512971716742844b51835606cc7534b4d806201d25a5cbb719e205e46024b4783ea07cc2f083548be312cc2f84b4581b60ca40688262968718ac2e2484b8c52212a353c6a70cf12cee316862b04d12cd62d082fa899b186c2664b33870622aa0cec19d1a612cbe5cb8b8a965b113c0e98363014239f2218c4410861212e425900e932718844c94b2987062b4a591c23f17552c7e1d78c0e9633186c5778d7d1ff51ac611286b0962b18bc8364b0d870a3a6a584c4cd0bd717ac376488f86ee223a57fc1d703222be60d8814e95db0c8c1674ae19896323c11f8bb095b706dc30a4ad78b420bda569c16306992b3e6b08498917709ec17b82f50c0e22ea218c4a50861039e0e980e684230dfc80f41bf842206fa55fc2eb04412a5e0d383b6952302747594a7596a22d345a54a6f98d230f414d8c4694ab04ac2414a51836206a40ca4a418a8610da51fc15f032928ee0ed8387032928be1908e868d4b073c6a986a51f8928a67d582d6942705dc44449fd83ae3b2a4e7ccd918c20aa467a42a185420adc0df42a1939e2f7c1508bd2939f0a7c15c8c3e937f108434449bd84f60cca4ddc31d1bb126862238922933f0d7c6fb48fb861a0c0c47d471f89661c7c1bb8fcd0d6d259e28e851f0c29258e247811f06163b72367cfd70d9d258618888e8912b0df480f4893983e2f6c1528bf284ef10ec13b480b889224ea38cc3590217042c6ad470f8c1e18042e6440381aa100a34ccc650b6e319a342c62d0d09034e1d080d3012a070a32fc823091e24da31bc59f0b560cba08ac639022917ce281859f07cd179e2118d2c81530204054440388061a222f2c543202d16162cf85cc8a57034484b43918b3e12121b1c1d31fb90d662d58fd8866f177c1aa42db89f63d1213bc6371bc509ae6df8512812f025c295823884230a9415b82bb17dd06fe0df82a3056a32d20dfcc0f053a2fd20d6c37d0afa17ca0c0c15906d606020cfc4ad1f5d020e3168fe480830e6c0418af900820e741c44083835a06d41ab8a6f010606fc0cf817b08e22cca0dfc4710329067e0cf8041073a0e6c449889506b63d7a0cfc08314de0ad414f8a911ea62b6a0bacf2506b20d8c44f408394de2cec15c8dad152200ac27a8083040219fc3308041073a0e6c78f8acf047a05d42f48b3308d62ca46af837706d6268a0bac04112bd020e537835700820e740d681b507363c9c528404194de020c0208adb1e7605d45488f5308e505d60208adb1e762ca40418b3302ea2be40bd80ff052600ac08c865f0cfa0844780417580822b6c79d8083058611ca041c04115b606ec0df8605035a06d41cf8613073611c40418af9057a1a62041c47102ea09dc1ab804115b63cec5948b3b0ac20a4c030839d07220e841cd8f1f14de2b3c07f8d7b15220b5c27a802b05b61bd411e82ff0bce179433f867d0cf2020c4d087190cc21bf431c84fb0b623f1408c8b2f0a221a841bb826b133d05d613b835708e22cec0208adb1e762ca40dd81bf0c0a06b40da839f0c260e6c5288a6f032203fc013817715ae196c32f867d033e2a4415f8f2b15da17240a78acf1016090403f817485b713d40158f4d0b0909de13b839d073e0e6c16d89bb06d2258a16dc39d073e0d7c1ba896084ef0e741cf839b137e26f41ad8966808301046d68a90808309dc0208af904220e7419b88c8842308f413b404180820eec58a80fd883a3d62020c2db14a2273c5488f2b159e08fc03f8a6f01fa00ac149806103d207f451d803100820b2459d870f09ea19dc31982110086146c5848b1507d210741e3404184de06ec0df81ad036a0e7c1cd8aed029e0b4c2c7804085b7273c1378061037606fc0d681b5073e10a45178b1f166627f42378f5b14b60b245948b1515da124c20982da93fb291450986050c260b4c2e289fc94270e841cd88df00de098a4fec39f07360cc24e7c1bb037e18140d681b5073e184c1cd82cd058e1a66576814f0b921c9213bcf2b159d084634c81e90ac603f437c8633042209da29ec4c10a7926462b9829082d305a4233849a92db09446c4495188fe0f9a42cc33f0521067e27a8f7e81d707640ca40e581ca067c075485590b2215246fc1ad0376053245dc1b106a1223e30e815b095a39da13fc5a505f60bf413f8332907b133c73d8496902318846ac47a1889e38023bcc6191bed1c5e10e821b09c62d1234fc37b1c210d961b2869e8e0708d404790088d0b0c7c33dc5a10b991916312906b08a61912328c8ed062224da320c60f208e0bea31fc4eb0a65080e101899106be25b2101c37506b6273a020c0411079029601482030cf6029231ec3ef117518ee0f98f568c6f356c69a43a394623dec7da427d8b420be213cc27d05e907b673a819083831a14109417580c207a41d0839b0ef225441068632822b13ec28840418746204201fc48f0d721c8c36d86650626) (q (ReplayFast.packedGroup 6 0xf14134417f862e2a5c80382f90bfa05fa368c55d0da12fb629684ee96530034009809300e205246ff4adb805a3a3a56bc4af1d6d2b4e2c584ee90c70984392465d8cba218c244885e8cbb122c32e4ab782de17847c78351012e066c7224249849217dc7284aa3813a39fa504c44f095e38224dfc2bb17d926ee0908ec4891b12347f1499f83ae2be470e4495895a12524a8c63f077e1d92433c45f0905045e2a981168cd719ac8394859844a40d472e483d9a6e053225cc4b90f1305943c4478f80a6282234ac4ad0d291e360ec80b509761e2e73a81928f1307646e647878dee1af4834478598aa0a9c61b478381b200723c0c3191d0d1dfe1b98e088efb075c0d881910ef702ac0588d36841b12dc0b2820c8dcb02d46ab449582b612543728fb28ef33dec21d907a8eef056c0e5883c8a2f022c75d8f9f1eed03ae0b280ea8813107c204808d006a28dc05d8d9501d712dc07545158c1e18042e344d38a2e134c28a477180463d7227fc4ff20c51a1e3438f828ec30c3c7aa8f088ebf10842034757891a05123aac3f703391d4e3c784890f191d3e0fa81f106323762273c63b048e07d40f884e703e61d3a0a2c1cd02891d461d7832a8e9f0bd47fb81b10c0e0d523a2c06f1e6d1d0e1ac83308e83167c7c4473f8ab61574397c1b515b51ace7108d8085a3072c16846af86d21de2356c0d1137d0a861ab82a08d2f130476943ad83aa0eb2341caa3002119b6281895089d7041c42c449789e61e6a232c1271f8509e60968278880710746c143a9885637ea1a6c4b508c90cee2a3840281af091c31d80d685a3186c7464273860a3c52138c61b1d9d09a625a8e4e841f0df47d441ef86263e9a0e2c1c51aa5079618383a8833b0344344415d83ea07c408f81210ebe0d643b64157891e3b1c1858bdb0ddd045e1238268802318ec123801104c6055c08b834d0eea1d64008863b033a0794112815d14910796259874e833b12cc3a8415d8eea055c08b86830c7e0d3427587590c76383435a86930d5221a4703877f1cba1d4a0abc117094613ac3ba8759002218ec0ae82250baa18fc0ce8efd02ae0cec35487630d6a0eaa0cec63b002209c20aec63f0c7600441a681170946091c10781651dfa098a08bc63f0eb20794008834d02ba1df408b84eb0eea07bc0ce8c51047e10a45dd41e580220d340ae877d022e13ac3ba81f3192e18fc0cec4b90f0207547c6415d89d61d6431d81f3044a325c212863e822f0d3427587750eb2004431d81170ea21d3c11285d50c3a267c0ce8e56822f045c1a684eb0eea1d64008863b03ca1df411281591cba1abc35686a90cda1a5c39790730ef21d143c4815d0e7d07963ac863b0eea2adc35a86b70d52397437f81e509d61dd47c9857b069a3404139877a83cb045c25a863e82bb03446f9863e822f00443ac877509d60d340f2863b0ea21d543a785d3044a38d40ae81170d5e1ab435487570d661a5c35a849710d20b441f6852b0ea507961a684eb0eea1d64008863b03ca1e1c3c0861d1ff907961a684eb0eea1d64008863b0ba6056c0f2877d044a397435786ad0d5219b435986970e5e41cc24b87790e8a0fb43c4852b0e7f21a43c241e589d607943ba468389661cfa1a6c6830eea07d40f9834d069e17440b18b4709d61d0472b81c90e991d0630e8e0d0d6e1bfc2f8873f894e1d52341c0110ec513ae3ba8759002207d40f9837506fe1ddc569875085a3187475e8ab70e8107f601281fc84e707d40f78eed1f2509c612382628423059425b8e1c841f1e0c2538780841b075c0ca41e583923e32008c4eb1a6200420bfc1a9076d005e0ed8e72802318ec12382670eb205fc0f281f5002e07c400887430eea074c30d820f0ec2219c106807113761d7a107c74303ea07cc5a38b290ede1d3404e819e841b18ec0fa801703e600441128867190601c413887710eb907963c5877482ff1d0c3b2862f0c761d643ba878b03ca1d1c0bf82d10ee6123c59681fb877e1da20bfc62f0eb21dd43c581e50e8e186c0e985530c7607d40f781f103e61d7410685af02fe1d841128c6b190630ac64c827103f63da4341851682ff1e2c0fa81f3168e2ca41a7834d0ede1d342e88157095a043c0bf420d8eba1dd431d84ed03ea07cc3b98591042215f43a68c9b165208943b041e58eea1cfc31d84ed03ea07bc0f281f103e6077c0418771076e1dcc3ae8591063a15f43af8c55196a31e464d820d041e00940fd827304ea08a41138da490cf18ec0f98369044a2daa3c5c1f503e61d641bf83690ec22ca43a6477183ea07bc57642d183ea07bc19282d08eb7163c845474989da07d427581f109ce0d643ad831906361d223adc1f503e20d6427684eb09ce376456b87488c771d6c31d87711c0211243a147719ac2097c3b584470ee118ee3ad88671c221d0c12f80cf0c761d643b187710a6e18240ea878b0ec20d6c818478b968e35f43c5876f06ae1d342548e089c23096c3a1486790ce1d6c3b1825d1491219e433875b1c02031c524862903e207cc2a282590eb206cc0d5835b1c123c14251809b013a064c3a648678eb6219c1ab8d7d0ec1219e3ad8e011c1a1aec3798761168e1dbc43387749c0335843b54aef8c3a2bba168c58f05a103a606380e89b7f30e4621829917b12926275852e8f1707d40f98a488eef1ddc3c583690ef9) (ReplayFast.packedGroup 6 0x5fa1fec45f07f912d622f84b51df51b0e095814e8ce7035c12c4663849a025a028c051009a06ba2a3c1b31b2a34ac2a3843c8cbb03dc0d7464986022ab2321c5430d1210ec3374615812606ba308c5a11f9d180e2ea836b1d3d17260ed8163070606422bcc5ab026a046c38c801d1df205ac0d745758c1e140c0ce83e28ae715cc0a0813d17a915ce5b1813f16ad0006000878e8acb0004747450f80022b6a27fc00109fd13f60008b2889c3000436844c3800241da069c00101a5130600086ce897f00044b34493800227f2248c0010e0511b6000899088b700047eb4459800241d2213c00113a90fce0008df887e3000483e43ef8002270a1e8c00113f50f360008572879700046a543b980023b2a135c0011cdd08a60008dce83fb00046e341c380021cf20dec0011aed06de0008614835f00040e14105800215d40824113a0e21722080c923124223844848431124d029e000878f07c5016e46088b48013135c1f9400180b606dc00086030982184425f84c315ce200c3af842508d6029c2e28009164e2c145898b21163a16d423b8a15143e0fbc50e40098c062b9c30881b70002016c2e2842500620f1c2608009022601bc55e84410201044e004860315ce18440db80010b8a029c21284c30ffa044c2da81539002283c22487f8822706dc000805b08d6200c57381bd1621002608980091af62a4a004c113036e000402d803108d62cac5738b3d084a1384004802b01e642041d48daf02e62bec5688d5f0d921bd2089c1b70002016c270846b165603fc4018b0b098612fc3af8b17085e029c5738b3d09e2109430186110b8a002452981531366283c2db81af15261c742b38afb0226276a0dec477166102960bb8243014906be017805a82031304261865c80b736b400481b700021304261805b152628f408081af01be11c459e84f51e6a2aec6f183ea835f2c8451e8dad152606dc00081af14a606f454c8b16837b03840de8009036e0004261842508e21fc459e842f09ea3cd457141af964228f46d68a93036e000401a84271ec211c43fe8847162e2cf45958a710ac203fc27a83bb004a079c00481b7035e00020dec02503ce00240db800108221ff42388847167a2cac27a83bd0ac2054c52980351ec22c5c53880ff035f0ea46d78afb15a2146c04286f5047a19dc0fe86f90c660f2c5714153836e000425f84c3082a1d7c58b41019b5a2a4c51e80a70012130c08081531f6e13cc324867901be18e4288855314c1016e02d84c1037a06bc0a68826822706dc00084bf070e12f202fc4bb0a69016e301861115ce171201cc025156100265cc8ae715122a14004803900b62a6c5168a59004604f40538101165e16d46e1400980122a145448ae70452016e5448113004a2a345428ae70c06130430880a70b8a13840808b2f02a63b6c09e805f0c9a0efc384805b1b0e124a114ca9b151629646ce84f7014e2cbc2da826b0ee10026573886d15122a1423680090451044e573811284532b9c05383d10227290c15d8a2a80b7299453540098d861b8436a86c70c9a198c542847708da079c1dc8a8d15122b9c0db84c109860f341148a7b148603fc09e8023022600f4004845b08b2217c02d849107e2159422486210eed08a653186d305260aec27a8561145608a42bc8a5c845300f401286c70d02190c36281e7077213f4339821303fe146412382291fbe297a236ca8508da2b9c54d885d151e11dc28786c30daa116c07f8a588a1f2a142368a8f0f3e2a045468a630da60a4c287857914fd2a3654481bd035e0532542ca8514e12a262708a8515ce298c36982930c06130430884c30b8a0ebc199903b00de0efc3da8a6595ce2992542cae7167a0aec5494a65964e0aec5464771945a054c3b84a6395ce298c5cc8a9b16020ad42704a6394c62992534c0250076017a532cb9915120aec5324a6385721382236c1b70002115c236886c8da71b4c1498a63006e2a12531c6d314d22bd415d8a6294d31b4c3cf8ad5052629a23cfc79f053e13823cfc1b700021384153879f08e22c023cfc4e10f3e1b4c1538ae715e91e7e13781b700023e6423883cc8f3b1e74244879e8da71b4c5ccc293006d2b9e0db847100011b4e36982af09c11b4e17f8611037a2a4c0d7814f0c0613042e6882688bb1b04369845c956b11dc2878ab51e1d11d6410830d122506de0db83bf08e9103e2718e2e836f11d425181af036e103c21481928a1f11dc6b8440f881e12a42874a6d8dae0962436c4bf09820f346cc886d14d921762b08563151e21745404a618aee2c82527c87f096624b251cc02b156126ee0e689ba8ec3075424485950ec11fee3fd84a70fe911d623a84bf143324e425389329173004c03a48b5943222e425388b4943312a42598a1892f726d44db486d96620aec54743cd879a29ec52c82a514c10f361e68ae705462a6a42ac4e90a6111d623a8534892706f40d784c3027a053442a4153807600f40a944758a6621b42098417149e00d427184e9098212fc23a8f4f017611a40098b1d1b3a2c142498b2088eb029c080855301be097c0798d7b14722a3427980250a221c1c325805d007200ec6c4847490db1484436473380161cca249c4c1097e124c23b897a965f13c42798a9a8dc712bc1c945d7965e31ac5cc823f184d132e2eb84410dc61bac2654a9782ca))) (q (q (ReplayFast.packedGroup 6 0x97c02c8357003600c40fd815d100a228a0fdc5a30e8e104422a81fb20b5168e018908888ab218c13083310e8e097c2ad855d01ee03cc077801b1d7210442a980df0b461a5c36584548ed3322c5918c448d2f218c130833104be156c2ae80f701e603bc3a3801b1d72154c06f85a31db611566698cd11916115466a45a3826e2fb42d18c8309021a5c45a8388826f169c284401b8a5a00340098019003638ec7958d5316c631ec0db8805026e2afc2d38bec8e8f3d641ab82611e6e03dc03583e915561d1c03280ef01e6157478e8f790a6638ec2748e6f003a04bc2d684bf0376340c020412f825e34023a3c7630ed21d1c3b58eb10ee5115622a8baa8eaf169c4ed415d83ea1d8c72e83590e8e05743b987570ed939be1cf801d1a72393c0d74e5d8ec61d1c18987729ca324f42cc89469c97047484e89151c96208a727ce7502ce0e2a71dc0991cea05ac1c54e399b1e1b8271acc6b1b7938a61ce81ae90f3221443c830910f93846029812b07cd381e16487509c03388482b83309bff0e2c1c7827b06a926f617d89bd05f937e627980251bc90eae49188e112260eac4964dcf85863a7222ac41508a9363e0318ef710d31c0c1c543ab90d2363c1d54dcda0aa01bc39246cb877e2af222ac42f08aa1b2c55c4dc7877e24da6e1c1dd1b0202fa6d2c48f1c712e6607a85ef000219b2453c38f07160af461d48a39a722c9a44fcd37029d0dce1b988a3113e0da4453423383e62ecc1998b9904f6320c303880506a208cc37a4d9da056244a6cac84b1225364e410848b1249361e815891e826b16ac09a82fb057e0d625d9cb99073e2d8c1a18bb29b070d6483d8a3097330e7c11b84910a522e626bec819103e0c3c4164d77920a247c184894e93bb208c49b86d3122905d61b9817491470d6c1ba88a2938f080c4e3836913b90dce1b9837f06ce272a6b8c459079a0b52530c36d06f20dec45348538a3e14ca407d011101e21047c68852915b298445682b118350be640282f89ac3201471d4d5f86320e2257dc1b90356053a57acafb15e9354e0498e289a971764250847d036d31ae1c78c6b071534c6049823a9a07209c680c463090517c60e286211bba17c267ec7730e9a1dd43b786210396067a667c81f091624625abc2fd0c0e2d5a649cc93071d32665828354992709ec1c540cb81963b02648c2bd0219042e0858d6299070e740db8899837a2262556caad092131ee75c8abb1e56032c0d74c79a0e21712635c2bd06a9319e05a80ab0c7e364a5b1c52916c530ee2f08f84986f12fc2f144fd9d72148c33784fc986b00b4736850e817f116c05f4c2b88b21642613c53f15c51eb63d683030f252afe0098abe976706bc5ccc2ed036d2dfe00083e696c70d1411b4b5786aa0e2a1fdc3fb0d1117d60e785f4969f12e42f146118c5a18425a4c1d903252cf6303834105f92cc640281b6965f0c6c56985c69657208c440810f11d90a9e6258c35054e2f52594c3a1036e16ac5804b2785f60bf415e8332964337ac4894a9b848e18ec0c180b115352c767e8870f15a60caa58bc3191c752c4e1838904962307f41104b0b85d606da582c51f1133176c277453d8a7a169c277489389662262409c597060a204a3c3c8930f0e30ec63349db87b214223cbc44913b5177e0e78796899712bc2654287850e0d542ef84ee96030e8427f8d9695f72dfc5a4813f16a92bd65bf8b4e87c713fc1f148058b521694277479d900a1e72573c5d91dc6127a26cc03509b11ffe27482908a9b36443ff4549848e18ec2a6854915c742147e847ff889e1ffa09bc1af0a7a04da56dc5c10b8606da56ac52309dd2b461df8534957f006409b4abb8686024c5334aad868606ba4b3c967035d2a6e1d08d370d9d2a6625f852e951b2a3454c8d030b7233ea54cc5b70b7633f2549c09d11492a3e7e58ba8951b333c66685b519911f5e3eb83690fc12a2e25f85329513022405c4a85836606ac0c84a818a0a2afa53fcc93082a3242178c20b00c20f3417884bf09dd29ee8418de294e302247f44a6b8b5604d422d8eea94cb016c6054a63836606ac0ca4a61915a2f6252fcc7b06e60dd44434a5d8aa63d0a52cc1d71a85295e66782bb17ed1ff63fe8cf494a700d421480ba949b05240a3845a948705240a381ae947b00ec27d8f46945b2ed45d9842f176d28ae1598c54943f0f342774a1d88b602ea507d0711f1127f673a81ae8bdf03d407681ae82b7056c2e985ee93f701147e449d5816a26ca4e1c1b3037204324d9c58f071d26be69b8d66935b11bc241486d90da1f024d0cee3093926462ec84988f1f1e3c79c4967820604da45acf3905a522b615782b318c121b6224897e90bf13d40158a4c90bb04cc24140a9805202a2423d0850225200e62d8d1b054a32ea3fec2bb18091fe61e6828c8fe3064c1c5479f9e7a0fca32dc7b10892248a22ec5d9093d046607f8179004e117432d81188f1f385c6cc43ff9df2007423480ad1dc60ffc04c478791260aec1518cc08f0b1e14157829717e11e165fc82a3194d1dde1ff849a8ee30a8c1578ca88ebf26bc22389ac8e7b261424489808e3312cc25388ac8e0705ac37ac16700391b861cf8129035d1b5652b834e8da71e1c76346d183b20ee2367c1dd019e06ba0dfc1bf0f0a2f5a363c9290f6242544d046c5863237120bfc27b0702) (ReplayFast.packedGroup 6 0x12ac19882d7211e14cc29184bf0b5a168c237812f090640b400e44ab80d6019400d826101e6044c34b8f1d01de03dc00884ab1eb218fa34bc39d1e560dcc341ca87149608fc565463f8aba156c573858f08e6422c08244ab802212f4438858f154a3b8c845896705a90f461cf85a11515044e0898f36841f0b547688290822703cc07b801b0022019403581ec8203168425f8b2e8037098400d405790fe2084496820f11d5006e00d835700ae040408983d1064e12ac3ba876303aa18fc1c5874d168e12cc7c6876e8c7f02d47108dc4895701bc3b243d186ae0e243418b470ba21dd43b1876f03aa3562089c10100ae14b400d8a0f064e0e3c1c480b502c63ec2080c63f0eca040425580570a5a006c3158113019626ca080c4ab0036015c31f8100819702d40ec8d8d1c42388c07c83d101950406315855b05fe14b434b85c11ec62b6c164838f07120cac4ea81d91166058c25d8d75068203e46c18acd1d4a040477c46978c561d9463c463f877e015a31ec11f028912ae02b852d003618ac2ad85a300620efc82d8a7720e231e4284908482031d8c3ba903f0ede129c2b340578202015c0798151003618fc02b8101064e3c8c1c781830ef617ba059cf630165040608080570036291401a88530a661d1c29083eb0a5612ac3098aa51f1112ae5cc84e0820303cc02bc05709ce006c02b8f4b1e3a18fc0348d8f00d2077431580ef0202283c2e6908f0a46184c81181ae82030c9c0a38f23035d015e00d862b00ae156c42983f11ef23d2c6c681b7020212ac1e3800f10e213ae1468a9e89573c741f5859f02aa172c0ec89b28203006c315885300ae156c6c681b70b3e388c29985210a560fc478e8f7904be31ac3a881d9070a05545a483eb08d63dbc0804427897e2b4a0aace231b1a05545bf40579e9618fc00d862b0ab603dc0778f3700ca01ac2d18f7910a614cc55583f10a4238ec00e812f084e1734438861300ae2a7a213c63f1c7600740978e4f0c56156c1f8805906ae0bfc552875118d606bc1c2878b096e047425184271c9612ac40f891f01623f82255c145095620ba213cccf084e1db449c442789560d1e4a1848b105d02ce4298ada8163110448b405789d6259a00dc2610c7a14b4058801b0ee602d41c780570e9e201202bc38f071609ec58b401b8c7a0efc31e852d0162006c1ab87730136108c05a80ad016610ac295838b073a385c34b86c503660d1c39f816704be156c2ae8cfd0a7a007421380570a0a0872362c0b507160e742f7469799fa34da31ec2610162006c3a4869702520e7c78e81dd0c0e097c31e8b3d1abe38c234bc0b10e92077400d86c50fe2060c34b47f1803602c43a486c502520e7c2f746c582520e7c0ee8e2304be138463d8e351b8a1b141738a9e8e93214c00d80b11e3a3d2c3a487f1073a06ec6c0838a8fe317c43c4c12b0b5a13823b9c01b1c42006c82b80b08e9338847008dbc8d2f35241c745f1806a370a273c1dd08ab38840a64285993e08fc62e415d80161d1c00040b180360574058828504c20ccc17f852d073e10a4212855b1c42388c2ae84e7100a11540db8b2709ca141c34b83bf0be11a5e1f5900c89cf0a14199874909cd17c61ab85d10ee60e142f090110d2e1e244eb89d90be222923c4c3a50d761bcc3c487191cad1e265038a01132622c23b9cb4f0715139e0f881f306ae38847118763164e1dd43038dd1094e31ac25c876e850b14b41cf826109ce20143b9828505f213841a08dab09720e2a273c1f103ea139c17a838b016a3882142c4ef0ee60a1417c4773a0523882142cfe7050a0e223b6c915104607343b544ab8ed607344148825095620723b5ce571f1a1754485463d9b12002c3a380508163057400d863d04be02c4068cf7b07d502c629985210a563de41cf885309c216ac2d4826107d60f9c05882e701a118f6429815d073e0d5c1e3800b04c213842d485ab07ca1daa068c39f001604c431e40b19e3a18fc12f8f7b1f6a1db43b983e701a214ac3c481d9213202ac0588e6e8f130e3c1c5827b18760bd42068e208ee70e7c00581310e8e0bd41e88c928edb19d475c801307cd1dae55589231242244c4108eb1125518f63a383d116ad05760ae83bf04c2218c0ae8357206e244c4968fc71ba2129c43f84a30f12249a0aec26100360cc42ae855b10c6154c06f876b0a661484295815d00c23c8c5198a8315e2063e01d82931389057642981b7031e057401a874703f72e641f5415d8a6614844298f7901be388c24f815d166e0b0c1aa81fa82bb0cc410d8ae102ba16d4728865e831f3c747a58853036e16b429985211ef218fc1ab863d031e0e2c25e846b1c8918f606f8e230662086c1f58d4b08e22b840ae85b50cbe24f44a3891d0c7a253a3b5c357206e2484489892d095e37423a3ce551c4510c647688e711de237421888f282bb0fac5ba8ce119be311469a84f1004a28f4638401b803601bc3b2815d04be006c037806901de03cc07b82611b1e1074212852b0fe20e740d790230757088c1d5415d8e8a006e2ae825f02ba3c3471781fd10a6107400d421b991a2ebc11f8c488037097c130815d1e1a03dc077855d1c5e07f4024821b03e2156c0798853003600c47374697901e21320aec747083a057222ac805190607ee5a4838a82bb1d1c29680ef01e603dc2ae855b04c2)) (q (ReplayFast.packedGroup 6 0x231c70685970d72199436d872303ca20540ee80c11b7a234c08e848908f507961848629091e3eec0f289630e7231120fec29300620f1c018825f1e1603bc0798dad000a09842a9806f00ca0fa46e681fd050f337c6228bab18e213cc34e823389f62b120fec0050eb220ec20280050eb204bc00e8aab04c23de42038e3a831f350c0958fff031d07ee44e8984831f291c46c4167816221c20aec53f0a822b4c28a40b384160874030c06103f902c60588005119902c61df80b31e3a14cc290852b01620774082c3eb1c220532058c5330a4214ac7bc88531e3a15742ad80b301620984198839f036e16ac1f5810507cd02ce05880050eb2098412f80f701e603bc037806500d60cc42ad855d1cde2ecc07e8e3a816302c42ad815d077e02ca0aec3eb0c5600143ac8261168631e430386130a4614b4290852b0be60416005815d0e8e076463540b1800a098402c80f701e603bc037806500d6168c555875901620e3c1c48c69077211c450540b18c560bfc16482bd21162d0c63c86130b3a148c29685210c7e38ec251846b003a393c6488287023a041405885670c3625f2082c10502ab20e4245898a820b04144bc848b1069041670686291d6e1adc22086ff132e37dc4b740b18162159c4bb8835088237b2080c541184d02c66e88974803713c451e40059b5a0014214801b0202098410d401b8202001412f801b04c21074212852b0162388c77e83ab0209042638c88b10952280205fcef308de0e42058c005083a14ac00d80b1020214b42ae825f04c2004407b80ef006204241d580be821301247178f0b14ee13940fe86e104663b8c00e81670bc502fe00d8005084a0f440088101006202fc031878d149d02fe00d80110aba001429681010162107429580f701de0424018855b00ee011c05f880505fa142450f40bf81ee006c058810100221574002852d083a14ac07781090ab6098405f8b8b0aba156c277845918f1042602585a31a123e542ba83e309ca36d46a1810904663bd2082ca4f07a102fe1988725017d04061df800481eb08fc5b540ed9726090461840eb848608f45d040cd8362026469c40b19e561a0a002c155148a03d401a80ed04be3aec002839f020215742ad801b04c2004478e85330a3e148425f83f11ae614ac2c985ab03f603ac082818f06e6271c0558d390bde17c45f980d1019a0f24239857b104e0a5420c82ff084e207c058880c831f05540808a4504be03440808155148a063c1f5445580222fcc0ca418f80360404002839f02aa03d42ad855d0a6612fc2d580ed1e3a147c2908a450a5607ec075810507e23d2c01a801101be0f9c009883d08e6209c2c88cfb18ea2ddc0c78c4e81d700d400880eb200a2b9a0fdc03514e207ea0aac155078e002c0808e230036355c002839f0aba09842998521097e14ac2ba8a5f124211544914155800a0e7c2ae8533097e16ac00d85230202147c2ad83f11e3a0fac0aa84ab03ba209a22ac87f014628b2213c31306ea20ba20cc6210b7a1c9c39486dd0d7a35e440f8fc112310016002810108320542002c1010832001400d8261148a14cc7118d570a46297c6ef80be88330014080841903ba291422a4419800a040420c8a451b19106600d826106560cc478e8005020215742ad8011022629141e385331c460b5400785230a3e0d4c236421b925a0dd448941138b82109a002c101000a06ec0898dbd0036001479582610202044c10d86130aba1734392421b95d22b2411e8a828227237c5524005800a04042ae8f1d1e96086c6de85330a3e148425f87890a56044a10dcf4b1e3a0014080855d04c214cc28f8521097e14ac08987890be23802089c1dd0b3e0fac0aa8e110be102fe5d38c41047e321a002c10107d614cc290852b0aba12fc28f85230202044c12f8f1d1e96156c00d8261000a218c2d683db08fe086c07a80ed006a319c05f421b8a6614842918f1d0022388c255821b1a96197c14a85b515c211c40cc8a5f08310a56416894f123a251c0e783751d9900163a085cb0be60054238846f10e212643fc834f08620a543628ca509922ddc67d8c09000a313a264c347199e1314264876a8d8b271c1b680b08d2f0d4c0b387f9069d0f4664b8bbb047e3142089cf790036098419583311e3a3d2c080855d0ab614cc28f8521097e2b6c295859f07d60f9c0058015022635cc72d41139e3a14cc290852b07ce005428f8f4b0202006c71183531cb504063a28101003609841e88333022603cc12f8f1d1c5e3ed42998523104e12aa1e8c1130aba0f42119c16d02d6178a089cf790202044c00d80f30466218c130832b0956086c7a5859115c216d447b8a6117ee0aec620423380360984080832b022603cc0088f890e82172c5078db70b3616748478523095611c423789910466353c682835284670dcc1198b2b14c912ae64a84ab173e08f45c844ab8482090c6174419883212ac5db8bb508262eea255c23f14fd08ce1b99011068e333c460876a82033cdc00d826101e6044c34b825f1e3a38bc07780f70aba0044032806b0956040411988bb1f6a396439f42339e3a3d2c34b80110aba0404717855b0d8a0d6411985331a9e1cfe1b98827192910665c68c4d08323142362c55d05ca0b9c13d81af097e138477185e2895701ac032801b04c203cc08986971e963c74077855d0022) (ReplayFast.packedGroup 6 0x7b600881ec84d32544134406b94c201aa28ac5031a8902fe2ff80be815702ac54d44c9800a3fca254c0110ef909ce2ed8272893f072c6ae43fd8bba0ff2246c56f10dd05b60b6877688f70e84367420b92a22fb2029c0530cd90186105806083d3001413141c183d2070223ac1cb0e3d0e5e1cb8810835b185c0d641eb877607aa08dc5ab023511560eb8fa0884f10ec7bd44198f2e1f721f1c7c312ea2624224884a875713ec51c43a7856a0adc5ff43a5801a366a1b9c8ad1e050d7600688b886b3188430d89e485f30be40f882f486731284235849e8613138c0098d88860f11d447542fd9fde3922168c4a108d6117213ec107035d09ee5278eb7122509ce140834e84c318ac2e342038ade0d420fec20303f9097e589882e8407241c1bb835d122107f6443887b10f907be4ff8c09189e0a8c65841cd99f6313c5bb904f19d1070e1a482d48343305462d8aa11975063e7de884082cf225c4d483771361057630d85eb099d052e1b888da826b14f40db412d92d229f2035c06b025904461b582d08193212c4b940bf83e2181c40281c280a301446c4406582ca02fa019c38f0da20e22002c00511b6019400282611196097c019835706e20ddc1af88c510ea23240ec816304f62ec40c84065800a00cc13088cb00ca236c0ee83570eb20dc41bb835f118a21d4464839d02c61df40884065800a231c40a826111960c1c01988db06e20ddc4628875119a032424788d90c56001413088cb0066236c1af88c9073a0ddc43a8371118a231c40a83070eb203241b98dd700ca167c0658a8a825b222c1be897c822705ac6a141118bde3b42064c5670192212a087c59f028903260198357000a1d64251819901e603240888e83021d04460ec80cb161a080a087c441095e265a064c1d908a903060248b8a817f06d43978163186d02c60ec80b501f101ae1b8836f1121019684580050eb2098412f85a314623c2c08781370c56044c19540338066001403588d9017e205406082611196019405880df1c1a1ad434980c9026902fe0028261119601ac46c86230066019405880df039a0c4c6978b71199a1ad434980c918de00ec6d68f41188101ae002826111960444019c2ff000a0984465806b11b204b435a8693019200cc03280b101be02fc09acdad026902fe46c81dd09123bfc469406b80660bfc1938321000a2334002862b00d6234c09580be80d7001413088cb118a231c32486b90d42075412f80b1201623241df8ab711b6233c76688d4806700144668005102a0bfc03588d9091e098446581cd074a1ad434980c900ca02c406f83eb006604d2035c005119a001413088cb05fe20540e683a50d6a1a4c06480650162037c6d6806b026b2ddc67d8c750e72313a035c0050c56375c2cf8aa5077e2a2a032c00500d601940778261119602c43ac813511b203043118cc90612231c5f7839f025221d445e81c911aa34bc35d86f3132504d6032800504c20444465406b800a205409a806b11b104d60328059000a09844658313091e188c096848d0c7a1ad446988c70d2603247da406b800a09844658815039a01943ac862b06e601ac1868307118a231c0ae85a107e2236c2e385d10c3a15ec39b406b80b218f433d88c680cb0014032806f1199019602c8065000a098446582ff102a07341d286b50d26032435488d90662123c31181ef073e123408e81a111a616ac1ac89bd04de232419c85d109c1019600288cd000a098446582ff102a07341d286b50d26032435c866501ee01643ac825f00ca01ac0b381350636052a0b3c81511a6375c7154135902a0bfc465832b118e18f43ad8dd6825b188c1d34033806604b46bd8e20825b098419982bf04be3dec19881351de23cfc1f3403384c20cc412f8f7b000a1d642a183d51d06059c710812d0066420c00e41678a56098419880050eb209fc5f68f5882970e7c2bc4145906e122c4c0411f8a5a163c63c410f8a7e150458e40b18162043c002811f11b203040b388c503ba05144638129031e052a0a2c00504c2232c1878623074e1ae439185971e0e236a060c1dd000a122446988cd00de030208fc00504c2232c05881119c1a1adc37f87590b963e242bd85690b3a2fb446d88cf095e3e4a087c00502ce231413088cb0162154c06f8815039a0c341d286b90d6a1a4c064810f11b2188c247827302220bf2087c00504c2232c0b388c5102a0c340e683a50d6a1a4c06480b104be18ac0fe88cf06e6043c08e811f166a231a087c8c5061a07341d286b90cca1d640a28143021e032c43a40c9800a097c06488c28223188c18681cd074a1ae439186db13763b647e085bf091a04442bf8de483fb0dcc002826103f90516462830d00b203dc077863d028a231c08e839f04fa19040d783cd1e910dce0028f890b3e375a0c7c0ef03ba00143ac8261031d03261058f7b01922aac46842fd91a63ed446342958dc2025477a4167800a059c466418f80d238e20b3c18f02ce02c4130825f000a236417e83bf05290bf624483a311a50a5646781fda07212bc46d41e59cea21a20c7c167016200141308dad03fa07946d68293000a1d64130825f0aa603dc07980ef1e1600c41df82951b1e063c39e904d050d0a5612f8f0b01e636b4002855310c607ec14341fd9b5a059c0588261000a07f40f2c8cd01be0fac1e488cb11b2))))) (q (q (q (ReplayFast.packedGroup 6 0x143dd8cd507e3113c6e3430784ea079c1138306877b060c1c74307891e079c13a800500ae0c1c5b9813d17f109c615b8cc6844f19b4413822704e209741d1412f92a23a0c2a183d3087a04bc06a83c300390c1e3dd844f077e197a181c037188907160e78621096607141bf8fd51b621bc42db85f70aad0c0621986cd0e1a1562138c271105a0c1440d427186221b3a113c8f7091e20620f3c5af0b961c3c6db803707e2079c35a8cdf16ea31142798ac31ea219e4668863909a6144c5cb855309ee31c469a8685060e232a0f3c3f10b9600dc2d782750aa63e242ce85a103ce206411388e511f218ac1fe835706fe1df443b422799be2dd462281f989a639a47db41e780ae09d47c4859b0b3a082c2d083f10b9615ec0f380050f5a074c18081f906ae0de41bd877d110d07e60fc882f104612bc7e941f98606241413888fe83cf3e242d0859d0aa600dc66f8b75188a13cc0f38263048e3dcc7448c7083cf18ac302870f0b9616bc2a98cdf16ea311427984d304ba079c0fc8701043a31c401d8f7308de336c5fd83bd01fe0ad43b886331992130c19e822719150ff60e7875d0af63f4c13884b3094e23b443b88f31582211a1f8c5cb00ae0fc447c88c51032122c47887410b0a167c47a862d1fea23a41e983750cf614e447743f180ae172c2bd8db70e1e0fc446d8759102a1ad46eb87410b0a167c3168ff511960f4c1ec8e53184a421446a8d7f07fa233a1f8c5cb04ea1d041a3837b1f1216742cd80050af610043c981d307e110062e582750e820d1c1bd8f890b3a166c002857b039e122c3db83f18c36082c49884af089e133c6ee8f92860323ec180439b852e0ac4660437199b20a9462143078af623143ac88db06e2394c6648de11bd623542c484a3184a3d9420042df92a6067213acad100ad062669a8fa3090d01ee3cb88ea80af015c379879d006e015c81b857b188a24ac47588210c42073c0c489251d3a358c3b8807b11f9062641081cf12561884475857b160e3a743b841439ab634d424084830a0a3e8a02bc3070b5e1e7401b870f1b6e181402b85530c563e244a883f103122dd46228cdf20e2079c4758767104223f427984d30a32073c38081431ee613ec12386f904c609d465484c317f62ccc7ce41899f12167c6c94057860e16bc3ce803707362dd46228cdf104224a40e78645028618b46ca818904da015c459905c828731c447586051b6e1c3c2e683f10b3e23f449289c105be199435180150cce40543b881428c8b00945cb803b09f61c043838d410c96084c322805c873736dc183879d0af6364c475859f0b9a18b449689131ca611d44938a1b10fd0a861cd82a0860f0c1c475882106061a1447e479d8b961e7481b8037188a33846b288ea8f3b172c379c6f312551e5e410830311f91ad635a862d07e2231440a8303118d1e56315826c8f13295c620477d8c5e22aa3bdc103051d1dde3b9877701791ad635a88c48eef18b4455477383c218b41db474981fa10ea37ac953086d157e22987ba845f0d3c1a8822f0de90e8601780c08387070c4ec837d1149030606082a18742098e15082628a9332fc60e82a318c5099632b8d6e8183152419880c10b4628c2060c0c100f20014132883f0abe3afc2a482ff1db606222a4c0c100f200141328079000a03bc018854914ee29b2320c16314cd0dbe1af890883870dc41b788b08183070c2d18749000a098c06083310a8a21944a8855d08b2190454582eb100a148c647803101ad19062a289510a5a082c40282190a11162e65782a3180903062e0803100e203042c5856f0c810306038804910ca035c4a88be715b6096429480c08387070c1998c690e911db61b48db08ed70adc80e475b8ffa313213fc44f08821f7a0f4c44f0f39070e39385a30eb61d24131855b10ca070c018807101ae01247bc8258838715742ad8331074a254429681e9100a18f40e1827f009200c4038427f84b2142413f475b86361c9c43289510e9218ac3738b431b9200c483882630a46035c64743ab989a0eac639474f8a5a31e23a4c72704d91d1e2718dc9191d1cfe1a283888e732e4c5c884c5171d1cde0f28c6a8e532e0420a8c028e4f0efc38f42a1800a09920dfc2a1037d00ce1748032888f266480b41a990861224422418d836206a20c3c18d030e06ba0c4c9291246111c6ca41838312060c0d7427784ee3dea13ec4411329040e081827c8e3f001429a46058c2618142e647198b421712180c81b0602207a379c8eb0622208236ec79509161f3a368c4f31cd607fa083c107020638a414546cf8606240a362c8d91cf2205235ccd910fee112450646b7889e11343dc46b59d2e2052341cb9709e63dc233dc8ef088e23d2336cd7d0cda0c4c7fc466d92c22472332c3f1162105560aa81448c9310ec2ed46419dbe0caa2e1c39f0b4212fa2b4c5c30ad118fe25888b08c7b0e7c598460399e22f240bb8c168be32f3c0bb8c1c84bf097c48f423b925a2424301887e838714a475581c3047517ae3048c6a82ab0efc0aa45dd8c0e17f42e240c192a201c406084ee8bb73e9440584531f49171e60a8bc71a16345c08c8d128b7f010c5104593926a114c3d9457f883a3cda2bccb85004e2e422b4c5c1097e421229ec95d091620c2295c88912be0dac4aa427f837209fc10541a983520642052c2b50149) (q (ReplayFast.packedGroup 6 0x4940a644759352225c23a89b081830c9419380c08817181c30786130269041e083828c81a70c6418b83a08123148404880d3081512863ad876b18c20ae45ec4447932e25dc1af896e886712bc25289e3062628920c2c18b030a13021b3c36706fe2732213c5d909410c1e01d84fb060d09ee820827a8833074c551433f9c121062113c22711990c26489892d0f62233458c8922811f023c30a426b84d60c2205bc0b7015e34da19dc33f05e9086e10d88cc82eb05d4096414b867623140a588ca88332a4c3ed44018d121bd406c83e48693186c58441e78692079a1b5c88d06d625aa1e0c1d309990bde6f587ae83871a1c26341678386059a066c2f705ea20140dc852101990cee19d891f06da23e21d6c88b013e1efa1cac7d706ea0e521d1c50919050e664c484490f850e563f0835b0fb10e464e38da686e30da41ba89c886770dec1ba88e8862b40ac46543079b82144217dceb70f5d09fe13f8418850f244c475830f125509e60dc839084030c543538200844f1ec404e887e83cf14a42f1405180c201420e2c103051905061b88ca680af054402b4121888e134a068c1df0c5e0eda02bc05710e236b402b80d1024205040e2904b11b22dd446b88cb075a337c2858293188a089c66a8c25089a10ec20e88ce838b034446c88cd01a2205409088d70c4a015c0e28e1f02fe23241ca81e704b6236c46183a30baa14ec46985950bf61b6c7e083c907d5079e06888150242050446b87a920d61bbc36d86eb0d9a079c1f541c58242034446b814100ae0a4c5ba8cdf0a16071406f825b044e36b462242279e6a3ee46388f7b19a1079e1e48fc10866234c1e988d0838b034409088d702821ea42298cd48243015c43880d1000a0504090904b04c60c1c3d4412181a223346d6862f00ae41b412e8141000a154c0688293102a1ea40e788d9118621d41cc80c507d60f247bd9081050e387c0bf83a31192234c0ac81210ce23f020a0c05710e24164068c1e701a1042e75f85da81a3034429a814105f636b402b81c5044e1da406884ab067613240f8841d033a388c13c82630e4a2504067821707820fac04c801d0216378a0e2c1411b5a0bec06880570526100419d80df09921b5c26983870a6a104464483bf03890cee6d684030dae0cec1fe4401828236b417d80d10dae12aa19dc64904cd0bee0688f3285e3104429a427984b60e1c7bd83eb038b24a4410892b125a071443f42358a9e0bea0f1c921089e1ec2068c1e71b5a0342097c279104103460028141025e03442ad855d03c60bc44a0814100ae04bc11380d10ab615740f184ab000a41b41c0823485e32dd466a8bab01c21ec211ac8210f62293c495887f039e24b44848621013a38da0f1c95107d63dec0f187491bc503460688a4484432384484892d0d6221fa068c12f000a254406882630a8a157452981e30441034612e80d0825f154c0a08057025e0cec11a8263048e25041784235852618bc836823487fb316c5e3823f19390f661218bc6846b00142a987b110fe02745e88b91173608d45aa433b825e291217dc0db04b10bc65ba8c4518e2337c2798f7284f323f4185892a825f015c149814105e204bc39282630a8a0fac17d83d904b104be02b81410ab60efc29988531e960fac317906d000a01041e183fd12a23a0c097833b09ee09e400e43fd8a721ed440643d98a460e161df853285f73ed40dc8d970b520bea184ce6509dd0bc62a98b75188a31c466f823589e608cc7db41419b5a079c0a08826844f093428c826302fe08dc18482348443004c1f585e514f505060f3822712a205042ad855d206e078e1f583d91a6a0bc46b1414183ce40dc1df8fb503c6089c00280570aba04bc299852304421c948368539028204fc213422183ce40dc1f58227000a0884200882c84432bd45b4823f0ae5078e11381e7070a050c01a82a1000a254402b82210746085c535825d03c611bc16b422180ae0a84113800508de0b5c16982211e7214141a084e0870b00d400280571f6a40dc1df84d9017a36bc04380890aae0b5c16983851bf60ff22abc9510b1a11c46ed8a3b04b2098a29cc793101220bc548882483d307a455e422184423e8c10e82510306218228cc24d0e2d13de0db84ff0b59135612781ae89a7098c13680cf04b111765ec84c517b9105e62e841718ad109e57a8b590ae5107e13b83ea87fb3ce423943038b0e13542c04275884e378a113c1e715a240da0f3c87100af079c02b86c5044e0c0c5ba8275000a154c3d48cdf158613cc33c86391e86144466884fb18e23dec183cb7519aa0384224844f17562344467841f0875089e0f3905900af089c1838275000a079c02b8793105a0ff4336825d102e2cb41df882287fb089c5ba830704ea00142698792844f09d40f38227060e09d400281e700ae0ff41f5840192a2209c3c983d907b60f4c1df83c3104a197c3da80a119ae2ea42da80bd09b2336473a808d08e211742cc882887fb0c1c0f3882c860f079c1fe830704ea001402b84f7062210043d544f780ae079c1fe830704ea00143dd8401877e1944227880c87fb015c0f38275060e0c0c1fe8b7519be13cc012800519aa0fac269840107a60efc3da44d399aa03842278bab000a156c2148a53210628d2200c3c9000a154c3db8a3d1f8231c436f8f7b0d7a097483487ae87fb) (ReplayFast.packedGroup 6 0x79423d826280d70104239806f006e3754035831d033601f60df88ea80d73754008807d008211cc0a3832d0ac201ac037806903ba118c77c8ef51a860a540b58d4d023610ec6c1406b808211cc008806b00de0294084814a82db1e1c475414b806e40ec2ba40a583ea01ac6cc407d808211cc190814706520e3c0088f190bba01ac0378109033600dc0348063027201f40ba82c080fb0044117826280d70774233872d1de90106238804102a21d1403580b5133d01ae020815108e211bc035814b034a163403e802f059d01f60a8874503ba053c0028129024a06c4162829100fa0edc2fe86d706a501f60a8806903ba053c0088d3702da02b403e812900de042406f90551996311c6718bfd175a13cc052414b80d601040ee814f025204ac0dd814b038a163400283b3153220fc2d641c580d60104238846f034b07740a78125025240540a88d69025606c403781390b22361408481a4829701ac020815108e211bc07981dd029e0544034874500de00141c7829305860b340a581c502520a7443c84b31aed0a765d58cdb17f604642018cd2838b04ac3a98ee102da34da0d2d03b0a91052e0ee814f02520544037813920aa311c6558ce315422ff2035c00500820544037874503ba053c0948125037206c4034846508e211bc2c785891ad236dc3879015093a01ac3b9835102ea00441fd810919e207143af406b9b6e06c4002838d0dae0d52020c4710e4e010422a80410e4e0bfc238857b03ba3cdc0318069016a12e47f8878b059213b43ae85910eea1dbc1948e530ec50106393847103ba0104194858f0b120c840358147034a0b2c00883f90d36052a0e2cafd18160714301414b8212052a0b3c29d18720a7c626414b8296059c31041a58e4e01042c7832903490fe6238846f1df63aa424241a585fe15ec23a414b834a1bca035c72703ba38cc0358d5501f101ae0ee80410b12163c19084c10d3611c423783290e4e04e41e2814b0596004441e816d00d6042416042cb8082163c194838e8297077434d81390eba20f40b6838f0212052c160cc511966302c5508cfe808311841648011000a1c9c1658323058211c423786310ad63cdc0a383f920760102242c46f14b61be2020c01100821be40848c1d1a46318c6928cf901fe13cc38e80f3179d0fe66da8a5507f2121237cc1dd0e5a427c77a456b88c20b2400887270df111862c884610e4e11c4237869b0b2215ac2768e9d0e0e018c03489a1207604242ba47078b2213b437cc1dd1c661be222ac455016a35522a4cc1d1a46318c692854910a11be607c81dd1aaa00d4056883c8aeb152447543f98b4e342402583f90ae91bce07781c48bbf07542ef410d8372043406a46df9c1223a2367c4b703310f8e4c7898b09120f8a366c61b09a11b2e21d82628d73365c131418b817a062c50e46b7990230a415d8be28d6b12944cd45f5971e2f3415d8b828bbf074c2ef40b992a200742fa80b88b0f161c3fc43ad875a2b5c3e346b185422a621cbc3970fa91a9e2ea876c8d47019c41e468792f626d425289b88cf712bc25888868ce337f475b891e8ccf199c3fd42718c9209c447b466d99f232cc67b8ceb156a31da333c4af094a201a2c2c58519dd196612c89c30ce50ad66068bd717d22d6c5c084f3056904ce09984828c43180c60546198dd213cc562460398a20a8c65945e587d617941f345f59cea0432219c6190865176618885f48a63102c8134527800a14c227ec951152d0d861b089688497187412542578a4e095a256c1f315a911fe1858bda85a31764168429583ba0a52225cf2b09f9056e256815a8867112c32c43d78d963b6a0cbc3d7177d05866dd819702c2299a1e8c3d107f50f5e64d823f18a90f461eb858a81db18840ab40eb81d603b41e84133836206e4099436d96c22d921b0c36d06c20dec4e5417b82f6180a1d3c5231bcd0ae623f81ae841f3b5c10742ad855a0ae46a3425784ae19ba075c0eb07a10ae6121823d17390ab65c78c2d04823132155c43315510aa615c82a9055628ac5eb42ab855a0aac5ef42b98f120e9c62582b917a91946033801c881717fc205427184e2273c15682b11899192680c8649203509c64e78271188519262dc85bb1a411916582835285530abc15482b1181d18f66728cdd0b6a338a20acc13082a2e22319c103051116162c28c148c5b365c6f182588b0b344c07f8c5b178e161468c43d587aa152c21b428b85160e7e1cf82e7097d185634484390a960f92213c4270979184e0248b4c8c0b33bc67985b519e917ee68f85b51a39036621d8f7b01b1179606a85e392a61a222e6cf49032516662cc802700562e3a2cccbd900522e0a0bdc17b1695164e7e884368ac30e7c78841eb8ac207aa2c5c0d50879161e1ce8288884f3b8c21343fb803a03541fd458589e61c722c0c0d51d2a10e215ac0e1168105f61cf83cd1d5a1a220bdc17b02fa2e0a14ec58b056a0a745f8457383b607b22abc94f096622122a7c91f129e1b4c417450193d211344f840d9887210dc06c85008a9b153435c434b85ca0b9c1a5872f035d0a7e14f8bd88a731ec422989288a531adc2c9450b8c42186c3128a2681ab03543c1448588161212099c0990265087e69a821f0c790d2e0d7834b0ef5133683f8d5b065904d62ff81348937059424d41358c0e183c09a44c1851a))) (q (q (ReplayFast.packedGroup 6 0x18c5b78045049a321412882471b5a30fc5728077174a08ac11e8cb5075e0ea466182d5196e141c72f8183071e229c1c58293081a0cd47db8cb900de19da16accbd07923afc2f38cb9082610bc214892e845736b461f806316de01141268c85048e2b0c33b868b0e2232e403b8f5b174901de6d68c3f00c62dbc2798045049a32141238077047e07fc33b867f0cf21a2c32986390456135c288855308a5018e6d68c3f029632b4031807f855e2fd2031c14b1b5a0b4c6568cc10b961182022c04503e2098c03f8b6f1c5e3c2c271831d1ac1011616a8dad00fe2dbc785826300c618443628045195901fe6628dad187e3dec65b806315863ee433c80df00fd018e1318063174a36b461f8ae5048608fc22a8cb5190a0d0c1a283b10766014216acdad05aa0694169407f8c7201fa229cdad187e00a429a841108a62bca22acdad187e08fc72c8c8480ff33146d68c3f09e63dec65b8a5d04cd018e22a860b16de33146d68c3f00c606fc7db86790c7219fc32586770c6a00942798cbd1e5a01fa22ac063198a36b409c804117ea06fc231817308aa2dbc785826304ce0c7406844559b5a30fc22a8fb688c7010484044618b7623da031c1a500c6015a03fcf7b196d018e3058f0b034a04a40314077810201fc2308cb880eb01d4020807688c3198c64243a9875210ac38f445381c232f20bbca4d0749052e01780458296114c0228a4502ee069465e886d0d563afa0bbcba517ea32d416a81bf02ee2224052819888ab1b24001414b987e052c0a48147008a11545228ba488ab2b94121823f196a321423081a4829701142298078808b114c0188ae5008a051c0a4814b085228720a5c0450292019c0a3802f187e0fa465b8cc5006225445728ba508aa098c0a58243047e32d46428461957613520a5c263048e00bc61f8bf5005613cc27c8ae508c2052c2df8c6c8297098c128814a88c32e945fa8cb505aa06fc0f68a1288ab2e945fa8c3f06460ebc65a81bf0ae605dc1218888808b00bc61f8453198232f41f4803100e20e941b38045008e294c65a8ba5048620546eb87a90892123c2438e151279114e06f80050082331401780f306ce30fc5d28cb5048600a40df869d0cfe194c36b8c8505e22bca1f9c0ef0cb903c60168e6d06ba03c41f9436f925a0dbc590444d886e1a241f48e32883700141a4440f92a2003c00a8f4f0f150a3e2078f4f051d103e2e6819887ff0f5410543f9876a06ba0bcc4ab02f105c61c08170841f319410741f58366058c0fa434b8696041a0bcc19902f221d21cdc62b15150de6020826c807f00fc834436d80b2015a1b5c31f07410d9e1d783a086a72c7c5ff40e59a7603921a4c07900ad0c660db82e7098507fe01481fe85f31fb404e88ae859b260c22987c08597003c00a8074858f011406e410d83660432162c3dd0a610876175821c8583208449580ed11f903d653a836d048603d20abc8c711b2055c40a429f919623643698814853b073c1a4417982f23b942f8417998122ee40bc8cf8852b306469082bb18bd0a062fd8d1684fb02d413941f3907e1b5c0f9427383b2388c0c84253907e292436b8c98831b0634129849084e3255c4ad86e312bd094e0c683b883cf0f340f381b6845b11f428185710b590816092814e83eb34c412c41f3802219120eec2ad02f61284444416d84a62c2a089cd4f0225048647588cd06f221fa055c0ab095e0482055c893136d01be042851b045901ae035836711620da4450406b86d6261a034c7851b7d017e1568958808301ac02080f302a10106002806b0082017c4cf404183e603cc0f9806f1e6e07cc02080690409018e6ec840f05f1010600281f300de01a4031806b008207740b6841b029e06e4092812b025218540fa82d71a5a0b4c811833d0156096c1c541f5825204ac09285cb04e607d41449023067a0aa43af827084e7172c81d88eb0b96200c501906707361a620b6c1f300de01a4031806b008207740a78473024a04ac094816d1a5a0b4c79c828114520ffa0b6c1290256172c0cd903b02d908be7ca8d090b4e36d20f9c06b00ad06ee2dd900081570cf43ff8fde80d702ac07980ab00d201ac031806f03763cda0e2c2a1035d06ee0ee81ed0f1a18ec0b5c3af048e098a055c06b02d607740a684a9015606961d7826282d71acc0354127864e1b7a090c4b11135044e13984ee815b03e4067826280d706940ee8113002201ac01a883d015a28dc0a68127024a3bfc0028a4510aa3cc42f24113800a3754089832303ba01ac0a68db30242069401a85eb1aaa02b40b58d36834b01ac273412183ba07cc2738035011620f2089cdd5064601ac0ee814d024e38cc6d986e11dfe044c00283eb1a6a0482089c3c303ba38cc0f981131079046e4c6844d04f9044e04580f880d701bc03580a5884a3cda035c069028e01040ee847300d60c6408d8011014a118c77c8ef502ea3cec0898f38814b010423980a502eb36b416a40a59e76029208dc06b06460104239845705fe0b1c15e811b08be118c0dd806f021204e40d2817483771d343b1876f092a1dd20d2ca9515be29cc5508b3e82eb01a477c806303ba07946a1416b83e2134a08dc06b057a0b1c0378323064e01040a38a4f0235052e0f281ae823701bc09c814b0ea6046a0a5cc1d18c632fc693802b1ada367a08dc06900c6) (ReplayFast.packedGroup 6 0xee6118dad17be010c561867f0ca600ec0428b8907da011460d4043984636b45ef803b010a2e2402c8077047e2fac12680428013020401080e100123c4a042cf3300ef308c02e8b5f183601dc5c485531af62f7c01d84f31b962fac04285110e021c2431a868115863edc11e8c0f01f630446fc8f6d085210b42228a3481f70a4c611805d16be35ec5ef803b14f2141c02a8f7b1a6a25b412e824f07790216611805d16be35ec5ef803b09f230447bd8429010901de03b8dad17bd01de611805d16be154c01d8c1b01c237e403b8c108153075c361405d80ba306a042c0050a8a306c3da908314a501de6118077047e424c5f5407789e607fc33f8653008a107403b40458136304c20a8045015203845af407783e2214c29084030aba087a022cc13008a00bc5ef804901b201d43bc800d005a30447ba8b89085e2fac11f897e80bb01742128c21098a307a02ecf37008b307c3938c23008a2ffc2e585bb0f76307c60d84c5089e30842128936808b306c1f4872700ee0bfc0188727010a09741d78353008a2f94024805d00e1011602287090d021c0431a83e91822306c611802f17be13cc59c84c7182610b404b840917d62e2411e81fe810b01143808d4107d230441318247010a3e0c5f240858742051c0a4806707d2098c75f82ff183600c43938951005e2f7c53c8a8104a209345a181af17d639d45448b89047e06f40188727009201c41f48a811d42017413183bf1d7e0f8a02ec25d063a3c2a022cc2307d230440178bdf18361c9c2798f430aa601da01dc04508223c6c5f28c1b008a00ec02e8035082200942798059147a3dcc06f82471b5e2fac11e8254807713cc012803b1e82045458d405d89e600945c4841501c228f42a98402808b009460d8be509f613cc0fb803b010a2e240708a3d20663d0402e855317d6090c3238523181e350410982471fbe0112042cbe5183600d401284fb09e600ec02c84291eb6145c6098beb0776021412c823d04aa091c7b981c10aa603ec7f5867284b310a4012803b1e822c6c06f86770d822ae4216839884ab015c0d28c0e822b19e42288114849f0ba41778bff04570a5c01c41eb895e18fa0cdc4fb0c31006e070801a8323174c2538db080131b0431a803d085e00241e7415f872a1f1a098c13105e9049e13682630a8a0962092c361024a049a096c1d712a206540cc8db30112057c0168650824f26ac4af835b134d0496096836906ea268a06ec9510a520f442ed40b98082254401680b71b5d02460b18125028e124c04880b90bba0d541a8824f034902e60b1839d0b8202e42068fb1073502e609280910082075c0a3849302c60e74114802d010e11bc05c40918652254404884e90ade31e43158378812304940eb8a2f064e0a340cd819106ae0cf47cd834104aa0104194826d00820ca40928019064e13340eb8a2f028e124c0b1839d04520bfc2d7862b168a0fbc06e82470a8a2c0456d8b8b0416294c2078091094607ac09385f52092028417d41eb84e217d414a86b709f608ac6168c6118ae316427881ea84ab06441a081250082075c5178327051a0b2c194814709260e740d282551f22036c56d8b430b3a082c3da4399873206f622784410f8906460eb8163032a06440208a2f064e0a3425d8f4e824b38cc194832703ae0e7402081251fa206f43ca8342824b075c5178d81024a12340de4231894a28620dec32902c62544206862b037a17742e283550b3a166c131823109dd06f64a88ec30c5617040de8532881b0ca41bc4257886e095c21c41b5836206d455642b9857206da1d4c3af00ad0d2e0bd8874868b167c26e909a86870f341a542db8082168c16d9012866b00a411f8af285cf001436b42db883a1c7a16ac4110e3d08ae0148682843b0aa447b4215a0de23d20cbc87111f1061600287ab014223120c1c6070bfe018410e416b8bfe0b9c2c3414b81a2099a09acdb70e1e199208bc733030a02f2085c135090101fe3f684890fcd01de085826680df034c6e440438086099a022c0450dae065a022c4f300b200e413380df1e6a0a5c02181a515c1010e291866f01f20784131403997ea36b461f8cbd198a011463684fb00ee2dbc01d804309e62bdc6568039037e0ebc0378a690c8e19346a08709164a045c288406f80ee01bc5b74039807613cc57b84fb1f6e173c01c86770cf204f46a08639042a14447e285970aaa1c8203bcdad187e01dc014807e80e7012c1f4807280ef01dc03fcba5029632b40168043210e331465e8a450852294c1f48087087233042e585bb02a501de6d68c3f198a011463684fb09e601dc28887090d02052c656879b17e901de662814b195a36b461f855300ee2c6c11f86d7190901de6d68c3f198a13cc0228c6d0cf218e416d8cc0808701146368cc509f636b461f84f3197a037c03b8cb7008605ac03f81830dd219dc33c80f30c6a18e45d283cf167214442168cb9088610744b28d511909060e0b58dad187e00a40798ba480ff05ac6d68c3f029601fc656416b9b5a30fc5fa802b01be01146368cc509f613cc5b7803b00ba3cd457b8647037e32b46a0816b042501de0208cc10b46010406f804518da331427d8dad187e13cc5b780250076017479a86470c9a0a4c6a08709042a144c16d82d90b5e0cbc656406f827a3302031c04909b50116662806300ae)) (q (ReplayFast.packedGroup 6 0x12fa0dbc2a108d90646150845a83030a8422c412f8542267208ec2a11a85043e15083cc81df0a8411440db854206da05ac37113a20d6c4ef40178a1624b4494892b016a03bc3d8853903a604bc0ed818112120e0c00b8dd30dde1bc446686a10e1622fc34f8559021e17e42fb88eb124605740bf80db0af616dc47e83b9023a0b741378174802f0e0c25184a7095e005c49389210846385a0c0c12f01de1ec40e98539016a24b42858181013606443668d0d099e40dc49384a3204106462ea892b12521bb437f88cd06d21abc2f680170afa0e1c47540178946129c00b8926825f03bc3d88929125a07fc43f40ef816a24ac494892d0a16010481b882101de21fc24f88950dde1bac475872304b6238429d8191070205fc47e812f0d4a165c0a1861e832324b4484823b0b621bea077c0ef1212233449680411042073c81b83690d4e0644257892709722482077c0411042073c81b80b5125224b42858163070603bc372905c81df1344378870b04b6043a05ac92d122607dc020903712823f1c43f80ef02c6212c0ec905d0ace02d4251819281df244c0ea892d0eca24241b7835f20ba0644077892683ef244c4958929125a1ec429c8e470da621fc4108203013607dc484835f158e128c2539021124d07de489892b0da620840eb81f720a23b441434203922614e40c0890903ee086c70441f7925a128c25384af124e248425a8e1920760c220c0c2a1125624a4496818110fe07dc489835f1c06208402087b1158e39c46ce84a7018640ec493816514b107de496892903ee238456c88cc83ef24b42ea892903ee2484257825b0f62368c1b488cc83ef096c3d881d3125224b4466836908662c0c4918e1b124d060625981cb1566362c0c041b5a0a224b42578920835f181c44c418d8a0200143f1414384de15ec0ba41138542075c4fe40f986e63ca403440f1854203c204bc03101f101161418091065900860eb81ec80373afc04b82568013008400d841100123cdc5ad4021803606d40048b5b1812301400d841107d21c9c6068011008a02247a7873320062fdc12c84710b76172c400401b80360efc01040bb885e1f944bf809d1151024e16286148037024c00d8b8100122d6c0178bd7181a037c173903317d1024e010801b17023fc411340218042302c60284c5181100860048b5b005e2f5c606802117ee24841f48471180211ac604803b180e11dc2da809317c23b545cb40938092050c5408a15168614d2010c921181a00245ad802f17ae0bfc00d8b8100520fa42388c0105522a347df401b854200245ad802d008a006c215818d00422912044c2a1035d00860dc83e9180a300c6008439085e24ba00dc42900122d6c0798d6b017a02240ca81d7074900260048b81085214d40048b81180a00d421480050ab602ec84187b4801300246d68bd6801307dc04d8059180a00240da82b48013024c01d80210136002420881131eee025c2a9824d00350026049803b180a03841018c030012300436b80210136154c849801a84070b9c20e87b2812730140708c0d09e607dc010809b00b2080c15a80931802379400485530806300a101c09b036b03f40894093981a024c5f08a3d0aa61b5a049c52300223dd4283872b012613bc582820280a30a841268b6304c60ec41d981b500a1023e150808e852b220c04e88d6851b06c419d42738ac637c20fdcebf04c506be6b580f302ed01c63938070831b29c42f7818a80372e046068c0500362f82089c729180903e602583e900e901de542818c804701dc5ec802316cd013e1d7825b03c2001406f82e7050a1c9c41f81af02260a3414a80f9055a013c3634113800a20fc393828505ce0ebc008825b005e00dc15f8273022607ea14ac72711990a36393828505ce0ebc017814d055a2332145c3bf1f5907ee47081fb11990a16214871e83f724b4484892310b221fa087c73111c100f608781fa801300f4004411b823600141cc4271858627b2135c2e7089506d60d981b482d7183c0b54073806201ca026c04d12d909a64a9840082c3076c0b0417d8b4a05f212cc02d0b010956008826a849f0e7434b424189d20a2a057c165096e254455783f709fa2814304860d093605a4127861b0eaa115c22f82410fd627e421f81d3079202bc0eb8479109d02be4a88acd079602bc45b424f82ca12dc0778577155e0fdc30481691a6609060d58acd01a903be06580ef029a34cc3048aae843f068c3d0408f811e08e2109c53f0a6507fe70588cc83e3100c16f41c181d6066408441bd972a30cc1208bbc835f14742a84171870e05c20a6c0050e4e410a08ac1d70f1503ee1508de7049a3dd428c826301260ba41fc40e796a62db411f8b6681030a145e44077804a00ac5ae405d8876152c21b83d5033a0f7434481b3035601dc0dc814d010201742718de70a062914299852f167610942e2819301ce0ebc4d940e782f205141e280eb04d20422042c1d31c9a039a02ec0770a961a240d581b9029a10dc1ee8827010201dc2a58689035606e40a6843707ba0f240ce83d500ba20843d8892512563f04742836280bb0f2441087b1124a24ac0e78fc1089e00fc36c892112261bac1d7905f00ba293a040c05700ef152c21b819d0d55017625d8a62808b00b4079908680872ae43278334807700ec02e8b5e807701dc01d84031825) (ReplayFast.packedGroup 6 0x49200fcb7d003e05a403a8b7d0b320244201801f0e4e0fa44a885db03cf08742c9416996fa1664048840313f60a2c8214125802e0e82048cb7d012214fc0f3895115c502465be81e712a218ac00f859901060f1c143874e8107001435580c103ce254431583bf068a214c14382a718f205a4291808305ba08fc05284ab037e049419486dd089e23b2041c62b0106093c3a883af01220e3a0f3c00509c615041c286130d562e2a0acc6930d520562021c043054906f63e4844f1349025604a81c4809f168417e404b8a8a150c7ed4017802e0b6c027401780960ebc00288fd037a010441083af000a0bfc09083251256165c52780171b49012e1d78041062e012c0908005037b09f429a404b862e013c1d7804a825f2ef40de823d04862e8a025c1e1006203cc020874b1dce004469c801d025e012c4fd8121033210842a3412191d604847ce8008829701040a54169877e046a068c0c101a616b2052c0990afe00c405289fb00e9029604c80d1014a2914821819902f621fa085c22f00e5034604c80d1000a00c42ad8e130cb503466798099000a154c0528a45033205ec43a8613005e15742ad8c73189a0ab42798233189a02645228bb70012009c052857f10be1ba424b8cf50526059c663846f04b205a42e081e6813300c439383bf07d20c8456882a701a211c42378099021607cc6738cf119da11dc1668327020242041a58a150efa126c09682ab198d0b360cc817b176e220443a80a10f4907ce23783bf0022046c0a9858f020200dc07e8f1d1ef207ca085c727077e0fa456882a706420d2c3da82cc81330044202848310ba042c20381b10372294429180bd01310d2e6d683bf01a211c41f4872715a20a9c04481991ef20dac1cc834a86d711bc00880fd1e3a07ce4c8839481a30efc068872707d20b5c56840d195a2154c19083e9077e33cc673860519ea13e4278850d0e0a1bf40048a9d195e00bc0f984a101a2012478e8f6a86430fa41df872719de0de439383bf07d233bc16bc7b5054f03f4520421d8dea10e42b6856f021907ce16b8a8d0b960872068c3ab19e5020e190836a80d70044041806b01a20a9c00989ae81a3054426d808395fe01ae041806b0082015c1ae82271d5e2ee2041c1df01061b0c81d406b81a201ac0d381f286331b0c39e416982d22b3a166ccc70b7633ca038c07100e909e6344827904d104a60948da0847f0ebc54f409f813e0c62049cf3700ad010e17f822b14dd006e66a801b0086196c1df8cd50036010c3da401b80360db45ba803112a2150c11f8093002600641fd908d0b1508fe1b68b750036150c018804312a201cc432858a81270db45ba801b0a8600c44a88093087a06ac44f409386da025c5ba401b87720db45ba839d0086006c7ad89fb1699006e1b68b75005e3114021839d19aa2eac00d8c8b047e0b3200dc36d16ea0ee41ce804312a2006c025807315f603f4291809287730e74021857719a90e760218cd50bb60db45ba83e91d7e010c133437986f21532021c2e719160db45ba80f3175600bc622872701be335479b857f0822334c021842d02990e6e0958e62843703cc10d43958332016c075437988063fac21b41fb83f60632118c231126612bc4a4433583b6049a154c293066a0aa2172c7b5148214a2081c2d702ea040c172829085d3282c018804b022a39d4174807284570ac4115405580ae3de4093805515010dce3ab840b19050dc625786b486df16d47b3416383b6058a1b1cf4b0b210d8617382ac84931074201822590a607fa0acc159044a09221afc74904c5069e0d38af886b717f41d9835086ab077c094885a80c3018472f4033808200cc19540e581ca0d8a1a9c3af057a1d0a0d7c951071206bc54f434390ea25ac71f8986867f14944f0433b8656086426941a98352122c24789e0854b339462382a51955095e436800510d507be0e5833f0efe27643ed8ab308321bb40d18e8a83d704240f59041000a21fc25989870fde27644f5809d0c523c1406180c71be627d2080c34306763e240028951141e14b47a781011b6e148405e833d0e66148c2d0870f0c56163c104858703de1ddc12e81db1666015c0788257089a1ed407cc0f9086107be2c7859f0b3636dc19e84690b421c3c27586d5024a0d4c2f98a4504120fac096860b0cda1a1c07c84c503dd0d4e5a88688868711c4080433d896e389a19dc62b020217040e7873a820318ac00289510852291452986e71de61ccc2e5810121060f9c04483ea866b0b140df43278a42421c21185268633028443a430987ca10d408e416382c60e0c0ca42fb8016004c351402183ae01046c0806700da0ad401042f580020f820e3c1c702b50a9e016815085470a9c17a803b054600e217ac2a5137d0bbe54782ef05ea16dc7be879085eb318411f8f7d19450bbe62f823f1efa3282150c2a114850ae615082b882ef0a840bb41178542045a174c2a107e5042e150810a826b0a8409a4077854201da16ec2a106310b16150834283cf0a840f3416d854205b215fc2a10c65062e150818a856b0a8450e4297854213da081c2a10205061e1508186850f0a842b44283854235c212cc2a11855095e1508c34849b0a8456d423b85422a2a053c2a1014d0006150800084530a842b2421b8542143a101c2a109fd07fe15084e083ef0a8426141cf8542)))) (q (q (q (ReplayFast.packedGroup 6 0x1a4437f86bd036e09143478aef1bee088c4a2891b187a243207ac4b301e9065e46b894d02821ee40e98197034625140db8b03077e14e20dbc94d06f6085468341a3832e2b04297419791ae253430d81410f72074c441829509661a547598e37128a24ec749890c83230314247801a82ef050413641678666006a0a0c7271251002e0058013042e0bf208ac4e90a421bd2025c28900960afa04ac37d022900ee0a080951d4500e61518039056200ea061c4af05aa1ef433d8411094608c450b8165089e030c51d81db11f2059c108820d02c608241478f8100d1059e16a84a30cf6104411880c302ca076c0b3821b03b60ea40ca416783b636e2061c7bd089e247c6fa894d02ce030c0c88177105e0d1c2478e91018a0cac3a04191905e06441a3848f08be03142c78472818720bc48f82ff06260c3412f80c5018623e20c8c82f03220bfc189830d032e03120c8c7bd02ef074c3148e6682cf08341ab8d8702b2250c108848902020312024c865074a00c4024801c825b386c1fb834d07fe099a08ac61b043e3ad205cc0c5091e1c94198801a816f346c62d82b719dd02364a881d702ee0f0c08a8d7b011702344a881d702ee022c1e18115025a3ffc05b80b9037239d451d878104c61d1c299408d811625441e181d702ee04540468167135d02360eb8781032203bc046812b05a61e3c239408b83ae1e04744804112a20f0c0eb8177022a20f40458e751c6628ec093417792a20bea0b6c3e908d629520b3c06d00ce01044a8811501de13620acc165073505566b4816682a71924062410f84ae414a081c62906b103ee29180fa81df03cc0bb404b800a012a060cdad018103860ed820e81ab00140f840b5816a111a016c35d059600b4757879f0c8219ca01dc29b05662f4a01cc03b00720a6415140d1800a4172062c0ef110a253c46c837f018a247406a80e1000a24dc50487ba818b23640778557129e2214068894b000a1eec06280f588322acc0d1866b0dd903164a780ef110a03444a580050f76236404e837f0aae097447180c501ea243c70281590cd103d608180d11296253c0778885000a1eec46c809d1d6624f412e867501a2252c4a780ef110a00143dd88d90c3630ec07a410381a2252c4a780ef110a00143dd88d9013a3acc49e862f089e24dc49585430c36043c105869507aa0fdc4a340f58d2a251a068c94f01de221446c80d10206157a077c155129600143dd80ef07e224aa077c155129600143dd80ef02a624740ea88d9129e092c1ba86bb1412382432b8937094e251c02b84fd01e905560a98553020609b20a9c0e10a6a054c077877c82a7038449b83570706243c4a785d5025e040c3dd412f83a6113c71641038e4e24aa07ac0591ade24f2077c2ff000a1eec0708937089e03bc48e86e3129d03be00287bb01c224dc22781d304ba236447180a11cc21954378894f01c7186c81240e1877e24aa06ac94b129e247444283770aae391c3dd80411ba21c9c81b40d381de01c2068c37f039612cc38985f71dd1030e2d0858f04c102264a9805d04f1007e061801f0b9624840618535000a156c4a8801f1e3a3de407e8741020216bc044810310e211c423781f3006e26440bc844d072a055200fc0c30a6a157400f85c10475007e6d68535018604040448103000a24842a989510aba156c84586e710a631e438c8523003e020c1f58d3501a20c9435c812681a3148c1278241037e1f2c4ad81bd136e03d409785d706d203840cd8b8c818714d400280c301a20b5c08140d18d56015a061c5350aba030c0688f7b1a6a214c0b640d19242030c29a80051b5a022408189510aba156c07e8f790a663c7428f88cf01a202f401a84d90e6639d4841808707ce0cd415c40d189561ed4226865e8187040c29a800505ad022629a8103000a3d640b5892101a214d44a8810300a2001442981ff1eb215742ad82ff075e069421d839902a609fc06a805900620e840448147029206dc06982bd01860e9c55d81c48187188c09386730cb2030c0d9907908ce11ac0c9888101c61fd41cb87f2836f0cb42d285a9100a0e7c2568a9e81ab3d640d2843b075e214c1f5820301aa0cb42d28805165212b464740d59ef206941d781270c5a38cc1a940d19b5a14d4490885303fe156c2cd859d0b3e12b406a8871075e0694068835f0c5a0faa06ac535000a214c0ff85a10b3a166c25680d502063d640b5c057012e0b9206ac3af01aa08fc3a88389008a0e3a028c85303fe3d6402883eb04ee11f413a405180a2141401880491b9238bc0388a8105e609746b381e51bfd05760bd8199055a21d2081c15d0a6a0014299851f02d63de407e8dad0aba156c3d9893903a6040c0db8357160624cc71381dc836f233c28f84a1055a23b405e8f4f1d9205d41cf81b6820714d40028921119e0574299851f02d63d2c7bc82ff1b5a128c82483c3075e0ed425082ad1ae60ad447681b9020507761d788a682bb14d4002815d0a6505ae29a80050a6605ac0aec57b08e211bc84887b3127208c449981d30ba605720b5c5cb0c9224da0b4c19903b903560b5823e812b08ac0a0402b818221c2014c07900d6098a013c0d5003a0254344401f824a00a400f85cb08e200ac0138738805700a400f85cb08e21172014c02b0052007c2e58471170e13142cc4125970a00ac2bc40758082) (ReplayFast.packedGroup 6 0x28c06c80ad0002156c2a98dad019202e4192801b006502e61978283017103260be80b980ba082a058c0170cb502b6055801700f2003c365865a80970a8402540ab802e14e2019c0171b5a291429c80a30cb614b420e84250c8602aa00bc0b1094600141738727002e02b40198dad05fe14d4356842b021e410c15640b18e4e005c02080ad000a0b9c26980c906620bac058907b04920672058c00505ce1c9c00b80ad09a6098c02080c90662086405c8293016200cc6d683a101be033c80688330399033e171801105ce2c141a740c981720a4c058800505ce1c9c00b80ad09a600cc6d680410742037c18d8d35107e06248208d93039902e600282e70e4e005c056826300660044020833306760a1c002872705ce005c056804109a60cac17180331b5a06fc29a8429080605a40ce875e8157293c05540b18e4e005c13180cf00820e84058871e815b1c9c00b8263019e01041d08005015a02c429a40ad8e4e005c4cc853705fe00140048727122621fc821871480670a142648727002e01041d082e7000a388c05684d30356076401982bd015f094c1c540ab81d62332051c0d103c500f601e80c88003012c0208001001e38cc051818d01fa425a051c2ff00f9027e04f80ab01460eb2055c7a315ae1e9a04ac4bd072901f682081eb20a607bc1c988a48097000400782ff008221fc489892d044e223c493827b0cb638cc6f94001801e0004025807c811f0bfc0da407d85fe07ec0da404b9b66075c4a88e3315ba0712000c00f000214b4131855b00fa38cc0eb811d00960bd203ec1f501fa1de2025d097038a10842118a0a8003003c1318f1d000238446c0400183ae10ec2908d2b00020c22010c4bb032638947f8400f80420c8c0078d3f00160ebc31781df0ab6012c71982a911d5012e00583af06460c7419480410596012a007c00b075e0c8c18e8329001e012a010c32906460082025c62f009600863178020809736b42ad858700f900862ad825880170efc02583231b5a09741d7862f063a0ca40ef808f028e00842ad826b044a181c127800b014a0efc1b18f1d1e9606fc2d680ab0a5605b4075408f877e18bc18e832903be156c1f5808f07a6214c7a58296811f0efc046cf1d020901de1f583bf0476140c082404b875e18bc020908114a6156c1df802101de420c1f58053047500fe2ed83d70b8d00de0d981ab15f608a200cc52304ba0c7c28c83b5075e18ac0478237047206c455f8019211640541a8860906e60482013c00900362544013838304ba00dc00280fd075201e41f48031077e1a146db81e7067a0b9407c402780360c7c3a8401b8012076c12e810100ee254400481db0efa0974080855b006e006c0048005119a0ab432d81e3015e12ec0e0401b806e18ac1e183bf03da3c746f48a850d9e3a0c14382a90861002e02581f68013038c06281770016123c244882b127e077c361801b01c60314005848f105624a4244893f025605dc4a6800902e6186c0a087b903a60c74191890111ea0d941be857d121a009c4a2829502b5009e0b788670bc212d47c78e4307a6354200dc0e3018a002c244893f091e20ac0bb800902e6253430d81410f720d5c013831d0646240447a83650afa243414a8095038e006c49a402782ee038c062800b091e20ac0ef84890d8624fa00dc4b51289002e4a680090966038c062849f0dda1bfc00581ad11e9002e0bb81410f722534004849f022224340bf89010dde1a84005882b03be006c17f86c3127e048c07180c50b2a009c13782e107021b6c7208173052a052c75982470385009e0ef8381076e2bb41ad802f040d006e0bb800b1056077c4a68009093e1bbc39186a101c603147f688f502220c8c48686c302fe0e0449f890110ae050c74c400b929a002424f86ef0e4605dc07180c50c36225447a8111121a05fc1c089010b2e1a9418581430b7900264a681410f72220c46b80f50012246c6838a09126a12ec005882b011a24a2005c0091236038c062894d02821ee409c848f062600fc2b3893f094e251474880b8801303d444180e3018a253430d81410f720e1c005882b091e24a400483171b5a2404076847f0a5204b43778945094e0f02004c009001620ac07181908017002444181db01ea038c06283230d8624fc244801a801303d4441838702c6076c07180c502821ee417f906d0c02002441586c3125224fc2448151040a0f0c02c80dd01c900260a080f511060bfc133906d0c0217fc1c3816303b6235c07180c5129a1ee44a8848f061624040bf800b121a17541b48009025e04ec49a80e50976176c8328a3f14a2009a0b1c8d7110605043dc809b01423fc449a40f581c6031447a80f502c60c44182882b06aa24020b1c8d7129a23d41bd80e3018a15f40a087b903a6058c415848f0bb23e2c253893512522514096881312e22404748893e825b0504096416381ea235c4a688f506f6220c07180c502821ee40b289450ba604bc49a84bb06aa058c48083651219059607180c5129a23d42be888302821ee40e98165096e0e6c49f89710a5214e4096c12d0bb503d646b894d11ea0dec07180c50afa220c0a087b9123603d41878761141220ac729893f126a251425d815881eb038c062891b0626123c09c816681c7253430d81410f72074c46b8197126a14a406180a101c603d437686f71106)) (q (ReplayFast.packedGroup 6 0x401d8035141e01a42968521000a00040b5403b800200e201ac55d0ab60a4c12c403386861f02016c03101a5009e5118872804b0b6c0a6401b8002006a011c001004500461ab8011000214d478e87330efa2b9c1b883908047172c0a94021821a178a00ec5cb0c9200ec47b401b8a46283c36b401395f6041a006c013001a01c200cc0c70892021200bc4af1a79003e000805680172f445c8819b1735000600b800b000236b4007826d075e03ec29a842508520572007c00f000214d2007c3bf001e10942148001001236b4005801704da0ebc1338ebf0f62233449182ad15d60584113400f801e0efc466400f877e000400580171b5a09b41d78267001e10ec11a8423084205845278e80801f000400483c9002e1ec449186250601000600c8001018216bc149800f1b5a154c005801b003e030c5bd8c5d03f2347200dc019000215744a8811e80030064005800f000236b4062801b0502030c01083af062e008c00e865e8047031430282810186346462d8d1b0b66007c0ab842907b10086005800f018a006c14080c300320a4c0008dad002e0bfc1d0829f06620b644ee854f003a316c5bc8d1b004a17a4214860505ee2f1c15e809d197609cc60a401d877e40da00dc00100160bfc00d8331003a40dc6ca401d84c600041d0855b0aba005c1f583bf0a66147c0e78b2900a9006e00c82c90016003c0008dad002e097400d83a504d6294c0ae401b80320c5c00582c90526003c0008dad0aa6008c1608e89077e007c0618c5d1a3a066c63f40198016156c000855d1b5a006c00c8333206e0ebc4758259016d006608080010036002c007855b0aba36b44a88019049a147c842801d075e069439f8e0707120d046d4401d8332048200cc7190ea20cac0b481990031006e00580010036156c2ae8dad002e25441f4836707420e9443280310b1609741da8a53058e3ae416282ad02aa231200dc3bf001636b401180fd07d6003c000855d0aa6007c29980c3039e2dec62e8d1d1a2e305c31b84f3027a09d41838c7e801f156c00580170002007400d84a30aba154c4a882ff001e0084296907103fe17440138357075e177c338402789460bfc0169051064a009a016c4a305fe4144192812080433d2c78e823b0a66167c290826907bd003e0058001003a36b4010801b020202442ae8553005a08ec2cf85c11b26346c62d8c150576003a016c00b0002128c2ae855312a20bfc296907107464144466825d064a009c110402180361574010859f039e37ba010c01d001603ec00d8101094600042ae8dad002e0bfc01081ff04761744016831f06360b8c13190531b5206bc156402d89460bfc01684bb00fa0c941d784a100bd00b62bd8e07055a20dc4c381450539008600580fb002e0004080855d1b5a0bfc303859d03060184026825d007a01f40c382ac803b36b400d810101220004005855d002e254407e84251bde08ec7bc85c30b3e170423583c3003a012420f401d8b5e007468d8d1918b6305463e82bb2079007600e8021057a1d42010c2ad1bad00764fb8659034a0ab40ba853c8037002c000855d1b5a005c00d801d084a37bc11d8f79073e0bac2d582ed08d60f0c0c58659034a008200ec01b0016128c2ae8dad003a00b418b8259094223aa016c2ff20a1007617f83af20a1006e00d851f1bdd006e0058001066209742ae80b31b5a006c06d8023075e0cbc1418293076a154c00e85150a060a5c116820b001e000400b8951206e03f41e983db0786045c0f68426803b0fac81b800e8037002c1d7825d000236b400b895100f20fa41d28865006209ac529801d08d60ab4023848300350086156801b90761612007cd1918b6066c63e400180020efc00d800f0002157401081d701fa1b2c03b40218042005c00d800b1b5a02f44a880fd1e3a3de4156887502f612f46d982d08043000400b801f0036002c00782ff06ae3d643658021017a3de4453809f097a016c5e4402183ae023200dc55b001e098c000855d002e25440368067028e05241df82b50036214c0ff8a8100421e2c0898e751ef211ac06b85330cb2324402282408043000403383bf0036214c036800f12a23de439b401b800215741df8017029201b40a382b5001e019c2ad8951014a07b478e8f7903fa1c0c12a40018aba005c17f801b001e002c03e8001029200cc016800f0002052403180208067005c17f801b001e002c03e855b04c614b40008149005a01bc05f825109ca0194025402d80fa156c131852d005a07d47d8401b801e023c005c01b078600cc00d8017010602ac429809504263d2c25b8471014600d400f8dad04c60ed40d2855d03fe002c2e480e103da2a1415486371d0606f422787d10fa61b7426587cc806b005c7ad84d9006a062c04380ef212e0fac429805303fd02ae01980830146005c00d895101561ccc75d84d9006a39d404380ef07d63dec09383b5034a0652055c083014606940cc40958146005c133408380360efc05181a5002e006c84080a31b5a099c2ad80ab07d209ac153811b0956098c00583e912a200c4153811b2102020c0f48405012902ae00d83eb0036005c051826704c6002c3da83d30cea214c00b801f01861ed48408dad01fa425c0d98339097a05e40758dd6814700cc00b80fd08761ed2019c3bf0037028c20e80b108760694055855d0d96) (ReplayFast.packedGroup 5 0x645e5836f1781000e5c18bc7002e2f346d68b8f10be19fc33085f51e42001c001867d0dfa19dc36084f5002200040078ba90b7208041818583039218741bb84df0806067c5e182f107e9005e6d68b8f170600045d482af002e006c5e3813f00022ea200dcf1709e62f2a00cc07307d201d200bc0ff08de2f1200ac00f0a6900466d68598801f00441df8005001e00d44a88533022a1ed2008c00f000a196c01a855b087a000457d80010835003e01a800f1482107401a800f12a20454299400f806a00144a88001001e36b401180110b5e04043158a0f00363e242d0852d0a42007c238802108de00ac80a9091002a04d400b8417171d005e00b8cd718322f2c6878d1d1a2a0abc08c40178b322a9c3688ab10f220204157866701422e0a008c0231b5a003c01a80050002005c1df80fd1e963de41b1803108e200844298dcf013205746b9809b21023d3c148808b162a28c405a8019002206a41ba883a8023327462d8d17047a004200cc15f004e040c00c4017925a000400780230aba156c12c802900b200e42bd80050066254400080170f821f6c1ba86d303aa2c0c704902b0f321fa4251815900fd005e30b803b0da600dc4bf8849002e075c4f38add029d00de01b8b0f01d238f40eb83188077274c5878489067e02a40c74033800a41040f58f931c1240bc39a89d304ca1f6a014c00504ba2c540148381044200ca01cc005130a27cc3f68a07018e00dc4eb8b15083222ba01bc1d115de383c6b740358002025c02b402180161c9c4a8803500020efc00f8057012e11c4153846f004204044388a0f21221a1c0c287b51791008600583bf0002015c04b846f0e4e00c401b855b0aba06044a880fd1ef23c742998591039e0b3c010825d00a2049a010c00100ae1c9c4a882631c5e0e1c05e8133019a16b2005c0fd004215742ad8181000a25442a98471148a00d400080390a5a082c507805d08de015c0858613026e14243038499083604e44cf903b024a00ec4f78a110212002c05d8d108077068468c40398002024a010c46f007211c401d86bf04da0004167895108061a3429a83c50042104441f86d7148a00d41d983b10d6200f405381330b5a1e0401f403d834e0d2201dc58f006a23aa01cc2e70082037c2388a45006a000423788eb059e163c2c684030c4e292429a80d50822126401d80390196282c17489ad20863b6c629403b8082000402b81e11dce00b43a58170807320fc1ab82e70082291405781b11c46410c68484831db60ff418a4035800200d4201803900d2292434682df029900e64a8800100720a4c01a8ad108de100c35f868d011215dc034403592a2))) (q (q (ReplayFast.packedGroup 3 0x172c0624009801e0d54004400d801e0024000806b0031000e00780010b96410c00186490019006e31e81bb1a5216e4692400d80362612003c951000e003200dc00705f100660038348802f25448474011800e099a002c00500f1003625d8e1d01e23b0a004c26d000f000402b800580b20094003872700ea03cc07b80311b5a0104006874b0e3601c4466802d06c20024002804f02620a34062827105dd001e6d6872705ce0a1407388cc800b2334002804100f6377c12d8381000d00261738790800f23844848ad912590016002800880072f1c5c18017179a36b45c784f510be19e431c8003027204fc09e8ba916a6) (ReplayFast.packedGroup 2 0xe3c1c680110d7e0ec40178001003623dc0218129029d000e006800b001e1a341c7838d00221afc00a842b0842006400140118762003c00086850dae14bc009833703661d1c008400b801e002c821883f0d1a005c00cc43b0021002e006802f0002006400586488033003400c802f00170b0c00540198002)) (q (ReplayFast.packedGroup 1 0xe005800f0d1a00340178001071e0e341d880110d7e0024009800320860072001c00d0016005c001838d002a3864084401780060034005800f0d1a) (ReplayFast.packedGroup 0 0x2003c56840018002015c002800d002a000400181a7000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25106 : (runProg 6 (evenMask 217) (s25106,get4 s25106 0) p25106).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h36 h48 h74 h84 h86 h88 h98 h104 h106 h108 h116 h118 h126
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u113 (R u98 Z2573 98) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s25106 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z888 u20 20),(R (R Z5782 u36 36) u126 126),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1911,(R Z7119 u74 74),Z1911,Z1911⟩,(R u127 Z3250 127)⟩,⟨⟨(R u1 Z201 1),(R (R Z5064 u20 20) u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1268,Z6184,Z1268,Z1268⟩,⟨(R Z2236 u108 108),(R Z7382 u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3496⟩,⟨⟨(R u1 Z426 1),(R (R Z5244 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1395,Z6532,Z1395,Z1395⟩,⟨(R u113 Z2633 113),Z7729,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3793⟩,⟨⟨Z695,(R (R Z5376 u36 36) u86 86),Z695,Z695⟩,⟨Z1527,(R Z6890 u74 74),Z1527,Z1527⟩,(R Z2988 u42 42),Z4494⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4927 u20 20) u36 36) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z967 u84 84),(R Z5856 u126 126),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u118 Z1958 118),(R Z7169 u74 74),(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z263,(R Z5128 u36 36),Z263,Z263⟩,⟨Z1295,Z6242,Z1295,Z1295⟩,⟨Z2347,(R (R Z7471 u104 104) u116 116),Z2347,Z2347⟩,Z3575⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5268 u20 20) u36 36) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1430,(R (R Z6636 u104 104) u108 108),Z1430,Z1430⟩,⟨(R u118 (R u113 Z2732 113) 118),(R (R Z7831 u104 104) u116 116),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3858⟩,⟨⟨(R u15 Z731 15),Z5509,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6942,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z3051 127),(R Z4750 u126 126)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5002 u36 36),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1084,(R Z6020 u116 116),Z1084,Z1084⟩,⟨(R u48 Z2032 48),Z7227,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3327⟩,⟨⟨(R Z299 u86 86),(R Z5186 u126 126),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1318,(R Z6282 u116 116),Z1318,Z1318⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7626 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3642⟩,⟨⟨Z585,(R (R Z5301 u20 20) u84 84),Z585,Z585⟩,⟨Z1480,(R Z6692 u116 116),Z1480,Z1480⟩,(R u127 Z2837 127),Z3978⟩,⟨⟨(R u79 Z755 79),(R Z5611 u36 36),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u98 Z1751 98),(R Z7002 u104 104),(R u98 Z1751 98),(R u98 Z1751 98)⟩,Z3101,(R (R Z4789 u36 36) u86 86)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z5033,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u88 Z1228 88),(R Z6120 u74 74),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2112 106),(R Z7277 u104 104),(R u106 Z2112 106),(R u106 Z2112 106)⟩,Z3418⟩,⟨⟨Z366,(R (R (R Z5212 u20 20) u36 36) u84 84),Z366,Z366⟩,⟨Z1367,Z6436,Z1367,Z1367⟩,⟨(R u49 Z2524 49),(R Z7681 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3729⟩,⟨⟨(R u79 Z646 79),(R Z5340 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1505,Z6749,Z1505,Z1505⟩,(R u49 Z2920 49),(R (R Z4206 u20 20) u84 84)⟩,⟨⟨(R u79 Z792 79),Z5741,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1813 u97 97),(R Z7057 u74 74),(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u127 Z3166 127),(R Z4858 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4904 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z915 u86 86) u114 114),Z5790,(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨(R Z1919 u97 97),(R (R Z7123 u74 74) u108 108),(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z225 65),(R Z5074 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1282,Z6192,Z1282,Z1282⟩,⟨(R u48 Z2248 48),(R Z7427 u104 104),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3506⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5248 u20 20) u36 36) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1401,(R Z6582 u108 108),Z1401,Z1401⟩,⟨(R Z2645 u116 116),(R Z7787 u108 108),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3800⟩,⟨⟨Z711,(R Z5382 u86 86),Z711,Z711⟩,⟨(R (R Z1548 u86 86) u126 126),(R Z6900 u74 74),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,(R u106 Z2994 106),Z4542⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4932 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1027,Z5938,Z1027,Z1027⟩,⟨(R u118 (R u98 Z1969 98) 118),(R Z7181 u104 104),(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z270,(R Z5149 u36 36),Z270,Z270⟩,⟨Z1299,Z6250,Z1299,Z1299⟩,⟨(R u48 Z2352 48),(R Z7573 u108 108),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3589⟩,⟨⟨(R u79 Z544 79),(R (R (R Z5274 u20 20) u36 36) u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1439,(R Z6654 u108 108),Z1439,Z1439⟩,⟨(R u113 Z2744 113),(R Z7850 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3864⟩,⟨⟨(R u79 Z743 79),(R Z5532 u36 36),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1629,(R Z6975 u104 104),Z1629,Z1629⟩,(R u127 Z3062 127),(R (R (R Z4768 u20 20) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5013 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1153 u24 24),Z6040,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u48 Z2039 48),(R Z7235 u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3352⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5196 u20 20) u84 84) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1327,Z6302,Z1327,Z1327⟩,⟨(R u48 Z2472 48),(R Z7638 u108 108),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3661⟩,⟨⟨Z608,(R (R (R Z5306 u20 20) u84 84) u126 126),Z608,Z608⟩,⟨Z1491,(R Z6713 u74 74),Z1491,Z1491⟩,(R u127 Z2847 127),Z4098⟩,⟨⟨(R u15 Z761 15),Z5655,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1765,(R Z7018 u104 104),Z1765,Z1765⟩,(R Z3120 u108 108),Z4814⟩⟩,⟨⟨⟨Z178,Z5044,Z178,Z178⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z6140 u74 74),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2135 u97 97),Z7289,(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3451⟩,⟨⟨(R Z378 u24 24),(R (R Z5224 u20 20) u84 84),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1375,Z6450,Z1375,Z1375⟩,⟨(R u113 Z2534 113),(R Z7700 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3756⟩,⟨⟨(R u79 Z657 79),(R Z5352 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1509,Z6781,Z1509,Z1509⟩,(R u113 Z2940 113),(R (R Z4218 u20 20) u84 84)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5758 u36 36),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u98 Z1848 98),(R Z7071 u74 74),(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z3196,(R Z4863 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4919,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z937,Z5802,Z937,Z937⟩,⟨Z1924,(R Z7144 u74 74),Z1924,Z1924⟩,(R u127 Z3258 127)⟩,⟨⟨(R u65 Z233 65),(R (R Z5087 u86 86) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1287,(R Z6214 u108 108),Z1287,Z1287⟩,⟨(R (R Z2266 u36 36) u42 42),Z7436,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,Z3528⟩,⟨⟨Z473,(R (R (R Z5257 u20 20) u84 84) u126 126),Z473,Z473⟩,⟨Z1410,Z6600,Z1410,Z1410⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z7808 u108 108),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3830⟩,⟨⟨(R Z718 u74 74),(R (R Z5389 u86 86) u126 126),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1553,(R Z6912 u108 108),Z1553,Z1553⟩,(R (R Z3013 u114 114) u126 126),Z4686⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4938 u86 86),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1064,Z5968,Z1064,Z1064⟩,⟨(R Z2001 u47 47),Z7198,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R (R Z3316 u112 112) u126 126)⟩,⟨⟨Z284,(R (R Z5156 u36 36) u126 126),Z284,Z284⟩,⟨Z1303,(R Z6266 u104 104),Z1303,Z1303⟩,⟨(R u48 Z2363 48),(R Z7583 u108 108),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3596⟩,⟨⟨(R u79 Z555 79),(R (R Z5279 u20 20) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1445 u84 84),Z6672,(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R u118 (R (R Z2802 u86 86) u114 114) 118),Z3874⟩,⟨⟨(R u79 Z747 79),(R (R Z5550 u36 36) u126 126),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u88 Z1646 88),Z6981,(R u88 Z1646 88),(R u88 Z1646 88)⟩,Z3073,(R (R (R Z4774 u20 20) u36 36) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5019 u36 36),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1161 88),(R Z6082 u108 108),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2046,Z7244,Z2046,Z2046⟩,Z3375⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5200 u20 20) u84 84) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1336,(R Z6332 u108 108),Z1336,Z1336⟩,⟨(R u48 (R Z2479 u47 47) 48),(R Z7655 u108 108),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,Z3690⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z5316 u86 86),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1496,Z6720,Z1496,Z1496⟩,Z2855,Z4146⟩,⟨⟨(R u15 Z766 15),(R Z5686 u126 126),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1789 u36 36),(R (R Z7028 u108 108) u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z3124,Z4821⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5050 u126 126),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1236,(R (R Z6152 u74 74) u108 108),Z1236,Z1236⟩,⟨(R u106 (R u98 Z2179 98) 106),(R Z7338 u108 108),(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,Z3460⟩,⟨⟨Z390,(R (R Z5229 u20 20) u84 84),Z390,Z390⟩,⟨Z1382,(R Z6482 u116 116),Z1382,Z1382⟩,⟨(R u49 Z2543 49),(R Z7714 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3761⟩,⟨⟨Z669,(R (R Z5362 u86 86) u126 126),Z669,Z669⟩,⟨Z1513,Z6818,Z1513,Z1513⟩,(R u113 Z2952 113),(R (R Z4242 u20 20) u84 84)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5765 u36 36),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1886,(R (R Z7100 u74 74) u104 104),Z1886,Z1886⟩,(R Z3201 u54 54),Z4868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4923 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z961,(R Z5810 u126 126),Z961,Z961⟩,⟨Z1939,(R (R (R Z7155 u74 74) u104 104) u116 116),Z1939,Z1939⟩,(R u63 Z3266 63)⟩,⟨⟨Z244,Z5106,Z244,Z244⟩,⟨Z1291,(R Z6224 u116 116),Z1291,Z1291⟩,⟨Z2342,(R Z7441 u116 116),Z2342,Z2342⟩,Z3553⟩,⟨⟨(R Z484 u42 42),(R (R Z5262 u20 20) u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1423,Z6616,Z1423,Z1423⟩,⟨Z2700,(R (R (R Z7824 u104 104) u108 108) u116 116),Z2700,Z2700⟩,Z3847⟩,⟨⟨(R Z722 u74 74),(R Z5406 u86 86),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6921,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u63 Z3037 63),(R Z4741 u36 36)⟩⟩,⟨⟨⟨Z88,(R Z4943 u86 86),Z88,Z88⟩,⟨(R Z1072 u86 86),(R Z6004 u104 104),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2025 u104 104),(R Z7220 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3320⟩,⟨⟨(R Z294 u86 86),(R Z5164 u126 126),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1307,(R Z6274 u108 108),Z1307,Z1307⟩,⟨Z2383,Z7611,Z2383,Z2383⟩,Z3616⟩,⟨⟨Z565,(R (R (R Z5284 u20 20) u84 84) u126 126),Z565,Z565⟩,⟨Z1470,(R (R Z6680 u108 108) u116 116),Z1470,Z1470⟩,(R u63 Z2814 63),Z3880⟩,⟨⟨(R u79 Z751 79),(R Z5580 u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6987 u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3087,(R (R Z4781 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,Z5026,Z141,Z141⟩,⟨Z1181,(R Z6104 u74 74),Z1181,Z1181⟩,⟨(R Z2105 u42 42),(R Z7272 u104 104),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3399⟩,⟨⟨(R u79 Z344 79),(R (R (R Z5206 u20 20) u84 84) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1341,(R Z6424 u104 104),Z1341,Z1341⟩,⟨(R u49 Z2515 49),(R Z7672 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3716⟩,⟨⟨(R u15 Z621 15),(R (R Z5330 u36 36) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1501,(R Z6733 u74 74),Z1501,Z1501⟩,(R (R Z2883 u24 24) u54 54),(R (R (R Z4190 u20 20) u84 84) u86 86)⟩,⟨⟨(R u79 Z786 79),(R (R Z5716 u36 36) u126 126),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1799,(R (R Z7046 u74 74) u104 104),Z1799,Z1799⟩,(R u127 Z3162 127),(R Z4848 u126 126)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z5060 u20 20) u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1260,(R Z6166 u74 74),Z1260,Z1260⟩,⟨(R Z2211 u47 47),Z7352,(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3489⟩,⟨⟨(R Z401 u104 104),(R (R (R Z5234 u20 20) u84 84) u126 126),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1390,(R Z6514 u108 108),Z1390,Z1390⟩,⟨(R u49 Z2597 49),(R Z7723 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3765⟩,⟨⟨Z689,(R Z5367 u86 86),Z689,Z689⟩,⟨Z1517,(R (R Z6864 u104 104) u108 108),Z1517,Z1517⟩,(R u113 Z2958 113),(R Z4271 u86 86)⟩,⟨⟨Z881,(R Z5776 u36 36),Z881,Z881⟩,⟨Z1900,(R (R Z7111 u74 74) u104 104),Z1900,Z1900⟩,(R u63 Z3241 63),Z4874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4891,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z889,(R Z5786 u36 36),Z889,Z889⟩,⟨Z1913,(R Z7120 u74 74),Z1913,Z1913⟩,(R u127 Z3251 127)⟩,⟨⟨(R u1 Z207 1),(R (R Z5070 u20 20) u84 84),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1273,Z6186,Z1273,Z1273⟩,⟨(R Z2237 u108 108),Z7412,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3498⟩,⟨⟨(R u65 Z446 65),(R (R Z5245 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1397,Z6572,Z1397,Z1397⟩,⟨(R u113 Z2634 113),(R Z7731 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3794⟩,⟨⟨Z705,(R (R Z5379 u36 36) u86 86),Z705,Z705⟩,⟨Z1529,(R (R Z6894 u74 74) u104 104),Z1529,Z1529⟩,(R Z2989 u42 42),(R Z4510 u126 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4928 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R Z5862 u126 126),Z1023,Z1023⟩,⟨(R u118 Z1960 118),(R (R Z7171 u74 74) u116 116),(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R u63 Z3271 63)⟩,⟨⟨Z267,(R Z5137 u126 126),Z267,Z267⟩,⟨Z1296,Z6244,Z1296,Z1296⟩,⟨Z2348,(R Z7473 u104 104),Z2348,Z2348⟩,Z3578⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5269 u20 20) u36 36) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1432,(R Z6640 u104 104),Z1432,Z1432⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z7833 u108 108),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3860⟩,⟨⟨(R u15 Z732 15),Z5521,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1606,(R Z6943 u116 116),Z1606,Z1606⟩,(R u127 Z3056 127),Z4757⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5006,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1093,Z6028,Z1093,Z1093⟩,⟨Z2033,(R Z7231 u104 104),Z2033,Z2033⟩,Z3328⟩,⟨⟨Z300,(R (R (R Z5193 u20 20) u84 84) u86 86),Z300,Z300⟩,⟨Z1321,(R Z6284 u116 116),Z1321,Z1321⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7629,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3647⟩,⟨⟨Z588,(R (R (R Z5302 u20 20) u84 84) u126 126),Z588,Z588⟩,⟨Z1481,Z6700,Z1481,Z1481⟩,(R u127 Z2840 127),(R (R Z3982 u20 20) u84 84)⟩,⟨⟨(R u79 Z757 79),Z5620,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u106 (R u98 Z1753 98) 106),(R Z7009 u104 104),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,Z3110,(R Z4790 u86 86)⟩⟩,⟨⟨⟨Z172,Z5034,Z172,Z172⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z6124 u74 74),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u106 Z2113 106),(R Z7283 u108 108),(R u106 Z2113 106),(R u106 Z2113 106)⟩,Z3420⟩,⟨⟨(R Z374 u24 24),(R (R Z5220 u20 20) u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1369,(R Z6440 u116 116),Z1369,Z1369⟩,⟨(R u113 Z2530 113),(R Z7682 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3733⟩,⟨⟨(R u79 Z647 79),(R Z5341 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1506,Z6752,Z1506,Z1506⟩,(R u49 Z2921 49),(R (R Z4210 u20 20) u84 84)⟩,⟨⟨(R Z810 u112 112),(R Z5746 u126 126),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R Z1814 u97 97),(R (R Z7061 u74 74) u104 104),(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R Z3175 u126 126),(R Z4859 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4908,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,Z5791,Z917,Z917⟩,⟨(R Z1920 u97 97),(R Z7124 u74 74),(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u65 Z226 65),(R Z5077 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1283,Z6200,Z1283,Z1283⟩,⟨(R u48 Z2249 48),(R Z7429 u108 108),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3517⟩,⟨⟨(R u65 Z452 65),(R (R Z5253 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1404,(R Z6584 u108 108),Z1404,Z1404⟩,⟨Z2658,(R (R Z7798 u104 104) u108 108),Z2658,Z2658⟩,Z3823⟩,⟨⟨Z712,(R Z5384 u86 86),Z712,Z712⟩,⟨(R (R Z1550 u86 86) u126 126),Z6901,(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,Z2995,(R Z4550 u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4934 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1046,(R Z5960 u74 74),Z1046,Z1046⟩,⟨(R u118 Z1970 118),Z7191,(R u118 Z1970 118),(R u118 Z1970 118)⟩,(R u127 Z3295 127)⟩,⟨⟨Z275,(R Z5151 u36 36),Z275,Z275⟩,⟨Z1300,Z6252,Z1300,Z1300⟩,⟨Z2356,Z7574,Z2356,Z2356⟩,Z3591⟩,⟨⟨(R u79 Z545 79),(R (R (R Z5275 u20 20) u36 36) u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1441 u84 84),(R Z6656 u108 108),(R Z1441 u84 84),(R Z1441 u84 84)⟩,(R u113 Z2745 113),Z3866⟩,⟨⟨(R u79 Z744 79),(R Z5541 u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1630 u24 24),(R Z6977 u108 108),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u127 Z3063 127),(R (R Z4770 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5015 u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1154 u24 24),Z6058,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2040,Z7237,Z2040,Z2040⟩,Z3357⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5197 u20 20) u84 84) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1329,Z6306,Z1329,Z1329⟩,⟨(R u48 (R Z2475 u47 47) 48),Z7639,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,Z3663⟩,⟨⟨(R Z612 u74 74),(R (R Z5310 u20 20) u84 84),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1492,Z6714,Z1492,Z1492⟩,(R u127 Z2849 127),Z4114⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5662 u126 126),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1785,(R (R Z7019 u104 104) u116 116),Z1785,Z1785⟩,(R (R Z3121 u108 108) u116 116),Z4817⟩⟩,⟨⟨⟨Z180,Z5045,Z180,Z180⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z6144 u74 74) u104 104),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 (R u98 Z2167 98) 106),Z7296,(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,Z3452⟩,⟨⟨(R Z379 u24 24),(R (R (R Z5225 u20 20) u36 36) u84 84),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1376,Z6460,Z1376,Z1376⟩,⟨(R u113 Z2536 113),Z7701,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3758⟩,⟨⟨(R u79 Z658 79),(R (R Z5353 u36 36) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1510,Z6782,Z1510,Z1510⟩,(R u113 Z2943 113),(R (R Z4222 u20 20) u84 84)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5760 u36 36) u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z7081 u74 74),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,(R Z3198 u54 54),(R Z4865 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4920 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z940 u20 20),Z5804,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1926,(R Z7151 u74 74),Z1926,Z1926⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z237 65),Z5103,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1288,(R Z6216 u108 108),Z1288,Z1288⟩,⟨Z2300,(R Z7437 u104 104),Z2300,Z2300⟩,Z3536⟩,⟨⟨(R Z481 u42 42),(R (R (R Z5258 u20 20) u36 36) u84 84),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1413,(R Z6604 u104 104),Z1413,Z1413⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z7818 u104 104) u108 108),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3831⟩,⟨⟨(R Z719 u74 74),(R Z5391 u86 86),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6913,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z3018,(R (R Z4734 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4939 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1069,Z5982,Z1069,Z1069⟩,⟨(R Z2002 u47 47),(R Z7199 u116 116),(R Z2002 u47 47),(R Z2002 u47 47)⟩,Z3317⟩,⟨⟨Z286,Z5159,Z286,Z286⟩,⟨Z1304,(R Z6268 u104 104),Z1304,Z1304⟩,⟨(R u48 Z2364 48),Z7584,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3613⟩,⟨⟨(R u79 Z556 79),(R (R Z5280 u20 20) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1446 u84 84),(R Z6674 u108 108),(R Z1446 u84 84),(R Z1446 u84 84)⟩,(R (R u118 (R (R Z2804 u86 86) u114 114) 118) u126 126),Z3875⟩,⟨⟨(R u79 Z748 79),Z5551,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u88 Z1647 88),Z6983,(R u88 Z1647 88),(R u88 Z1647 88)⟩,Z3082,(R (R Z4775 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5020 u36 36) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1162 88),(R Z6084 u108 108),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u48 Z2050 48),(R Z7245 u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3378⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5202 u20 20) u84 84) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1338 u74 74),Z6336,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u49 Z2509 49),(R Z7662 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3697⟩,⟨⟨(R Z616 u108 108),(R Z5327 u86 86),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1497,(R Z6724 u104 104),Z1497,Z1497⟩,Z2859,Z4158⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5709 u36 36),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1796,(R Z7040 u74 74),Z1796,Z1796⟩,(R u63 Z3127 63),(R Z4825 u126 126)⟩⟩,⟨⟨⟨Z189,(R Z5056 u126 126),Z189,Z189⟩,⟨Z1238,(R Z6154 u74 74),Z1238,Z1238⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),(R Z7346 u104 104),(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,Z3463⟩,⟨⟨(R u88 Z391 88),(R (R Z5230 u20 20) u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1387,Z6490,Z1387,Z1387⟩,⟨(R u49 Z2545 49),(R (R Z7715 u104 104) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3762⟩,⟨⟨Z671,(R (R Z5363 u36 36) u86 86),Z671,Z671⟩,⟨Z1514,(R Z6822 u104 104),Z1514,Z1514⟩,(R u113 Z2953 113),(R (R Z4246 u20 20) u84 84)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5766 u36 36),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1894,(R (R Z7102 u74 74) u108 108),Z1894,Z1894⟩,(R Z3203 u54 54),Z4870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4924 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z964 u84 84),Z5825,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u98 Z1955 98),(R (R Z7157 u74 74) u104 104),(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨Z247,(R Z5114 u126 126),Z247,Z247⟩,⟨Z1292,Z6232,Z1292,Z1292⟩,⟨Z2343,Z7443,Z2343,Z2343⟩,Z3560⟩,⟨⟨(R Z485 u42 42),(R (R Z5265 u20 20) u84 84),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1424,(R Z6620 u116 116),Z1424,Z1424⟩,⟨(R u49 Z2719 49),(R (R Z7826 u104 104) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3848⟩,⟨⟨(R Z723 u74 74),(R (R Z5411 u86 86) u126 126),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6927 u108 108),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u127 Z3045 127),Z4742⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4946 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1074 u86 86),(R Z6010 u108 108),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2027 u104 104),(R Z7222 u108 108),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3321⟩,⟨⟨(R Z296 u86 86),Z5166,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1308,(R Z6276 u108 108),Z1308,Z1308⟩,⟨(R u106 Z2392 106),(R (R Z7613 u104 104) u108 108),(R u106 Z2392 106),(R u106 Z2392 106)⟩,Z3618⟩,⟨⟨Z579,(R (R Z5289 u20 20) u84 84),Z579,Z579⟩,⟨Z1471,(R Z6686 u108 108),Z1471,Z1471⟩,(R u63 Z2815 63),Z3881⟩,⟨⟨(R u79 Z752 79),Z5587,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6988,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3091,(R (R Z4782 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5027,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u88 Z1216 88),(R Z6106 u74 74),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2107 u42 42),(R (R Z7273 u104 104) u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3412⟩,⟨⟨(R u79 Z346 79),(R (R (R (R Z5207 u20 20) u84 84) u86 86) u126 126),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1343,(R Z6430 u108 108),Z1343,Z1343⟩,⟨(R u49 Z2516 49),(R Z7673 u108 108),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3719⟩,⟨⟨(R u15 Z622 15),(R Z5331 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1502,(R Z6737 u74 74),Z1502,Z1502⟩,(R u118 (R u88 Z2889 88) 118),(R (R Z4194 u20 20) u84 84)⟩,⟨⟨(R u79 Z787 79),Z5717,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1800,(R (R Z7048 u74 74) u108 108),Z1800,Z1800⟩,(R u127 Z3163 127),(R Z4849 u36 36)⟩⟩,⟨⟨⟨(R Z193 u84 84),(R (R Z5061 u20 20) u84 84),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1262,(R Z6168 u74 74),Z1262,Z1262⟩,⟨(R Z2214 u47 47),(R Z7363 u104 104),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3491⟩,⟨⟨Z406,(R (R Z5236 u20 20) u84 84),Z406,Z406⟩,⟨Z1392,(R Z6516 u108 108),Z1392,Z1392⟩,⟨(R u49 Z2598 49),(R (R Z7724 u108 108) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3767⟩,⟨⟨Z690,(R Z5371 u86 86),Z690,Z690⟩,⟨Z1518,(R Z6865 u104 104),Z1518,Z1518⟩,Z2965,Z4374⟩,⟨⟨Z882,(R Z5777 u36 36),Z882,Z882⟩,⟨Z1901,(R (R Z7113 u74 74) u108 108),Z1901,Z1901⟩,(R u63 (R Z3247 u47 47) 63),(R Z4875 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4892,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R (R Z5787 u36 36) u126 126),(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨Z1917,(R (R Z7121 u74 74) u104 104),Z1917,Z1917⟩,(R u127 Z3252 127)⟩,⟨⟨(R u1 Z213 1),(R (R Z5071 u20 20) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1274,Z6188,Z1274,Z1274⟩,⟨(R Z2238 u108 108),Z7422,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3500⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5246 u20 20) u84 84) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1398,(R Z6576 u104 104),Z1398,Z1398⟩,⟨(R u113 Z2635 113),(R Z7771 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3797⟩,⟨⟨Z706,(R (R Z5380 u36 36) u86 86),Z706,Z706⟩,⟨Z1532,(R (R Z6896 u74 74) u108 108),Z1532,Z1532⟩,(R Z2990 u42 42),Z4522⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4929 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1025,(R Z5868 u126 126),Z1025,Z1025⟩,⟨(R u118 (R u98 Z1967 98) 118),Z7173,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z268,(R Z5138 u36 36),Z268,Z268⟩,⟨Z1297,Z6246,Z1297,Z1297⟩,⟨(R u48 Z2350 48),Z7567,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3579⟩,⟨⟨(R u79 Z539 79),(R (R (R Z5271 u20 20) u36 36) u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1433,(R (R Z6644 u104 104) u116 116),Z1433,Z1433⟩,⟨(R u113 Z2738 113),(R (R Z7843 u108 108) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3861⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z5523,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1627 u24 24),Z6970,(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u127 Z3057 127),Z4762⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5010,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z6032 u74 74),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2034,(R Z7233 u108 108),Z2034,Z2034⟩,Z3335⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5194 u20 20) u84 84) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1323,Z6290,Z1323,Z1323⟩,⟨(R u48 Z2465 48),(R Z7631 u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3649⟩,⟨⟨Z590,(R (R Z5304 u20 20) u84 84),Z590,Z590⟩,⟨Z1482,(R Z6706 u116 116),Z1482,Z1482⟩,(R u127 Z2841 127),Z4006⟩,⟨⟨(R u15 Z759 15),(R Z5653 u36 36),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u106 (R u98 Z1756 98) 106),(R Z7016 u104 104),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,(R (R Z3118 u108 108) u116 116),(R Z4791 u86 86)⟩⟩,⟨⟨⟨Z174,(R Z5035 u126 126),Z174,Z174⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z6128 u74 74),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u106 Z2115 106),(R (R Z7284 u108 108) u116 116),(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3434⟩,⟨⟨(R Z376 u24 24),(R (R Z5222 u20 20) u84 84),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1370,Z6446,Z1370,Z1370⟩,⟨(R u113 Z2531 113),Z7684,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3735⟩,⟨⟨(R u79 Z648 79),(R Z5350 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1507,Z6753,Z1507,Z1507⟩,(R u49 Z2929 49),(R (R (R Z4214 u20 20) u36 36) u84 84)⟩,⟨⟨Z811,(R Z5752 u126 126),Z811,Z811⟩,⟨(R Z1815 u97 97),(R Z7067 u74 74),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z3184,(R Z4860 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4910,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z934,Z5793,Z934,Z934⟩,⟨(R Z1922 u97 97),(R (R Z7125 u74 74) u116 116),(R Z1922 u97 97),(R Z1922 u97 97)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z227 65),(R (R Z5078 u36 36) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1285,(R Z6208 u104 104),Z1285,Z1285⟩,⟨Z2252,(R Z7431 u116 116),Z2252,Z2252⟩,Z3524⟩,⟨⟨(R Z455 u74 74),(R (R Z5255 u20 20) u84 84),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1406,Z6588,Z1406,Z1406⟩,⟨(R Z2668 u36 36),(R Z7799 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3826⟩,⟨⟨Z713,(R Z5387 u86 86),Z713,Z713⟩,⟨(R (R Z1551 u86 86) u126 126),Z6906,(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,(R u106 Z3001 106),(R Z4566 u36 36)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4935 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1049,Z5964,Z1049,Z1049⟩,⟨Z1977,(R Z7195 u104 104),Z1977,Z1977⟩,(R u127 Z3297 127)⟩,⟨⟨Z277,(R Z5152 u36 36),Z277,Z277⟩,⟨Z1301,Z6260,Z1301,Z1301⟩,⟨Z2358,Z7577,Z2358,Z2358⟩,Z3594⟩,⟨⟨(R u79 Z550 79),(R (R (R (R Z5276 u20 20) u36 36) u84 84) u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1442 u84 84),Z6660,(R Z1442 u84 84),(R Z1442 u84 84)⟩,(R u118 Z2782 118),Z3868⟩,⟨⟨(R u79 Z745 79),(R Z5543 u36 36),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1631 u24 24),Z6978,(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z3068,(R (R Z4771 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5016 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1156 88),Z6068,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u48 Z2044 48),(R Z7241 u104 104),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3359⟩,⟨⟨(R u79 Z331 79),(R (R (R (R Z5198 u20 20) u36 36) u84 84) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1332,Z6316,Z1332,Z1332⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z7640 u116 116),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3680⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R (R Z5311 u20 20) u84 84) u126 126),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1494,Z6716,Z1494,Z1494⟩,(R u127 Z2850 127),(R (R Z4122 u20 20) u84 84)⟩,⟨⟨(R u15 Z764 15),(R (R Z5671 u36 36) u126 126),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1786 u36 36),(R Z7021 u104 104),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R (R Z3122 u108 108) u116 116),Z4818⟩⟩,⟨⟨⟨Z182,(R Z5046 u126 126),Z182,Z182⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z6148 u74 74),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u106 Z2168 106),Z7331,(R u106 Z2168 106),(R u106 Z2168 106)⟩,Z3456⟩,⟨⟨(R u88 Z382 88),(R (R Z5226 u20 20) u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1377,(R Z6474 u108 108),Z1377,Z1377⟩,⟨(R u113 Z2538 113),(R Z7712 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3759⟩,⟨⟨(R u79 Z659 79),(R Z5354 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1511,(R Z6786 u104 104),Z1511,Z1511⟩,(R u113 Z2946 113),(R (R Z4230 u20 20) u84 84)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5762 u36 36),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1871,(R Z7095 u74 74),Z1871,Z1871⟩,(R Z3199 u54 54),(R Z4866 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4921 u20 20) u84 84) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z941 u20 20),Z5805,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1928,(R (R (R Z7153 u74 74) u104 104) u108 108),Z1928,Z1928⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z238 65),Z5104,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1289,Z6218,Z1289,Z1289⟩,⟨(R Z2318 u47 47),(R Z7439 u108 108),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3538⟩,⟨⟨(R Z482 u42 42),(R (R Z5259 u20 20) u84 84),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R Z1420 u20 20),(R Z6610 u108 108),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R (R Z2672 u20 20) u36 36),(R (R Z7820 u104 104) u116 116),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3832⟩,⟨⟨(R Z720 u74 74),(R Z5394 u86 86),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6914 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u63 Z3024 63),Z4737⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4941 u86 86),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1070 u86 86),Z5996,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2016,Z7215,Z2016,Z2016⟩,Z3318⟩,⟨⟨Z288,Z5160,Z288,Z288⟩,⟨Z1305,Z6270,Z1305,Z1305⟩,⟨(R u106 Z2379 106),Z7587,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3614⟩,⟨⟨(R u79 Z557 79),(R (R Z5282 u20 20) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,(R Z6676 u108 108),Z1447,Z1447⟩,(R (R u118 (R (R Z2805 u86 86) u114 114) 118) u126 126),Z3878⟩,⟨⟨(R u79 Z749 79),Z5554,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u88 Z1649 88),Z6984,(R u88 Z1649 88),(R u88 Z1649 88)⟩,Z3085,(R (R Z4776 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5021,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1165 88),Z6088,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2053 u36 36),Z7247,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3395⟩,⟨⟨(R u79 Z341 79),(R (R (R Z5203 u20 20) u84 84) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1339 u74 74),Z6404,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R u49 Z2511 49),(R (R Z7668 u104 104) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3703⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z5328 u86 86),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1499,(R Z6726 u108 108),Z1499,Z1499⟩,Z2876,Z4170⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5711 u36 36),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1797,(R Z7041 u74 74),Z1797,Z1797⟩,(R u63 Z3128 63),Z4829⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z5057 u20 20) u84 84) u86 86),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1239,(R Z6156 u74 74),Z1239,Z1239⟩,⟨Z2189,(R Z7348 u108 108),Z2189,Z2189⟩,Z3465⟩,⟨⟨(R u88 Z393 88),(R (R Z5232 u20 20) u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1388,Z6492,Z1388,Z1388⟩,⟨(R u49 Z2550 49),(R Z7717 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3763⟩,⟨⟨Z676,(R Z5364 u86 86),Z676,Z676⟩,⟨Z1515,(R Z6824 u108 108),Z1515,Z1515⟩,(R u113 Z2955 113),(R (R (R Z4250 u20 20) u84 84) u126 126)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5767 u36 36) u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1896,(R Z7106 u74 74),Z1896,Z1896⟩,(R u63 Z3237 63),Z4871⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z4925 u20 20) u84 84),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z965 u84 84),Z5826,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u118 (R u98 Z1956 98) 118),(R (R Z7163 u74 74) u108 108),(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,(R u63 Z3268 63)⟩,⟨⟨Z261,Z5125,Z261,Z261⟩,⟨Z1293,Z6234,Z1293,Z1293⟩,⟨Z2344,(R (R Z7469 u104 104) u108 108),Z2344,Z2344⟩,Z3561⟩,⟨⟨Z512,(R (R Z5266 u20 20) u84 84),Z512,Z512⟩,⟨Z1426,(R Z6632 u104 104),Z1426,Z1426⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R Z7827 u104 104) u116 116),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3849⟩,⟨⟨(R u15 Z726 15),Z5418,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6939 u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z3049 127),Z4745⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4950 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1081,(R Z6012 u108 108),Z1081,Z1081⟩,⟨(R Z2028 u104 104),Z7223,(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3324⟩,⟨⟨(R Z297 u86 86),Z5167,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1315,Z6278,Z1315,Z1315⟩,⟨(R (R Z2398 u112 112) u126 126),(R Z7617 u104 104),(R (R Z2398 u112 112) u126 126),(R (R Z2398 u112 112) u126 126)⟩,Z3619⟩,⟨⟨Z580,(R (R Z5290 u20 20) u84 84),Z580,Z580⟩,⟨Z1478,(R Z6688 u108 108),Z1478,Z1478⟩,(R u63 Z2826 63),Z3883⟩,⟨⟨(R u79 Z753 79),(R Z5597 u126 126),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6989 u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3094,(R (R (R Z4783 u20 20) u84 84) u126 126)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z5028 u126 126),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u88 Z1217 88),(R Z6108 u74 74),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2108 u42 42),(R Z7274 u104 104),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3415⟩,⟨⟨Z349,(R (R Z5208 u20 20) u84 84),Z349,Z349⟩,⟨Z1364,(R Z6432 u108 108),Z1364,Z1364⟩,⟨(R u49 Z2517 49),(R Z7678 u108 108),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3722⟩,⟨⟨(R u15 Z634 15),(R Z5334 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1503,(R (R Z6741 u74 74) u104 104),Z1503,Z1503⟩,(R u118 (R u88 Z2900 88) 118),(R (R Z4198 u20 20) u84 84)⟩,⟨⟨(R u79 Z789 79),(R Z5724 u126 126),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1808,(R Z7049 u74 74),Z1808,Z1808⟩,(R u127 Z3164 127),Z4850⟩⟩,⟨⟨⟨Z194,(R (R Z5062 u20 20) u84 84),Z194,Z194⟩,⟨Z1264,Z6170,Z1264,Z1264⟩,⟨Z2229,(R (R Z7378 u104 104) u108 108),Z2229,Z2229⟩,Z3493⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5237 u20 20) u36 36) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1393,Z6518,Z1393,Z1393⟩,⟨(R u49 Z2610 49),(R Z7726 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3773⟩,⟨⟨Z691,(R (R Z5372 u86 86) u126 126),Z691,Z691⟩,⟨Z1519,(R Z6884 u74 74),Z1519,Z1519⟩,Z2978,Z4470⟩,⟨⟨(R Z885 u20 20),(R (R Z5778 u36 36) u126 126),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1905,(R Z7114 u74 74),Z1905,Z1905⟩,(R u127 Z3248 127),Z4877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4897 u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z914 u84 84) u114 114),(R (R Z5788 u36 36) u126 126),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨(R Z1918 u97 97),(R Z7122 u74 74),(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5072 u20 20) u84 84) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1280,Z6190,Z1280,Z1280⟩,⟨(R Z2240 u108 108),Z7423,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3505⟩,⟨⟨(R u65 Z449 65),(R (R Z5247 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1400,Z6580,Z1400,Z1400⟩,⟨(R u113 Z2636 113),(R Z7782 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3799⟩,⟨⟨Z707,(R (R (R Z5381 u36 36) u86 86) u126 126),Z707,Z707⟩,⟨Z1538,(R Z6897 u74 74),Z1538,Z1538⟩,(R Z2991 u42 42),Z4534⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4931 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1026,(R Z5872 u126 126),Z1026,Z1026⟩,⟨(R u98 Z1968 98),Z7177,(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R u63 Z3273 63)⟩,⟨⟨Z269,(R Z5147 u126 126),Z269,Z269⟩,⟨Z1298,Z6248,Z1298,Z1298⟩,⟨(R u48 Z2351 48),(R Z7571 u104 104),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3582⟩,⟨⟨(R u79 Z543 79),(R (R (R Z5272 u20 20) u36 36) u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1436,(R Z6652 u104 104),Z1436,Z1436⟩,⟨(R u113 Z2739 113),(R Z7845 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3863⟩,⟨⟨(R u79 Z742 79),(R Z5531 u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1628 u24 24),Z6971,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u127 Z3061 127),(R Z4767 u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5011 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1129,Z6038,Z1129,Z1129⟩,⟨(R u48 Z2038 48),Z7234,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3351⟩,⟨⟨(R u15 Z309 15),(R (R (R Z5195 u20 20) u84 84) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1325,Z6292,Z1325,Z1325⟩,⟨(R u48 Z2471 48),(R Z7636 u104 104),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3651⟩,⟨⟨Z599,(R (R Z5305 u20 20) u84 84),Z599,Z599⟩,⟨Z1483,(R Z6708 u116 116),Z1483,Z1483⟩,(R u127 Z2846 127),(R (R Z4054 u20 20) u84 84)⟩,⟨⟨(R u15 Z760 15),Z5654,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u114 114),(R (R Z7017 u104 104) u108 108),(R (R u98 (R Z1761 u97 97) 98) u114 114),(R (R u98 (R Z1761 u97 97) 98) u114 114)⟩,(R Z3119 u116 116),(R (R Z4798 u86 86) u126 126)⟩⟩,⟨⟨⟨Z176,Z5042,Z176,Z176⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z6136 u74 74),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2116 106),(R Z7286 u108 108),(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3437⟩,⟨⟨(R Z377 u24 24),(R (R Z5223 u20 20) u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1371,Z6448,Z1371,Z1371⟩,⟨(R u113 Z2533 113),(R Z7698 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3739⟩,⟨⟨(R u79 Z656 79),(R (R Z5351 u86 86) u126 126),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1508,(R Z6757 u104 104),Z1508,Z1508⟩,(R u49 Z2932 49),(R (R (R Z4215 u20 20) u36 36) u84 84)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5753 u36 36),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1817 u97 97),(R Z7070 u74 74),(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z3190,(R Z4862 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4916,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,Z5794,Z935,Z935⟩,⟨(R Z1923 u97 97),(R Z7127 u74 74),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z232 65),(R Z5083 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1286,Z6212,Z1286,Z1286⟩,⟨(R u48 Z2261 48),Z7433,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3525⟩,⟨⟨Z471,(R (R Z5256 u20 20) u84 84),Z471,Z471⟩,⟨Z1407,(R Z6592 u116 116),Z1407,Z1407⟩,⟨(R Z2669 u20 20),(R (R Z7800 u104 104) u116 116),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3829⟩,⟨⟨Z717,(R Z5388 u86 86),Z717,Z717⟩,⟨(R (R Z1552 u86 86) u126 126),(R Z6910 u104 104),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,(R u106 Z3007 106),(R Z4582 u36 36)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4936 u20 20) u84 84) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1063,Z5966,Z1063,Z1063⟩,⟨Z1978,(R Z7197 u108 108),Z1978,Z1978⟩,(R u127 Z3299 127)⟩,⟨⟨Z282,(R Z5155 u36 36),Z282,Z282⟩,⟨Z1302,Z6264,Z1302,Z1302⟩,⟨(R u48 Z2362 48),(R Z7581 u104 104),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3595⟩,⟨⟨(R u79 Z551 79),(R (R Z5277 u20 20) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1444 u84 84),(R Z6664 u116 116),(R Z1444 u84 84),(R Z1444 u84 84)⟩,(R (R u118 (R (R Z2801 u86 86) u114 114) 118) u126 126),Z3873⟩,⟨⟨(R u79 Z746 79),(R Z5548 u36 36),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u88 Z1643 88),(R Z6979 u116 116),(R u88 Z1643 88),(R u88 Z1643 88)⟩,Z3071,(R (R Z4773 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5018 u36 36),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1158 88),(R Z6076 u104 104),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u48 Z2045 48),(R Z7243 u108 108),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3372⟩,⟨⟨(R u79 Z334 79),(R (R (R Z5199 u20 20) u84 84) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1335 u74 74),(R Z6330 u108 108),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R u48 (R Z2478 u47 47) 48),Z7642,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,Z3682⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R (R Z5312 u20 20) u84 84) u126 126),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1495,Z6719,Z1495,Z1495⟩,(R u127 Z2852 127),Z4142⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z5679 u126 126),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R Z1788 u36 36),(R Z7027 u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z3123 u108 108) u116 116),Z4820⟩⟩,⟨⟨⟨Z185,Z5049,Z185,Z185⟩,⟨Z1235,(R (R Z6150 u74 74) u108 108),Z1235,Z1235⟩,⟨(R u106 (R u98 Z2170 98) 106),Z7332,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,Z3458⟩,⟨⟨(R u88 Z385 88),(R (R Z5227 u20 20) u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1381,(R Z6476 u108 108),Z1381,Z1381⟩,⟨(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R Z7713 u104 104) u108 108),(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R u113 (R Z2540 u97 97) 113) u114 114)⟩,Z3760⟩,⟨⟨(R u79 Z660 79),(R Z5355 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1512,Z6817,Z1512,Z1512⟩,(R u113 Z2947 113),(R (R Z4234 u20 20) u84 84)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5763 u36 36),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1873,(R Z7096 u74 74),Z1873,Z1873⟩,Z3200,(R (R Z4867 u36 36) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4922 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z960,Z5809,Z960,Z960⟩,⟨Z1933,(R (R Z7154 u74 74) u104 104),Z1933,Z1933⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z239 65),(R Z5105 u36 36),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1290,Z6220,Z1290,Z1290⟩,⟨(R Z2319 u47 47),Z7440,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3540⟩,⟨⟨(R Z483 u42 42),(R (R Z5260 u20 20) u84 84),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1421,(R Z6612 u108 108),Z1421,Z1421⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z7823 u104 104) u108 108),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3842⟩,⟨⟨Z721,(R (R Z5396 u86 86) u126 126),Z721,Z721⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6917,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u63 Z3025 63),Z4740⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4942 u36 36) u86 86),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1071 u86 86),Z6000,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2024 u104 104),Z7216,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3319⟩,⟨⟨Z291,Z5163,Z291,Z291⟩,⟨Z1306,Z6272,Z1306,Z1306⟩,⟨(R u106 Z2381 106),Z7604,(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3615⟩,⟨⟨Z562,(R (R Z5283 u20 20) u84 84),Z562,Z562⟩,⟨Z1452,(R (R Z6678 u108 108) u116 116),Z1452,Z1452⟩,Z2806,Z3879⟩,⟨⟨(R u79 Z750 79),(R Z5558 u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1655,(R Z6985 u104 104),Z1655,Z1655⟩,Z3086,(R (R Z4778 u20 20) u84 84)⟩⟩,⟨⟨⟨Z139,Z5023,Z139,Z139⟩,⟨Z1171,(R Z6092 u116 116),Z1171,Z1171⟩,⟨Z2083,(R Z7265 u104 104),Z2083,Z2083⟩,Z3397⟩,⟨⟨(R u79 Z343 79),(R (R (R Z5205 u20 20) u84 84) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1340 u74 74),Z6416,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u49 Z2514 49),(R (R Z7670 u104 104) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3706⟩,⟨⟨Z618,(R Z5329 u86 86),Z618,Z618⟩,⟨Z1500,(R Z6731 u74 74),Z1500,Z1500⟩,(R (R Z2881 u24 24) u54 54),Z4178⟩,⟨⟨(R u79 Z785 79),(R Z5715 u36 36),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1798,(R Z7042 u74 74),Z1798,Z1798⟩,(R u63 Z3140 63),Z4838⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z5059 u20 20) u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1259,(R (R Z6160 u74 74) u116 116),Z1259,Z1259⟩,⟨Z2191,Z7349,Z2191,Z2191⟩,Z3488⟩,⟨⟨(R u88 Z396 88),(R (R Z5233 u20 20) u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1389,Z6500,Z1389,Z1389⟩,⟨Z2594,Z7719,Z2594,Z2594⟩,Z3764⟩,⟨⟨Z688,(R Z5365 u86 86),Z688,Z688⟩,⟨Z1516,(R Z6834 u108 108),Z1516,Z1516⟩,(R u113 Z2956 113),(R Z4270 u86 86)⟩,⟨⟨Z864,(R Z5774 u36 36),Z864,Z864⟩,⟨Z1899,(R Z7107 u74 74),Z1899,Z1899⟩,(R u63 Z3238 63),Z4873⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4926 u20 20) u84 84),Z35,Z35⟩,⟨(R Z966 u84 84),Z5855,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u98 Z1957 98),(R (R Z7166 u74 74) u108 108),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u63 Z3269 63)⟩,⟨⟨Z262,Z5127,Z262,Z262⟩,⟨Z1294,Z6236,Z1294,Z1294⟩,⟨Z2345,(R Z7470 u104 104),Z2345,Z2345⟩,Z3572⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5267 u20 20) u84 84) u126 126),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1427,(R (R Z6634 u104 104) u108 108),Z1427,Z1427⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z7829 u104 104),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3854⟩,⟨⟨(R u15 Z728 15),Z5443,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6941 u108 108),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z3050 127),Z4749⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4973,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1082,Z6016,Z1082,Z1082⟩,⟨Z2029,Z7226,Z2029,Z2029⟩,Z3325⟩,⟨⟨(R Z298 u86 86),Z5178,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1316,Z6280,Z1316,Z1316⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7623 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3620⟩,⟨⟨Z581,(R (R Z5300 u20 20) u84 84),Z581,Z581⟩,⟨Z1479,(R Z6690 u116 116),Z1479,Z1479⟩,(R u127 Z2834 127),(R (R Z3907 u20 20) u84 84)⟩,⟨⟨(R u79 Z754 79),(R Z5607 u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u106 (R u98 Z1749 98) 106),Z6991,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,Z3096,(R Z4788 u86 86)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z5030,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u88 Z1218 88),(R Z6112 u74 74),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2110 106),(R (R Z7275 u104 104) u116 116),(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z3417⟩,⟨⟨Z353,(R (R Z5211 u20 20) u84 84),Z353,Z353⟩,⟨Z1366,Z6434,Z1366,Z1366⟩,⟨(R u49 Z2518 49),(R (R Z7679 u108 108) u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3724⟩,⟨⟨(R u79 Z645 79),(R (R Z5339 u86 86) u126 126),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1504,(R Z6747 u74 74),Z1504,Z1504⟩,Z2912,(R (R Z4202 u20 20) u84 84)⟩,⟨⟨(R u79 Z790 79),(R Z5731 u126 126),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1812 u97 97),(R Z7052 u74 74),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u127 Z3165 127),Z4851⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5063 u20 20) u36 36) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1265,Z6172,Z1265,Z1265⟩,⟨Z2235,(R Z7379 u104 104),Z2235,Z2235⟩,Z3495⟩,⟨⟨(R u1 Z415 1),(R (R Z5238 u20 20) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1394,Z6520,Z1394,Z1394⟩,⟨(R u113 Z2632 113),(R Z7727 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3774⟩,⟨⟨Z694,(R (R Z5374 u36 36) u86 86),Z694,Z694⟩,⟨Z1520,(R Z6889 u74 74),Z1520,Z1520⟩,Z2980,Z4482⟩,⟨⟨(R Z887 u20 20),(R Z5781 u36 36),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1906,(R Z7117 u74 74),Z1906,Z1906⟩,(R u127 Z3249 127),Z4880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25106 ok25106)
