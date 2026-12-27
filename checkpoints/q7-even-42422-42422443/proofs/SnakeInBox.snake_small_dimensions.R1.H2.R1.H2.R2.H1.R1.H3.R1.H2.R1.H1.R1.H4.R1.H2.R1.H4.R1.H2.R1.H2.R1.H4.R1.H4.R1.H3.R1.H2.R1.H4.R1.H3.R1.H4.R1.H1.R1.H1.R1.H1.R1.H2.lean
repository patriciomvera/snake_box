import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s22757 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123156241842216) (lf 57349) (lf 57349)) (node (lf 1368227) (lf 1008919578309034062) (lf 1368227) (lf 1368227)) (node (lf 65426781003847) (lf 12818546748) (lf 65426781003847) (lf 65426781003847)) (node (lf 70926889558109) (lf 9002956961756329164850) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 83572548509830) (lf 1117024659922944112) (lf 83572548509830) (lf 83572548509830)) (node (lf 102816485367955) (lf 138554572243056) (lf 102816485367955) (lf 102816485367955)) (node (lf 106994141370981130044981282) (lf 8559955857719852957704) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293449)) (node (node (lf 1243008891927830532) (lf 105563317338136) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1116998273120764056) (lf 14965571596) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 7181262891) (lf 101159096745996) (lf 7181262891) (lf 7181262891)) (lf 3227973)) (node (node (lf 33537051025421) (lf 8265105201110486532124) (lf 33537051025421) (lf 33537051025421)) (node (lf 12027736546106338197510) (lf 14966030372) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712114419) (lf 1098969576328445988) (lf 16712114419) (lf 16712114419)) (lf 3375481))) (node (node (node (lf 1335443) (lf 1008906383028650038) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 8855301948771138011194) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 2039961) (lf 1044942878508122180) (lf 2039961) (lf 2039961)) (node (lf 2105595) (lf 107758314094652) (lf 2105595) (lf 2105595))) (node (node (lf 1206980094170578948) (lf 837748699420753936) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 134152566751380) (lf 122604673818632) (lf 134152566751380) (lf 134152566751380)) (node (lf 7047258149) (lf 9002758780282980319240) (lf 7047258149) (lf 7047258149)) (lf 3359007)) (node (node (lf 3691192343) (lf 8265123213309972791320) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311931) (lf 115461539381260) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980418765) (lf 747678904554389524) (lf 16980418765) (lf 16980418765)) (lf 3178833)) (node (node (lf 10537353364) (lf 864793387331960872) (lf 10537353364) (lf 10537353364)) (node (lf 113813212455051) (lf 945860936248999974) (lf 113813212455051) (lf 113813212455051)) (node (lf 7986667575) (lf 134148203708452) (lf 7986667575) (lf 7986667575)) (lf 3506559))) (node (node (node (lf 107762072748165) (lf 981890282822516800) (lf 107762072748165) (lf 107762072748165)) (node (lf 10920940896786378424328) (lf 136352327729216) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1126021967331868826) (lf 111057050501194) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 2105473)) (node (node (lf 1187857) (lf 131951059927056) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 105012487553032) (lf 135801968418983) (lf 135801968418983)) (node (lf 16040927463) (lf 7453376393276635529224) (lf 16040927463) (lf 16040927463)) (lf 3244331)) (node (node (lf 84626873552489231146975240) (lf 12080873500) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1581121) (lf 1004400583371014164) (lf 1581121) (lf 1581121)) (node (lf 7584211049) (lf 1098959680723828756) (lf 7584211049) (lf 7584211049)) (lf 3391835)) (node (node (lf 1237135) (lf 136353133035560) (lf 1237135) (lf 1237135)) (node (lf 1071978770998051014) (lf 127558314950698) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13872528070710259417144) (lf 828753594928267302) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 1008895936393117712))) (node (node (node (lf 13355901063) (lf 123158993854560) (lf 13355901063) (lf 13355901063)) (node (lf 1581231) (lf 123159127523406) (lf 1581231) (lf 1581231)) (node (lf 1827031) (lf 1099005867393450088) (lf 1827031) (lf 1827031)) (lf 17249018049)) (node (node (lf 10134659219) (lf 837753097467265048) (lf 10134659219) (lf 10134659219)) (node (lf 66524279021593) (lf 1004413776705437704) (lf 66524279021593) (lf 66524279021593)) (node (lf 13282196226605860044900) (lf 4026826764) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3522871)) (node (node (lf 6107144219) (lf 113260167282716) (lf 6107144219) (lf 6107144219)) (node (lf 1663171) (lf 1098959680724262932) (lf 1663171) (lf 1663171)) (node (lf 16846332147) (lf 9002893894868871446548) (lf 16846332147) (lf 16846332147)) (lf 3195235)) (node (node (lf 10805813401) (lf 1135009372759359546) (lf 10805813401) (lf 10805813401)) (node (lf 12470512453668770955282) (lf 1004410481391730744) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8389615675) (lf 97860561813546) (lf 8389615675) (lf 8389615675)) (lf 112161126055964)))) (node (node (node (node (lf 90119) (lf 11678277678) (lf 90119) (lf 90119)) (node (lf 10773348921001831055364) (lf 9150449851752004452406) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12617996332616565440534) (lf 134148203995196) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 114852675792889672658288700) (lf 891813885987225656) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 2885787659) (lf 684626310882066448) (lf 2885787659) (lf 2885787659)) (node (lf 8929061901273753084066) (lf 1080977173957705806) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1876131) (lf 828737101985251336) (lf 1876131) (lf 1876131)) (lf 3260685)) (node (node (lf 12147925139) (lf 9298023787849274884120) (lf 12147925139) (lf 12147925139)) (node (lf 33539064422427) (lf 122607492284428) (lf 33539064422427) (lf 33539064422427)) (node (lf 16040943819) (lf 107756703416332) (lf 16040943819) (lf 16040943819)) (lf 3162439)) (node (node (lf 33537319477261) (lf 864786790262095912) (lf 33537319477261) (lf 33537319477261)) (node (lf 127007486173319) (lf 134148203995172) (lf 127007486173319) (lf 127007486173319)) (node (lf 16443662517) (lf 97860561813540) (lf 16443662517) (lf 16443662517)) (lf 3539321))) (node (node (node (lf 1409359877) (lf 864793393975787578) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 138550948364346) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51133398278219) (lf 1099000917779185732) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105535) (lf 115454895603772) (lf 2105535) (lf 2105535))) (node (node (lf 5301739535) (lf 95667175669776) (lf 5301739535) (lf 5301739535)) (node (lf 31339772796951) (lf 12818571324) (lf 31339772796951) (lf 31339772796951)) (node (lf 1908965) (lf 8560090965708674318344) (lf 1908965) (lf 1908965)) (lf 3178789)) (node (node (lf 5838921751) (lf 9298167903037351002136) (lf 5838921751) (lf 5838921751)) (node (lf 1423205656265465914) (lf 12818546700) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1135039063198040268) (lf 81370034765844) (lf 1135039063198040268) (lf 1135039063198040268)) (lf 3342673)) (node (node (lf 221199) (lf 12885426216) (lf 221199) (lf 221199)) (node (lf 8634058124478226456770) (lf 1044957720237375526) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880279) (lf 127550328897572) (lf 16577880279) (lf 16577880279)) (lf 13691543619))) (node (node (node (lf 4764803079) (lf 1135012670153392192) (lf 4764803079) (lf 4764803079)) (node (lf 10994736874783047434250) (lf 1135019269169315904) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53332555816989) (lf 1098989367538212938) (lf 53332555816989) (lf 53332555816989)) (lf 8658067521)) (node (node (lf 9731956873) (lf 1008918476381487120) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651826838) (lf 860285394489851912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16040911047) (lf 1044909887320719368) (lf 16040911047) (lf 16040911047)) (lf 3457327)) (node (node (lf 10330428900450345598984) (lf 1080962877085319196) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 96718788228421268288241696) (lf 882810540257738772) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175194345) (lf 7231952420594004721684) (lf 16175194345) (lf 16175194345)) (lf 3539291)) (node (node (lf 8191210140627507527822) (lf 105564793733166) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8781650092016033906830) (lf 122607492366386) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17249018101) (lf 9002839861568947552294) (lf 17249018101) (lf 17249018101)) (lf 89620398538776))) (node (node (node (lf 13745036271623) (lf 1008919577168183374) (lf 13745036271623) (lf 13745036271623)) (node (lf 1974465) (lf 119861129461846) (lf 1974465) (lf 1974465)) (node (lf 6510321697) (lf 828737101985054728) (lf 6510321697) (lf 6510321697)) (lf 3162371)) (node (node (lf 12013723795) (lf 1116976278524985368) (lf 12013723795) (lf 12013723795)) (node (lf 136901614297269) (lf 105012488011784) (lf 136901614297269) (lf 136901614297269)) (node (lf 136905372803301) (lf 127550328438796) (lf 136905372803301) (lf 136905372803301)) (lf 3522875)) (node (node (lf 12550643867) (lf 136349911810076) (lf 12550643867) (lf 12550643867)) (node (lf 178125514752004) (lf 12818137124) (lf 178125514752004) (lf 178125514752004)) (node (lf 16846315731) (lf 945837291782946836) (lf 16846315731) (lf 16846315731)) (lf 3211625)) (node (node (lf 10805780625) (lf 1135012671294242880) (lf 10805780625) (lf 10805780625)) (node (lf 16309182611) (lf 122607895281720) (lf 16309182611) (lf 16309182611)) (node (lf 16980599019) (lf 107756703416362) (lf 16980599019) (lf 16980599019)) (lf 1080953531236483100)))) (node (node (node (node (lf 1106053) (lf 13691682979) (lf 1106053) (lf 1106053)) (node (lf 30239724216359) (lf 123157516910646) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430036119) (lf 909834889686761540) (lf 14430036119) (lf 14430036119)) (node (lf 16980599029) (lf 1098979471933276216) (lf 16980599029) (lf 16980599029))) (node (node (lf 5033517067) (lf 810733704497561616) (lf 5033517067) (lf 5033517067)) (node (lf 101716973740181) (lf 1080983771027472474) (lf 101716973740181) (lf 101716973740181)) (node (lf 1892515) (lf 1044909887320260616) (lf 1892515) (lf 1892515)) (lf 3277077)) (node (node (lf 10268876933) (lf 119856968712216) (lf 10268876933) (lf 10268876933)) (node (lf 94905178124558541550665754) (lf 6375833612) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980467917) (lf 107758314094604) (lf 16980467917) (lf 16980467917)) (lf 3293511)) (node (node (lf 51131384569877) (lf 105565196386344) (lf 51131384569877) (lf 51131384569877)) (node (lf 1035945575395639430) (lf 801731999512805414) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16712114357) (lf 101161244229668) (lf 16712114357) (lf 16712114357)) (lf 3391869))) (node (node (node (lf 2483134469) (lf 981886984287633466) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174537) (lf 9298239979323086733370) (lf 31338833174537) (lf 31338833174537)) (node (lf 104576584825608357357961242) (lf 1004418178912763974) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056383) (lf 1044942872669552708) (lf 2056383) (lf 2056383))) (node (node (lf 5301985295) (lf 7084369458605781860368) (lf 5301985295) (lf 5301985295)) (node (lf 65424633258007) (lf 122609103093823) (lf 65424633258007) (lf 65424633258007)) (node (lf 1876165) (lf 828737104401334280) (lf 1876165) (lf 1876165)) (lf 3309861)) (node (node (lf 12282159251) (lf 864776894657396764) (lf 12282159251) (lf 12282159251)) (node (lf 532543) (lf 127558314950668) (lf 532543) (lf 532543)) (node (lf 7449731119) (lf 747678906030800916) (lf 7449731119) (lf 7449731119)) (lf 3293523)) (node (node (lf 1319063) (lf 1671208) (lf 1319063) (lf 1319063)) (node (lf 13758980293) (lf 14965768234) (lf 13758980293) (lf 13758980293)) (node (lf 16577650871) (lf 909818389160345638) (lf 16577650871) (lf 16577650871)) (lf 98966986424336))) (node (node (node (lf 4765048839) (lf 13825761358) (lf 4765048839) (lf 4765048839)) (node (lf 61026049810471) (lf 14362968150) (lf 61026049810471) (lf 61026049810471)) (node (lf 1567305453124927516) (lf 1044957723190165586) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 8657969249)) (node (node (lf 1543675923) (lf 7084252369413516525592) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558553) (lf 74773166522376) (lf 35737953558553) (lf 35737953558553)) (node (lf 15503777959) (lf 828743699054886924) (lf 15503777959) (lf 15503777959)) (lf 3195187)) (node (node (lf 10268876937) (lf 8264979100320919928860) (lf 10268876937) (lf 10268876937)) (node (lf 17248559289) (lf 909808494965243924) (lf 17248559289) (lf 17248559289)) (node (lf 1990771) (lf 9002839851673342902292) (lf 1990771) (lf 1990771)) (lf 3318163)) (node (node (lf 4362346525) (lf 138550143057966) (lf 4362346525) (lf 4362346525)) (node (lf 7584096273) (lf 1004413779524010034) (lf 7584096273) (lf 7584096273)) (node (lf 17249018089) (lf 91265639612454) (lf 17249018089) (lf 17249018089)) (lf 1008895936929988632))) (node (node (node (lf 9740061028098951421958) (lf 1080981569252753494) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 32439284424723) (lf 123159932829786) (lf 32439284424723) (lf 32439284424723)) (node (lf 876645) (lf 1044909887320064008) (lf 876645) (lf 876645)) (lf 3285391)) (node (node (lf 14161436819) (lf 112162266873880) (lf 14161436819) (lf 14161436819)) (node (lf 106115288703129) (lf 1044957718224109576) (lf 106115288703129) (lf 106115288703129)) (node (lf 136355080093924) (lf 91263491948556) (lf 136355080093924) (lf 136355080093924)) (lf 3408193)) (node (node (lf 12550627467) (lf 981896879422521372) (lf 12550627467) (lf 12550627467)) (node (lf 15369609413) (lf 122607894986788) (lf 15369609413) (lf 15369609413)) (node (lf 2007157) (lf 91262283989028) (lf 2007157) (lf 2007157)) (lf 3457393)) (node (node (lf 15100813457) (lf 14631207002) (lf 15100813457) (lf 15100813457)) (node (lf 1728661) (lf 107764957872188) (lf 1728661) (lf 1728661)) (node (lf 16846315707) (lf 828760194145517618) (lf 16846315707) (lf 16846315707)) (lf 102265520603176)))) (node (node (node (node (lf 1138823) (lf 138550546030716) (lf 1138823) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 1117004869988712502) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1761433) (lf 1004418178778546244) (lf 1761433) (lf 1761433)) (node (lf 1056887) (lf 891813887463702584) (lf 1056887) (lf 1056887))) (node (node (lf 9887580933094851559428) (lf 7600761199080276983824) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 101167217918100) (lf 1135043459230433400) (lf 101167217918100) (lf 101167217918100)) (node (lf 1597603) (lf 747672308961034248) (lf 1597603) (lf 1597603)) (lf 3424537)) (node (node (lf 12147990677) (lf 138548666662936) (lf 12147990677) (lf 12147990677)) (node (lf 137451705688242) (lf 108858027065356) (lf 137451705688242) (lf 137451705688242)) (node (lf 1974501) (lf 1044950569250865164) (lf 1974501) (lf 1974501)) (lf 3244363)) (node (node (lf 87971467575444) (lf 864791188308672552) (lf 87971467575444) (lf 87971467575444)) (node (lf 12175256455500754599946) (lf 882810541465698342) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023543) (lf 108856349261860) (lf 2023543) (lf 2023543)) (lf 3359103))) (node (node (node (lf 4630814725) (lf 1135009371618508858) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999397) (lf 117660629778496) (lf 57728185999397) (lf 57728185999397)) (node (lf 120410684874907) (lf 1098987168514957382) (lf 120410684874907) (lf 120410684874907)) (node (lf 1958111) (lf 1098993765584699474) (lf 1958111) (lf 1958111))) (node (node (lf 13892722831) (lf 13691387920) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957927) (lf 105012487356424) (lf 101717107957927) (lf 101717107957927)) (node (lf 7047274567) (lf 74772965195784) (lf 7047274567) (lf 7047274567)) (lf 3309863)) (node (node (lf 1253401) (lf 95667980976156) (lf 1253401) (lf 1253401)) (node (lf 1581247) (lf 105013292859412) (lf 1581247) (lf 1581247)) (node (lf 16040911055) (lf 9002758786880050085908) (lf 16040911055) (lf 16040911055)) (lf 3424599)) (node (node (lf 1269911) (lf 16107044904) (lf 1269911) (lf 1269911)) (node (lf 61028197556295) (lf 115461539381290) (lf 61028197556295) (lf 61028197556295)) (node (lf 70926621122665) (lf 801731997163995174) (lf 70926621122665) (lf 70926621122665)) (lf 10939924496))) (node (node (node (lf 13355786375) (lf 16107044931) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594819598) (lf 16644669560) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 778327) (lf 127558314950748) (lf 778327) (lf 778327)) (lf 17249050849)) (node (node (lf 5570224147) (lf 9150287705672744402968) (lf 5570224147) (lf 5570224147)) (node (lf 66524279136281) (lf 1004410478170505224) (lf 66524279136281) (lf 66524279136281)) (node (lf 66527500754985) (lf 1044916484389896204) (lf 66527500754985) (lf 66527500754985)) (lf 3359031)) (node (node (lf 12416393353) (lf 918839887569354780) (lf 12416393353) (lf 12416393353)) (node (lf 614467) (lf 81370034987028) (lf 614467) (lf 614467)) (node (lf 7986896947) (lf 1044916484390223892) (lf 7986896947) (lf 7986896947)) (lf 3490145)) (node (node (lf 6509830169) (lf 12215287862) (lf 6509830169) (lf 6509830169)) (node (lf 63228026216531) (lf 1099000916571226162) (lf 63228026216531) (lf 63228026216531)) (node (lf 2056315) (lf 8560172046994641551398) (lf 2056315) (lf 2056315)) (lf 819744752848519196))) (node (node (node (lf 684626317392527492) (lf 1135026963804553306) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11289920815357025861650) (lf 131956428636256) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 843843) (lf 666607515668217864) (lf 843843) (lf 843843)) (lf 3350935)) (node (node (lf 10182728842672787832836) (lf 918834389742698520) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 864792845495992472) (lf 105013292728332) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 7449960523) (lf 1044926379994693644) (lf 7449960523) (lf 7449960523)) (lf 3522881)) (node (node (lf 1286173) (lf 1135019266753396764) (lf 1286173) (lf 1286173)) (node (lf 56630687948871) (lf 122608700391460) (lf 56630687948871) (lf 56630687948871)) (node (lf 1675405039932162148) (lf 909818389160312868) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 3277173)) (node (node (lf 303139) (lf 16912908412) (lf 303139) (lf 303139)) (node (lf 2007189) (lf 122608834625596) (lf 2007189) (lf 2007189)) (node (lf 9298289549712696230074) (lf 7748515314347014651954) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 113260637044776))))) (node (node (node (node (node (lf 90117) (lf 131952334995496) (lf 90117) (lf 90117)) (node (lf 1466531) (lf 1008926175378800730) (lf 1466531) (lf 1466531)) (node (lf 47834326425623) (lf 14966030396) (lf 47834326425623) (lf 47834326425623)) (node (lf 70926889558077) (lf 1098976173398655026) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 83572548509828) (lf 1135039058432458864) (lf 83572548509828) (lf 83572548509828)) (node (lf 133603213615283) (lf 138555109113976) (lf 133603213615283) (lf 133603213615283)) (node (lf 1892581) (lf 9002677715489687502856) (lf 1892581) (lf 1892581)) (lf 3326217)) (node (node (lf 10268876947) (lf 918839887300919320) (lf 10268876947) (lf 10268876947)) (node (lf 1531963) (lf 122606686879756) (lf 1531963) (lf 1531963)) (node (lf 1958123) (lf 882806686598234124) (lf 1958123) (lf 1958123)) (lf 3260741)) (node (node (lf 18143888187405) (lf 9298167905236374257692) (lf 18143888187405) (lf 18143888187405)) (node (lf 12027736550504384708614) (lf 127556167467044) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136905641320629) (lf 101158828195876) (lf 136905641320629) (lf 136905641320629)) (lf 3424633))) (node (node (node (lf 7158066364012550996100) (lf 1080963977066709046) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981531652258) (lf 13691732026) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16711950489) (lf 1044957722250641476) (lf 16711950489) (lf 16711950489)) (node (lf 2105591) (lf 1044942872669356092) (lf 2105591) (lf 2105591))) (node (node (lf 1206980094371930116) (lf 864770297587630096) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 134152768102548) (lf 12818571276) (lf 134152768102548) (lf 134152768102548)) (node (lf 7852564549) (lf 828737101985300488) (lf 7852564549) (lf 7852564549)) (lf 3440927)) (node (node (lf 5838675991) (lf 9150566928849641881624) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860061) (lf 115455096930316) (lf 68723570860061) (lf 68723570860061)) (node (lf 2072805) (lf 828743699055018004) (lf 2072805) (lf 2072805)) (lf 3211601)) (node (node (lf 10738704532) (lf 12482723880) (lf 10738704532) (lf 10738704532)) (node (lf 120410282221707) (lf 1004418176765280294) (lf 120410282221707) (lf 120410282221707)) (node (lf 16712130803) (lf 107758314094628) (lf 16712130803) (lf 16712130803)) (lf 3539327))) (node (node (node (lf 1105927) (lf 1008911880586788928) (lf 1105927) (lf 1105927)) (node (lf 32438747488267) (lf 138551351017536) (lf 32438747488267) (lf 32438747488267)) (node (lf 1126021967331803290) (lf 122609103241290) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 8658067577)) (node (node (lf 9346855575561) (lf 136349106503696) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010591510958326464662) (lf 122604673597448) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577798375) (lf 891787499184635912) (lf 16577798375) (lf 16577798375)) (lf 3260715)) (node (node (lf 10330320810210796666888) (lf 112162266906652) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 70922862567481) (lf 1004403881905946644) (lf 70922862567481) (lf 70922862567481)) (node (lf 1657395039200723048) (lf 801722103706828820) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3440987)) (node (node (lf 1826967) (lf 138552156323880) (lf 1826967) (lf 1826967)) (node (lf 999912930287337614) (lf 134153237332010) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13872528070710125199416) (lf 7231952430489609371686) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 1080953530431176720))) (node (node (node (lf 13356032135) (lf 131955086876784) (lf 13356032135) (lf 13356032135)) (node (lf 1433745) (lf 131955220676686) (lf 1433745) (lf 1433745)) (node (lf 1827023) (lf 666607512983797768) (lf 1827023) (lf 1827023)) (lf 17248952545)) (node (node (lf 10403094675) (lf 864774695634141208) (lf 10403094675) (lf 10403094675)) (node (lf 11511308769138242404392) (lf 945860934235734024) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 13282160193960349040680) (lf 107756703219724) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3277113)) (node (node (lf 6107389979) (lf 119857237147676) (lf 6107389979) (lf 6107389979)) (node (lf 1728707) (lf 1099000914557960212) (lf 1728707) (lf 1728707)) (node (lf 16443662515) (lf 9002902902068126203924) (lf 16443662515) (lf 16443662515)) (lf 3309923)) (node (node (lf 10805813393) (lf 12886376512) (lf 10805813393) (lf 10805813393)) (node (lf 14698602707) (lf 1004411580903374904) (lf 14698602707) (lf 14698602707)) (node (lf 8255266907) (lf 101159096746026) (lf 8255266907) (lf 8255266907)) (lf 963859940924637212)))) (node (node (node (node (lf 155655) (lf 100067639058486) (lf 155655) (lf 155655)) (node (lf 10773348921001831055364) (lf 13691699254) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12618104422856248672278) (lf 891820491177246788) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14020102025499227422780) (lf 909828284765143096) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 5033271307) (lf 6715299469142098378768) (lf 5033271307) (lf 5033271307)) (node (lf 8929043885775664726162) (lf 1008923977966157910) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1925351) (lf 74770817515528) (lf 1925351) (lf 1925351)) (lf 3293453)) (node (node (lf 99516339658901) (lf 13691453464) (lf 99516339658901) (lf 99516339658901)) (node (lf 67624059232299) (lf 105015708942348) (lf 67624059232299) (lf 67624059232299)) (node (lf 16846250187) (lf 6174507020) (lf 16846250187) (lf 16846250187)) (lf 3211591)) (node (node (lf 51129505521677) (lf 11677319208) (lf 51129505521677) (lf 51129505521677)) (node (lf 1035945575865442498) (lf 134155384815652) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16980582645) (lf 1098976173398310948) (lf 16980582645) (lf 16980582645)) (lf 3187075))) (node (node (node (lf 2483101701) (lf 12483584058) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174565) (lf 1135019268766662714) (lf 31338833174565) (lf 31338833174565)) (node (lf 51133398278171) (lf 909835989198389318) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056439) (lf 1044950569250865212) (lf 2056439) (lf 2056439))) (node (node (lf 5301723147) (lf 819754097892048912) (lf 5301723147) (lf 5301723147)) (node (lf 31339772698647) (lf 122608700391487) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443580645) (lf 9002812823478508863496) (lf 16443580645) (lf 16443580645)) (lf 3195173)) (node (node (lf 10268893331) (lf 98966515810332) (lf 10268893331) (lf 10268893331)) (node (lf 1423205656064114716) (lf 6376095756) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7584210991) (lf 1044916484390027284) (lf 7584210991) (lf 7584210991)) (lf 3162451)) (node (node (lf 188431) (lf 112163071459368) (lf 188431) (lf 188431)) (node (lf 8634004080183119200394) (lf 1098983323579875366) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577880247) (lf 1099005860212703268) (lf 16577880247) (lf 16577880247)) (lf 734170311808974864))) (node (node (node (lf 2617368583) (lf 1671203) (lf 2617368583) (lf 2617368583)) (node (lf 10994736881380117200906) (lf 9298167925027583557696) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 68725718605853) (lf 1099000918181838922) (lf 68725718605853) (lf 68725718605853)) (lf 8658034801)) (node (node (lf 10805715081) (lf 1080976070419546128) (lf 10805715081) (lf 10805715081)) (node (lf 9076653868811560468630) (lf 1004400582565707784) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16040911015) (lf 1098953083654471688) (lf 16040911015) (lf 16040911015)) (lf 3506479)) (node (node (lf 10330428900450345582600) (lf 1135006072613863452) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11806492703664705601568) (lf 882786897200971796) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1974505) (lf 7453313349478921994260) (lf 1974505) (lf 1974505)) (lf 3178845)) (node (node (lf 1318945) (lf 13691633710) (lf 1318945) (lf 1318945)) (node (lf 7584096335) (lf 882810542271004722) (lf 7584096335) (lf 7584096335)) (node (lf 16712114409) (lf 882796790993616934) (lf 16712114409) (lf 16712114409)) (lf 98966986489880))) (node (node (node (lf 22541666230281) (lf 1080977171206242382) (lf 22541666230281) (lf 22541666230281)) (node (lf 1974417) (lf 123159664394326) (lf 1974417) (lf 1974417)) (node (lf 12987084341976450695200) (lf 74770817318920) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3187075)) (node (node (lf 14161207443) (lf 819754098428919832) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719513) (lf 74773166784520) (lf 106115288719513) (lf 106115288719513)) (node (lf 1117024664621465828) (lf 91262283989004) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3277117)) (node (node (lf 14698127515) (lf 138548935098396) (lf 14698127515) (lf 14698127515)) (node (lf 1459221259480481796) (lf 105015306240036) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846315699) (lf 1044916484390486036) (lf 16846315699) (lf 16846315699)) (lf 3309929)) (node (node (lf 12953329817) (lf 1671348) (lf 12953329817) (lf 12953329817)) (node (lf 8929206034056095482002) (lf 1044940129259290680) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599003) (lf 6174507050) (lf 16980599003) (lf 16980599003)) (lf 1134996726765027356)))) (node (node (node (node (lf 1138821) (lf 119858848358490) (lf 1138821) (lf 1138821)) (node (lf 25841275035655) (lf 131953610063926) (lf 25841275035655) (lf 25841275035655)) (node (lf 9076798001593970114710) (lf 1004413780731969604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249050869) (lf 882806688208945208) (lf 17249050869) (lf 17249050869))) (node (node (lf 13624270987) (lf 6862891436130552741904) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025331) (lf 1135026966556016730) (lf 134702591025331) (lf 134702591025331)) (node (lf 1990891) (lf 1098953083654012936) (lf 1990891) (lf 1990891)) (lf 3293461)) (node (node (lf 12147957909) (lf 123155503644696) (lf 12147957909) (lf 12147957909)) (node (lf 94905178124558541550600218) (lf 107764957872140) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2072811) (lf 1044942872669356044) (lf 2072811) (lf 2072811)) (lf 3342663)) (node (node (lf 51131384569869) (lf 1474600) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486466157489704943750) (lf 1004400584578973734) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980549813) (lf 1044936275599491108) (lf 16980549813) (lf 16980549813)) (lf 3416479))) (node (node (node (lf 4630618117) (lf 1008908582051905594) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999399) (lf 9298276008120105762874) (lf 57728185999399) (lf 57728185999399)) (node (lf 104576584825608357357895706) (lf 108858027245638) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023663) (lf 9003056050843736145988) (lf 2023663) (lf 2023663))) (node (node (lf 9731956875) (lf 9150404794865009737744) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855654) (lf 122609640030271) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1892455) (lf 8560117987306438590472) (lf 1892455) (lf 1892455)) (lf 3326245)) (node (node (lf 12282159239) (lf 10469310492) (lf 12282159239) (lf 12282159239)) (node (lf 516155) (lf 134153237331980) (lf 516155) (lf 516155)) (node (lf 16175194319) (lf 7231871355800711905300) (lf 16175194319) (lf 16175194319)) (lf 3342675)) (node (node (lf 1319055) (lf 13825065000) (lf 1319055) (lf 1319055)) (node (lf 13758972100) (lf 107764957872170) (lf 13758972100) (lf 13758972100)) (node (lf 9150697582724241866934) (lf 945847186716180518) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 819744752043212816))) (node (node (node (lf 9597689991) (lf 15033720928) (lf 9597689991) (lf 9597689991)) (node (lf 61026049810447) (lf 14631403610) (lf 61026049810447) (lf 61026049810447)) (node (lf 1826911) (lf 1098993770618060882) (lf 1826911) (lf 1826911)) (lf 8657969217)) (node (node (lf 1812111379) (lf 918820096091324440) (lf 1812111379) (lf 1812111379)) (node (lf 66524816023607) (lf 122604673794056) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076870068535266164902) (lf 81367887151116) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227955)) (node (node (lf 12416393365) (lf 8855274910680699322396) (lf 12416393365) (lf 12416393365)) (node (lf 1153027620231119008) (lf 1004413777510744084) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8255348851) (lf 882786895388966932) (lf 8255348851) (lf 8255348851)) (lf 3375457)) (node (node (lf 6509830173) (lf 1135019267961356334) (lf 6509830173) (lf 6509830173)) (node (lf 184724396556304) (lf 122607492628530) (lf 184724396556304) (lf 184724396556304)) (node (lf 17249018041) (lf 1044926379994873894) (lf 17249018041) (lf 17249018041)) (lf 1080953530968047640))) (node (node (node (lf 9740061028098951421956) (lf 1135024764781297750) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11289668611578869858322) (lf 131956025983066) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 942181) (lf 1098953083653816328) (lf 942181) (lf 942181)) (lf 3293443)) (node (node (lf 7748434236364146507923) (lf 1116991673835913240) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184565) (lf 1098983321566609416) (lf 136902151184565) (lf 136902151184565)) (node (lf 136355549880550) (lf 882796790993436684) (lf 136355549880550) (lf 136355549880550)) (lf 3440961)) (node (node (lf 14698111115) (lf 1008918477186793500) (lf 14698111115) (lf 14698111115)) (node (lf 13758931077) (lf 12818284580) (lf 13758931077) (lf 13758931077)) (node (lf 68727597867123) (lf 828753594659684388) (lf 68727597867123) (lf 68727597867123)) (lf 3482023)) (node (node (lf 15101075617) (lf 15033860192) (lf 15101075617) (lf 15101075617)) (node (lf 16443400389) (lf 107758515421244) (lf 16443400389) (lf 16443400389)) (node (lf 16846250203) (lf 9002839868166017318962) (lf 16846250203) (lf 16846250203)) (lf 105564055535656)))) (node (node (node (node (lf 1204359) (lf 864791194952532022) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 105565599039546) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16711950551) (lf 107764958068804) (lf 16711950551) (lf 16711950551)) (node (lf 1056863) (lf 909828285973217336) (lf 1056863) (lf 1056863))) (node (node (lf 9887580933094851559428) (lf 8264843985735028801552) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 134152768102578) (lf 8265105228598277226574) (lf 134152768102578) (lf 134152768102578)) (node (lf 8929278100447367282850) (lf 7231871349203642138632) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490073)) (node (node (lf 12147925125) (lf 927853683625541656) (lf 12147925125) (lf 12147925125)) (node (lf 1126004372998078618) (lf 122608834625548) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980517069) (lf 127550328897548) (lf 16980517069) (lf 16980517069)) (lf 3260747)) (node (node (lf 87971467575444) (lf 12214255656) (lf 87971467575444) (lf 87971467575444)) (node (lf 12175328513094792527882) (lf 1004410480183771174) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121147479) (lf 111055640952868) (lf 8121147479) (lf 8121147479)) (lf 3383707))) (node (node (node (lf 10000343173) (lf 12886237248) (lf 10000343173) (lf 10000343173)) (node (lf 57727112224777) (lf 119859653066816) (lf 57727112224777) (lf 57727112224777)) (node (lf 138003407790235) (lf 1099000917913403462) (lf 138003407790235) (lf 138003407790235)) (node (lf 1958079) (lf 9003056058540317540434) (lf 1958079) (lf 1958079))) (node (node (lf 13892706443) (lf 113259361976336) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957911) (lf 122604673400840) (lf 101717107957911) (lf 101717107957911)) (node (lf 7047274535) (lf 1044909887320457224) (lf 7047274535) (lf 7047274535)) (lf 3326247)) (node (node (lf 13745439023113) (lf 918829991964557340) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564859) (lf 122605478903828) (lf 1564859) (lf 1564859)) (node (lf 16040714415) (lf 828743699055067156) (lf 16040714415) (lf 16040714415)) (lf 3490135)) (node (node (lf 1269903) (lf 16643981352) (lf 1269903) (lf 1269903)) (node (lf 100949364644899552838074382) (lf 122609640030250) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 66528306077753) (lf 7453286337776762372134) (lf 66528306077753) (lf 66528306077753)) (lf 112161125957648))) (node (node (node (lf 11208351879) (lf 16912769148) (lf 11208351879) (lf 11208351879)) (node (lf 11745419407) (lf 16913105020) (lf 11745419407) (lf 11745419407)) (node (lf 778319) (lf 134148203995228) (lf 778319) (lf 778319)) (lf 17249050817)) (node (node (lf 3422773267) (lf 9297861658262689251352) (lf 3422773267) (lf 3422773267)) (node (lf 35737953443865) (lf 891817738707189768) (lf 35737953443865) (lf 35737953443865)) (node (lf 66528037642341) (lf 1098959680723648524) (lf 66528037642341) (lf 66528037642341)) (lf 3424567)) (node (node (lf 6789122479188201341064) (lf 8265006121918684200988) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 680003) (lf 122605479362580) (lf 680003) (lf 680003)) (node (lf 8255332403) (lf 1098959680723976212) (lf 8255332403) (lf 8255332403)) (lf 3514795)) (node (node (lf 4362346513) (lf 1116992775226589238) (lf 4362346513) (lf 4362346513)) (node (lf 50033618214931) (lf 105015708975160) (lf 50033618214931) (lf 50033618214931)) (node (lf 8389615731) (lf 9002893904764476096550) (lf 8389615731) (lf 8389615731)) (lf 837759151358033948))) (node (node (node (lf 684626317392527492) (lf 1080987066810892384) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 102816619602099) (lf 136354475212896) (lf 102816619602099) (lf 102816619602099)) (node (lf 843811) (lf 7305577260705321746440) (lf 843811) (lf 843811)) (lf 3211529)) (node (node (lf 1243008891927830546) (lf 9150404799263056248856) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 1116998273120780468) (lf 81370235961356) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7449960491) (lf 1098969576328445964) (lf 7449960491) (lf 7449960491)) (lf 3547567)) (node (node (lf 15944730714125) (lf 7896134290838605381660) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687883271) (lf 122608834625572) (lf 56630687883271) (lf 56630687883271)) (node (lf 1675407238955417700) (lf 945847186716147748) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 3309941)) (node (node (lf 319523) (lf 119860459110490) (lf 319523) (lf 319523)) (node (lf 16443285653) (lf 115461539381308) (lf 16443285653) (lf 16443285653)) (node (lf 2072701) (lf 9002893911361545863218) (lf 2072701) (lf 2072701)) (lf 117658683621416))))) (node (node (node (node (node (lf 155653) (lf 136350381572136) (lf 155653) (lf 155653)) (node (lf 1315073083908046852) (lf 105565330604086) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 65426780905495) (lf 127556167467068) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329235005) (lf 9003056040948131495986) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1138699) (lf 1135043456478969976) (lf 1138699) (lf 1138699)) (node (lf 133603213631667) (lf 981897982155374670) (lf 133603213631667) (lf 133603213631667)) (node (lf 1925349) (lf 747672307484622856) (lf 1925349) (lf 1925349)) (lf 3178765)) (node (node (lf 99516339626131) (lf 8265006119719660945432) (lf 99516339626131) (lf 99516339626131)) (node (lf 33539064487979) (lf 12818137100) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056427) (lf 101161244229644) (lf 2056427) (lf 2056427)) (lf 3293509)) (node (node (lf 33537319477269) (lf 9298239962830412316700) (lf 33537319477269) (lf 33537319477269)) (node (lf 127008023109831) (lf 127558314950692) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980549875) (lf 4026875940) (lf 16980549875) (lf 16980549875)) (lf 3449251))) (node (node (node (lf 1089541) (lf 1116992774085738550) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 123157785346106) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 136354475983000) (lf 1098986074036666436) (lf 136354475983000) (lf 136354475983000)) (node (lf 2105583) (lf 1098986069003108412) (lf 2105583) (lf 2105583))) (node (node (lf 1171471) (lf 9664004112) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 122605479125012) (lf 1499191) (lf 1499191)) (node (lf 7852564517) (lf 74770817564680) (lf 7852564517) (lf 7852564517)) (lf 3490079)) (node (node (lf 3691175955) (lf 9298140881439586730008) (lf 3691175955) (lf 3691175955)) (node (lf 68723839311901) (lf 122609640030220) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876173) (lf 81367887282196) (lf 1876173) (lf 1876173)) (lf 3244369)) (node (node (lf 270359) (lf 1080966172666970152) (lf 270359) (lf 270359)) (node (lf 129207314800843) (lf 105014501277734) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712130791) (lf 1044942872669356068) (lf 16712130791) (lf 16712130791)) (lf 10939293736))) (node (node (node (lf 1006706695) (lf 1080969474624847936) (lf 1006706695) (lf 1006706695)) (node (lf 58827831894059) (lf 963882483328925760) (lf 58827831894059) (lf 58827831894059)) (node (lf 9224371956382669815962) (lf 1044946177043005514) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658067569)) (node (node (lf 18143082815497) (lf 138548129792016) (lf 18143082815497) (lf 18143082815497)) (node (lf 9076653869361651925158) (lf 1004393985495842824) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15638257863) (lf 9002920909869565952008) (lf 15638257863) (lf 15638257863)) (lf 3309867)) (node (node (lf 10330428900450345598996) (lf 981883685282988060) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11806208975238779568160) (lf 105013293056020) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16175194345) (lf 9002812830075578630164) (lf 16175194345) (lf 16175194345)) (lf 3473755)) (node (node (lf 1564815) (lf 837768498414829614) (lf 1564815) (lf 1564815)) (node (lf 1071978770998050958) (lf 134155384815658) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712130793) (lf 828753597075750950) (lf 16712130793) (lf 16712130793)) (lf 1116982327450206224))) (node (node (node (lf 7305658333200028598407) (lf 136353133387896) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1974447) (lf 136353267253326) (lf 1974447) (lf 1974447)) (node (lf 1843297) (lf 74769206706184) (lf 1843297) (lf 1843297)) (lf 17248821441)) (node (node (lf 12013707411) (lf 10200875032) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719541) (lf 1004418174752014344) (lf 106115288719541) (lf 106115288719541)) (node (lf 13282196222757368004648) (lf 115454224138252) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3359035)) (node (node (lf 10537361555) (lf 123155772080156) (lf 10537361555) (lf 10537361555)) (node (lf 1613893) (lf 105014500835364) (lf 1613893) (lf 1613893)) (node (lf 16577880275) (lf 909808494763917332) (lf 16577880275) (lf 16577880275)) (lf 3342691)) (node (node (lf 12953329821) (lf 112163072409664) (lf 12953329821) (lf 12953329821)) (node (lf 16309248211) (lf 1004413779926663224) (lf 16309248211) (lf 16309248211)) (node (lf 8255135803) (lf 882806686598234154) (lf 8255135803) (lf 8255135803)) (lf 981874339434151964)))) (node (node (node (node (lf 155659) (lf 102266662314042) (lf 155659) (lf 155659)) (node (lf 1315106069256880132) (lf 113261912113206) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12618104422856248573974) (lf 891820484734795844) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 14020088513050675216444) (lf 101161244262456) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 2885804043) (lf 7084234350616960499728) (lf 2885804043) (lf 2885804043)) (node (lf 8929061900174174208146) (lf 1117010369023246422) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1990887) (lf 909801896485879816) (lf 1990887) (lf 1990887)) (lf 3326221)) (node (node (lf 10537345173) (lf 113259898847256) (lf 10537345173) (lf 10537345173)) (node (lf 32439015923739) (lf 122607894986764) (lf 32439015923739) (lf 32439015923739)) (node (lf 16175161549) (lf 127550328635404) (lf 16175161549) (lf 16175161549)) (lf 3227975)) (node (node (lf 33537050976269) (lf 100067638165544) (lf 33537050976269) (lf 33537050976269)) (node (lf 963883583311200390) (lf 122606686912550) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 139104933028021) (lf 101159096746020) (lf 139104933028021) (lf 139104933028021)) (lf 3219847))) (node (node (node (lf 4630585349) (lf 112162669617210) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 9298086856935755857978) (lf 22542605918217) (lf 22542605918217)) (node (lf 67626206978123) (lf 1004413780866187334) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056431) (lf 127550328897596) (lf 2056431) (lf 2056431))) (node (node (lf 3154239495) (lf 864790094165835792) (lf 3154239495) (lf 3154239495)) (node (lf 65424767508519) (lf 107764958093380) (lf 65424767508519) (lf 65424767508519)) (node (lf 15638241477) (lf 828737102253850632) (lf 15638241477) (lf 15638241477)) (lf 3227941)) (node (node (lf 10268893319) (lf 819740897712603164) (lf 10268893319) (lf 10268893319)) (node (lf 1423205656265465884) (lf 14966030348) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7449960527) (lf 1098959680723779604) (lf 7449960527) (lf 7449960527)) (lf 3227987)) (node (node (lf 86441664369572614215221262) (lf 1116998268757737512) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058123378647646346) (lf 1099000915765919782) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577781975) (lf 828753594659717158) (lf 16577781975) (lf 16577781975)) (lf 734172510832263184))) (node (node (node (lf 4764852231) (lf 1671331) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 9298239982621621616704) (lf 1433647) (lf 1433647)) (node (lf 68725987057693) (lf 115455097012306) (lf 68725987057693) (lf 68725987057693)) (lf 8658034785)) (node (node (lf 87970662170760) (lf 702645107438092312) (lf 87970662170760) (lf 87970662170760)) (node (lf 1515577) (lf 860288693024784392) (lf 1515577) (lf 1515577)) (node (lf 16577781959) (lf 81366276538380) (lf 16577781959) (lf 16577781959)) (lf 3522863)) (node (node (lf 10268893321) (lf 102265050841116) (lf 10268893321) (lf 10268893321)) (node (lf 11806492703664705568800) (lf 1004410478975811604) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 2105585) (lf 828743701471100948) (lf 2105585) (lf 2105585)) (lf 3244381)) (node (node (lf 2214830105) (lf 123156980039726) (lf 2214830105) (lf 2214830105)) (node (lf 6510206993) (lf 1004410480989077554) (lf 6510206993) (lf 6510206993)) (node (lf 136905641238713) (lf 909818389160493094) (lf 136905641238713) (lf 136905641238713)) (lf 819744752580083736))) (node (node (node (lf 9740061023700435124228) (lf 981902377450422358) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 131954281660560) (lf 131955757547606) (lf 131954281660560) (lf 131954281660560)) (node (lf 140752589668512) (lf 945830694041518088) (lf 140752589668512) (lf 140752589668512)) (lf 3219847)) (node (node (lf 12013756563) (lf 864790094702706712) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184567) (lf 122604674056200) (lf 136902151184567) (lf 136902151184567)) (node (lf 1117024664621465828) (lf 801731996492808204) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3350935)) (node (node (lf 12550627475) (lf 927853683893977116) (lf 12550627475) (lf 12550627475)) (node (lf 1459221259480481796) (lf 122607492284452) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16309182643) (lf 1098959680724238356) (lf 16309182643) (lf 16309182643)) (lf 3285391)) (node (node (lf 15100813465) (lf 13825900622) (lf 15100813465) (lf 15100813465)) (node (lf 1728709) (lf 1098979471933562936) (lf 1728709) (lf 1728709)) (node (lf 16980598971) (lf 127550328635434) (lf 16980598971) (lf 16980598971)) (lf 12080930856)))) (node (node (node (node (lf 1204357) (lf 123157383241824) (lf 1204357) (lf 1204357)) (node (lf 30239724199943) (lf 136351656640566) (lf 30239724199943) (lf 30239724199943)) (node (lf 1843415) (lf 945863686705791044) (lf 1843415) (lf 1843415)) (node (lf 140754468946164) (lf 8560172056890246201400) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 13624369291) (lf 7084252365015470014480) (lf 13624369291) (lf 13624369291)) (node (lf 134702322573461) (lf 1080987069562355808) (lf 134702322573461) (lf 134702322573461)) (node (lf 1925283) (lf 747672307753074696) (lf 1925283) (lf 1925283)) (lf 3326229)) (node (node (lf 99516339626117) (lf 131951596797976) (lf 99516339626117) (lf 99516339626117)) (node (lf 138001260109979) (lf 107758515421196) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925325) (lf 111056849027084) (lf 1925325) (lf 1925325)) (lf 3162443)) (node (node (lf 85837127663781805736280084) (lf 13691682856) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663051) (lf 1004403883113906214) (lf 1663051) (lf 1663051)) (node (lf 16443547829) (lf 1098979471933243428) (lf 16443547829) (lf 16443547829)) (lf 3441021))) (node (node (node (lf 2483200005) (lf 1080966176089964602) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241161) (lf 13691781184) (lf 57727112241161) (lf 57727112241161)) (node (lf 104576584825607806998102042) (lf 122608834805830) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2023647) (lf 9003056054142271029322) (lf 2023647) (lf 2023647))) (node (node (lf 9731956871) (lf 105562780467216) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855638) (lf 12818571356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7449944167) (lf 9002839845076273135624) (lf 7449944167) (lf 7449944167)) (lf 3162407)) (node (node (lf 14429905047) (lf 112160655343644) (lf 14429905047) (lf 14429905047)) (node (lf 516151) (lf 134148203995148) (lf 516151) (lf 516151)) (node (lf 16175194287) (lf 747678908178284564) (lf 16175194287) (lf 16175194287)) (lf 3359063)) (node (node (lf 1564833) (lf 14630469672) (lf 1564833) (lf 1564833)) (node (lf 1695823) (lf 122608700391466) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 91265639464998) (lf 2039929) (lf 2039929)) (lf 837759150552727568))) (node (node (node (lf 10134560903) (lf 16107044899) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594852390) (lf 15034056800) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 794719) (lf 1099000918718709842) (lf 794719) (lf 794719)) (lf 8657838145)) (node (node (lf 3422724115) (lf 8043483061248158040088) (lf 3422724115) (lf 3422724115)) (node (lf 31339772715033) (lf 882810539452432392) (lf 31339772715033) (lf 31339772715033)) (node (lf 1908841) (lf 882786895388639244) (lf 1908841) (lf 1908841)) (lf 3277107)) (node (node (lf 10805780617) (lf 9150422815860589019164) (lf 10805780617) (lf 10805780617)) (node (lf 565315) (lf 945837291984273428) (lf 565315) (lf 565315)) (node (lf 7852679251) (lf 891794094777925652) (lf 7852679251) (lf 7852679251)) (lf 3408225)) (node (node (lf 2214797329) (lf 837769598329110582) (lf 2214797329) (lf 2214797329)) (node (lf 184725470445584) (lf 1044940128856637490) (lf 184725470445584) (lf 184725470445584)) (node (lf 16712016057) (lf 1098969576328626214) (lf 16712016057) (lf 16712016057)) (lf 89620666974236))) (node (node (node (lf 84122371432583) (lf 1008926174237950042) (lf 84122371432583) (lf 84122371432583)) (node (lf 11289920815357227327522) (lf 136354072559706) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 876647) (lf 666607514057605128) (lf 876647) (lf 876647)) (lf 3318163)) (node (node (lf 1220629) (lf 7084369463003828371480) (lf 1220629) (lf 1220629)) (node (lf 136901614280857) (lf 1098953083654496264) (lf 136901614280857) (lf 136901614280857)) (node (lf 136355549880548) (lf 909818389160312844) (lf 136355549880548) (lf 136355549880548)) (lf 3473729)) (node (node (lf 14698373275) (lf 1080976071224852508) (lf 14698373275) (lf 14698373275)) (node (lf 1026932878448541828) (lf 14965768228) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13724936103172250681444) (lf 91263491948580) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3539313)) (node (node (lf 8265006124671490523280) (lf 16107602032) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 2007237) (lf 122608700391484) (lf 2007237) (lf 2007237)) (node (lf 16846250171) (lf 1044932977064640562) (lf 16846250171) (lf 16846250171)) (lf 1335336)))) (node (node (node (node (lf 1335431) (lf 112162401181750) (lf 1335431) (lf 1335431)) (node (lf 100617059360903) (lf 918839889582620730) (lf 100617059360903) (lf 100617059360903)) (node (lf 2040033) (lf 107758515617860) (lf 2040033) (lf 2040033)) (node (lf 974943) (lf 1044936275599786040) (lf 974943) (lf 974943))) (node (node (lf 1206973497100812292) (lf 8855139796094808195088) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1098979476296319124) (lf 8265123242996786741326) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 7852597349) (lf 747672311108517896) (lf 7852597349) (lf 7852597349)) (lf 3522841)) (node (node (lf 6641530511650192507012) (lf 963882480644571160) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 137451705688218) (lf 111063492804620) (lf 137451705688218) (lf 137451705688218)) (node (lf 2072817) (lf 134148203970572) (lf 2072817) (lf 2072817)) (lf 3293515)) (node (node (lf 87971467575444) (lf 112162400288808) (lf 87971467575444) (lf 87971467575444)) (node (lf 12175328519691862294538) (lf 1004411579695415334) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8121147447) (lf 6174507044) (lf 8121147447) (lf 8121147447)) (lf 3441023))) (node (node (node (lf 13221568645) (lf 112163072270400) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999369) (lf 123158187999296) (lf 57728185999369) (lf 57728185999369)) (node (lf 1126021967331868874) (lf 945866978798223434) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1827007) (lf 1099005860212703324) (lf 1827007) (lf 1827007))) (node (node (lf 13892706439) (lf 119856431841296) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669491) (lf 860268901815189512) (lf 135802102669491) (lf 135802102669491)) (node (lf 7986798631) (lf 1098953083654209544) (lf 7986798631) (lf 7986798631)) (lf 3424553)) (node (node (lf 18143619751945) (lf 837768497206870044) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564855) (lf 860278798225293332) (lf 1564855) (lf 1564855)) (node (lf 8855513644349823500462) (lf 81367887331348) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539287)) (node (node (lf 1564827) (lf 16912449576) (lf 1564827) (lf 1564827)) (node (lf 131405532717255) (lf 14966030378) (lf 131405532717255) (lf 131405532717255)) (node (lf 13872528070710259515448) (lf 8560090982201348735014) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 927831143100301328))) (node (node (node (lf 13355835527) (lf 113263389204558) (lf 13355835527) (lf 13355835527)) (node (lf 16040452263) (lf 117661569302606) (lf 16040452263) (lf 16040452263)) (node (lf 1843423) (lf 134155384815708) (lf 1843423) (lf 1843423)) (lf 17249018097)) (node (node (lf 5570256915) (lf 98966247374872) (lf 5570256915) (lf 5570256915)) (node (lf 66524816023593) (lf 1004411577682149384) (lf 66524816023593) (lf 66524816023593)) (node (lf 62129454227497) (lf 91262015537164) (lf 62129454227497) (lf 62129454227497)) (lf 3473719)) (node (node (lf 1269787) (lf 8855301932278463594524) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 1044940126843371540) (lf 1614019) (lf 1614019)) (node (lf 7718199347) (lf 882786896999645204) (lf 7718199347) (lf 7718199347)) (lf 3539297)) (node (node (lf 6509830161) (lf 864793395116638266) (lf 6509830161) (lf 6509830161)) (node (lf 12470512453668972421186) (lf 122607895019576) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8389615723) (lf 1044926379995136038) (lf 8389615723) (lf 8389615723)) (lf 864780749122306076))) (node (node (node (lf 79174032212100) (lf 1117015863829921888) (lf 79174032212100) (lf 79174032212100)) (node (lf 100617462112403) (lf 138553498501216) (lf 100617462112403) (lf 100617462112403)) (node (lf 942187) (lf 7453151213295266594824) (lf 942187) (lf 942187)) (lf 3227913)) (node (node (lf 1243006692703223812) (lf 7084387477402337886232) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9150449853405433594008) (lf 122605478772748) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 8255266891) (lf 4026875916) (lf 8255266891) (lf 8255266891)) (lf 3178821)) (node (node (lf 33537051025429) (lf 8043708243428550230044) (lf 33537051025429) (lf 33537051025429)) (node (lf 12027736550504854511682) (lf 122609103093796) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1675407239156768868) (lf 91265639432228) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 3342709)) (node (node (lf 352291) (lf 123158993993824) (lf 352291) (lf 352291)) (node (lf 134154513055892) (lf 115455096930364) (lf 134154513055892) (lf 134154513055892)) (node (lf 68727732084829) (lf 9002902918560800620594) (lf 68727732084829) (lf 68727732084829)) (lf 117653516083240))))) (node (node (node (node (node (lf 286725) (lf 138549404860456) (lf 286725) (lf 286725)) (node (lf 1315106069458231330) (lf 918839889314185270) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 12618104422856248672326) (lf 127558314950716) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 14020102025499227619388) (lf 882806686598266936) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1812045835) (lf 5756068777307456864272) (lf 1812045835) (lf 1812045835)) (node (lf 6863008549520194945170) (lf 1008919579919646798) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1990885) (lf 74769609555976) (lf 1990885) (lf 1990885)) (lf 3244301)) (node (node (lf 10537312403) (lf 9150449835259330035736) (lf 10537312403) (lf 10537312403)) (node (lf 67624059232307) (lf 105015306240012) (lf 67624059232307) (lf 67624059232307)) (node (lf 1925323) (lf 1044936275599491084) (lf 1925323) (lf 1925323)) (lf 3342661)) (node (node (lf 51129505521685) (lf 9298275991627431346204) (lf 51129505521685) (lf 51129505521685)) (node (lf 118211393151111) (lf 134153237332004) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104664576181) (lf 127550328487972) (lf 139104664576181) (lf 139104664576181)) (lf 3506553))) (node (node (node (lf 872488965) (lf 1135007172595253302) (lf 872488965) (lf 872488965)) (node (lf 1035927981061849222) (lf 131953878499386) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1794139) (lf 1098986069003329604) (lf 1794139) (lf 1794139)) (node (lf 2105567) (lf 1044946171204288572) (lf 2105567) (lf 2105567))) (node (node (lf 3154255887) (lf 1116971880478474256) (lf 3154255887) (lf 3154255887)) (node (lf 31339772796967) (lf 122606687084582) (lf 31339772796967) (lf 31339772796967)) (node (lf 6778560549) (lf 1044909887320309768) (lf 6778560549) (lf 6778560549)) (lf 3522847)) (node (node (lf 5838659603) (lf 9150593950447406153752) (lf 5838659603) (lf 5838659603)) (node (lf 1423172670715281436) (lf 6174531596) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 2072781) (lf 882786895388770324) (lf 2072781) (lf 2072781)) (lf 3260753)) (node (node (lf 778273) (lf 1135009369000722472) (lf 778273) (lf 778273)) (node (lf 120410416439435) (lf 122606687322150) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712130743) (lf 115454895603748) (lf 16712130743) (lf 16712130743)) (lf 105564055560256))) (node (node (node (lf 2617319431) (lf 1116998271643877440) (lf 2617319431) (lf 2617319431)) (node (lf 10994520702000933650442) (lf 1117004870659801152) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 68725987057755) (lf 1044957722653294666) (lf 68725987057755) (lf 68725987057755)) (lf 8658067553)) (node (node (lf 1140957193) (lf 927853683088670736) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925142) (lf 105012487602184) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15638257831) (lf 945830694713180168) (lf 15638257831) (lf 15638257831)) (lf 3359023)) (node (node (lf 10330428896601853558792) (lf 1008905283047260188) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11806492703664705601592) (lf 122605479100436) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1974511) (lf 828743699323617300) (lf 1974511) (lf 1974511)) (lf 3490139)) (node (node (lf 1826959) (lf 918836590242381870) (lf 1826959) (lf 1826959)) (node (lf 1071978770998018190) (lf 1004403883919212594) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712130745) (lf 8560118003799113007142) (lf 16712130745) (lf 16712130745)) (lf 1134996725959720976))) (node (node (node (lf 1122313) (lf 138552156643452) (lf 1122313) (lf 1122313)) (node (lf 1581201) (lf 138552290541646) (lf 1581201) (lf 1581201)) (node (lf 8657838173) (lf 747672307484426248) (lf 8657838173) (lf 8657838173)) (lf 9482761497348356702400)) (node (node (lf 14161191059) (lf 112160386908184) (lf 14161191059) (lf 14161191059)) (node (lf 101717107974297) (lf 74772965220360) (lf 101717107974297) (lf 101717107974297)) (node (lf 136905372803303) (lf 6174310412) (lf 136905372803303) (lf 136905372803303)) (lf 3391803)) (node (node (lf 10537361547) (lf 131951865233436) (lf 10537361547) (lf 10537361547)) (node (lf 178127595151426) (lf 122606686879780) (lf 178127595151426) (lf 178127595151426)) (node (lf 16577880243) (lf 9002920916466635718676) (lf 16577880243) (lf 16577880243)) (lf 3178857)) (node (node (lf 15100813469) (lf 1116998272784728128) (lf 15100813469) (lf 15100813469)) (node (lf 14698569875) (lf 1004418177973239864) (lf 14698569875) (lf 14698569875)) (node (lf 16980599027) (lf 101161244229674) (lf 16980599027) (lf 16980599027)) (lf 1008895937198424092)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105565197197376) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 117659958689846) (lf 1368103) (lf 1368103)) (node (lf 14430134471) (lf 1004411581708681284) (lf 14430134471) (lf 14430134471)) (node (lf 14020102025498824769596) (lf 1044936275599523896) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 5033287691) (lf 9150269686876188377104) (lf 5033287691) (lf 5033287691)) (node (lf 8929061901273685835922) (lf 1008926176989413466) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1892547) (lf 74772964999176) (lf 1892547) (lf 1892547)) (lf 3178773)) (node (node (lf 99516071190661) (lf 117657945423896) (lf 99516071190661) (lf 99516071190661)) (node (lf 67623924949035) (lf 12818284556) (lf 67623924949035) (lf 67623924949035)) (node (lf 1974507) (lf 134148203708428) (lf 1974507) (lf 1974507)) (lf 3260743)) (node (node (lf 51129237020685) (lf 102266661453864) (lf 51129237020685) (lf 51129237020685)) (node (lf 1035941177349128326) (lf 860285396503117862) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136905641205941) (lf 882806686598234148) (lf 136905641205941) (lf 136905641205941)) (lf 3375485))) (node (node (node (lf 1409392645) (lf 927843788759089210) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241189) (lf 9298167921729048674362) (lf 57727112241189) (lf 57727112241189)) (node (lf 51133398212635) (lf 945864786217418822) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056415) (lf 134148203970620) (lf 2056415) (lf 2056415))) (node (node (lf 5301723143) (lf 12080775184) (lf 5301723143) (lf 5301723143)) (node (lf 65424633258023) (lf 122608834625599) (lf 65424633258023) (lf 65424633258023)) (node (lf 2007269) (lf 7231952413996934955016) (lf 2007269) (lf 2007269)) (lf 3260709)) (node (node (lf 12282175639) (lf 837755296490520604) (lf 12282175639) (lf 12282175639)) (node (lf 1564735) (lf 127556167467020) (lf 1564735) (lf 1564735)) (node (lf 7449960495) (lf 6789149498030877360148) (lf 7449960495) (lf 7449960495)) (lf 3277139)) (node (node (lf 1319067) (lf 1135012667535654952) (lf 1319067) (lf 1319067)) (node (lf 8634058124478159274122) (lf 6375833642) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781943) (lf 91263491981350) (lf 16577781943) (lf 16577781943)) (lf 89619861667856))) (node (node (node (lf 4764917767) (lf 1671363) (lf 4764917767) (lf 4764917767)) (node (lf 25841409253391) (lf 13826097230) (lf 25841409253391) (lf 25841409253391)) (node (lf 1567320846489067610) (lf 122609640112210) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 8658034753)) (node (node (lf 1204243) (lf 6862891440528599253016) (lf 1204243) (lf 1204243)) (node (lf 35737953558569) (lf 1004403881100640264) (lf 35737953558569) (lf 35737953558569)) (node (lf 16577781927) (lf 747678904554258444) (lf 16577781927) (lf 16577781927)) (lf 3162419)) (node (node (lf 101715094446217) (lf 918836589034422300) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526433) (lf 1004411578487455764) (lf 12953526433) (lf 12953526433)) (node (lf 17248952553) (lf 8560117993903508357140) (lf 17248952553) (lf 17248952553)) (lf 3277149)) (node (node (lf 2214830097) (lf 131953073193006) (lf 2214830097) (lf 2214830097)) (node (lf 7583948817) (lf 1004411580500721714) (lf 7583948817) (lf 7583948817)) (node (lf 16712114361) (lf 945847186716327974) (lf 16712114361) (lf 16712114361)) (lf 864780748853870616))) (node (node (node (lf 9740061028098481635332) (lf 1008923975214694486) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466419) (lf 138552827412566) (lf 1466419) (lf 1466419)) (node (lf 843877) (lf 74772964802568) (lf 843877) (lf 843877)) (lf 3227907)) (node (node (lf 14161240211) (lf 12080840728) (lf 14161240211) (lf 14161240211)) (node (lf 136901614297241) (lf 1044940126038065160) (lf 136901614297241) (lf 136901614297241)) (node (lf 131957033582820) (lf 828753594659684364) (lf 131957033582820) (lf 131957033582820)) (lf 3375425)) (node (node (lf 14698111123) (lf 963882480913006620) (lf 14698111123) (lf 14698111123)) (node (lf 1459221259480481796) (lf 105015708942372) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9224480056519836713138) (lf 9003056024455457079316) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3441009)) (node (node (lf 12953329809) (lf 14362771542) (lf 12953329809) (lf 12953329809)) (node (lf 2007251) (lf 1099000916973879352) (lf 2007251) (lf 2007251)) (node (lf 16846315739) (lf 134148203708458) (lf 16846315739) (lf 16846315739)) (lf 100066497314856)))) (node (node (node (node (lf 1335429) (lf 131953476264048) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 138550679928886) (lf 56628540203047) (lf 56628540203047)) (node (lf 2040023) (lf 945863680263340100) (lf 2040023) (lf 2040023)) (node (lf 1056891) (lf 9002893914660080746552) (lf 1056891) (lf 1056891))) (node (node (lf 111061010333835) (lf 85771570872336) (lf 111061010333835) (lf 111061010333835)) (node (lf 134702591025301) (lf 1135030265090900064) (lf 134702591025301) (lf 134702591025301)) (node (lf 1990819) (lf 6789149491433807593480) (lf 1990819) (lf 1990819)) (lf 3375385)) (node (node (lf 10537312389) (lf 136349643374616) (lf 10537312389) (lf 10537312389)) (node (lf 104466155454618) (lf 122608700391436) (lf 104466155454618) (lf 104466155454618)) (node (lf 16175112397) (lf 115454895603724) (lf 16175112397) (lf 16175112397)) (lf 3195211)) (node (node (lf 85837127663781805736280076) (lf 837769590141796392) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 58829979639883) (lf 105014501015590) (lf 58829979639883) (lf 58829979639883)) (node (lf 9298276040563618513076) (lf 107756703416356) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3506557))) (node (node (node (lf 4630683653) (lf 1116994973108994106) (lf 4630683653) (lf 4630683653)) (node (lf 31338833158153) (lf 113262583201856) (lf 31338833158153) (lf 31338833158153)) (node (lf 138003407855819) (lf 1044943978019749958) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023615) (lf 1044950569250947154) (lf 2023615) (lf 2023615))) (node (node (lf 11745239183) (lf 9150449830861283524624) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407757334) (lf 127558314950719) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7986815079) (lf 882780298319200264) (lf 7986815079) (lf 7986815079)) (lf 3211559)) (node (node (lf 7896026202252887867526) (lf 1134992876326158364) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516143) (lf 134155384815628) (lf 516143) (lf 516143)) (node (lf 16040943823) (lf 8560036929110215540756) (lf 16040943823) (lf 16040943823)) (lf 3408215)) (node (node (lf 1826977) (lf 15033172008) (lf 1826977) (lf 1826977)) (node (lf 5302214727) (lf 122608834625578) (lf 5302214727) (lf 5302214727)) (node (lf 66528440393833) (lf 1044926379994726438) (lf 66528440393833) (lf 66528440393833)) (lf 864780748316999696))) (node (node (node (lf 11208302727) (lf 16107462768) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 16107798640) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 778331) (lf 127556167467100) (lf 778331) (lf 778331)) (lf 17249050873)) (node (node (lf 5570207763) (lf 8264843990133075312664) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136297) (lf 882780300131205128) (lf 66524279136297) (lf 66524279136297)) (node (lf 62129454243881) (lf 81370034634764) (lf 62129454243881) (lf 62129454243881)) (lf 3309875)) (node (node (lf 12416458905) (lf 105563585773596) (lf 12416458905) (lf 12416458905)) (node (lf 581699) (lf 1004418175557320724) (lf 581699) (lf 581699)) (node (lf 7852679219) (lf 909808493555843092) (lf 7852679219) (lf 7852679219)) (lf 3440993)) (node (node (lf 4362346521) (lf 864791196093382710) (lf 4362346521) (lf 4362346521)) (node (lf 1728595) (lf 1044957721042681906) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812360888) (lf 882796792604295206) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 98966986522652))) (node (node (node (lf 84122371432581) (lf 1080983768276009050) (lf 84122371432581) (lf 84122371432581)) (node (lf 11289920813158002606098) (lf 138553095848026) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 942183) (lf 6789068426640514777096) (lf 942183) (lf 942183)) (lf 3326211)) (node (node (lf 10182728842672787832836) (lf 100065759117336) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136902151184537) (lf 1099000913752653832) (lf 136902151184537) (lf 136902151184537)) (node (lf 1925227) (lf 91265639432204) (lf 1925227) (lf 1925227)) (lf 3506497)) (node (node (lf 8043618171440365453450) (lf 1117004868243882012) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 107764957872164) (lf 1630279) (lf 1630279)) (node (lf 13724936103172250681444) (lf 882796790993436708) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3178869)) (node (node (lf 1335331) (lf 16644472952) (lf 1335331) (lf 1335331)) (node (lf 1613973) (lf 108858027065404) (lf 1613973) (lf 1613973)) (node (lf 16846119099) (lf 1098976173398392882) (lf 16846119099) (lf 16846119099)) (lf 13691543592)))) (node (node (node (node (lf 1597575) (lf 981884785264377910) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 8265006138411358617658) (lf 127005875364007) (lf 127005875364007)) (node (lf 1843353) (lf 122608700588100) (lf 1843353) (lf 1843353)) (node (lf 115457138689183988937637950) (lf 1098979471933538360) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1206980094371930122) (lf 819734300642836496) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1098979476296319124) (lf 8265123247394833252438) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 7047258181) (lf 8560036922513145774088) (lf 7047258181) (lf 7047258181)) (lf 3490077)) (node (node (lf 1237015) (lf 981896879154085912) (lf 1237015) (lf 1237015)) (node (lf 35738222026781) (lf 122609103093772) (lf 35738222026781) (lf 35738222026781)) (node (lf 1974477) (lf 1099005860212703244) (lf 1974477) (lf 1974477)) (lf 3490127)) (node (node (lf 10738704538) (lf 1116992771199516712) (lf 10738704538) (lf 10738704538)) (node (lf 120410416455883) (lf 1004413778718703654) (lf 120410416455883) (lf 120410416455883)) (node (lf 7986896983) (lf 127550328635428) (lf 7986896983) (lf 7986896983)) (lf 3473791))) (node (node (node (lf 13221666949) (lf 927847087293972544) (lf 13221666949) (lf 13221666949)) (node (lf 10920940896786378440712) (lf 131954281152576) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 999919527894007962) (lf 1004418179181199434) (lf 999919527894007962) (lf 999919527894007962)) (lf 9445859000902036996286)) (node (node (lf 13892968591) (lf 123154966773776) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669479) (lf 1004384089891045384) (lf 135802102669479) (lf 135802102669479)) (node (lf 6912794663) (lf 8560172030501967134728) (lf 6912794663) (lf 6912794663)) (lf 3162411)) (node (node (lf 31337759285257) (lf 864790094971142172) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564847) (lf 1004393986301149204) (lf 1564847) (lf 1564847)) (node (lf 1974385) (lf 81370034814996) (lf 1974385) (lf 1974385)) (lf 3359067)) (node (node (lf 1826971) (lf 123158993305640) (lf 1826971) (lf 1826971)) (node (lf 113813078204559) (lf 127556167467050) (lf 113813078204559) (lf 113813078204559)) (node (lf 13872496543863466164280) (lf 9002812839971183280166) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 981874338628845584))) (node (node (node (lf 11208417415) (lf 117661435715670) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664227982) (lf 119860592590926) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1827035) (lf 1099005865245966440) (lf 1827035) (lf 1827035)) (lf 17249018081)) (node (node (lf 5570453523) (lf 819738698689347608) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023577) (lf 909832137216704520) (lf 66524816023577) (lf 66524816023577)) (node (lf 66528037642281) (lf 101158828146700) (lf 66528037642281) (lf 66528037642281)) (lf 3506487)) (node (node (lf 3959660571) (lf 13691486236) (lf 3959660571) (lf 3959660571)) (node (lf 1630403) (lf 1044957719029415956) (lf 1630403) (lf 1630403)) (node (lf 16577896691) (lf 8560172037099036901396) (lf 16577896691) (lf 16577896691)) (lf 3162467)) (node (node (lf 6510092321) (lf 12483723322) (lf 6510092321) (lf 6510092321)) (node (lf 12470512451469747699730) (lf 882810542673657912) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8389615707) (lf 1098969576328888358) (lf 8389615707) (lf 8389615707)) (lf 10940022812))) (node (node (node (lf 83572078723204) (lf 1135030262339436640) (lf 83572078723204) (lf 83572078723204)) (node (lf 133602945179827) (lf 136355548954736) (lf 133602945179827) (lf 133602945179827)) (node (lf 876579) (lf 666607517815701512) (lf 876579) (lf 876579)) (lf 3260681)) (node (node (lf 1243008891726479364) (lf 9297996766251510611992) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1116998273120780440) (lf 12818087948) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 8255266859) (lf 1098976173398310924) (lf 8255266859) (lf 8255266859)) (lf 3195205)) (node (node (lf 51129237069845) (lf 8043744272225569259548) (lf 51129237069845) (lf 51129237069845)) (node (lf 12027664488512300269574) (lf 122609640030244) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104933028083) (lf 1044926379994693668) (lf 139104933028083) (lf 139104933028083)) (lf 3252619)) (node (node (lf 417827) (lf 138552156782716) (lf 417827) (lf 417827)) (node (lf 1761367) (lf 122609640030268) (lf 1761367) (lf 1761367)) (node (lf 68727732084797) (lf 9002920932959310135346) (lf 68727732084797) (lf 68727732084797)) (lf 119857706909736))))))
set_option maxRecDepth 524288 in
private def p22757 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dfc39247198efe1c62343c77f0d0d1c8e3c687228ebf1e2c3af46698f1619a2395c78b0e55187e3cf861e8f331e8c30f47658f42187a3b1c79d0c3d1d863cc861e89031d84240475f8ebe1202353c76509011a963b18480835b1a940d646a38d4e06b2350c6a3035919de35081ac801f19dc00746738ce6003a337c66f001d19a6334800e86230ccc188431386660c4a21ac457086910c622b8430880f1164203440b88b2102a204c4590811103622c840c8777116c1dd439986b20e621cec35907390f861ad83e088d711542354ed183be3b424ccc33b1331020e22f808286a70ce41a94ec784023b1a758c2f10cf139f632a8e7c9d2b14047584e838ada3a5272fc3551cbd39ee1998e7a9ce30d5c7384e7786ba39da724c45f1d05097e19f825e8793118c1e4437586ba0dd221ec45f08790ebe1b083ae87530d841d443c388c60f0a1e0c46307810f1e23183c6858b0cf416242c9867a0b22165c33d05950c6619d8318862f0cec18b42278402089a111c201044508a61008228850f080c143428b84060a2a1f5c36307d50886100822087230d7c1c8441388c2104a161c33d05850b1e19e82c6851f080c147428984060a22146c20305190e3e1af838e87170d7c1c5438d86be0e321d5c36107550eb61b083ac888b117c222444188be110221fc45f087d110e22f844289330d84724446d88ba11b21c9c35f0725007e24c801e9cc30cf47304ee5828a1d5c34cc7850d31089626882249dc73aac1b74ee1891a165a35ec7850d793b7e36f873b8eb61cea36dc7850db53b762bc836f1db71c143bd4ed981aa0db276bc6930ef53b5626784c70bad0e4e03184d107253b4e10185ed0bce0a3a768c4550caa11aa761ced11d862394168899a9d870b6c7614ed19202281416a89a89d9f12a427849ad83be26b2766c1e902b526662f6831891eb131c27848e3867a04bc16147838f0a1e0a46fc8f51332238c16988de93330b7c16c899891eb0b8416b82dd11e9320665d8c71031a3202483c9071d973b2c0c8819318c53b2e63f818d18dd34d626384ec920f31e4635818f19710db61aa803701fa3aac1b648e9920e23a2504c91700d6230a4d6c4550caa11ac740834a891f34d467b818d1ba1007e247801f044d0c6e19d831a933f06bc0dc815a920f241c16d82d1133d241e4d682d5141123ee0db81c302b523a647d88e9059e241a764c01b00f13b1e02b82269d8b133c265863e84ef07fc13b43538cb60d4a761c8f7059e2402760c76b0d031d443404ebf8076054403f4ebd859204bc099807e9d77080426382228cf30ce40f583528ab3029c12c44bd897a15641578481043619e43b2431d86760c7275cc33b0bda0c7275bc49f09c93ad60fe8089048d279e0fe80890495276e24f836c91e71afc34248eb91d623cc4eb82df13b523ce16882d913cd23ae47988eb05a623b2360c3590a021b047584eb3867615842b183189d6307f4048824a8e0b1d443824eaf81ae00d472d8e5301f91a4e3a886929d5b0d540c78e5f1cea3aae38386958dda1a52754c48b091a17e2728c4d11ca13a9e318862d0c56087c16581c104bd3a9619c866503e60d4a751c66508d93a862958337014e095a74fc64906913a761af846308c20e4a367c78b0d9d3a6e0f48e998172033274bce97046e08c46bb4e979b8608b46c7457f893615fc2944e9581e20faa15ac335056919ee33d86fe9cfb0cc473e436b805a0daa112c20100c6097411248c787a20f2c4634e858662194473f8e851d271bbc363c79b0d8d3a460da81c5019906ae2ce81aa8bd317a42f3849a9d1f08041124e5184023942746c33906a53a2e255858b09d93a2625585cd09d93a1e0b084329d0b14ac1088258878b118c05f83c49d0717bc1f284409d031bdc3acc75b0eb139fe19a82cf1cfb077c1a641ab866a0844295825903560ada73dc5e502c60c4273cc45f067617dc31f4e77807e0dd20d1c58b0c2906860d081af034539d606a80fe9ce70b6c16a8a06841712841054e71897e01441c14e6f845a39b61048e6b80da39a6355867b8f1a19ea733c13900dd3996063809c86cf0d541b3420783f2081a106c1f900620832731c1f904190dbe1aa836e8ce319c43bc857a9cc316c409a82c68e2b1c543c586fc9cbf128c01b836e9cbb035c07f4e5b894a083272cc1d3035a11ac350879b0ea5395e1ad855501ae0f8272ac0ff1ca71abc348c76d0d213936091859b0292170434d875b0f0d1e0619a81210b3a0adc2e086d98db21e6c3c040838bd61102040c08300220202071c5c50ba218fa070c0e301c207221e2c53b07891da610182951c991c5e09782e702b51aee23183c48cf319e435d46b98d721c463a887108e171ddc384c78b0e2919ae3358708800f001c002870a8d7f1e2c35f46d38da61c5a397c6710e5d1c7625c83808cdb19b43b4470b860a155c13c46d58ce21b52369c66d0e151b061cd86750d891ade3c686b68ceb19d438e46b58f161ad2098c6d30efe1b02096c1330262008a095c12d0256008a728c063044d393e22f839f07890d2e198834a9c9b03942b1828a9c9706c40dc819e9c93059c0b583ac9c8f12742dd85749c8b06cc0dd819e841307e41044e4394aa0f4445c436986aa0da2720ce411c86009c0158ccc9c87390463a803118c53906014802f006a319271fc1df0691) (q (ReplayFast.packedGroup 6 0x6b2445c88b05a622327dfc0d51f7d3fa600882209fcf129462f4fe58ce61ac27f1c631037a0fb42204fe1867a0cfc7efc4d100c608a25ccc33d067e3aea5c7c035027e3efa5b2c5fb0af52cf65c78b3d16ca0fdc5cc4b6596ca3f7601c84a71e3d3f6e04586b10d16028278fcf1f1cc53f5625c837c9757103c5d2c05907212e5e048850107392e3e5d28b6503f23f545d5877f16ca2e3c01a86b10d262e5a7ecc5cd1faf152c2794fd596ca00d41fa8b99094e3f543588e629fab2d9425380350e0a0dba5cbcb9701fd3f4e0c680fe9743054c17f4b9783222e5a5c7c0d701aa2e847e78b8e9fa304e417f4fcf86760cf4078c0f10ada0a3a7e6c5070a513f2e01e83749f933f141024fc780060014125813104f13f16358868b01393d8e2ce8f6f0c963d8a7e1c5630511278618f89e09f83022405046ad8d0e1ab276fc33d0672054c4a5c5cf05f924fe76f8f78927b24fc49e832112953efe07e8e5304153ef625c804907053eee01a8fb981fa394c1044fb78c5218dc1fa85d69ee700e47b94fb5898a0e427d2c33d067227667d289d89f671db42bc4fb18eda1aba7d7cfa105f53eb625285571f5715e47d4c77d0d66398a7d3cedf08193e967d282cf05aa23b27d2c8dd05a226427d1c42105f13e86314833d0c6e0ce42eb815305f13e7e2e782fa9f3b0cf419f8f9b80ae0882199c3330bc21d827ccc9e30642277a7cbc6f90f313e567ca8f9714c20f3c45f4f9787a20f2c45d4f959182298c1e68a789f2725044fc832313bd3e4601c8f8f9e420d9a2b3c56b0acd3e362f0860a9f1700d41024f898cc63baa7c3c1e3033d3e160158237094a39a60378e6904113e0e023802d00de19ec1b44f8182ea17dc22046098c8e18227bfc0b3016a008a7bec07700ea008a188c15f0bc20c427bdc5af05953de62d08129056d065e22681969eef048c2cd840a9eeb09bc2b882a09ee7129c1b74f718796259a7b7c2d90242167415b4f6d826a104a7b5c44711b503be2cd85bc81d703bc07581c89ed304640cc4f25867605a40e44a65918629fc1e78a6482cb3c940b280229ecf14ec05f83c6874302ec1d04eef87a229ea189c3130dcf1b9c37844f583be3bba279c4f3090613d2088c1290b4206b436f82b48207040c088802282831a8434c81408b2f12bc2cb4f65808e086a0b2c165020e066a0d4c1a906211d5607282868c1311ac3aa86089ec71b843cc4f61873e3d7e310862508863d760dd86ba9eb71a643504e6f808e12ec7374f598376110a7abc03306de3d5604e8f538d1a1c1a7a8c66d0dfd3afe02c8ebe9e333c641a64f4f807639d40114f4d889a26b27a5c6990de60d327a4c1f30f253d1e32c846c9e5b079c7964f458696065c34f86f69e8714fc1364f1f9e3e0dba774c6591dd13cbe0af8f2e82cf05940b380229e5f0c8c7974f418242052279fc16b033d3cf620f80808b5316a431f45678ace18fa12bc53104ad3cee2728f398cda1aaa79bc6750d493cd63348f338d52398a781c3251e053a1e1918e869e63057c797c5e106253cb6331846c9e571924794c34b0c163c9e3bc86f08ec71d8c39c840c9def05ac77b4f25822e066a791c6591dd53c861048f1f8d661c1a78ec1c102b53c6e1a48f198d36052278bc12d05913c5628c849a9e271684094840c9d0f178422686471d0d3c4609782c69e1f058c2194f0d825e0b22785c0571d1d3c262638e8e9e0f05640404f0582460522781c64906953c060b584429dff13441c84efd8376033277dc16108963be62ef84329def0e7c2214ef583c204340cd43a18742025a779c1d11de3194c1a54eef8caa0d2a776c4ab09e11dd637c87749dd707c42364ee983ce11b234dc69b0ded3b9e73a807c9d7b099c0404eaf8a620962756c4c71d8d3a8e07f800d01413a7e2358e878c161d563bc87549cff1de43054e7580a601540e44e6f8ce61a9272dc4a909d939660d687649c7f128c76e4d35895234d23c2c5df0f09276e32388e9889a11aa2bfc4af0afd1e8e22a8e588f430cf475e44bd83f612f20d5c2d703551e7e0158e6e8f030b643c0479d805a276a360c0910d81156619b85588f37237c474479388ba3a8a3c8c3311d3d1e360fc8eae86d70d541b5478b806e3ab23c2c4571d0d1c761ab871c8eff00d472d4773894a398a105c1f904151d6e32a8e7e8ea300dc73a41a38cae068a139c1ff04e508160fc8204869b0cc41a64257866e095a125c1fd049509260fe824886fb0d5c1be438386ae0e0a15bc335056d086e0fd821a843307ec10c4259866e09621cdc35907350ace19a82b284ab0cdc12a424783fa091a13cc1ff04f109d60ff82748e8f0cc471f434986620d221a3c331068d0d1619883448df700dc1b443df86b60f7a1bfc35706fd0e061ab838087bb0d6c1ee443388ae10ca351c6fb0d451be637d86f88dd31bec37446e18df61b82366c6fb0d991a7637d869c835b1d6c0d6469f8eb61a7a38fc75b0e3d1bb63ad87468d371d6c34d400f8dda003a359c6ed0d651a36376868c8d071bb434146738ea219ca345c7510d151cc63a887308ee31dcc3b846c98ee61b2239cc7850e711de63c987908e831e4c3a046e78f261b9a3b0c79b0ec119de3cd86768e7f1e6c39f47358f361cd2372c79b0dc91db63b687788e9f1db43a746eb8eda1baa371c76d0dc51d363bf874c8e4b) (ReplayFast.packedGroup 6 0xf8280ac18f1995404e262838ea02303fc3488688a01f39741f0872b0d1d31ee316843c8e630e4463d46d78e621b5a806c3df00160e0a805c18d1cb940160c68e551cc53ce679c820881bb022c04e408786b603740438668a00712e4024838095b712e456d4ffd8572089a7b2c4bb1ec93fee34a80fc9ff316c47b64ff382e20c5a7d2c0df04f23e947314fc79f8e11cc10386a90d7e1b3c7f94fc784ea3f1c36a86af04093fde01a830501aa092c36186bf0daa1aa413c84731cc53fce13a827308fa00341254fe995fe3f745894fe1894e3f4601c8e629f5f12942ab820904ee3e9636786a89e8b3c0c33b86ee93ab07447a249c581be15741f047898df21e224c7c9c5131e27527cfc33d06720be24c7c211131d023632785bd0f121be41a6404b8c9e0d32007c1fb011a012c0074c1b88520f82605c15101012c2e09f836c8f0f2bfc13782870f0e129c2529001184a0a4c14a8bdf17e22d24115803516163e2c3588693183603fa587c6b30efd237e243848d09e11e1e5878af90f0e3e947cf88de9617033c60548df850e00e411582090d621abc3b686931f9e0cf419c8b2f1642035c07e813916162ccc2aa88df0af12c2e09c833d0672172c3cd47879f4a2c3c7cf87869547011c33d478795f20a1c01c8fcf03f62a8c5908b0b1f522ccc3c3877e9f530cec19e856305260a227d2cb0f1f4a2d223c3c55501ae0d6c14381fb065e1aa435886af0e561a4c3b683df07c2397407e85790af6166c09185df089605840e686430b8239343c380470dda06b4334808f08653e965f880351f9e305473186b10d26397460dc19118352c3e5878b129f470c842bb4b2984d613ba587c0391f520cf44a585510ed22ccc587857b0c0a2ca27d0c5bb0af13e7e5898039050e08bc7c74f9d88520e727c2c18f1f813cee359820695b7012456d4b3d867e0ce41364287850e2cf47ce8e91067e0ce478fc51f04d93b060368ec109c53b6604885011d0b0edc1cd4c538972138a369c6d3073530de19f83391d2209b2608c0b11d090a1e59e8b99050d302e06b833b067a3f3c147856318a52dae21285550b6a15e2388c089176519ee016836f0cf601b2338c7110d490eae338870e850f3fa414382fd85fa128424f8b7685fb30842538b82850f3fa459e82fd050e3e741d54adf8db61a821d5cfe1186e3084577804900720cf419f82210446400c00c848b09662f545df8e63180a1aa418286bf0cd63a541c08c45076a0eaa4efc0d7032203fa143cb3d1fd20bf41438adf13bd2ce6245852895bf2cf47f48adf0b6a0cf419f8f9d044612cc59c8b6b047616445794b6b80722daa59cc33f167a0cf411184831f3a3fa46128ad50b1a08ec59c4adf8b6a0cf419f8f9d044612cc56f8ad504763cec7f94adf80722b7c5b5c2090d5619b475b49df967a3fa417e8c1113be0bf47c88adf80720d540fc823b1f3a400c7fd8ac90aae2b1c73186a90cd61d7c2808ade93bf3fa459e8b6b167a3fa460589df0411302e355866d167a3f847f48c0b09723b642724edf8546252c14d4ed98d621a0459e8fe118160cf419c85bb17be3e7456a802b1fa22b32608cb3d1fd20bf41438f1f1fd22cf461284af0b262ce45b5c23b1ff92ce659e8fe11fd2302c25c833d067e081c35486ab0cd619b4271853f0a52122c28382291822010c56dc3b70701277e0158ffc92970cec19e88eb81ca0a3a17ec28716ee0bf480188eb16d604e40898ada91d70cf419c879b05fe2dba17ec5b51f3a2b04801802d16d616441b78b870e06155c7d9428792962ddc4ef82870842252c5bb89df050e173c4a58fa516dd0a1e19e8339050e23ac17e8b6e850f2ddc1438b6b02723b641fc8b3893bf2e0c1438b6b067a0ce45c389df13ee16ec5b782fd0272054c56dced91671277e1438b6b0c520cf431b83390bae3e8417c8edf1671252e7f0894b13be30dc605835500723e747cf8ada93bf0cf419f83392016277c62f8fa31f5e04e41108f9d05f6010c5778f8517d53ebe19e833911d60bf45f54fa393be0a1c5ea86290c6e175c19e83391f5e0be45ae8edf82723b624efc33d0672277c7d1833d06720bea566c04900dd277e01c83570c5218dc2eb89f71f3a3e7c57985bb1599252e7f0900d13be00d47f08355129630dc76f8f9f8476082435887050f393b7e7f08ff89297401419e8339129640447c882391f3a3e7c566494b81aa01247fb8edf17d60db419e83390272252a76fc035027e08dc73449dfa01e401476f8ff7177e301419d830513bd3b7e76f90119f3a2bba76fd00f1f2208e47ce8acd1dbe2af2807cfe1201b302c805cc211ffa12e419e8339047600ac02482090d621aac340866d00de139409c90098b6a23ac17e8bdea00f19a43428098a00b0a1c5ea8f9104763e745644faf867a0ce47d74ff7807208ec7fb836ea0070cec19e833f0442006c147848d04450a1e19d833d067e0a24143848d003608a2800c33b067a30947e18bca9fff022404e4ffd9f3a2b5256fcfe1067a0cfc11082231f3a010c00c848b15b62b7c1d583b50e393fee7f0833d067e12cc25c822900ae2b6a78fc0391e3d3fe67ce8ada9fef00ac7904ff58e761d927f9c02b04153fa659e8fe9067e0cf424182229fe300441ba4fe99fd22cf27f7c50107353fa619e833f1fd20dd27f6c4a11e76082a7f5c45b0162))) (q (ReplayFast.packedGroup 6 0x1392352c49f06de1c1c34185bb0d4a04e40a98acf047601ba34bc45f00ce05442bc85b70b760ecc48f8147076e1a5c39a840c8ceb11f457884e1096a00cc007849f06de1c0c3b686750af20544352c45d08c23dc233acaf109c212d4019800f093e0dbc214808b0dfe19b4381876d0e0e1a3422e846108be2b0c53886750b6a16ec212815316e119d623e84750aea29d42728421089a2444035809a896b003c22e8461182630a425a85b50b762f5c5f0460188c2118c25d84b917360e4c60744b598520fc460c800f1556114c5bc81f9096a14045da44b58852155424e83591f3a1c6c33a876d0e5e1a942ba83dd07c212d425b84b90bfa1804093876298b318145fa4c518522067c08e442f885e10b472c4c478076053c611c05700fd2f062308463175a0e4c61d4b8588c2117c66044e195e2003c62e8b8507ee307c24e836f0dfe19b45e085b507662d7c22e846309c2293c1e58a5497832bc40078c5d170a0fdc60f849d06de1bfc336845d08c22f042dd8c229783003c5af849d08ba11842728bc115da08f4611cbe917af054c2124bc188ba11840a88424970b00cc1fb8c1e96bf118423184bb09722cc65d3839318692bc600783f916a62d6c0458b3b00620834358868b01422ade0c98b46841b12841064a9d885227124bec56301ca0a54146492183260282007c92118462cc40198369001e31645af87070d1a25f45e0400f87f2003a4becb311242308c0198f84924b29ac1e58a6c92430fd4007455b80a212fc1c043a98aaa249472e400f801e308c2ad8b31036e06fc22f83ed07ee31646288b5f0336063c1d48c470852258a1d4c45f08c60ec41d484851f951ba622f8463076e10a44be455b801e308c5788c591662071c0db81bf07ee2d7c0cd818f019a031c44b400f970a3184251836f0e061db400785550ab615e2344c1391ee1156e2da8689027211742308424801f248463084a306de1c0c3b686fd0d9e1c1c3448ab708c2114c22f8c5106c63a0c5eb8ffb0aae1a5425183550ea203542bd8579039a05842ad827904ee112c218832302421d0c3a486db0dd21a8c7b7800f1e61248663084a306de1c0c3b687070d2a1bf436783550d122adc230845f124231441b18e8317ae07fc2ab8c5907e22d7c3a880d50af207340bf8277153a11342bd4a9d88ba1184229845f08c62a7c54e81291eee02bc80dc7390d4124864908c589dcb3b9423549219242318280ac2e11c992486251836f0aaa1a2438189210eda128c09c845d08c215d47b8c5b508493dae02c8e9c9deb11842318ae68d131a245984c0793fa250c22489fa91a7035407e46898d12234c1f78c5091a70fe462c8f6b188e10a446981bf1dea117c5af818f12c51a2662c8f6b188e022c7b88c0716be063c05086890d224052603cf711ed6311c630808b07ee308c2518c0706dd3dc601780331ee22d7a80cc0d701f14056017818f02013fee1f88b5e9ed73dac5984f7187ee308a7b5c45f08c631d428383b1075e308c62c808500660da4603c7070d1a02840c98c069ea31a4438183689e6700dc72f8f299ff61c1a057c0ab015e19a2469cc5911a6117422f84f7036e06fc0cf4eff88c2117c64648d391a618bc31383f90c293bf61168f8291a7301c62c81b7037e2d7c0ce81910a4e234a76bc62f0c4e24a62c98614924b3b5c2bd49218c0a301a27bc4f712522484226892492531124225892884af02c412b496f831e25ba755cc8d07f92e1601c8b8492ff118422f8447089a25fa665ceab01f119f6343867c998b0274343866e9987194c1a34cc181ce0faa584c46108be033c06b80d5164a2c242b683ea991b0d8c7414c7f84ce0c0263ecb1b07262c0a63ac45f08c62c3e28383a895cf01641c648fd8c8e183a46ac5f702ea0c723cac325064623f2399c6490bbe3ca22adc55b0bc209e2398c0631dfd1a9e7b8896089ef23547b588d686f73d4427141fd835e3bf20c1c65f1dd505ee66281fd02f600f401f8c7501ae15541b9802500260dec64683ad084e0f84399869503050dee01e803f18ea00946654183a016322a0bdc02506f6331425284f7200a07e42aa803d06b61dfc3c686a90d621abc39586930eda0f841ef8e5d0af615e422b8123030605ec0c786430bbe166c30587950f2e1ce4376840d0866022c339804d15ce06b227bc37b198a12940fe855506e600f401f80250026398c354872b07c2109c1d68c7d085231fa1bdccc5007e00f406b84a50aaa009473186af0eda15ec1bd860518fd0dee01f803d01ae31e20feccc5007a00fc01284f70a0e07f406b8c7518fa1dcc35487091f3a31fa0feccc50a0e155401e803f004a00440fe8c7518fa07e4252808b1e66122c27b835b0e561d7c33483df07fe0dec39843798af216d427841fd998a00f40fe9015161e4054252803d03fa141c24584f70aaa0dcc008835b0e661a9c1ef83ff072233041bc8a4f0a6e0f02660c01109160ffc1c88507007a009466090191985405601e850709ee155464690150e5a1c646478f9d81163e7280ac03d07c210a464741fd83f207f46434ccba032323a662c03d19963314649803f1906035c1b980250026141c1d68427202a1cac1f08473200a32f280ac03d007e320c06b80250d1e405407f4ccb807a00fc64180251996406604580d7031e10a407f868f0e121cac1ce901788fa) (q (ReplayFast.packedGroup 6 0x64430283a8827b02ac1fa860081571d8c01b84b909760e0c166879f096e11bc23b847908f612cc230845308c60e5c5e0836f0dfa1c1c39586950dbe0e4c74e8ef500861a7415b8b931dfe0a4c34b80d707c20f7c1b680ff0cd20584091840d027a2264055901a8dbf1d8c01b846f070612e425d839717820dbc37e86cf059a12dc23b84b3173a1364763869d056e2f3c2b182930516006c11342b7806e0dbc37e872b0d9e03541b6827702760adc36f83ef0e761a5c20683de89b30a9415c8bcf01aa09da1cbc763006e13641cb479f88c2118c5578393154d1366237847709b11d8e25c84bb08de11dc26a80a1072e0fe401c8bc109b33b741b784d91e411cd67d882088e2b2e7402b8ffc8e2700d407e45e3979e0e4c5c94383897612e427e87131dfe0e0c34e85e300521a5c06b87348d2f11842318ba3072630c22f1c5e309aa0e722f1c4bb097213f4313863509aa2f042eb85bb13ee178c05081130d2d178e313863509aa175c1c1845d08c203d447d84248707189c22e84610c6a13543cf85e30e261c541c183f50c023bfc25c8ef50ec630c244cc45d08c628042248b5e8ec71d8c06b84bb09722d7c44c80ff031e13e244cc46f1dc51e7e3898eff09723bd4618871507061d8c06b84bb09fa11bc09c80fd0d221a4c381877b0f3e2f041fa836f0c011e7e23784771f411d8e01a83968e2b054434b4713897612e425981c30c6a0b1c38983830e2a2e743b180291d8e2b723b1c4bb09721c545ce81c30c6a0b1c2598ec70e260e0c25c84bb09fa1c545e780d50d3a1cd609f84b9097611bc23b8b0b01fa180434983f50ef63e845e0471589661a92389c1c30c6a0b1c25d84b909fa11bc259839704721a5c09c81510d3a00ac10486b10d021a945ce806f0086089a352c46108c60e2a34ec46108c62b741c98ac48d2f0fe426a862708ba118431a85e38bae109227ec46108c62f8c1c98b9489f311842318c7c89c3011c734442b845e08ec562439788c2118c1cb439d87f202821cdc6830e25028657e804d801e117c231804d080e31d428383b1075e0214050839b08562ef45da839d17621c1c3468920885710ac22f84630a0e0ebc00c801318ea0ec40078b79073a1c1c3468fff01822b0c25ac15100f110ae63a83b1001e071c22e81b7037e118c03380cd08561a34383839d183e031c5fa819f0326226c44c851f07962272215c0c71ffd02865a6849f00660dbc383868d0856028223fc5551f4111d62aa8578885f011c3cf442d8e0e1a347ff44078062003c250842d0e0e0dbc203442d801e1acc106442b956e2d6a203c45f009a118c28383af010a31d41d8800f183e101c34586b10419101e01880a103262fd2200c3b70ab50f6e367827487733bd45bd439d893e0dba1cdc03316f10e5e25d84b906fb2d9c1c98b7a8317077c32a834d1d023b42062cf5306dd030e0ac8424809b003c23081b7037e114c2318af1009a2d6c5a98aa503362d8c1ac808b093a030c5a6803306de1bf438386ff0d6a1c24341868d0cda0e0c0c5839d08fe13e427e8397169e0e4c77a8b3f157e011c06282350cd23adc037821b024a16dc2dd85b906fa05121cbcb6316b62d3424e803306de1bf4384808b036e06fc0cd818b076e0e620c5c383093a00cc1b787030eda1bf43358359154a1184229845f085210b45ab83631d062d040ff8557031616dc2dc875f09f20e5c3b2873b0736101c205804f07010e6e22e846108c62a6c224897a8707118423184bb09722cfc1c98b4e8317155c2ba81438c0a2d1a093c969089229ea061c3ed16ae10a40e381b708be049c5a78ef5157e0334061412788be118c1db8a5e809b0fdc02640c3818e22f2026c4e115e2003c1f884b506aa127c019804d018630fc625855506de1bf4093875f03f22df2093c46108c612ec25c8b9f072630b2061c033001e127c1aa83f108c2114c231808b03162acc62a81430f3a030c37e87070dfe19ac35a87090d061a34336839d0736031421683db024e30c41c98ba30976011c7b282191f061394271859d0a5604842dc842e824f12e402483b9024e0e0a1edc23b16fd062e0198f9d0e2a0dba0a1c00f093e0fc45728ef506de30c437e87091d0901361f8804d187e14045dd412789ca01bc2db85b91fea3dda061c033093e0dbc383868d01850136093804d02862b82061c0c301390316019818b018a026a0a1c1c7036e031c1d980cd11710136578812718962ac427084b50066003c24f836f0e061db437e872b0cd611fc23e847506aa114c34b85e308563bd4616804d0a5a050c1ed8401080602bc1d9869d088e15d42dc876508d206b234ec45d14a90df634e8798828711f423a900c809b3bd4616815100ce2ac422e845308c60df41c08403009a0ecc543891b08d23d6c0a146978066127c1b787030eda1c1c34686fd0e56117c23189c507c22f4400680cf0d2e0ecc542469782a200ec22e845f0af216ec5f28291076604745478179079a026a093c4e115e212d4019800f093e0dbc37e872b08fa189c22e8461036e06fc31a8429153a0f84067812717b22e2c34b8af7007605442128c510bad1a5e38386b3006619d611d820a824f11f457884e1096a00cc007849f06de1bf4395842907c20f74093800b0e12022c1cc86ff0cda1c0c3b684750cea1a5c35285750c0a2b4c397c49f0476) (ReplayFast.packedGroup 6 0xf2c51b4ed182320a8a5ddc6530a8528ce1cf83c2945f194c2a187751de1260e0d881c10199235e0ec81d703a2235a4a8c98306420c944a84983945e0c7c4c144318bbe058422584308c7318e41474987851e0a824aac98706420c944aa4987930e0c7c5194a4b879a28da494c051043523a608c81a0916f190c47448938b0e0a8236ec6c90db91e261908325112503be3c480ee916718b43128928912b075c0e688949163140c29448ad8a46126a455c8ad13ee0b4c455488f84f63b4418d488b911e222c16f82d91161223e45b888f05a222ca515c1af08d904160828198921b24344894a1f84f63fca31cc63b0c7203a45dd495b92b6287c1918a4a929f28ac4bc8321129d28ae5fa831f145528b618f8a2c9e430c844a6428b8ac60a2a78dc0b9078539b60158e6c8693193c1a44e6b805639ac1024f03947e29fc16f891483b3077c0e981d911a128864fc89f3088e27c229ec4830a792576526895d06462882507c1230242283a482c905039a256a77ac64f0ca629fa29ec4850a793b7609487a29da306e41634ec7823e0b2a4fdc44713f51e8e22481610f451cee39d86f6921b0f2c48646d9898213ba04fc6d9013d3ade24684930a793ac60af897a82670b1c16281331d1d2e7e5cf86a09d3b1d5c2354e8585963a0e0dc831a87cb0f941cf843c9d0309ec18d4e558402080c1624cc1805639ac20346018a72180263ec2830635186613f82c68b870b4c04f45bf8b8618642df4c758b361702630c3ed0825315609a82ca98a30bb42eb439b80923ef41cd806c985b01641e14c1b84f60a825fac44d064a1d1a5ebc1b905950ad609082b4881b166c2064bd180720dba5e0c59d05b217025ddc0ed03912ede1f18424976b00ac20380491cd52ec609a82c88f23074419287908e831d0437841a5806206947ff4ba98062000c0d2c6ad0411052e2ea84f2828f052c0d28146973f1b6c15a4b95921628d416f8a589727193c0eb8f1a971f05d418d4b8d80c63a3a1a4c1d706922dee3c485c088230184208839096bf004c00c807e968f1674585c1211cb12bc602b805505950476070811c8e8f3b447408746959f03ac1f540a382260a8a04fc59d0b81000e0518003013d2b1602c9012956f078c0cc4ab380b20e3a558c37b06dd2abe06a847e955715747d2411188b20442553c49d1f412a9601a8fbe832f074c0cb46df81da1b7a344c1d30d112a760188208953700d41044a5f805e402a500c03306dd25ee19b8fea8f0319343c046978b621a5a188c323062124fe0e88f029243079c79f479383de1e4a3bfc1f90efd1d1e32a8746923f196c758491b827a2ea2488c911123620e418f87ea92370c8419287da922320a442483230fb923ee25585cb11e922f626084c30c7d22762568fca856b167415a489b87c622660b584408ffb01841c6405d80ba07223cfc3d114ad1e760f180b50391086625d82188ec71c541438beb177e2f5418282a71f8d1c56143822f04562faa36fc1bf037a0a362b3828c8d4b118c05c81c88d3b075c0a2469787de3db2344c44908d519d60e881db03ae221a300c5370935178e1cf8f610b4311b40d781b3088618b435d456d83c63a6227ec1e51d1906560e9819489f3193407743a9806a0ea223fc55704ed11e622e845f14e2258c2268a7688ef035c60d436d89aa0e741fa836d16f212841f78c1901ae00d458b900517e90e4e01a8e5504110db626a83f9014200dc24f836f0e0e1acc34a836d1fa2035c01b8b011fa62dd21b6c49f07de1354592804d005e0dbc38386b3093e0fbc7e88b7e86c72e040c88b74827b135409e804d160504f65d38363173604f424f836f0e0e1a34581818f06d90e0e21490171f390db67e08b8c86c70d8c5d18ba7003e0db45cf837d876231d21b6c45f08c60edc2148a5e86c70fb45cd849f027a0fb45cd846108be0d8c7418b9306fa11741f78bad0aae0db43448edc86fb118422f80d701aa2e8c6468b92827b00e45b3401f803e04f21afc0c7013504f6230846306f9007e26a847708fe0e0c34e802b04761284230846304121aa435886af0d9e1cac34987050eda2e3c7dc80ff06be13f409d8393003e04f423c86970ada13e47d783ef178115b623087fd0f3a0fb460744f9927e102223cc55d04ee0f7c7bc85a11f4d007e231846107260e0c34e8eff05721a5c00f835b0f3a303c1fa8bc108f215ec1f0844b186911fe06b80d508fe1a5c2b6813c86bf2e741af83830d3a08ec01584a104121abc3b6845d08c22e3c7dc84fd027210942da85cf178211e42bc4407805619d21c1cef517f23bd427c8b7b0706123426a84a1080e11fc26cc035200911fe230845f019e035c1f5869688f3118422f85550aae1a5c741813c87073dac5bd84f91ed613646078479027a0e0c27e823909423bfc34b803104121abc3b683f508fe2f0226cc479027a0e0c27e8239096712847c844799ed62e7402b81c30c6a09bc23c82c7044d11e67b58b9d1d8e3c2c23c8b7a88f7056403f447988f200d4250824d173a13e45db80891cc61aa435f86cf049211f426c447989aa11de02684f887073dac38a413d88c2118c2f140ab897212ec25984d5070602ac30086a5173a0e5c34e813d08df0fdc050439782b200f4611413d805212e425d80ab0c020fb434b84bb097212cc3528bf9027a2f042378b5f056f)))) (q (q (ReplayFast.packedGroup 6 0x622a8459000203ac5454001800203ac7a4861d034e186c22c8a45083a107c5468115123903ae22d845907a603ac1cf8a5c87a703ac20a8455073e116c53040eb81d61ca208ac2df02290dfe22a845714e10da605c83c681d7115c22a841514e1010e1318a1880032dec25a83b316f6000424e845708aa03ac1b386fd0e0619ac3a78fd5008630cc58c845103262fda021c001093a0d9c37e872b06d21bfc391837f156a1c6c0218c4c86ff1154000849d06ce1c0c3a78457089e1814588849d06ce1bf4395836907ba031c5688aa900862ff2075c00116f612d422b8455162a30741bf8c0d01d62b5c1e987210e4e1cac3a7836908a21d2c60b437f9faa1c3c3a78aea81d73074556845708aa010c60b83690e5a1d34228818f06fd010e02c845708a6116422a840f17562b9c246839f077e2a7c1f580eb083e0054021407b818201ea575cb3503262fca25acb7b076212d238dcb2b07a62baa25ac4b500010f4e22d845507a512d622b845507ee0fb457d872d06d22c8c6268c3d16aa12d40c7871b0e9e114257dc45708aa1d345a88b2b15f611440c88b1096a31d3438c845708aa12d46208b9f16a12dee22a8683082a29521e9c0c707a5151e2a3863e96c300c43b94b4b80b201fa59ac45708aa114257ac03d16f529a60c7895e8e97063c1f88b4a8e53115c22c8a688e03116c22c8a5c8d07116452844b588b6115c81a447b807612d21eec45b08aa0f4c380836686ff3afc5a543698aaa115c22c83dc808707c403d400186d2309c0008af5007a0dfc3a58b608003116c22a903300862fb4000823717110006394868300862fb41bf8b61027e30e4000404386fe2d84021872718922cd2021c04315ea116c22a90328087316c390866b00860da4613803d08f53f5622d84591fa9316e22d845507a603047834c0984722a6a1b4c37f16c200dc22b845518b60da4381874f08a20644604503581160e62624c45708aa1d3c62d8b9f831e11423a5c45b08ae11542588375166a0ec462d8c49031e022c22883990e121d2a073c0e700450dfe5cf8b8906fe2bd422d84551ee61bfc391903387a630e60638b3486ff00ec5c4845b08aa3dcc37e86ff0cd61c8c1e980c102a201e4021c45b08b2010c02c837f18712a8e1168aa2973f0fdc61344e1845a00ac270455d8aba09da036c02700d90f6e11582a7040a3f1c354847d07b5034606980d101aa2e7a818c8b914aa0f345275015867a169c31f4f158a1e3c527d5c1d500d64052031c0631f5513a627484e7093540be331853308da06cc1e34fab89a20e3a2b4c4a51f5515962b485650c7d1c9648588b900d626c2380c7250e01157e2b0855f0c7d03be0ed864f01de0d321f2c5ef07c93abe0588eaea05b16942d1849a915b144c456502b8cc20bcc27e440d85ea13ca039c123081901c61d383c8800301cc0008070a053141c1d75027899a18fa812c20104bd3e5e4fa88af079e27b271dcf97068d38d671a8e3d085238ea811c12f02b5408603e805300b20f1a5bdc05900f904565bd834c820b06cc0dd8ab7020a04547bf501f85e213f280ec58b0bad406e1b6800e8203129c06b8fba81f7040400280faa02f1314277501383f208b40238fe59fca08126fcc0d701aa37e2497c321125d26be4d18933063e26a24c2c931135e0c8c4d0495b864226124a8c95112b5293632886471499403653e8a3d064a25921d4c4a5075122560ea88948c3316ac30c42b585b20ad25d8c5eb1e012e362d88bb0943313445c64a078b260a8a4e0c9c11432281c5234a19859e0b7450c4a0785ae281a7f9cff3201a0b5c16e8a04a01b28541678a408a8b15147c2500b94f229cc2248966885b10b41b75005846608e46be4dc59b8a38741178d909ffb005400d807e9f5f005c00e807e95670f2c42b469b82921a6c1a243bd89920ef45594e3380ae3e9a6edc62d0c66104c0dc84409b4710e40bb4cf399c606346794d339b96365c1178e228137063c07f800d0135349e719822f1bb533ce6938d33045e357a671ccf319c608bc6894d379bae368c1178e309903241c640819304763ec2695c1f11d3132067ce8c8119f20634695822d1a6d327664e8faf047608b46ee4ffb8996088a7e8cfd11ec13fd66e08cad045a36327f9c9a913760b4c4cd4fef935226ec16f88e49fd709ec4cc4e3f8aae00cc71f499d935a26da473c8e713560b444ce49c1938226ac169899c8813048c2044fd3936626dc1e589b89fa31dd45dd4fc9816e03327dfc90d12293d4e7a98a569f7b02447f74c9d993a323c1178cc899f333a41168cf89b9308dc1168dc89f7308c46c04c6798ce08bc6384fb199d208d466e4faf9b5208d46be4c9199220bfa7d2c4a31b5535fe1518c9185720a82642cd7f1f4a3244642823319113e967d282390456327a7d2cfa5196535fe7d7823d046208dc6bf4faf9f5e35cc11a8d929f5f08ec1168dc69f4f132c7474fa5845e325a7d0c5550af53e767ce8cbb191608bc64c4f9d9f3a367c11a8d749f3b08b411d8dd29f0b13047b8c4a909dd3db651a82db1215361e6c38235047635c26c3cd87045a36da46bc0891f91076646b81d898c33184212490583ae0b7c7b041d983b224127b5c1df03ae244a778ca3d1de228fa7b2c4a103493d86329834c9eb7129c7c84f538796293a798ca11141b284c1e58a0c9de3) (q (ReplayFast.packedGroup 6 0x194c0a34ad1884201fa55ac661155b07bc7464aa98c5a18522eec33102c23d122edc5a7059112062ee85db09012a7e2ce82d30b792a3631586149517075c7b047778e561ddc7d043ab893a0eac38e4a4582461a72427c2e113ed0d8613d829886bb0d741b083b3109d0ace19282b29463044c178829893c3022c280824a8dcf1b9c18849d7837e18fa13cc5a7058904c6182827902623a524bec1f90062022c79a495d92fa25723d1c6470f45275613d82c5058618ac7414929897e24a24e1c2bf044d26fe7d8823b19f126960d78e8c86a707941a949a185e63a924cbc64b09be3eaa4c7c5330781262613d8086926b24d44df497d864a24f24aec9e11279256e0d0817692a7364c7ee8e1492972fd44994935926a2fd44e1491d84f60c02470c40f07f9228626685b117491e3617588e28ecb0f2c4d9475586423e323a7c65720391d3621b83fc8e97140c282863e8e6b149428a849a8e5b0a5c180472992ba1ca44a9832514611ca618f895a8e370c146de47118066127c25d8ab08dc7228c169889e82fb05f406980fe8dbb0b5c4eb46ad9dc603ea343c5b118a919ce0f590228cdf0064009807c8c13123424384ea8c071a4c07d45a982422b7c15a45778a660e1c1e342f78cc20bda2aec2d11e81138611d8bb488e73cec3be43db818209b21a1c4610b510cbe2b3828e8657121c294416f82de0f9c21f432984b63a3a189c4a714010b8e06b84d908e6403a073c03b01cd0ace324816108962752156c31f1de6057c18942ab8c9a3b7212ac5f118f90926295821104920952144c047093e19ea139c6610e35092636e82b2828f051c0eb8f4a848f037c2ae42178c6638cc16442158a0e0eb2103d0290765081625384a11c29050624f8fa4824b00c473186ad01310316062800281ef124424484ec81b712542448528810f169c163407b82ce0662002cbf117662ddc143833b067a00141828bcb01e21e1c60a871100620d6c0438c251f5225f42b18bdf16920a3c115818d01ae005400d820520261ac456a86930d1603dc04c813900f5021e002830517961e1c5bb8031067a0cec0788c1505120a1c25287730aaa1ac435786930eda1b8c52f8b490522252c5ef848d0456021c06d85b50b763b3c61040db9f460b8a043cb77000a0c145e58787067a0cec0788c1500621dcc358869314be2d24144829117be0a1c11586af0eda1aa435f8555094a0d6c38881fb0aee021c3af82170491021e19f8339048a2622002c28916ee0cec19e8005179603c43c38c150062021c14880db16921ac43498a5e810f0cf419d8005179603c460a835b16ee1e1c0188711050e07ec556832f17be08ac10286a90d621abc35f868b0dd6091c1258251049e13fc0928215055a0aac3398087019e0a3c2b18c25028206240d687650686180c194414186560264193860303b63962092cb77050e2f7c115833b067a265a002cb77050e00140928bdf04560a9c10384711f8d04960028b7701b600c458940db96ee398c3b982fd1fb23092002cb77050e1aa435f86cf000a2f7c09280db08fa09e413a800d0422091a002c2a707b6001413940db8d52049423880da824b1afc4f38fe881b70b3435486cf0d7e2ab4143833b065e0ce423e84fb09fe09e413a800d024a035406d82af048e2d2412789a109c22b540a788e103ae0502270c339067626845898b77155a0a1c19784e1134a09ac06388a089c3194c3b281ad03ae1382144c28706760cf419f898f05122fc41828bb285132ddc19d833d06722f2c80080f10f0e1d541448c1500622d242a8878d027240242b4457786420b4c2bb44e38976138a25ac5cb1dd904f609e8b8087e7118423184b486fb131c277413d827a3f7460f413d88c60fcc5768b2d0062182409e8ac5186a0df45968c4301160edc337809d0d0a1c247de8bbc8cdf117423180c10a963e52304c66f183e182425283f518b91826596866f183e18241fb8b5a8c13182426c8c028cdf2cb401884a71f1d0fce59683f318ba19bc3438c428e4f031c0d246878d0e0df460f4687977a022425280310e4d1a0e7aa836a8cdf0fcc62e84a5165a00c4045866f027a08b45d384c70d061c9c60f4683895a152c277466f811600c410486b10d1639921f9c3f308c2118c023804916610fce5968bbd01121ca460f83f3189e0d6c33786090d0519be01881f90cde1a1c73247298062129c393c36b0e0e1a34732468387f62d6a30dc4a50e6a3e82304c0d701aa182209ec00f047208ec1178be915da04f47ee8397183d18265e98eff189d113e2588fcc87bb11340e986088003113c00083dc896b13141c5417382e6186a227c00108b61154530437f8c26153439141a7896a0f1a000c68306fe00040d383e3089d069e1cf8683034d1c8e25785288e370bb427e40018d06116422a8457153e0004545839f07de113a341c4150e52178c341470f85ca3a9217bc2f70cf11c062628ba48c3b14e41c283c68c3705bc01145a18a661b6225ac1c1082511160dd844488a30f041e1862d1eb1113e21e843f0c5a3d72000c44f08ae1154538844f08b61154530800108a212d435d83c10376103c21f44b58002114431683e30879114622c845514d6113e20a872900020f747af85a087bb105438043d38bde17cc24d40eb8a661aea000c001082a03ac0d3c45514a9045625286051f41) (ReplayFast.packedGroup 6 0x20a442183111e5e11340cb8243032a1e1420d802f01aa21041368529108a03041e58fff107e1a141cf8669042637320d7c69f040624fc3788779035e20cc226819501ea23f42b882a1101906be04e844d10a5013e42d8781000e05e448880b7035e013c06d82ad089609144188829106a178c0e8852b145e20bc1e784df0f6a060c41b42ad816e09342448201092237446ce822f1c5a09b40c184ec848b20ec225815f016e074449f86f70dde1bd437287711e5e10141088251049e0ab412285e310ed10161008d751b9a0ec47ee8dca855b1c7c32480b7040608041088251049e0914411886b0d0e116c4bd83bb10e210141994245816e192419b824d040608042a1800109be0ccc33b826d0b32047c0c182cb1049013e05b87a50fe61fc4401864903a224fc2f0815f0a560ab404e86f70dde1bc4122844b0e3e1b1c37287790fee1ffc18885e30ff2116c058897b07763abc51786070666013c24e84bc835f1e040bc8911035d106e3c0851f107906be1008f8916621fd47ce848909221074278415d8402152c28f8f9d0fed027649f86f10ef219243aa40078f0202dc101860f06320c5c3e385d90c4205740d78169086a2124403882710f21fac16781d10422001c20d809d0865106e3a187490db61be47bc8e7d069a21cc43f864f0836221204ec44908da21fa003c303086a201c3e38827072a02dc10887810402001c6d78d7519e23a54479809c800f10d440387c7104e080c18b81690fd602dc1088201000e33ac0c98db4800f10d43c0884904060c5c0b487eb10320c0c40387c7104e0e5405b8211059e080474a850101221b14345800708e202746768cef19f63fdc14b8cce813b00c404e886688e3080466e8d731b02063414b8d20800f0c0c74a86bf0d521b0c36a843504060c5c0b487eb1032201c3e38827016e084410085710542001c66e819310e9001e10182010ee6001c0188cec886b1e04101831702d21f8c40487c70fb21d143ee82cf016e183c3f28211035e057418c86210bb20c0c21a839508da1f9c223875b0e823be221ac7d70406080421a8cdd19da33ac67a888319de140404886c30d7e3fdc36a86a9199e0a5c67d80070ee510d605b87e50406080447189e1006221bc6d88dbb0112279c238852f1556049421a85590d9a1d22437c2011d2a36d43f2849700420804437842907d636ca4f0c2011ae23a546bc48e38fca125c01082010d8a1a2c4718d7d1af221bc21483eb1af5238e018809d0fc11d163c087450fc5220e1008ceb1d2a33d204ec0b7049a080428f826d01823ffc04e808b1b611d16192860f1082112c05b8203062e05a440487c70fb2084418182011b6a35f467b848f011200c443a86a90d621afc34589e113ce1e1429787450d92156404e4875840235f467b80311fc21dcc6eb83fb1bbd1f6640d83250fb120263f983250fa91f8e3c080b710121f8c10888749013080c18b8169063217643e3860f1036207c40487d88fc71e043f1887584060c5c0b483190bb2183c3f987ff0faa20260e8844b1e551f8e3c083030c1e080c18b8169040236bc0ae80b710121f743f28649059e0d1c37986f70dde1b6c37686c71ef23abc3f1886f0d823be2437c447082a1f9a404c2011ba2080c18b81af06321884307844d089611b443a478184ce1e023f4c2030402238a3e3c20304020c6418b862b17ad1e067a4886f04d21e043e383d111051e065a88b2d04d23d2443787810f86202443b860f106a2d6c07b884706462d543f4480983ba12242488447101213b45adc775102d20263238201190a205c166877510120b9444087d31046051474e478196a22cb47a4886f016e08041e88b5b190a1ec4172877510121ecc3e287ab0422137c3c04b5b84d2122424884ed0eea1ec25aac1e51e7d2d461348f4910de2d263d783d110052d1e2238f3f0ffd2cb61348f4910de007400b807916332024518c7b107a2205a471c2ed04f11e3610182010f19185e101861690df1f04400881510121f44035826910fe20543ba887d10021f0400e801710f6191447180790fa2075407b8201190a0b3405b820309be393464f886f04221a1c41048e390122052434c2cf11c62082423c2011f3920261018a308eeb080c17987748fdb1fb4167880a8f7b0bd442347b9803a12241008491002e40ac17884ed163102de4048265016d1ede3248f8d0e6620cc30788748eeb164414d46638f6e1ed418f87ac816f198c05b8809165a1ee43ba8869079e1f023dcc0b710122cb43e1886b079a21ea3bac3d107961ef2331c263101114d65dd8775198502de4048535016e40943128eea83b7076c7b0453590122cb429a88510f720f3c42b4535840214d4331825f036611b24dfc9bf18ce319259ac41d021a0c02598c01d002e01f2596c0bf0a764092595c1d50c962d1a591c16b040d2c6603c8f9c95d7080c24484911bea152c27641b183623a3230bcca7060a32a2307c17515d5183630786170c1913f617284fc962b08e467349a58c56188c4d2831a8b7b068c76982a0847f07f4033823e828b167409086990db61e0c0a282b50b7a03d47ba4b1394fa25942258a7091431cc44508f0c89cb12ec250822f09c92c462d284d295f700dc06b8ccb06dd2bb601e807c93d30c8c4f44aeb840617dc18d4adf889a182a171c18d05c52b5e254852895ab))) (q (ReplayFast.packedGroup 6 0x8fe0f98332818b07cc0d687b1016e07cc126826d0912124406241f3813a07c47a38006835b06b404e800703e63d1a0d6c197035907760f6846c82bf02dc126826c823f01ac26f8616815b02dc100821100d6325204ec203000e266405b8337040208fc056809d023e099c0af88330fce20043e08309060a073c10880a7102a2e443ba891f10fa16a43e8415f823e099c003815f07a2149c3dd415f83ba115408f8267032e0274056823f0406001c4cc80b7066e20d43e18309060a029c40b8775123e22042d487d2823f047c122409d800e027428e815e813b047c4108843013a20520afc11f02be208c4228817013b0b9404e415f823e02b410180071332057c0d68663035e106a0d6c0b7049a0f6a0afc26702be0f443d9415f803a080400b878d0fd201e407b83d10f5e321417287b0823f001c08f85270fc1047e1018007133202b418f8527105902b608f80ad000e149c40e40ad81b6001c05b80ad0a56147442b40ad840608041568db9047e0c3c18680b702be077422a8337015a09c412c86cb056206b4326825302420aa413487cf1b821ef440742b18d961b240d682b10c3d09c600380b7014e149c138441b84ce20f2138c83d04ce1eea056c20304020ab46dc8271047e02dc121815f0836029c05682011aea001c0fb852719e200c43d48cc4883713d47498258855b02dc108840483bb077c0ee81d30fba099c3d642538caa1934328884516b6220208fc11f02bf06bc430411f800e047c2938203000e2664416815f0fc1047e1568245023e13d4377865508aa06bc100823f016e093c1018db904a61a1c0038999066e0934248882d10be0c3c3b085990b3604cc43282e91021047e22a82ad040608043438007016e0cdc293883d03be13d437986f70f0606b408f82c305960b34311862b0b4e18542b8885f09f22192202c0070a4e1fda199c007016e093428e826c855b007400b878d0fd2099c134807901ee211c5a48800813b001c101809c8217115405b83370406080432a84f50dee1bbc0d6810b0ec108fe11f8269047e0ab4400880304ce0f443d742ad847e001c00e801704ce0ab443d8815123e1dd403c833310fa03dc26f8ca6855b08fc10180071332099c156883507a21ed2156c007003a005c20282ad00f1101605b84890402124458c8333192a321c6528211045e08ac30b8ca309da0bb43ba880a8667122410084911b0e13b43ba87b100d61f2a156c91f146108fe11f883a848b06bc41e423f81b608fc18f87de847f36141018de1040236bc2448491032e06bc3fb822b045e378c6f684ed1d1233f42da8def00623eb20d7c527000d065e28e800681b7080c0038999105503163ba84ec813b164c14d404f88b2115c4364007809e001c3c080b703ee036c06287f3100e1fc4156864904d61784401852b032e24fc0e8809d0dde1bc451780010dca0ccc3bc84b70c0e127420d4197900e1e043f9823f100209140ef8f2a813b112c04e40c581b6031402780070f02065c0bc891110b609ac0d7883a872b1c647de41af872a06bc2028433106a02742258eeb076621dc310843587da10f2219c93f0de21de437786e503a2192405b81f70a5628bc26e84d710560274225841b86b217841888f2f0c0e155c2808f37172d101649f86f10ef21bbc37281d10c920d6405b81f7106621ec3db85e106223cbc2958a2f0896181c2ab8501172e137426b8f36835f24fc37887790c922b7c22685e1106a0f2c3608dea832f216c0038781035e24440cb8321080906be06d87df09121244594801d0402005c7ce807f02bb04340d040db8f0202dc126826d0a3e031606287811079031606d800704d6007400b841b00fa0572027c04f018a06bc11fc1f1003a005c3ef8e45083e01fc06641af8f0202dc126826d1e5a1f7a085c5991d8d031600380c5035e042c43f83211065042e0d78781122202dc126823f021609b47c3816b08660c844748818886720e422388308837106c433423f835e08fc085c51f0216106e190882c847f06bc3c080b7049a09b43c08911032a08fc202c8e9101908fe190823f10f10ab640383210fe108fe32a81df0bca3c3c39f875308d506be3c08911032f23a4407419582d63e1a062c04f000e1e0406288490fba20a44218197016e09342238841107a05ac0ca41978f02212432385e10fe602dc12682011f1a1e5c3768f0f108205ac6e88d9d1f0e08bc136854b1c590316062885a8217147c43340c5809e1f7c3c0804f0c9206bc3788779032e091437986bd0406122424a82011c960684156826b1f0e14a406282c30596169c07b8f9d029e046418040c582d603040d080b70402042c20282111aea37346788031076208fc6e584a1018910164108447103d042e16d82cf0fda042c3e642ad83421e0405b824d003a080400b826d0a963e740868078848b02dc12687d510022d1c3fb81e31e3d06be101820106960d1c27a81d7059a200443487d0832f192402780070c161e0405b824d0bbe178441887db02d620b40cac51f1f0e09b2027c0070f0205e4488885b009e06540af88291e9a20ca0cac781000e05e4488885b009e065437b8797032d06563c0800702f2244442d804f032a1b94377878f032f24fc41488430bc2191c56f41958dda1a7c3c0800702f2244442d804f016e0934244849503ee08040d787a70fe6) (q (ReplayFast.packedGroup 6 0x2bc09c846e815f13e4027836d001e173416684a70ae20fe41f780af17462cfc57d818f160502be25383670e0e1a5437e866b00720d540fc845d08a6117c738855b1dfa2a8455f8ae509ea035c201817902fe061c05786a10f0616fc09344f986da003c1f98b9d08e211bc56e81391df913d655f901915c90db61b6804e824f049c53a44e9806e3d4407f447988ba117c58984790892111c4b544dd806215a2239c5d5174111c60ac846f88ba11842ea8424809f013c1c9c54b029508662aa855709ba2dfa027c04f1235034e2a88555170a2dfa068c60516e9013e0078471036e06fc239804f160201340c780f50336106c22e845f08c6258c4b284470d4e146c4b5404f801e06dc0df822f009e2cdc026818f01ea066c499404f801e08bc166804f08de026e01a8b0904123eec35781390eda0fb422e846116d62c92027c00f045e02ac22e8461036e06fc229804d031e00c407a819b0726082400580d501a61aa435886af0d6a1a4c345876d0432086c07d809b066e029c0ea804f01a226044bf857c88e7003c23884e9045e13d458b804d031e03d41fe83931dfe11ca27ac4e9001e11c47c844e997162de4580804d01ea1e2c1fe84dd9dfe2db222dc45b12d512f61338f948857083c21582351585126e1b18b3a892f32345f3441b89ba106c31786270c2a147422f81b7037e0fe40ce849b092d106e25e841a89bb117425e89fc89af2a1c1e78a94897b06dc0df8ed71ed2117422f84b7896e2a5c547844b12e512de25b8979088e25c225bc449089a2a4a20dc45d08be106c4ff449b879625d42248a90892f117422f8463150a2a1c224896c892b06445ff447381aa2f32238c49d09422e2a235ceff1799065e38a819688b73c844ab44598f2a233c19088d083630b944d2888f058e18840d844558a9a151a227c50d0a2e091221ec5110a420ac221ac58f0b060912219c8d5051d106e4fd89fc80c3251c2258a0280bb018402e417582ea17dc740440584a6066a1edc1e1133e06621e9cec5098e406a1c0c0bd00450d7650c83c500c50d4e252823908e62a9a1a4c6710701019624884c7098a019401143338c6618942eb430f83f23f92186c4c9204d0c2e1ae873486130d7445640e786ba039a183c35d07a505ce1ae817280f70d7403d416786ba059a082c35d02090ac61ae902c855f0d7478b42ad86ba13a2154c35d1e290a961ae860084e70d747be427186ba3dfa081c35d020505961ae816484a70d747a7425186ba15fa124c35d0bd104b61ae812c82570d74095402386ba008a122c35d0935090e19287911e4e183211fc20304020ba413c4213883a0c020fbc8511566214a0f9cd4f045e348a0f2c4190b6506be21a83b2835b075c34d41ab8882081a0cbc287170608cc5b7416399de08bc683415f837a275a0a0c34112b9047e1748988822302f42bb410b894e050207bc2eb0ce5037e2508c0881b70ec422740b78caa293204dc02f013502b601888d6813b0b7c1a440998476330203cc2df1725013e19a81108043073445b40178c9e170a003c0070a3a06bc3fb8007013a005c08f8bb100f2030406d80ad02f202dc24b8203004208040278daf1b7235d467882430062026434286cf01be1a1c1f582471b9d037e0d780791039013e0d78079103a02b406f8d8501b6080c6c4830f061a02dc1278251013a06bc02780071dd220f443081df0215037e05b8213013a005c003811f176201e402780c101b602b40bc8497040600840fb8201045608bc0b1868702be0fac07b8aeb1c5637b4686835b01be090c018900682c702dc40d88230a5614d20afc09d040608042d38e4b059501e606d80b700f2090c00b80c1015a02740bc80070402124420282111aea33c409284a1094a374c7458dd480f3013c00b80db015a027400380b7066e080c1008daf1bc22ebc10882af054e1fcc4018cc3023e14ac32986ef17621d842f287fe809f099c00bc017000e02740af8353015a200c3dc8816802f02dc0cb80a7013a057c0f28f3f01b602b419b8203003a080400b852b035a0a9434382730f1a013c07b8079108e1ffc0d587fb0f92058c2f2864b0246166c0ea8e58835b06bc40e809d000e057c32d80b7035e14ac0cb80a706a6036c0568337035a115c0b185e510221ee43ba901f100a2cac3e441ad813a001c0af81e51e7e0d4c05687ff0f72204a0cbc09d000e057c1a980ad0f5e1ee43d840ad815a047c003809d0a4e09ac7748811116605144318861079621720a2c0b90d75047e003809d0a4e125424c8f86815b213428f80db000e02740af8353059a196c0f28f3f003a005c0a2901f09fa1dd403c80f70a4e02b40cb87b30f9a1fbc08f8824832f02dc2958337032e1ebc40287ff0f92029c325859d0002058c2f281d51615065e05b852b066e08440cb87bf0f561f1422b85e51ec5065e05b82110a5615643648865016e14ac19b864b0b3a00040cb83070c3d02b600e801700f202dc19b87c3100621dc3e988231102029c22b816303aa16a418280ac8357027440282730fdd065e2ce81ab0002065a0d5c0b70bca0c2c12487fe832f167432580b70a560cdc3cc86e10d9a06ac3fb4145800e149c40840c585b205143ab409d813a080c0038999016e08040d681f30f6a065c3e180c5047e2cc43d788470f621c3c3ba87b30f8a084426f871b1b6d) (ReplayFast.packedGroup 6 0x7c31386352036175a007c04f2036013c007803709420214026823900c203d455283fd1f2211aa030c04f0142013c0078037009a08e40428635003e189c2eb84a108ba117c7c88c290b7627dc089811911b2248c2248926809b007c586804f001e00dc250801f010a2f845e887070d2a01840264085806e013c00f83f7014202145f78b0d00c21a44357877e810b013c1fb80a1001e00dc250823901be1ac434980fb031e026c59b4061803e118422f818f005e03e446980d7092e2f1a01bc037009e003c00f8b7116f20fd45c58219160201340c78aa70c061dea01bc04f001e127c042803701a20d9c76d806081a3013c1ce4085809e003c24f836f0e061db480d8061803e2dc4027800f0c4e117431a845f0bae2e2c2dd821914ea29ec2238e46809f007c0e381c308ba06dc0df845f08c602141fb806102b6066c066814301a205fc27b804f1f2903460a181bf010a0fdc0db841b03360ec4068806107e62b7457080d3157505fe0df808507ee06dc20d819b076203441f9801f027e2f8c5f28b0d01a7063c37440d1810a0fdc1f68b57003e2f9c0308ae5027e06dc0e1815b038e06fc0cd8b25019a063c063888680c302141f6806101a22dfa030c41b010a0dcc1b880d307da0fdc1fa83f3003e05fc5f18c3b169e30c45ce803500c208ac30d417f8286106c04283ed07ee06dc0df8463076203440cd8b25187e063c1db8960828702141f683f702862d5a069c05715a223d2068c061010a106c1d880d316fa018406983b9037e02141fb81b7033603420a1c06101a602141fb8b3a81a7106c04283b107ee0fd41f980d3169e2d8c57e8b53094a0edc214808b1f421c2c1cc40d3837e02141fb81b70836066c1d883f507e6034c0c783a918761ba462540d3966e2c7c2aa84a50eee11da068c49b0dd102ae384872b0705018604281bf07ee06dc0cd83f5003e0a8c22e845f00c1021622e808501a2054423084250b6a0fe40558c2907e230642aa8b79094a15e43be86b316c22c5a068c0ab15b202141fc8c2907e2306400f8be101a22de401582370c350346055808507f2316461440cf818e39b2030c061089a111c4a240ab810a033c0a8841b08be118c05540cf9fba02141fc8b8b1fba02141f884a316fe2b0c1b587030eda03447d04085803e061c1fe8eff010a034c0a181ff028600dc0e1801f0c6a3bfc1638ead019e2f645d682a702fe0dbc2538b8a82ff0354230845f0dfa1c1c367869504ee03f42a881391ffa0faa067ceff08c2117c2518e5f0e061db40bf80cf07d612342a8848706f105fe0bf8e5f0e0e1a5401b80ff03222f220bfce5f0dfa1b3c06a817e8287070c00f86351dfe0b1c7568b4316c62d0459f84a3054e050c5e88b3a8287155c230845f0dfa1c0c367876d08fe15e406785b511be0faa069c0850386007c0c383fd1dfe06dc0ad81f901a62d8c5a084a30aae0dbc381876d028615ea069ceff003e034c0ffcbef178e1e2c58640d39dfe1174230845f01a6033c06a83eb15962f642a8813f0946397c356870302f21db45b284f681a707fc069868f0dfa03f472f813f15ed07fe5658bd9027e3cca069c6cf01a605fe2ab817f155d034e57b813f01a505fe2518e5f1e661c0c16c8fb2810b070c00f8635030e0ff477f82c702fe0d5c22f846317c22d346148bcd03fe03541b1821b15b2012409f80fd0d1e19a404290291826022c58b421b81aa007c5f0817f1d5a2e6c25f8051054e11fc36886b7043608ac5bc4187830e0d541b1cb4d006a2de21aac03700722cea0fcc1f9006e00b455f41f9969a00a456c4187830e06dc313801f1d1a2f842e581c30c6a23ec1648ff2830f06dc0df819d030e07e459d8363128107e62e583ef003e129c5e88f910e0e1a540fc8b43045623ec59f41f9803e07e44278be713be2f720fcc71301f6035c24a41878b2606dc0df836c82ff05fc2e5841b0a3e13ca0bfc3f3181e007c5f18c3b094605fc1fe8b4f1dfe397c5e786fd0e0603542ab86cf0eda3ccc55782d90af105fe25183f307e230c40bf836f0e061db47d0860517f105fe1f980331635034e79486fa815f09ac040404f8a36106a00fc04f0836117c231801f072e0564055cb5f040d007e00f83f70836071c22e81b7037e118c0cd84790a3603347ca401f809e05fc00780af030e127c00f8af7015603d40fc83fd1dfe2b2a055c04f015e05fc0078187003e2bdc24f83670e061db405083f115862b9408a8ad2803f05fc007849f06ce1bfc33687030eda02ac02780af08ba118400f80a102a610942da872f1716034c0688574803f003c24f83670e0e1acc07a83fd1dfe007c2038b6c803f003c027820f003e127c1b386fd005a01241ab845f08c607fc06a8669010a07e41aa902918950db60ce847886ab02445e241f986ce1c0c3b687070d2a155c3a8857b02f217ec23c418782fe003c027820f003e2b640248b79001e08ec01580ab08ba11841058fed0d6216d43408e67084905fe02785d5098e3b3a057c63d0c5e189c1e984b52035013e22e8461009e02bc2e780c2815f02bc5618b67009e117423083f50b9e10945bc81391fae003c2158f82815f013c1b6800f07e602bc0bf83f907ea0fbc2378b4d1736303c56c8c19027200d406b822d159a19fc348871282ff0db4238800e824f09ac57640af86da003c238836d001e))))) (q (q (q (ReplayFast.packedGroup 6 0x1864185466988fe0aba331ca99148e0c944bb432b89260caa32ac0151d91193e13d83188c9b046459a433583a20cd203dc00700f515ae3278a9e873b158c21942838be20a0a0e9c1d313b50e0e29b8382803b0e7400e436b8cb60daa227c007089d0c562b5831482ff083c0bf45dd805a1a0a22bc35912f90cd622b85dc85c700d417142ab866a0aaa323c9d312760c8c4e3463f91aa3232167ce73059d167e578859e858f0b6c4774247938a1b5c12342c3858e0804161463d932a17dc4f242af9caa0aba31ac0ed0279180e16d84590c05182e305895085070a0c18c42cf92060b3c47c462f926626f419289a88c4f19742eb461f889a296a305c94f0c15185e30f86168c070b6c30188fe8c3f2614192831f134d185e49b892f12610a16142831881e303c4150460f93d22772306c31f145108464d489c904222812305ca1d12b20c8c52446079282278c19289f88c070c7c28b43438686050a300c3f11ff113ae0b584ea8bf307441a645f785ba27da2f9c5eb028517be0918f1889d706f40af816909d517a60fe8f868bcb322c2eccfdd196d08c62ec8237046235d22eccc8b045632622e6c5cb054516be2d785cd1b3e08dc65d45cd847208f464545af9c1e363411d8cac846716bc6c68d750466367a2d7c5af047208ac6e945c398f234c41168d24868f193c1a3427387ee0fd46bf412f825e02541394171867605c2050c03101411706107822302ff0a1c0bf45478a8e240416e8916888b1274222428585060a1417c43d396260f4c4b5844914ed16fe4de89b7089a24ca2ddc1f1019916be6e0822f1c1d05c603f81710855067e003819f034200ec0b345ad9b3a32e411d8e2c8b53295451a8a5b17ea257a18ac31501da0a3a2cfc33d025a008c09e80ed059516760b983c88b3332c470e823b1b2113f63238e9e8393078c748898303fa03340e484fc8b1f07f455b41ad824206b209bc187026d128e13d84a28a6b26c429a89ca8aeb15d44fb457f807a2d2a2beceeb084915ee2d684d28af3370c6c7822f1c2915de11982391aed15d617082dd11d9058e0b18cde8acf12c47e54079824601e22b2c9351355157e164891d0595156601c84bb045e11522a7c12d02560bfa222c2350889152617f81e909d1129e2538aa28a8f0b8416d8a408803140404883b70da6100229ac211141514be4f989ad13c51486111822109063fc202ec05d13ee0b7436e451788b2236a163c47f058d144623f8f108a1b11b4212450b88fe0b2a282c64b0b8113f6059816489f3042401144f798c20eca114ced50bae169c11440f181e20ff227ac5f7171d13ae13b85f8843308642cb43678cc20d9a274c36d0441139e23f8142886b0ba421a85d68987003c1c644b5935226f44a589b683f3195c0fc449b89362222251c2e71e21126e168889e892f14142f8824486870d0c2d68244892b11344a1447f8b5e16ac12244798a16050a23bc5c70ba6050a238cb8d084907860f0819888df0ac42eb446b89a60922160c4cf1385070e107828703860b0413b824488c706ec0d9819c88c318ac31085d688bf32441804137826e04f222ec5890545115624f8ab086f7127c1bd8a0088a70ae47ef4445808e12ec760442b829a055409e405380a630b21d7c307075d00be01786930d163a8a20dc5db0592130c27543dd894a2a6a14ec41d1f29037601880dc800700bc8088002803b3f5c1d1826b08560f741d180cb003a061c19d833d095a006c277848d051e106c0a583f70539106e1d180cb07ba00740c3833b067a006c25684ef091a0a3c19c842b0c523bac03a82f907ee106a215c3dd0746032c00e81870c523bac2c8837984d60faa00ec3f507ee007202ac43b075d00760de84ad00aa007431584c301c60de202ac5490db100760de801d0c42153c07184f2803b0e8c1ee807500ae015400d801d158a12b401e8eeb07da104c21285d50f4210ac22243af8a160eba222c1bd02863bac2a584ef088a3aa418a841a888b006c00c85ed12b510ae0de81431dd617bc1838e7909ce0a3c20dc29f07d50e8e2a583a288170fd4151440588420202201c8a5079a26ca1f9ca4b11690f664628a67079a29f21d1c3d9010102ae06b818f005e02ac34780fe812f05cc1d1809687d727d44f683cb13e50f7601e807f024e0f6621084f287a71134223896282e305c40b6c16d00450e7625685a1007a0e721e4c09507590ee613880cc875306cc78e412f867a04bc09e43a5818e32f21cec36920410e664dc88a5136e0da43b24383874a17cc22283c8836309ec0d84379895a13c21b6c05f00b604f208ec03b02390dae2f6861486cf169c62843638bc20c8c1ee4355827a059c08e405d931a27dc1698990801f003c02e430d801e0c32197c00f08090a360078454823b003c08e4277801e1d2a071c00f01c5094e007832e8437003c1464219801e157a0ffc00f1dcd07e600790148393003c3ce41c7801e22f20e1c00f0acd06fe0078f24836f003c1294187801e39d20bfc00f1d89038600780e08287003c31f413d801e072207cc00f0aca2b3a06fc00f00ba0e3a069c3d90b3e102a068c0571e1102867e2820c81370634092408584d640c2030c9f313da0f2c1e689f504d622ba027c48d090e13ba026c6ab0cda314a01bc0d509d1007e45a87891189003e09e800f027211742308425009e) (q (ReplayFast.packedGroup 6 0x2fc7ca464f9b3a34940c78ce0847b319411e8ce8894709ec251862b063117d62fa864e8ab308dc11e8da887b704341ed42a98552156408682a907b6156628e854b055209a4642841f0ab1037e007813d01be02ec011466388fe3c322acc9a90c5e16fc4ce42a9855210742ac82690ce515662ac854b0c8f32144d845598a960aa41348f2d0a7e156428d8c850c5d11567ee8c888553152c64289930a961154003865d0c8e175c2d185a50551191e2c884548937126c45144719fba2dba22ac26908aa11c43cd44558a96321422a43f387e628f222ac26b0a7e22943238455018e32bc3888c9688ab31a4681802d08aa33ba323ccb3018e341a049c0930279115625d8d0708aa340a1f3c3e7113115666c68e0f1c0e15646e045f780d632c22e9ce15195e08ec6c745c784ca286213cc27913b116ce14d88eb054514be29789928b3f16444ec45179c0e3d6c6c6445988b2145c484831f11fd165645289b3079e26e22bfc1f11f910e2e031838a8807100c4db454f8dc6229a29acf671f2914be2fb89e28a0b31a4683823b19bd13e674381d288ef11fc164438b971a0e2c3fe84cd059102fe29d80be85b30b6447242e185aa0b8450a425f818e229205fc0bf04bd0b664cd82d9137510b647b82d7122d0ef60a1830d0b650ebe48a84df122d0e4608d84f886db37246ca42bd854a05120d7c36d1e1105de6798d3282e70a941e0416d8e1e388436e818f1a1104de66e818d1a41025e0b980970e5d047650f816d062d000e08e8003050e0cf419f8534823b0204293826b00060cf417c82ff0c7618a40da81bd059a019c2ea811d0afe3f8c1b48f691dd604da08ec0c105fa00147ee8aff085a2da207cc11d164606da001cb5f1f5e03e417f830102ee0a4c2c48595000600f47e5854f18463dec185417594b628d4192895e8007020407c830102ee06bc474859305261cb417f8b5f1f5e05d413580c11dd6188c31083ef1d0a000a0bac8e90b2616542c4829304d6098c06480c114323c2c34286c5040e0fbc0ba8003857a00dc7ee8d531c4237e4684818f00050af6279845b048206b40c9819119b1090639482410c2d0aee52084df147d06be07c830102ee0a4c17f81af0d0e1092120c73509be29020d7c0f9060205dc2c9808104d6199c17f826314321a5c2be417781f20c0417f8081019603245af8faf02ee00ec1488c470b3e1a1c311857c82ef03e41808177054106b67188fdd1b5105de07c830105fe306c04080cb01920af413f82bb057204f40d6857f010209ac2798ffd16be3ebc2b383b1061623a426981770c5a06ba0d6c2cd01f20bfc18082bb0572020406480cb027a306c040826b09e6098c06580c11ffa2d7c03381ad11d23d1c20a8eeb07fa19046d183b30d9a1a0c38d87290c2e198c323852b0a861dbc35e8783048214147ee859b1a6e344c4b78d5e835b06840bb8bb707f904b64de8325126503e62e7812d00b201fc01d857f0102032c06485d3082e1b341c883bd061a1d3407c83fc830f3e644fc412d825a00f4040856707623c6c20e852704d60fdc0d083eb0102032c5af8faf1ffa008c0c3826b059a019c17482a1062a06bc09bc3d30e7e284451e8913201a06b2096c41d01020324065813705d2174c2d38ffd16be3ebc16683af007604740db8c47025a05a40b582cb0dbe18b40d1843393f228847cc852e875f1b245af83af0a4e10cc1d6874d034510ce040826b0da10ebe04081a10dfe0204064826b075e28cc1f543af87a61b5a09bc5d5082e107404080cb01923ff409b82f904c62d7c16683af08660a8408c86fe886709ac18a84770d6e121c29e8433042a0f0a1d7c081019603247fe81370b8e0be41318f9b0b6a09ac0608b5f1f5e149c29288e90e860a841f883b3075e18b42b78319054a1c54394895107961a5438c8ef08e8723a418a84770e863adc1f2828302ed1d0e1528433040d1cfe0c58ef0805f063c01747358c2e1ca426f89548e5f153c09e471b8e2636646c28d750802366a38cc32514591c563898d891b2e338471f8da08e273f7438944eb89d60662389cd331bd202b4684470f8e1e34440c88cd48e1f064c0c68d5c806f33846c48d251b2e00dc6ce470b84fe224a273c6130c22139a381c7230cce09da37fca3504d6257c52a869f13d62fd41b488b314b51bf61158f5a8df70c1c220463589063b82074c0e90c690946308817f04a11bc62f681c68dd318dc31485d68dc305ac55b46dd9a4a3d6c6a94037831e00da32dc8f105b627922f9c9f71326137c4fa447988f20eb2284c65b0be5135e2c5872288f3142423c43cd879a135a36bc9f30316278a36ace3306d10f3646388cb079a2a22272c4e509423ce2369c57f00391b4620e84170d9a3c6c1f542c793260b1c4f146cd95ce2e9429c81448aeb15d446e899105be27da365c52b1fa11b2619e85a704ed1b162418b388d87195c23746c18cae1852273c33d09cd1ade45988b086c726f44d189b706c624ca35ac48b090a13ba356cb5f18460aba353cf6d1361135e26b88c8875f11dc5888369075d1a86319862d0ade0a9234fcf5314a91a6e2508ba88d2b1a9c4b2468f864a286a167c2cf11cd1a1615283c6864f1abc37583268d0726c452c84df14ad19fe315862d09a510b6019842c8ce7151c7f7467189620ec47e5431b84f60c6c315855e8c33) (ReplayFast.packedGroup 6 0x1a9426141cb8a26148c23f84e708d506fe4a3889107a225220bbc6110c26161c3a2416d87860f0405e8fa682af3acc2cb40558c9a068201bc03700aa055c0b688e903ce391472581bf1e92061a0b6c0551e92055c01b80550c0e042c0a0c41f083a0bfc13d872e827b190c7d5410b88b61834085868e826f22d41928896823b0ce419d805e82170c0c191845a821328fc540832512cd00de02a803701e7107427940378dba0154079841d083e0fe47a483010526104c01b83271fba05b2079c00100aa055c36e82cd083a107c7a4870f01e602dc4dd89b9137a1cb44d486530a8216dc2fe83311c7503ce05b80f3075e36146cb8c8b19c20224085806b0bb903ce7ee823b196d02de6cf8fdd1c45015602a85d50dba015405b82ed05e60984133834f068230dc0ab80f30b9e04d419689f881e739442748ffb0376037e1e38f94816f01542ea805502ae1b74166842101be03cc08d826303fa173c20b8f870c0e0764317900d05d226fc05b81090606235418b83d30522062c0bb8211026e255a084c45908b6283c0c9818d1dc903ce06f86dd02ae01542108007059a105c398810904c607f407982f91ff604f41b4862f201a1a547788bf5142e2a044e88c1114cd042602a84170e621d6a079c2e905720c5c0c340df8dba055c02a8421059a173c20b80df1f3a26a44dc89b707960f440c589b3114a15b42df40df986e0b3439880df04da07f407982f909d23fec0e583691f7e3bc450783450de61a6434e80f50c7d03ce17482b9062e0fac2198f1b073e27aa06fc2630a69025e5408a7d0796299a02fc1410c1e24f202ac0070dba025c02f810905260a5c02080f301be1624185852500aa0472079c26705fe07a41f780f2823b13cc08d82f11f2a0a943a4842480ab1b7461b809700aa098c13381fd0a91015604b8e5101be042436e8c370a4a1d6c1a7835104c20bc402a411b8d6e09b202fc6dd186e025c06f810909e614940ab811b069e099c1a8826105e201547ca813511d20ecc1cf874a80ab001c7288223044213a424684cf02fe006402f805b0d0a015427b411b812e1ca4084409781be042428a852502ae1b7400382e505ce11fc33380970526162418582530ead025e00380df0a2a149423f810905ce0b9447484f302ae1b7404b82631306046c165855f05220474317869a823b3e7438d845a82370b9c3008424812f0424172826d0d6e042417380df11d20b940fa826d02ae0cf436e8007057235fc12d821d0236025c08e83548213042413386c8826b22944db83d11371042627982fb0dba042463f8e9b07d5042608482eb069e001c06f85150a4a11fc19e81570766109409a8f95073e0794003830d034107961e985f30359042613683010e163e5206fc5e503ca0bfc0f28157067a037c38185b10849037e4f5833d03ca055c33386c51cb61b7400382cd084a04d42d8827701be098c0fe813d0c020c6c30589b081bf09b4212800711d207d429a8135067a103c1fe81090522046c34380df06ba08742ce41e58dba27ac61b82e702ae1b14195857b03ca1c0a2bdc2e70af51796133861c8827179401b8fdd0476388a1aac4f307a61b8c387430d9c8a045c1aa842507e20e1c209425385fe30dc268830d0596260c129460b8c163e721c0c0bb0701055e0ab841d0ede1dd629389b08edf055c36e87650ede17540fe85271f3a26fc64e8f870ee7064c4af476f8eca098c0ab85271432068c31683690d3d1d96293861c8eb714d41364167800e3e1c08b816682af149c0ab859313d51d5e34b84248eab0a943a4461d9c86295a0abc1571e8e107c32c8f490c2a1cec0f88301082a17ac12982910ea9055e36e8c3702ae099c1a8875705e2001c2918513084a0d0c30e8f948eaf149c4f5461d8a4e15bc39d85090c3a0e1405d821507810ee61e380bb0429055e36e852702ae0ee4394c2ff0af7044c1e6c4190c7d0ee636e83cd03fa3ae429381571166001c13182e707720c240a584250c021a1c2bd829111c1180650c86011afd0f3629383cd0dba149c0ab80070eae09b40fe8e9b01723ae4212861d0e511d5e05f8f671ca2001c7f580bf043e1ca61dc830882af0c040ab869f1d3209b4385c0bf1ece1064398456f8c4a2aa2129c72905fd03a607482528773179c1dc856f0e1603c22b7c3f1052215ba3aaceab05411d4631284d28773188c54640f3930607f407983b88e970f4c64e4749870a15ea3a2c17f06111d0e25490168e2b326c1178cbe827b260c74881fd03c6041409e469b8bca1a6c38a8d751b3e0a246cb473f818e2b0239dc0070a46092430a446b800e148c23543279eb6388c1938d0888d71854316846a8e6b063468d472f86320c5c3108a2a8e27231454083cf14cd1a6e7ee869b0e251cb66d08f5b1c491ca6753826c8e37320464e47199a5602fc1364715818e3382388c73b00e51c3e2d68d9d1eb63882306c60d14851bfe39285e48dd7116430b806b003d1b8e12081ac8d37031c684432d9f3a32741968605192636ac11a8d80864f3d6c34d80c7196d05de7ee8ce302ee34cc693832716c11ae635c89288dbf3af400146dd9e0e1b5e13386d182b2000a196cfdd1a6e349c6998ce316c218140c986af0dd60cb231fc2a107fa18fc07846c993ea27cc1e888ae868718ac319863706850f2628383c88d7b3d9c72880be8d6f))) (q (ReplayFast.packedGroup 6 0x8bc250820b0d621c145008dfb09623f2c1f68e0307620fdc7008dff015635121e4c0c7094d00760268dbf079232ac6c5822d003a3d6c6fd401d87ee00721e4c1bf003b00742a58742803b152c00e40fb84d63c1a00ec45b1bf600740a5829f132500760268dbf1b1608b400e8caa809b013407d8e05098e09947b840fb81f60f246c540fb809a0994131826100a901361508e05009a32ac6c580fb079337cc14d82391325013602682a11c0a362c1e484070d5219ac27083cf20050f2650c8dfc809b0a847028d8b079237cc11c84a1143233fc6fe804d15390f261e482a11c0a362c50c8dfd08ba1b7c655445d894208ec02684068793362c1508e05040204e450c8dfd079232ac7858f9b0906122c0ac85108793128411d80490791116e7ee8d8a8543131c2a58f7080ff015c03ec07d00ea01fa004c67b001217720dfc0d11815057628f8036829f2bd400e40fb9b161b7c0a78d4502721b5c67f8df70542063407d8dfb0ace147c0ae841f037d03ee7f08e5301f5094672585da833f162c361406580ca14742938ee916be02040f18195042a1a7c029819e82cf195c12886c280cb3ba428e85270c3a078c774852706a90066254851d034239147258117020e116c0688167003201942768e8b00ed116e28e8ee90ec9116604082a8889f12b41be443587163fe21f8c0311fb62a721abcdc5200a0d5a18ac6290c621852167c2db069902360eb859b05be0232162c5d70b461694227418b94f2062c51f40d184d60344380841709e5091672a82c50ac6091213cc3390b3d06de19c833d0f3503e616789d50219034613586b501a203e456b410d8cb6265207cc26b009e01d47d780d1019212a4342826b1e461a7a068c0d1086a09ac0a584f30b960a8c13584f304d610741f540e39c263f746c840e184f215d2068c43501a206f431880750da62d7c1f881aa81a3099c06580c901c203e401d843500ea09ac001826301a23ebc2798b5f021a172c2e280e3036e1e8418a829a81f310d403a86d301960324003845901f20ce419e8f9f000a276423840f981c203e222cc07516bd10ee373893e886b03242a283c6886701d41358fbf1de20b44506807504d63efc1688a1081270f041e381c101250f260158e68877b295c45c83cf149d006e00a801b00f90e9620e841f05fd0cae663817b18dd0afe15f8222852f04847984249924a2972120c4ad06e9085e258803683d328fc4b38a7305662a02014c029088904a6507890f025223da0b8c4b71939057e0238cac812b08e411b8cbe80f7025403d815e829b24cc4b484df12cd04de3088613077904be0038136821b14f436c41038b9613ca066c32b0b3101ee21d83ac80ef001c12486c080eb040c03a81e9019a043403b807a82070f2406640ed8b5e26c2074c9ff092a27f2066c3a5000e03340e080b3016a040c0648ecc819b0e94219826704d610840668077000e01d40b8814d02a2107c20c829703d2098c22e82a305320fbc2c980e91142085c09783c707661a7a074c66709e618e414780e901da18c4120844107a510ce066814d0842107c20c83a5052e09ac13182670866228410b83c706f110ce02e84f30be6254a066c1e901990d764db835d14f502c651e8a61139a259453880b114f9103e1158dd886ab09ac74c869e852f103c06484331f96120c1358355074a106420f8297174a18ec0cb8434852f103c7e58489090a120c135807700ea106420f842b174a0a5c34f4433874a0fd41fb82a3086504be13e812e886b09ac06083988867103c20c841f07621b3478d837886af0d5c6e2441388322b9a207c1e9074a260c1fb815a816302c419a43a582b20e941e4c10d0b1d0ebe2528e6c874b0e940ac841f03d209ac74c83ea874b07a40ac83a504d6103413182e7083e3a4474c81fd09d226fc7ce8c9d03261a521d2c2f102b2107c0f482cd04d63a6434f852709690d7626f8a7886ab12b41aa4241867630041208c5686af36a41158ddc86ab405c00e43519a3631bc11d8ce6869f19d446843498c461d4208ec33d023a01745ed43458286134c18343438562189a196cc791ab208ec692432b8ab2332411c8c8e80df35646928d3d18f2334c250872680171a04005806e847f161430886130e89080e11f820282ef08040bb43278672142217ac2f50b990be61ab8348850b17c4142412f83d204ba101c5a70869070e10181c285cb0a0c0c9819119a1008e08b810700450a0e6a38e0d031e3402049c3c901260852099c48d0b5604ca140c6230685072e6c68fdd1c0d04de24b831c80ab0be402a82f9083a0be420f8301006e12c417c81cb07620b941b986df09e6324409b8f9d0e32165209bc2a10a4e001c085828104a61c4c0848137064a0f3c51b428185060a0413b431b89b610ba0e5c2f9006e12c473b8fcb0296107420f81cb0a520c0464882ff0bea042c186cf9d1361072e17c80370962107c20e841502960dd47e58e77000e196430a856f0bce17b41808659002200dc1868c9103961c641c6430d802a00fc4c343038962149c73b81a085f30be401b42fb838a18ec35d42f98c3a3e541d882ed878a09b2175c3a51a1d0b961fb80368597015c5764297837616741e1416d878a28640b6427787020a9435d4253912e259c1e78960843b0e041e341478c96051a108c4c91749079e25084d883cb) (q (ReplayFast.packedGroup 6 0x8bc1bd405d800a06fc00f803901f600da01cc19716de12cc5f5401f837e0b340cb82fd000a007c6028b830072082435486b10d9e1c1402e83130f0d03862a884dc80bb2efc166828717aa1d8c153830508fa09d200fc2cd003e030417a80e102020544166833d0672066414c805c83330b3419e833900ba0cec19e82a30ac6006c1474101803e1084070c2cd018206fc143820f067204040db8199053203820ccc3f90dd1040616682f5037e06dc19d833d0dd2158c32a828e803f06fc166833b0c7618a40da833d0c6e3fa413c801f020216d43748fc30ac616343b484eb03320a1c13f8b728333065c19d83390c2d040619e8339046a222a00fc1bf059a065c00281b5037a0cf419c813900ea0bd40a881990a9e3f3c0cb833b067a0ce43748fc30b1a007c5b98b4502022fea13cc1bf059a0cf419c8279057e0bd40a88299084222aa17ac287041e0cfc19c8302857f0b340cb833d0672126a13cc2cd046a1ba403a833d04f108d603a81b6801308d400441bf86de103c5b7833d067e0ce40df83af13b106fe2078287041e06fc17a82bf186d0bd61358458837f10d419f833900ea0bd40df826c886b0dbc2078b6f067e0ce41d781b6881f0cf419f83390baa0bfc1d7c0750a9609b21b7cfdd00090c7e19c86d0857f0cfc19c80d104d906be0688e9082c72e640d7403381a203042bc816300660ebc1b787070d1a0afc117831e875f03446c98fdd0af10dbe7b9836f093e364a0f9c1f31a5d0de632985f886b3286436a432987020f0a048c359012239ba18ac3150322063c68643158e6a38b212cc1d10095086e0c8818d1a39016602c807c826314ac12c401989e6149c2898329095239dc0a58a07062a090400a801306fa006432b8421083a15bc30a85ed0bd6086c10a8c070bca038470f8d4d1c1a379c6f881311c350ca626b84f282bf32b46c68dc102be384411683ae86070aa4136400b806a0f747dd800b0d6104c606a855702610ba603a857c847f080411f404f8a4e013a05dc05b065101c605d807085cb034404042178a32085a167c3410c050b2e35c855a8193072406480e71c9e18b477b42b5873e0512158c53301090a5e2f189b48507192c3228a82839f07340e781d111190a061188ff4813f027c15a419f85ca0a0c682818d1a99059e14082b10849013e16589b1052e052451a851d033e013c52c84f305ba254a027c2cb02ce0524426851d0a46144c32b82cf0d860064277804f013227ac76f86f0859f16344f5419f8a3a0b2c42685230a2613540cf86828597147414b803682cf052428e82cf02ce187421186a70e4a0c0a0b3c149146a147452b865305d2257c0e8834b0dea1dc442685230a2626c4165816704650b3e0a48a3505d2257c0e8851d06f201d41318b950d060b3a1bcc1490a3a22e430e841f172a34040638303810232b2174c51d1dd2019403a861c852f0a5c4f542cf946a295c36589ca8597295c26a85430a56098c4e54297829228d428e8a570ca6148c1ba8e770606164c00a895f0546074402a8075121626c416786f50ee2098c4e5852b17761a0c17485bc829309a40a4424994b6111c529414984ce3d2430e40e7849201d436f8b5f1f5e05245c6838b086a015c07386971afe0de20a4c26b04ce3bc403a8fbf05f60b6c0eb806705961bcc34c829702910bee1358fd284930924133826b00ea3efc77882db1fa5092603a826b04ce3bc40338fbf03ae092478286990de60b2e5458e7d14f1097e51e83d1147d04de2078da48187030c29c81450809030e12f85390d7607040d981bb07820e14268814505f60f14248848d0916120c061847703fe2bd401d82cb04d204dc227c2a30d910b2e26284d104da147428f89c105960ee615189ea85970fbc0d0843f0aca12dc1ab4137826e0ecc39140c384be14e41e08385018504de273813684bf14e40a28f3c8013127c0044127824e11c46b0412784be116c6418d2d0772049c1658047089e34e21dcc25f08b6320c2568127045a0df469c42cb84be116c6418cdb018e39ac696425f99b6097c6418d2d007a35bc1658075077208bc6118d3887730b2c0608d6f1a5a12840d28d40859735b41dc8d671ade34b425082cb1ab6064c1f843b984be19c464142cb84be320c6968d6f045e0b2c69c425f9a8235bc69684070d621a2c66d80c70771049e0938c8304be152c6b7823b1a59097e66d8127190609ac12f4127824e01646b1846b0a3e159a093c4731ac6049c235447384d611cc5768d6088e711cc7ad8d2c88e7116c6b78d2d045e171c69c446b9a5a358422d8d6f094214fc239846b18a511ce696845b1ade08e407d8d5088e33f74696446b88d61daa22dc45b1a5911ae3828f7288b7053c6b082a11a72116c37e8d5088b7152c01b414f81a2053a222c0c7088910be2ef844709f90f3e73081c3171906fe143820f067a0ce40df83f708e60aa2144c5770af108161028c891b26363c1448d72840b08147ad8caf085e370a0afc15f1b810ee60188ffe863f3ffc6c142bf9ae636b40448dc709423d5c2bc8e151b1e3d946f2427f806208bc272420b89422a720bfc1cd1d6104ce13f8132815718ac311817f057d02664af8a35063e288a026c3b9161d00766c5804d1b7e007470280ab1956011c67f80c7013102ae6c580ab006233fa055ccff009a36fc00e8e051b16) (ReplayFast.packedGroup 6 0xd6310846c801b286464e4001813612c41ba801307ee159c720807f07da0fd4000800d006a011c25281150c0a0adc3be861b0d662d84631823b19b1011e093821b01ae03fc34886af1f16011c171820d084e085471a404798e608ec68f403587ea0fdc03f856701360fb4000800d034212c41ba8011003a00d45348d0e806b01fc01a85af1f3a0b0472882250e6209cc20a8419082e03a41808327180d00360d0800d008b193c4af400d831e1dcc6664001834212c41ba8013065600046738d9d1a5206344af40019c820ddc000801d0b5a38bc71680d707ba186c2aa84a50d521abc7dd872b0eda395c1ef84750bbe01cc2dc8e7f0e6d000600081271c7a347406b81e6800339041bb84a50002035c02284d90d22346c3578406800312942aa8e4119ae35ac11d84dd06a616e42db80470002335c69f8089018e0492000c61b0bfe335c5b086a90e561afc5ac84a5031206041918aab1a86037400680d91a7e092c75a84fb049a0004229824f091d037666b84a50aaa0f841ef842707fe08543988d650202123a022c55506b6035c72e8a5f02fa03f418a8185164e0d4409d84070d521cac2b48e5707be109c03982150e7a34540228142813712c41ba856700fe0fdc1f683f501ba38e46d38e37065635a424e8e291a2e136400680c70135037609880dc831f06444af40dd87da339403f8d190ace0372098c3f7011e257c0c781930039023e1fb81a0808b0114047830e81bb26c411d8c6c80ff12b4262824109e2004420b8fb480a3192c750813109fe014425f82cb05f2136c5e0406d8b420f02023ccd1008e01fc63b4047838a35240e18d4f095a031c2a58d2306fa006469780db008e08b46a5806d0cfa03720e1cd23047612843938d3a829f0974719407f838607146a4803d029e01fc0f941c59fba348a0e1c0d10745053e691814f1a9e128466886711a96067c1f841bf95b60edc1ca870c837b0ea41fb82a8836f131c25481c2836b150408641af853a29920d4c5d708c2169c2e04035806a0f7435886930d521cac30d8e57089639720d2c6c70dca06a4098419d990a0812064c4ab019213ba000c0011cb10526000867682870004351413780021e62086c0010ec100562b3801481f3246416d8a42802b0054049407b82623a4c1bc403f833e24aa019c07516be1b741b28033002a001c13385250a2a149c1198ec3058e11dc33489d5037200ec55b810a802b0d9436e803f00ea00cc133823301f22e540868015013100fe36e80810cde00fc03d8f670187107c015403f829209b401f851d02ea08ca03dc41902a20d945738ba50422122c26680c3075a0efc0a1807b08720dfc1fe40938af20a2409b4005800a024a0ccc0050689065e00281e482f7001423c4169800a08620a1c0050855047600284e8801f001400740fb800a0cba06ac0050519033e00281fe819300140e34091800a050a042c03b184501be09a8267137a0d744d4813500ea19cc5fa814d00de05a400281e300ea1fd47e9856d1ffa2d7c197406f9352077c4de87f513460c844d8842f019226d202ec1d70ab901660d0851f023227aa01fc26b0102143c28f815103c2118c24c80eb1e5a00aa01cc2bb135100ae042869e804f07b438b4025807a016200ec01d004a0cb40374025803a356469284a119a600c469e80251aa600f402c8d55004e082435487090ce23b646ab4027804a354c692801d1ab208e41178d47072e34c2012c01d1ab234942508cd31a7a02247ab8f5b018208e404081591a8d007600e8d530a9612a401b8d471a4a0df437e8d30803b0fd46928127094a053c63c84b10a960df469880470b86033c66940158b223b42004c2b5073e31ea002c009000a0fd41fb82a3002a00141fb83f5001218c431481b5037a0ce40ce86150239005600480fb1f6e0012004c17b0012005419c801d0da22bca00ec28701f6317c117803917861c9c5994015801200e407d8015063e065c57780fb003a2efc0d28b2e803b03ec0638b2e802b0ce43688287001208bc00a8ab900ba2af41ee86b10d1600c45638fc1031e2ba200ac00900560a1c023822f00720cfc19c82091cda1aac060866d1e86138a004c31f170e005457f8ac1004e03ec5c18005050e18ec0e284b106ea3a4439f80090762111435d88bb079622fa00ac0fb000a0a1c012803d012214fc00a8aff15822e1c2228b82802b02440028013002a0ec47f18214802b0094002803d007e14fc00e81c501d6005200ec0fb050e2be45ae8abd088a049a00ac039000a00f40cb8025050e005400e80d504121aac33684e3000a00f407d8287165e2bbc6228101808e115a01cc0fb09423f9a00ec0fb050e2c1c5648bd5088a007200ac005007a005400880fb050e0cec19e8fcf051e00e42468101071e011c0cc8c4508ba30aa0ccc28708ae035c5dc8401185d065e07d8287045e08b45774091832e0cf419c83a48073001401f803d004a03ec14381fb15722ccc5978af9163a2c14590849d007214042aa8090832f00141b98005007a06d41aa861c82f70fd400240fb835e03ea080c00502f62b8a07dc54b167901761fb80048073035406b8b071f9e2c8200fc1cf112a0d3a004c629036a11b2002c1bf003e00140048fdd15fd002600282870792031c0048b82803f06fc0028287003e00e401b853f00ba2bbc5608ab90976)))) (q (q (ReplayFast.packedGroup 6 0x5c2b5805d1ede00a434e404587ea00da01dc93f0e823bea019c07f0ae900566568e0b1bc6383c0df8e0880230e7c0b64001803605640a8815500023a343328269002a01d42274001802a006c0ac81510546005400d8159000e00442878519007600cc000403b81a20d0a019c51f0c79004600a801b02b2054400082a300ea113c211852e8003006c01980110002147c20f801b02b201d400a80ee800300f400d815900ea00ec071800114a900ee20f801a8067006c0ac801502a201d401e8155019e0ee429383b3083e0ff420c8439191a0a7c51080e2803700f404080cb04ce09ac36f82e5002a019c00d804501ea00ec04280331376011c06c879b0c4616c4286404791ca26e40a389a8808b0a8c2f9857512a5006e04082630dbe0b9400a801b0066015c11483590cbe039a00dc6df002a0204133826b16be019c4c982a301ea00ec04280fd11ca26e44d48ec315a9005600a841d07ea1b7402883f9008a0284040803304ce005400d81a11dd619040328597053209bc03883610c2e19cc0d0808104d6011c0a68e0e80e306844dd808104d61e6c023814d119a027c49640658b12264a028c41f0029006e3098f2303ba020200ac0710b920054032866701421b7402284af000e014413385150102006c0a8866303421064048863502ae2e947c980dc81230a641ce813507a60d5a038c0a100ca1b74022800700a201c4315862d0ac20c2c269809100ea19e413680bf0825024602280a100e2001c028856106160fd436e84af010202444c980338066024a048c00701421644174875501cd01c600a83f50dba0114257800700a214540388b5f01023ff40b38267012202e405783f90532158c1ce82a5040d02be05080ae8173059c23b824507de06e429c81aa815f3ff41458319020101c603286dd008a01d433c811a80a3028436e8050802b019436e80450c26184406485270029019628f80af02b2152c028c015008b01942108057095e01940ac805102a201d447d83f5047e107c022851f0b2e23a4074802307a606b4071814d04722c54327818d1a510146100848d00a2089a022c065047e1064398841f02a2056447d83f500ae053c100810d04ca09a411081a1095e01442cb84a3021626c40e580b704720112032c14f010a23ec1fa80810dbe09ac133804306d201940c180e680cb0194339895280cb06840a68673033d014624985630a21005600a89b08047001c7ca8525073e05bc1f2827706e60eca004c023001e01441cf82b500121144316853907c6110c5d281fc80a309ac23280e7012e113434a81190b1d008e293800f80ca000403a80230bd601441338a35001e0b445ca89eb00e2282a007c00104d611940328023001e257c1338a3514ae014401583790de61ce44f588b30b260da41bb80b901ea007c1eb83e30812294200fc01f07f902e6032846500560004011800f00a209ac4af8267146a27ac4598145074e0da42c98a5706f21bcc34c884d148a29441f18387003e0e441fe4071916607e2011c00f0c3e257a007c001109a119401580b900ca05ac01183a7001e0da431683e700e1003e232802b00ca000405c8023109a003a011c6bb0c5a3c02007c1e302d6003c01583a700461b82038c1e301f615b2000c4650c3a1474232802b0c3a001c032846708d2296c226895f00022944075807106ee09a41668a35069a1bcc34c87391e26282c08382e713d5041e166890b0e4a3c12038c02b000e187429983c700e202f4011846281d700ac30e80070002004c0d08533020e045c1c0821d01d604441c483a7004504465d28731055100060b5853302220f8c44d843f0c560e9c0d38023070a0c1c25780010e9901961248a5308ca11244af80650a3a1872032c07500c9007e00f802a821b00ac1b4861c82070e2c3988385079d034606884048203264c0c3823281ff197416240fd8b4e0aba077c47b089d038650c8ffb078d037601e86dd01ba0ecc11980e101d301d428f813481c300f411984af0a0e0204060826b01ce0e6431986250a722ab41228ec30a2d037611989b081b31ab43cd407d87820ca407286a0807b00f433880d900a601f206cc5670a3e0fd41fb81a101ae107420f8f4900060a8c4a08575008d035e0738f948143152c081409d846e08c416685af0bb202841fb809c81430fd465e8c6b098e001c2a58d350b6a0384185409d8342241c4af409b814202b46f640839dde29fa03fc5db13b1014603a890a808f000c0cf401387ee004c00f802b082a107c20e8f4904d602040158f2d12161c944af8a59146a29447658078803f004c00383f707da0fd40008533205e3d9c1e381bb017a007c1c18e49088218ac3108047096206642908d7f13d5011e0dd84410c56020c0d9819b0382001c000889d1e120ab463081bd059a09a42d4401f802600044c785330099004e009801f0c39004e133801f07da00040158f1b06d218cc312862d002614dc1fb83f5008e0ccc36882cd0b1e15bc2d44013913a09040fe8013088205ea023c63300ea00042128c611bb6260c5af83ac803f105420f841d1e92023c00f8f2314b2242c5288a3502ea166c341809c803f00041de8f67076a023c20f8f49003e107420a8a5711722e5452c884b1216294451a89cb01de192c2cd89970662012c053852b0de61bbc39c87830d8e0434039855300a1) (q (ReplayFast.packedGroup 6 0x1884775836900ce09ac060805c80330124033826304ce07f47c38019041e010c2658369007e16bc027836900ce09ac060807d021607c418b827b023900fe131826704d626e44d889a91266262c4d98527025a0744329803e80330124245848300b2099c033898303fa3e1c135800708ee32144d88527008a01dc06d8019057a3f4c0f88415032d01de317851680930164033826b000e01241858f710c8d012603b805900ce098c0038043017616ec024407d873202142d7404984d60c2c7b88049021901de02c806704c6099c0fe8f8700ea0304003830906163b3c03b89b1021616ba03bcecf062e04bc13d84b104461e6c0ce405980ce098c13381fd1f0e01d4135848d090e09540018133044601643cd84ed190a26ec1358067190a26e44d780670182004c6568d8d0636370202cc48d00ce098c0018133044607f412a848704ce3e1c1358583053601dc1378f7100b101c6805818a80db01d4339406780ea006a01ec2d905c210b2006c0510019004e68680b7000600f42d78d9f1976004c1d88e270116031c04d4063882a29b2030c41f1229017e0288f0280b3042c1198933134626f421d89a880a7014c339807500a2019c16e813480a7107c33940518a96147c28e826900a201640ba40518a3e000c00080ec80531054537400d801a00562938012801b01440d7800d083a107c7a4808f01b6000c04084f30b2a00a406685af0326255c16e8c8500c60054389832504a501460068f4901b60bb2006cf9501b600340298aec801b12c406d808f0c3a01c41b98f95000e000c028800d02e60ca42c083e900fa113a006c4b101b6023c30e80711f2a0f1409a806d001901467ca8007000601440668134807f3abc749834a8017002c28f8012801700fc00183f5053e1b2401e803f00060fd414f8f49000606844a088af0c0e067c327890705d6007404e84a5027e002a01fc0db00060fd414f84b1007e0fac78d81450a72099c316831900862ca4080403f9dd6197c001826700ea0fd414f84b103421cbc01e805f0032405c2ba85af007d00ae20e802b01220184049826b0a360f62049c02b03ee025c001843d0e9d024620e809101ae07dc7ca81c90d29024620e851f0055018620e80910b220182048c417083a1084048853f1f2a099c049890d0a7e3e540bc85fb1de224fc5fa86f714c229ac09182630162273446a817f1449024e29f8f95121a024c77882db05f5024e29f84bc81231074015842101220b3407f8fbf14f2074c3ae86f9127e28fc1b38fd305aa284a048c421083a105c0488093089a02647ca82670315026620e826b04d20fca049c41d005629e451e80ff05e60182048cf6b127e2fd4379891314f229ac34c826b1e0a22fc035840281133d9c02d40838456328203fc26b01e501ce4d78eb90c5d003e00789ac80ab0ff420b8c8c809318942818ffb0996080a022c0751d8500ee1a386f30f0615aa018cd031b1e00c46f28089000232bc01d80450d621a2c1af8e070326384a022cb610416385c0508e14807732bc74b82a10ba500a60148504806f3ee41b64035806a0bcc13486611d1a06cc55a89a10a8a1d0c06f40358baa099c1348ea50d9100960dd81b3006a110200fc0651e0a0124324833118ea01cc046859b093a314c25c85730ece19b4335875f09021c742968136800b00ec21884290e65000e00f8045003e00140018f4900a9007e134854b0a3e000c012800100b2007c01b86ff0a3a05d201bc00507ee0fd420e845e804b0164000851f000a00dc1868141004900de000801f04260012012c2690131001601280051361009610b800302ba149c28f83b11f2a04d41e2806d006e0094006808f00e3008c1e940379f2a05b409a83c308a202f472283d315da3272002c0030c3a152c36e80030c3a1474158826900b20994015801f03ea01c402d85c70572001427a810b009a16b2001c08300fe09ac01b85270762085c135814b000e099c03a800303fa3e1c06083ed012216fc04980850c2e0a1415e40939bd636740568d0a812307f421f8f8704d602441e985ac812302140b6874a810b3bc434a8325012d020e04289b104ce01d4001826b006e085c0c185bb0a2a0c0417f81c1000e020c285827d06e609c2042c26700ea000c13581830b763c8c77584f3060206ec3108007020a0c74041810b1f39020e133807505fe0c041358273006d01fe1358013006d01360078a54803f152c28f80c30a3e107c299854d04ca147402c815304d226c403f86071f3a05b405585c700b6035402682ef086e05a400f407f93620b9c02d80719f3a042c46a817080b7088402d80e080db1d0c03640518c1201440b940678106230a010c643039a0314010406583ae1c4402540579d4a04d200cc0010962099c13580c11306015c279837d0db2006420d83690bd2060c02ec69508660e647788097064a3fd202bc01304ce015c4c181fd0962098c03a826b0a2a149c1d885e91e360174161806500ce042c2d78fd3030619ca033c27b063a15d41fa846080cb0054085827b0c0d017678d826b023a07c434a84331de2025c192801480af260c0fe8007096201d402b8c850c8e145429383b108ee17a430b8ec3002900b670e8cb11c3200b47094057863a19fc0974051898a3b3a016c02d0735011e53f82df147d00a611e8239046e31c200bc2df0242) (ReplayFast.packedGroup 6 0x290c5208a39027a240201fc01b001900ae20f8006801b11540068cae804b08ec6ec40239d4a001e00384171fae000400f8051008a008c012800700ae007c026804b04c20162011c417000f015c0088023000e017401f80030082044c2128661006a175c2d2802a8083008c00182a28047017401f8051000616441fc83f50002109402080230049001e02e80030926121c2c480a3000e1092020c10f00810176028802100a200947b38731017d001e2c88661006a001a011c1eb133e056c1d0802280970144001803f0cce008402185250a763d9c08186bc80870144021401180223d2400f4043817e0082008c04b00a2007c20f841d0021007e0288042802315d40048283003e27e44f589e313ee076c2f1841506621bcc37789f113de1e0c008404b80a2012a02dc21f0041015e293803f80a200fa024c0490089014e12f8018809b3944044403b85a600ea007c9bd00d60052006c00f0019012e0078f96808f003c1de4043801e1b2201fc00f0c3900de00781348067003c375402f801e2822016c00f0b29001e003846e8057001c1854025801e3e52011c00702550086007826c803f003c4574019801e22d200ac00f1189004e00788a88023177c2cd81b518e9003e0018267000e008c010806704d6007c03a80c1001e109427983ff0022004c00a819d0086019c06080cd0059004e00f852700990046007826b09e6019c00f80190c0e16bc0378012801f0084033801f0182003c02180110032181c0af82810ae226a449989bd0b7e090a008c00f0eea019c021826b0e863212007c00f04c6007c13580110b16195c012802b005e149c086402f84d63e12015c01f00ce09ac0608333190a0e62012cebb03510046007826300223aec02d802a8023019c00c86070502264a007c02100ce098c4c1804f010e09bc2ed8025023e27e403a8607003e076413580090c8a278c1a686f70eb227cc00f826b0e8e074c00783d300221a52012c20f00ea007c0ec826b0012042c0178a35147a255c5218a1b1de20044328802514761d4c344402f841e09ac00f80090ca60d3437b86ef0eb21b94017826b1452025c73d8a5b002229da017c26b003e00240128a2503a62532012c6e50bc20c440d28938804301d400c82c6803f098c133801f083a083c100806704d616ec052806d001200844d4898b00f6008c49940218032098c00f81f100ce07f40b182671e46080401186070b5d007e0338075003e099c4c180190065007e03f801f1362019c2dd80b3016a02940fe89831a563c8c00f81f100ea030420a8eeb0f260e343118349059206743fa812907da0dc40b286fb007d007e033826b01e6321200ecc850142007465a8083192500766e48036802f322c2ec801f014232f41fb801d0efe1ac400b8cb8803f007c65b80030b5e3d6a00fcca50026000c00685af01823d946354017805e31aa004c04b12ce005c53c8009144e007c27c8a80803f009413380170ec900264fa804b12ce009400b8a790362284c0238a8100120bcc1788a7f00422452004c02504c2273c13388c1014e27d40d88a13008e2a040298009002e012c8058e8d0cc226e453f82d71c1a007c04085f71229014e19b800914e6012c4b3801714f200940f781eb1182245405381210f45011e2c9836a804b009400b861d0a4e011c025c8e913e9011e00b8a79001229cc5408447147e077c0848732804b002400b8a3f004a01d448a89b905b601c2012c0670bd1007e4b38a810646289c4fa81b11426005c53c800914e6009453f8419055629b200bc0171502196477588c1083a29fc00f89671e9228fc00b841f00be096437987830e721a64377891503a2002453981611dea0cc420a8a6d024602340328f0501a631d40a4806901520eaa00bcf49147e007c00b8060803f001c00f88c10047019c0e4401f883a29fc7a48a3f083e245402f8ee91502215442c806303ae012c37987830e721a6437c8f0500d6007a004ca570012149c540841f0046011c51f80171229011e7a4800880472484004c009004629e2004c8c104ce28fc0238a811e460022023c8c100ea24540ca8016801329e42f58267147e068c029818b001227d2011c0c100461e7a012c2f70211005e0eb86490bf60d04084834b0dee1d644b3807712ce009415983410bf607a40eb864902120d2c37786e50de61e0c36d87390d321be442a8859082a29b420e8a7f008e01e400f8f7700d60f5c00b8f81048e0c44513402583ae19242fd834102120d2c37b86ed12ce017403e81d70c9217ec1a081090696295c02b8a63004a23040638085083a29fa042c5fb0682042403c8062804b109c23286ef0d8e1bdc38f86f30e72030403385bb0afe060c1ea80a5004a273c53f872107ae14c412b8eaf0cd61c247bb8b971ce20eea03ec1d70c9217ec1a0810906961bdc3ac896700ef074c53c405783ae19242fd834102120d2c37b86ed12ce015c53c85e300bb0014539405783ae19242fd834102120d2c37b875903a6259a024c01900920144001805704d9016650c86970c01012612e825b003226c4001800700920f1c2688e5108221862024c0510b29011600c8003190a014400181351d4a09b405f85948033000c00c403f935224cc4de83351369006602c826700ce260c0fe8f87000e0124241848b0032028426384c5098211dc2d98eb9063a))) (q (q (ReplayFast.packedGroup 4 0x8400e826105220bfc14980f111aa0152010c01f05723f740104027803a098400282e7074a00da00fc011001e009c00f8295003a0004002899f07b609842b88019133601cc2c8803b1375009e007827b003e0a54000800507b6009c2b8859306c5009605180048043008411680248043000438a401d80060044010801d00460a5400fc0a30059007601a8001003e008475285710086267c0f5811d003a00da021c0a1005900d6010801f0142000407b802d800a003e7ee8001006900160028f49006d001601b841d000a23a44c94005936224cc3ba800f008e239400c81d7006e26ec48286f70dda0064192802d000a0a5a009c26100263d240104013939a0144009402f89be00ba01cc3fb005100d604a85d28033013400a89a9082a107c20e8039003100a614d8010803f0a8c008c01f002a0042011c0351fad005629389eb0a4e196402280030046010c0bb873b05460a6c30a804b01ca3b4a007c05314fa003c20f8918801f003c09c805700a629f400782cd1d49003e00780531e9229f2007c00f002a07540298a7d0012290c32985ef0051015e07c89bc80a70054028c3d10011013602880528097014402d400980a20022023c0511371011602880468073014401c403780a200da016c05100590106028840c8043014401040198032) (ReplayFast.packedGroup 2 0x360088003001a0fdc205800d802200341c9801e801b007c05080a3001a007c0118ec31fba00c2006c27b003e008400e8001004600640278025001a08dc01981ca801b005c167800c804b3f5c2e8825104ba06da010c01f004201040024021803e0284012401f8022007c1488293004e00841e6801f004e)) (q (ReplayFast.packedGroup 1 0x3f5c002803f005e0002003c41d000d002e1268059002100066c98003001a00540088003001600040078048802b0284014400b800e005400680390015) (ReplayFast.packedGroup 0 0xac002801b0006001c7eb8c850002151c01e8ea50026002c21240018012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22757 : (runProg 6 (evenMask 217) (s22757,get4 s22757 0) p22757).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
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
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h26 h36 h38 h40 h82 h84 h86 h88 h94 h100 h106 h108 h110 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u88 (R u86 Z1106 86) 88) 118)
  have u70 := (R u118 (R u88 (R u86 Z1118 86) 88) 118)
  have u24 := (R u88 Z1182 88)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22757 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4238 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5562 u26 26),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2203,(R (R Z6518 u94 94) u110 110),Z2203,Z2203⟩,⟨Z3189,Z7622,Z3189,Z3189⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z4722,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1267,(R (R Z5787 u36 36) u100 100),Z1267,Z1267⟩,⟨(R u49 Z2524 49),Z6745,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3357⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z5002 u36 36) u100 100),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R Z1446 u84 84),(R (R Z6036 u70 70) u82 82),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u49 Z2719 49),(R (R Z6971 u70 70) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3635⟩,⟨⟨Z679,Z5179,Z679,Z679⟩,⟨(R Z1788 u36 36),(R (R Z6220 u82 82) u110 110),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u106 Z2994 106),(R Z7187 u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4454,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z964 u84 84),Z5660,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6558,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3248 127),(R (R Z7693 u94 94) u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4772 u84 84),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5874,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u49 Z2545 49),Z6778,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3460⟩,⟨⟨(R u15 Z518 15),Z5047,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1504,(R Z6078 u70 70),Z1504,Z1504⟩,⟨(R u118 Z2796 118),(R Z7037 u82 82),(R u118 Z2796 118),(R u118 Z2796 118)⟩,Z3689⟩,⟨⟨(R (R (R Z722 u70 70) u94 94) u110 110),(R Z5247 u84 84),(R (R (R Z722 u70 70) u94 94) u110 110),(R (R (R Z722 u70 70) u94 94) u110 110)⟩,⟨Z1901,Z6270,Z1901,Z1901⟩,⟨(R u63 Z3037 63),(R (R Z7247 u82 82) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3885⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4534,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R Z996 u24 24),(R (R Z5715 u36 36) u100 100),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R Z2344 u110 110),(R Z6615 u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3264⟩,⟨⟨Z353,(R (R Z4865 u36 36) u100 100),Z353,Z353⟩,⟨Z1382,(R Z5962 u82 82),Z1382,Z1382⟩,⟨(R u113 Z2621 113),Z6848,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3521⟩,⟨⟨Z586,(R (R (R Z5105 u26 26) u36 36) u100 100),Z586,Z586⟩,⟨Z1606,Z6120,Z1606,Z1606⟩,⟨(R u40 Z2865 40),(R Z7081 u85 85),(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3735⟩,⟨⟨(R u79 Z751 79),(R (R Z5283 u38 38) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2024 u104 104),(R Z6340 u85 85),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3096 u44 44),(R Z7332 u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z4034⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4606 u38 38),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5764 u36 36) u100 100),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6708,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u65 Z434 65),(R Z4925 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1414,Z6000,Z1414,Z1414⟩,⟨(R Z2668 u36 36),(R (R (R Z6906 u70 70) u82 82) u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3579⟩,⟨⟨(R u15 Z622 15),(R (R Z5149 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6167,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2943 113),Z7136,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3767⟩,⟨⟨(R u79 Z785 79),(R Z5531 u26 26),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2108 u42 42),Z6456,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3128 63),(R (R Z7412 u85 85) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4154 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4330 u36 36) u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z887 u22 22),Z5606,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z2211 u44 44),(R Z6531 u94 94),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3200,(R Z7634 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u1 Z200 1),(R Z4734 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1283,(R Z5793 u38 38),Z1283,Z1283⟩,⟨(R u113 Z2529 113),(R Z6752 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3376⟩,⟨⟨(R u106 Z495 106),Z5011,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1455,(R Z6052 u70 70),Z1455,Z1455⟩,⟨(R u113 Z2738 113),(R (R Z6982 u70 70) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3642⟩,⟨⟨Z685,(R Z5211 u84 84),Z685,Z685⟩,⟨Z1810,(R Z6231 u82 82),Z1810,Z1810⟩,⟨(R u106 Z3001 106),(R (R Z7216 u82 82) u94 94),(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4470,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z969,(R (R Z5671 u36 36) u100 100),Z969,Z969⟩,⟨Z2300,Z6568,Z2300,Z2300⟩,⟨(R u127 Z3252 127),(R (R Z7719 u94 94) u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4803 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1344,(R Z5911 u94 94),Z1344,Z1344⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6815,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3488⟩,⟨⟨(R u15 Z531 15),Z5053,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z6086 u70 70) u110 110),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u118 Z2800 118),(R (R Z7049 u82 82) u110 110),(R u118 Z2800 118),(R u118 Z2800 118)⟩,Z3696⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5258 u36 36) u84 84) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1918,Z6284,Z1918,Z1918⟩,⟨(R u127 Z3056 127),(R (R Z7287 u82 82) u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z3939 u38 38)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4550,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1046 u22 22),(R Z5724 u38 38),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2352,Z6627,Z2352,Z2352⟩,(R u63 Z3268 63)⟩,⟨⟨(R u88 Z385 88),(R Z4872 u38 38),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1392,Z5978,Z1392,Z1392⟩,⟨(R u113 Z2632 113),(R Z6878 u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3540⟩,⟨⟨(R Z590 u44 44),(R Z5112 u26 26),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1629,Z6130,Z1629,Z1629⟩,⟨(R u88 Z2892 88),Z7108,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3741⟩,⟨⟨(R u79 Z757 79),(R (R Z5454 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2029,(R Z6408 u94 94),Z2029,Z2029⟩,⟨(R u108 Z3109 108),Z7342,(R u108 Z3109 108),(R u108 Z3109 108)⟩,(R Z4054 u84 84)⟩⟩,⟨⟨⟨Z146,Z4634,Z146,Z146⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5774 u36 36) u100 100),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u40 Z2469 40),(R Z6719 u70 70),(R u40 Z2469 40),(R u40 Z2469 40)⟩,Z3317⟩,⟨⟨(R u65 Z446 65),(R Z4935 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1424,(R Z6014 u110 110),Z1424,Z1424⟩,⟨Z2684,(R (R Z6914 u70 70) u82 82),Z2684,Z2684⟩,Z3596⟩,⟨⟨(R u79 Z647 79),(R (R Z5155 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z6174 u82 82) u85 85),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2955 113),(R Z7159 u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3794⟩,⟨⟨(R u79 Z789 79),(R Z5541 u26 26),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u106 Z2119 106),(R Z6480 u110 110),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3152 127),(R (R Z7434 u85 85) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4386 u26 26) u38 38),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z922,(R (R Z5613 u36 36) u100 100),Z922,Z922⟩,⟨(R u108 Z2224 108),Z6538,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u118 Z3208 118),(R Z7642 u94 94),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4754 u26 26),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1317,(R Z5808 u38 38),Z1317,Z1317⟩,⟨(R u113 Z2533 113),(R Z6761 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3417⟩,⟨⟨(R u106 Z500 106),(R (R Z5016 u36 36) u100 100),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1470,(R (R Z6059 u70 70) u94 94),Z1470,Z1470⟩,⟨(R u118 Z2787 118),(R (R Z6997 u70 70) u110 110),(R u118 Z2787 118),(R u118 Z2787 118)⟩,Z3649⟩,⟨⟨Z690,(R (R Z5224 u26 26) u84 84),Z690,Z690⟩,⟨(R Z1815 u100 100),Z6243,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u106 Z3007 106),(R (R Z7234 u82 82) u110 110),(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4494,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z978,Z5706,Z978,Z978⟩,⟨Z2318,Z6580,Z2318,Z2318⟩,⟨(R u127 Z3256 127),(R Z7763 u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4827,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1357,Z5922,Z1357,Z1357⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6825 u110 110),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3495⟩,⟨⟨(R u79 Z550 79),(R Z5062 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6092 u70 70),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z2826 63),(R Z7057 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3704⟩,⟨⟨(R u79 Z743 79),(R (R (R (R Z5268 u36 36) u38 38) u84 84) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u118 Z1956 118),(R (R Z6308 u85 85) u94 94),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u127 Z3063 127),(R Z7299 u85 85),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z3994 u26 26)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4558 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1142,(R (R (R Z5755 u36 36) u38 38) u100 100),Z1142,Z1142⟩,⟨(R (R Z2370 u38 38) u42 42),Z6664,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u1 Z408 1),Z4910,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1400,(R Z5987 u94 94),Z1400,Z1400⟩,⟨(R u113 Z2636 113),(R Z6889 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3555⟩,⟨⟨(R u108 Z606 108),Z5134,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u88 Z1650 88),Z6139,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2912,Z7117,Z2912,Z2912⟩,Z3756⟩,⟨⟨(R u15 Z761 15),(R (R Z5472 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z2050 40),Z6420,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u108 Z3114 108),(R (R Z7349 u94 94) u110 110),(R u108 Z3114 108),(R u108 Z3114 108)⟩,Z4106⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4682,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1247,(R (R Z5779 u36 36) u100 100),Z1247,Z1247⟩,⟨(R u49 Z2510 49),(R Z6728 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3324⟩,⟨⟨(R u65 Z452 65),(R (R Z4970 u26 26) u38 38),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1432,Z6020,Z1432,Z1432⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z6921 u70 70) u94 94),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3615⟩,⟨⟨(R u79 Z658 79),(R Z5160 u38 38),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u106 Z1755 106),(R Z6188 u82 82),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2965,(R (R Z7173 u82 82) u85 85),Z2965,Z2965⟩,Z3829⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5546 u26 26) u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6494 u94 94),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3163 127),(R Z7574 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4206 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4418 u26 26),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z940,(R Z5623 u38 38),Z940,Z940⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6548,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u63 Z3233 63),(R Z7656 u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z268 u22 22),Z4760,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5816 u38 38),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u113 Z2539 113),(R Z6768 u94 94),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3434⟩,⟨⟨(R u106 Z504 106),(R (R Z5020 u36 36) u100 100),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z6067 u70 70),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u118 (R u86 Z2792 86) 118),(R Z7024 u70 70),(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,Z3665⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z5236 u84 84),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R Z1893 u38 38),Z6254,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3018,(R (R Z7239 u82 82) u94 94),Z3018,Z3018⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4510,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z985,(R (R Z5711 u36 36) u100 100),Z985,Z985⟩,⟨Z2339,Z6599,Z2339,Z2339⟩,⟨(R u127 Z3260 127),(R Z7839 u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4859 u36 36) u38 38) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1369,(R Z5954 u70 70),Z1369,Z1369⟩,⟨(R u49 Z2597 49),(R (R Z6835 u94 94) u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3505⟩,⟨⟨Z565,(R (R Z5092 u36 36) u100 100),Z565,Z565⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6102 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z2849 127),Z7067,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3719⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5274 u36 36) u84 84) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1989,(R Z6326 u85 85),Z1989,Z1989⟩,⟨Z3082,(R Z7321 u94 94),Z3082,Z3082⟩,(R (R Z4010 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4579 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1154 u24 24),(R (R (R Z5759 u36 36) u38 38) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6692 u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u1 Z421 1),Z4919,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1404,Z5992,Z1404,Z1404⟩,⟨Z2656,(R Z6898 u70 70),Z2656,Z2656⟩,Z3572⟩,⟨⟨(R u108 Z611 108),(R Z5139 u38 38),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6153 u110 110),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2927 49),(R Z7125 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3762⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5511 u26 26) u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2095,Z6448,Z2095,Z2095⟩,⟨Z3124,Z7359,Z3124,Z3124⟩,Z4138⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4706,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1260 u26 26),(R (R Z5783 u36 36) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2516 49),(R Z6737 u94 94),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3328⟩,⟨⟨(R Z481 u42 42),(R Z4982 u38 38),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1441 u84 84),(R Z6030 u70 70),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u49 Z2712 49),(R Z6929 u70 70),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3619⟩,⟨⟨Z671,(R Z5164 u38 38),Z671,Z671⟩,⟨Z1782,(R Z6196 u82 82),Z1782,Z1782⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z7180 u82 82),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z3847⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5550 u26 26) u36 36) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z6500 u94 94),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3175,Z7591,Z3175,Z3175⟩,(R Z4222 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4242 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5577 u26 26),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2204,(R (R Z6520 u94 94) u110 110),Z2204,Z2204⟩,⟨Z3190,(R Z7629 u110 110),Z3190,Z3190⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z4726,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1268,(R (R Z5788 u36 36) u100 100),Z1268,Z1268⟩,⟨(R u113 Z2525 113),Z6747,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3359⟩,⟨⟨(R u106 Z489 106),(R Z5003 u38 38),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1447,(R Z6040 u70 70),Z1447,Z1447⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6972 u70 70),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3637⟩,⟨⟨Z682,Z5189,Z682,Z682⟩,⟨(R Z1789 u36 36),(R Z6222 u82 82),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2995,(R (R Z7190 u82 82) u85 85),Z2995,Z2995⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4458,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z965 u84 84),(R (R (R Z5663 u36 36) u38 38) u100 100),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u108 Z2287 108),Z6560,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3249 127),(R Z7694 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4773 u84 84),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5879 u70 70),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u49 Z2549 49),(R Z6781 u85 85),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3463⟩,⟨⟨(R u15 Z519 15),Z5049,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1510,(R Z6079 u70 70),Z1510,Z1510⟩,⟨(R u118 (R u86 Z2797 86) 118),(R Z7041 u82 82),(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,Z3690⟩,⟨⟨(R (R (R Z723 u70 70) u94 94) u110 110),(R (R (R Z5248 u36 36) u84 84) u100 100),(R (R (R Z723 u70 70) u94 94) u110 110),(R (R (R Z723 u70 70) u94 94) u110 110)⟩,⟨Z1906,Z6272,Z1906,Z1906⟩,⟨(R u127 Z3045 127),(R (R Z7253 u82 82) u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3886⟩⟩,⟨⟨⟨Z88,Z4538,Z88,Z88⟩,⟨Z1037,(R (R Z5716 u36 36) u100 100),Z1037,Z1037⟩,⟨(R Z2345 u110 110),(R Z6616 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u63 Z3265 63)⟩,⟨⟨Z354,(R (R Z4866 u36 36) u100 100),Z354,Z354⟩,⟨Z1388,(R Z5964 u82 82),Z1388,Z1388⟩,⟨(R u113 Z2622 113),(R Z6852 u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3522⟩,⟨⟨(R Z587 u44 44),(R (R Z5106 u26 26) u38 38),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1619,Z6124,Z1619,Z1619⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z7103 u110 110),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,Z3737⟩,⟨⟨(R u79 Z753 79),(R (R Z5284 u38 38) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2025 u104 104),(R Z6346 u85 85),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z3097 u44 44),Z7333,(R Z3097 u44 44),(R Z3097 u44 44)⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4610 u38 38),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5765 u36 36) u100 100),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6713 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u65 Z437 65),(R Z4926 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1416 u26 26),Z6006,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R Z2670 u36 36),(R (R Z6907 u70 70) u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3585⟩,⟨⟨(R u15 Z634 15),(R (R Z5152 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6168,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2947 113),Z7144,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3773⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5532 u26 26) u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u106 Z2110 106),Z6460,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3138 63),(R (R Z7423 u85 85) u94 94),(R u63 Z3138 63),(R u63 Z3138 63)⟩,Z4166⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4370 u26 26),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z888 u26 26),(R (R (R Z5608 u36 36) u38 38) u100 100),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2212 u44 44),Z6534,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3201 u54 54),(R Z7635 u94 94),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u1 Z201 1),Z4738,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1285,(R Z5803 u38 38),Z1285,Z1285⟩,⟨(R u113 Z2530 113),(R (R Z6753 u82 82) u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3378⟩,⟨⟨Z497,(R (R (R Z5012 u36 36) u38 38) u100 100),Z497,Z497⟩,⟨Z1456,(R Z6054 u70 70),Z1456,Z1456⟩,⟨(R u113 Z2743 113),(R (R (R Z6988 u70 70) u94 94) u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3644⟩,⟨⟨Z686,(R (R (R Z5212 u36 36) u84 84) u100 100),Z686,Z686⟩,⟨(R Z1812 u100 100),(R Z6232 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u106 Z3003 106),(R Z7226 u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4474 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z972,(R Z5679 u38 38),Z972,Z972⟩,⟨Z2302,Z6570,Z2302,Z2302⟩,⟨(R u127 Z3253 127),(R Z7720 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4813 u26 26),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1349,Z5914,Z1349,Z1349⟩,⟨(R u113 Z2569 113),Z6817,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3489⟩,⟨⟨(R u79 Z539 79),(R (R Z5059 u26 26) u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z6087 u70 70) u110 110),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u63 Z2815 63),(R Z7050 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3697⟩,⟨⟨(R u15 Z735 15),(R (R Z5259 u38 38) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1920,Z6290,Z1920,Z1920⟩,⟨(R u127 Z3057 127),(R Z7291 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3974⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4553 u36 36) u38 38) u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1048 u22 22),Z5749,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2358,Z6628,Z2358,Z2358⟩,(R u63 Z3269 63)⟩,⟨⟨(R u88 Z396 88),(R Z4873 u38 38),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1393,Z5980,Z1393,Z1393⟩,⟨(R u113 Z2633 113),(R Z6880 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3542⟩,⟨⟨(R Z591 u44 44),(R Z5114 u26 26),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1630 u24 24),Z6131,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u118 (R u88 Z2898 88) 118),Z7110,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩,Z3742⟩,⟨⟨Z758,(R (R (R Z5464 u36 36) u38 38) u100 100),Z758,Z758⟩,⟨(R u40 Z2038 40),Z6410,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u108 Z3111 108),(R Z7343 u94 94),(R u108 Z3111 108),(R u108 Z3111 108)⟩,(R Z4066 u26 26)⟩⟩,⟨⟨⟨Z158,Z4638,Z158,Z158⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5775 u36 36) u100 100),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2477 u44 44),(R (R Z6720 u70 70) u94 94),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3318⟩,⟨⟨(R u65 Z447 65),(R Z4966 u26 26),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1426,(R Z6015 u110 110),Z1426,Z1426⟩,⟨(R Z2694 u100 100),(R (R Z6917 u70 70) u85 85),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3602⟩,⟨⟨(R u79 Z648 79),(R (R Z5156 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6182 u82 82),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2956 113),(R Z7167 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3799⟩,⟨⟨(R u79 Z790 79),(R (R (R (R Z5542 u26 26) u36 36) u38 38) u100 100),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2135,Z6482,Z2135,Z2135⟩,⟨(R u127 Z3153 127),(R (R (R Z7440 u85 85) u94 94) u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4402 u26 26),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z923,(R (R Z5614 u36 36) u100 100),Z923,Z923⟩,⟨Z2241,Z6540,Z2241,Z2241⟩,⟨(R u118 Z3214 118),(R Z7648 u110 110),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u65 Z233 65),Z4756,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1318,(R Z5810 u38 38),Z1318,Z1318⟩,⟨(R u113 Z2534 113),(R Z6763 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3418⟩,⟨⟨(R u106 Z501 106),(R (R Z5017 u36 36) u100 100),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1471,(R Z6062 u70 70),Z1471,Z1471⟩,⟨(R u118 (R u86 Z2788 86) 118),(R Z6998 u70 70),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,Z3651⟩,⟨⟨Z691,(R (R (R (R Z5225 u26 26) u36 36) u84 84) u100 100),Z691,Z691⟩,⟨Z1817,Z6244,Z1817,Z1817⟩,⟨(R u106 Z3010 106),(R Z7235 u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4498,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z979,Z5707,Z979,Z979⟩,⟨Z2319,(R Z6587 u110 110),Z2319,Z2319⟩,⟨(R u127 Z3257 127),Z7767,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4836,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1363,Z5930,Z1363,Z1363⟩,⟨Z2594,Z6826,Z2594,Z2594⟩,Z3496⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5063 u36 36) u84 84) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6098 u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2840 127),Z7058,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3706⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5269 u36 36) u84 84) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R Z1972 u70 70) u104 104) u110 110),(R Z6310 u85 85),(R (R (R Z1972 u70 70) u104 104) u110 110),(R (R (R Z1972 u70 70) u104 104) u110 110)⟩,⟨Z3068,(R Z7301 u85 85),Z3068,Z3068⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4574 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1145,(R (R (R Z5756 u36 36) u38 38) u100 100),Z1145,Z1145⟩,⟨Z2401,Z6670,Z2401,Z2401⟩,(R u63 Z3273 63)⟩,⟨⟨(R u1 Z411 1),(R Z4912 u38 38),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1401,(R Z5988 u94 94),Z1401,Z1401⟩,⟨Z2645,(R (R Z6890 u70 70) u94 94),Z2645,Z2645⟩,Z3557⟩,⟨⟨(R u108 Z607 108),Z5135,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1655 u94 94),Z6140,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2917 49),(R Z7118 u94 94),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3758⟩,⟨⟨(R u15 Z762 15),(R Z5480 u38 38),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R Z6436 u110 110),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u108 Z3116 108),(R Z7350 u94 94),(R u108 Z3116 108),(R u108 Z3116 108)⟩,Z4110⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4690,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1256 u26 26),(R (R Z5780 u36 36) u100 100),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u49 Z2511 49),(R Z6730 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3325⟩,⟨⟨Z455,(R Z4977 u26 26),Z455,Z455⟩,⟨Z1433,Z6026,Z1433,Z1433⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6922 u70 70),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3616⟩,⟨⟨(R u79 Z659 79),(R Z5161 u38 38),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u106 Z1756 106),(R (R Z6190 u82 82) u94 94),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2966,(R Z7176 u82 82),Z2966,Z2966⟩,Z3830⟩,⟨⟨(R u79 Z794 79),(R (R (R Z5547 u26 26) u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u106 Z2170 106),(R Z6495 u94 94),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3164 127),Z7577,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4210 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4426,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z941,(R (R Z5653 u36 36) u100 100),Z941,Z941⟩,⟨(R u108 Z2274 108),(R Z6554 u110 110),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3235 63),(R Z7663 u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z269 u38 38),Z4764,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5824,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u113 Z2540 113),Z6769,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3437⟩,⟨⟨(R u106 Z505 106),(R Z5021 u38 38),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1496 u94 94),(R Z6068 u70 70),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u118 Z2793 118),(R (R Z7031 u70 70) u110 110),(R u118 Z2793 118),(R u118 Z2793 118)⟩,Z3666⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R (R Z5237 u36 36) u84 84) u100 100),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R Z1894 u38 38),Z6256,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z3024 63),(R (R Z7240 u82 82) u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4514 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z986,(R (R Z5712 u36 36) u100 100),Z986,Z986⟩,⟨Z2341,Z6600,Z2341,Z2341⟩,⟨(R u127 Z3261 127),Z7841,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4860 u36 36) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1370,(R Z5956 u70 70),Z1370,Z1370⟩,⟨(R u49 Z2598 49),(R Z6836 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3506⟩,⟨⟨Z567,(R Z5093 u38 38),Z567,Z567⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6104 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2852 127),(R Z7070 u85 85),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3722⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5275 u36 36) u84 84) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2003,(R Z6328 u85 85),Z2003,Z2003⟩,⟨Z3086,Z7324,Z3086,Z3086⟩,(R Z4014 u38 38)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4586 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1161 88),(R (R (R Z5760 u36 36) u38 38) u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6699 u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u1 Z423 1),Z4920,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1411,Z5994,Z1411,Z1411⟩,⟨Z2658,(R Z6900 u70 70),Z2658,Z2658⟩,Z3575⟩,⟨⟨Z612,Z5144,Z612,Z612⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6156 u110 110),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2930 49),(R Z7127 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3763⟩,⟨⟨(R u15 Z766 15),(R Z5519 u26 26),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2096,(R Z6450 u94 94),Z2096,Z2096⟩,⟨(R u63 Z3125 63),Z7361,(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4142⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4710,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1262,(R (R Z5784 u36 36) u100 100),Z1262,Z1262⟩,⟨(R u49 Z2517 49),Z6739,(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3352⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4989,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R Z1442 u84 84),(R Z6031 u70 70),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2713 49),(R Z6931 u70 70),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3620⟩,⟨⟨Z676,Z5166,Z676,Z676⟩,⟨Z1785,(R Z6200 u82 82),Z1785,Z1785⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z7182 u82 82),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z3848⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5554 u26 26) u38 38),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 Z2182 106),(R Z6510 u94 94),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3177,Z7596,Z3177,Z3177⟩,(R Z4230 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4246 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z5598 u36 36) u100 100),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2209,(R Z6522 u94 94),Z2209,Z2209⟩,⟨Z3196,Z7631,Z3196,Z3196⟩⟩,⟨⟨Z194,Z4730,Z194,Z194⟩,⟨Z1274,(R Z5791 u38 38),Z1274,Z1274⟩,⟨(R u113 Z2526 113),(R Z6748 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3372⟩,⟨⟨Z491,Z5008,Z491,Z491⟩,⟨Z1452,(R (R Z6042 u70 70) u85 85),Z1452,Z1452⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R Z6978 u70 70) u110 110),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3639⟩,⟨⟨Z683,Z5191,Z683,Z683⟩,⟨Z1808,(R Z6224 u82 82),Z1808,Z1808⟩,⟨(R u106 Z2997 106),(R (R (R Z7191 u82 82) u85 85) u94 94),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3861⟩⟩,⟨⟨⟨Z35,Z4462,Z35,Z35⟩,⟨(R Z966 u84 84),(R (R Z5668 u36 36) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6566,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u127 Z3250 127),(R Z7696 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z300,(R (R (R Z4774 u36 36) u84 84) u100 100),Z300,Z300⟩,⟨Z1341,Z5882,Z1341,Z1341⟩,⟨(R u49 Z2550 49),(R (R Z6782 u85 85) u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3465⟩,⟨⟨(R u15 Z524 15),Z5050,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1516,(R Z6080 u70 70),Z1516,Z1516⟩,⟨(R u118 (R u86 Z2798 86) 118),(R (R Z7042 u82 82) u94 94),(R u118 (R u86 Z2798 86) 118),(R u118 (R u86 Z2798 86) 118)⟩,Z3691⟩,⟨⟨(R u15 Z727 15),(R Z5255 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1911,(R Z6278 u110 110),Z1911,Z1911⟩,⟨(R u127 Z3049 127),(R Z7254 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z3907 u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4542,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1038,(R Z5719 u38 38),Z1038,Z1038⟩,⟨Z2347,Z6618,Z2347,Z2347⟩,(R u63 Z3266 63)⟩,⟨⟨Z364,(R (R Z4867 u36 36) u100 100),Z364,Z364⟩,⟨Z1389,Z5968,Z1389,Z1389⟩,⟨(R u113 Z2623 113),Z6862,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3524⟩,⟨⟨(R Z588 u44 44),(R Z5110 u26 26),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1627 u24 24),(R Z6126 u94 94),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u118 Z2886 118),Z7106,(R u118 Z2886 118),(R u118 Z2886 118)⟩,Z3738⟩,⟨⟨(R u79 Z754 79),(R Z5419 u26 26),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2027 u104 104),(R Z6348 u85 85),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u108 Z3105 108),(R Z7339 u110 110),(R u108 Z3105 108),(R u108 Z3105 108)⟩,Z4042⟩⟩,⟨⟨⟨Z139,(R Z4614 u38 38),Z139,Z139⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5766 u36 36) u100 100),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2454,(R (R Z6714 u70 70) u82 82),Z2454,Z2454⟩,(R u127 Z3300 127)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4927 u36 36) u84 84) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1421,Z6008,Z1421,Z1421⟩,⟨(R Z2671 u36 36),(R (R Z6911 u70 70) u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3589⟩,⟨⟨(R u79 Z645 79),(R (R Z5153 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1712,(R Z6170 u82 82),Z1712,Z1712⟩,⟨(R u113 Z2952 113),(R Z7148 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3774⟩,⟨⟨(R u79 Z787 79),(R (R Z5533 u26 26) u38 38),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u106 Z2115 106),Z6464,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3140 63),(R Z7424 u85 85),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4374 u26 26),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z5609 u36 36) u100 100),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2214 u44 44),Z6535,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3202 u54 54),(R (R Z7639 u94 94) u110 110),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u1 Z206 1),Z4740,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1286,(R Z5805 u38 38),Z1286,Z1286⟩,⟨(R u113 Z2531 113),(R Z6756 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3380⟩,⟨⟨(R u106 Z498 106),(R (R Z5013 u36 36) u100 100),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1464,(R Z6056 u70 70),Z1464,Z1464⟩,⟨(R u118 Z2782 118),(R (R Z6989 u70 70) u94 94),(R u118 Z2782 118),(R u118 Z2782 118)⟩,Z3645⟩,⟨⟨Z688,(R (R Z5222 u26 26) u84 84),Z688,Z688⟩,⟨(R Z1813 u100 100),(R Z6236 u85 85),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z3004,(R (R Z7227 u82 82) u94 94),Z3004,Z3004⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4478 u38 38),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z973,Z5686,Z973,Z973⟩,⟨Z2303,Z6572,Z2303,Z2303⟩,⟨(R u127 Z3254 127),(R (R Z7727 u94 94) u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4815 u26 26),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1350,Z5915,Z1350,Z1350⟩,⟨(R u113 Z2570 113),(R Z6818 u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3491⟩,⟨⟨(R u79 Z543 79),(R Z5060 u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z6088 u70 70) u110 110),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u63 Z2820 63),(R Z7052 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3701⟩,⟨⟨(R u15 Z741 15),(R Z5266 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1922,Z6292,Z1922,Z1922⟩,⟨(R u127 Z3061 127),(R Z7295 u85 85),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3978⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4554 u36 36) u38 38) u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1129,Z5751,Z1129,Z1129⟩,⟨Z2364,(R Z6659 u110 110),Z2364,Z2364⟩,(R u63 Z3270 63)⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4904 u84 84),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1394,Z5982,Z1394,Z1394⟩,⟨(R u113 Z2634 113),(R (R Z6884 u70 70) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3543⟩,⟨⟨(R u108 Z600 108),(R (R Z5128 u36 36) u100 100),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1631 u24 24),Z6132,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z7114 u110 110),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩,Z3745⟩,⟨⟨(R u15 Z759 15),(R (R Z5469 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z2039 40),Z6412,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z3112,(R Z7345 u94 94),Z3112,Z3112⟩,Z4070⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4674,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5776 u36 36) u100 100),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z6725 u70 70),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3320⟩,⟨⟨(R u65 Z449 65),(R Z4968 u26 26),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1427,(R Z6016 u110 110),Z1427,Z1427⟩,⟨(R Z2695 u84 84),(R Z6919 u70 70),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3613⟩,⟨⟨(R u79 Z656 79),(R Z5157 u38 38),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z6184 u82 82),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2958 113),(R Z7169 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3823⟩,⟨⟨(R u79 Z791 79),(R (R (R Z5543 u26 26) u36 36) u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6491,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3154 127),(R (R Z7441 u85 85) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4198 u26 26) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4406 u26 26),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z934,(R (R Z5615 u36 36) u100 100),Z934,Z934⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6546,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R (R Z3226 u94 94) u110 110),Z7649,(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨(R u65 Z238 65),Z4757,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1324,(R Z5811 u38 38),Z1324,Z1324⟩,⟨(R u113 Z2536 113),(R Z6764 u85 85),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3420⟩,⟨⟨Z502,(R (R Z5018 u36 36) u100 100),Z502,Z502⟩,⟨Z1492,(R Z6063 u70 70),Z1492,Z1492⟩,⟨(R u118 (R u86 Z2789 86) 118),(R (R Z7012 u70 70) u110 110),(R u118 (R u86 Z2789 86) 118),(R u118 (R u86 Z2789 86) 118)⟩,Z3661⟩,⟨⟨Z694,(R (R (R Z5226 u26 26) u38 38) u84 84),Z694,Z694⟩,⟨Z1871,Z6248,Z1871,Z1871⟩,⟨(R u106 Z3011 106),(R Z7237 u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4502,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z980,(R (R (R Z5708 u36 36) u38 38) u100 100),Z980,Z980⟩,⟨Z2321,(R Z6588 u110 110),Z2321,Z2321⟩,⟨(R u127 Z3258 127),Z7816,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4849 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1364,(R Z5939 u110 110),Z1364,Z1364⟩,⟨(R u49 Z2595 49),Z6828,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3498⟩,⟨⟨(R u79 Z557 79),(R (R Z5064 u38 38) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6099 u70 70),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2841 127),(R Z7064 u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3716⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5272 u36 36) u84 84) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1977,(R Z6312 u85 85),Z1977,Z1977⟩,⟨Z3071,(R (R Z7303 u85 85) u110 110),Z3071,Z3071⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4577 u36 36) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1151 u24 24),(R (R (R Z5757 u36 36) u38 38) u100 100),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6672,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u1 Z414 1),Z4916,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1402,Z5990,Z1402,Z1402⟩,⟨Z2647,(R Z6891 u70 70),Z2647,Z2647⟩,Z3559⟩,⟨⟨(R u108 Z609 108),Z5136,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6147,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2920 49),(R Z7119 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3759⟩,⟨⟨(R u15 Z763 15),(R Z5509 u26 26),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),Z6438,(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨(R u108 Z3117 108),(R Z7352 u94 94),(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨Z172,Z4694,Z172,Z172⟩,⟨(R Z1257 u26 26),(R (R Z5781 u36 36) u100 100),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u49 Z2514 49),(R Z6731 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3326⟩,⟨⟨Z459,Z4980,Z459,Z459⟩,⟨Z1436,Z6027,Z1436,Z1436⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6924 u70 70),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3617⟩,⟨⟨(R u79 Z660 79),(R Z5162 u38 38),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1761 u100 100),(R (R Z6192 u82 82) u94 94),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2986 u42 42),(R (R Z7177 u82 82) u94 94),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3832⟩,⟨⟨Z810,(R (R (R Z5548 u26 26) u36 36) u100 100),Z810,Z810⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z6496 u94 94),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3165 127),(R Z7585 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R (R Z4214 u36 36) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4434 u38 38),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z960,(R Z5654 u38 38),Z960,Z960⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6555 u110 110),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u63 Z3242 63),(R Z7682 u110 110),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4765,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1337 u94 94),Z5828,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u49 Z2543 49),(R Z6775 u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3439⟩,⟨⟨Z506,(R Z5023 u38 38),Z506,Z506⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z6070 u70 70),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u118 (R u86 Z2794 86) 118),(R (R Z7033 u70 70) u110 110),(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,Z3668⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R (R Z5238 u38 38) u84 84),(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R Z1896 u38 38),Z6260,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z3025 63),(R (R (R Z7244 u82 82) u94 94) u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4518 u38 38),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z990,(R (R Z5713 u36 36) u100 100),Z990,Z990⟩,⟨(R Z2342 u110 110),Z6607,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3262 127),(R Z7850 u110 110),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4863 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1371,Z5958,Z1371,Z1371⟩,⟨(R u49 Z2609 49),(R Z6838 u94 94),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3510⟩,⟨⟨Z576,(R Z5103 u26 26),Z576,Z576⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6106,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2855,(R (R Z7071 u85 85) u94 94),Z2855,Z2855⟩,Z3724⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5276 u36 36) u84 84) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2015,(R (R Z6336 u85 85) u110 110),Z2015,Z2015⟩,⟨(R Z3094 u44 44),Z7329,(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4590 u38 38),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1162 88),(R (R Z5762 u36 36) u100 100),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6700 u110 110),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u1 Z424 1),(R (R Z4923 u26 26) u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1412,Z5996,Z1412,Z1412⟩,⟨Z2660,(R (R Z6901 u70 70) u82 82),Z2660,Z2660⟩,Z3577⟩,⟨⟨Z618,Z5145,Z618,Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6158,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2932 49),(R Z7133 u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3764⟩,⟨⟨(R u15 Z767 15),(R Z5521 u26 26),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2104 u42 42),(R Z6452 u94 94),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3126 63),(R Z7392 u110 110),(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4146⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4714,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1264,(R (R Z5785 u36 36) u100 100),Z1264,Z1264⟩,⟨(R u49 Z2518 49),Z6740,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3353⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4991,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1443,(R Z6032 u70 70),Z1443,Z1443⟩,⟨(R u49 Z2717 49),(R (R (R Z6935 u70 70) u85 85) u94 94),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3632⟩,⟨⟨Z677,Z5167,Z677,Z677⟩,⟨(R Z1786 u36 36),(R Z6204 u82 82),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2991 u26 26) u42 42),(R (R Z7184 u82 82) u110 110),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,Z3849⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5555 u26 26) u38 38),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6511 u94 94),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3183,Z7604,Z3183,Z3183⟩,(R Z4231 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4250 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z5599 u38 38),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R Z2210 u44 44),(R Z6524 u94 94),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3199 u54 54),(R Z7633 u94 94),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u1 Z199 1),Z4733,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1282,(R Z5792 u38 38),Z1282,Z1282⟩,⟨(R u113 Z2527 113),(R (R Z6749 u82 82) u85 85),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3375⟩,⟨⟨(R u106 Z492 106),Z5010,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1454,(R Z6050 u70 70),Z1454,Z1454⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6979 u70 70),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3641⟩,⟨⟨Z684,Z5192,Z684,Z684⟩,⟨Z1809,(R Z6230 u82 82),Z1809,Z1809⟩,⟨Z2998,(R (R Z7199 u82 82) u85 85),Z2998,Z2998⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4466,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z967 u84 84),(R (R Z5669 u36 36) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2295,Z6567,Z2295,Z2295⟩,⟨(R u127 Z3251 127),(R Z7709 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4782 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1343,Z5890,Z1343,Z1343⟩,⟨(R u49 Z2551 49),(R Z6790 u85 85),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3467⟩,⟨⟨(R u15 Z525 15),Z5052,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z6085 u70 70) u110 110),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u118 (R u86 Z2799 86) 118),(R Z7043 u82 82),(R u118 (R u86 Z2799 86) 118),(R u118 (R u86 Z2799 86) 118)⟩,Z3692⟩,⟨⟨(R u15 Z730 15),(R Z5257 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1912,(R Z6280 u110 110),Z1912,Z1912⟩,⟨(R u127 Z3051 127),(R (R Z7279 u82 82) u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3931⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4546,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1044 u22 22),(R Z5723 u38 38),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2351,Z6620,Z2351,Z2351⟩,(R u63 Z3267 63)⟩,⟨⟨(R u40 Z366 40),(R Z4868 u38 38),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1390,(R Z5970 u85 85),Z1390,Z1390⟩,⟨(R u113 Z2624 113),(R Z6870 u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3536⟩,⟨⟨(R Z589 u44 44),(R Z5111 u26 26),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1628 u24 24),(R Z6128 u94 94),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z7107 u94 94),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,Z3739⟩,⟨⟨(R u79 Z755 79),(R Z5445 u38 38),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2028 u104 104),Z6404,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u108 Z3107 108),Z7340,(R u108 Z3107 108),(R u108 Z3107 108)⟩,Z4046⟩⟩,⟨⟨⟨Z141,(R Z4618 u38 38),Z141,Z141⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5767 u36 36) u100 100),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u40 Z2468 40),(R Z6715 u70 70),(R u40 Z2468 40),(R u40 Z2468 40)⟩,Z3316⟩,⟨⟨(R u65 Z441 65),(R (R Z4928 u38 38) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1423,(R Z6013 u110 110),Z1423,Z1423⟩,⟨Z2678,(R (R (R Z6913 u70 70) u82 82) u110 110),Z2678,Z2678⟩,Z3591⟩,⟨⟨(R u79 Z646 79),(R (R Z5154 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z6172 u82 82),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2953 113),Z7151,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3793⟩,⟨⟨(R u79 Z788 79),(R Z5540 u26 26),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u106 Z2116 106),Z6472,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3151 127),(R (R Z7430 u85 85) u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4174⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4378 u26 26),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R (R Z5611 u36 36) u100 100),Z917,Z917⟩,⟨(R u108 Z2217 108),Z6536,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3203 u54 54),(R Z7640 u94 94),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u1 Z207 1),Z4749,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1287,(R Z5807 u38 38),Z1287,Z1287⟩,⟨(R u113 Z2532 113),(R (R Z6760 u82 82) u110 110),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3412⟩,⟨⟨Z499,(R (R Z5015 u36 36) u100 100),Z499,Z499⟩,⟨Z1465,(R (R Z6058 u70 70) u94 94),Z1465,Z1465⟩,⟨(R u118 (R u86 Z2783 86) 118),(R (R Z6991 u70 70) u94 94),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,Z3647⟩,⟨⟨Z689,(R (R Z5223 u26 26) u84 84),Z689,Z689⟩,⟨(R Z1814 u100 100),Z6242,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z3006,(R Z7228 u82 82),Z3006,Z3006⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4482,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z974,Z5704,Z974,Z974⟩,⟨Z2304,Z6578,Z2304,Z2304⟩,⟨(R u127 Z3255 127),(R (R Z7729 u94 94) u110 110),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z4816 u26 26) u36 36) u100 100),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1356,Z5918,Z1356,Z1356⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6819,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3493⟩,⟨⟨(R u79 Z544 79),(R Z5061 u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1553,(R Z6090 u70 70),Z1553,Z1553⟩,⟨(R u63 Z2821 63),Z7056,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3703⟩,⟨⟨(R u79 Z742 79),(R Z5267 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1923,(R (R Z6307 u85 85) u94 94),Z1923,Z1923⟩,⟨(R u127 Z3062 127),(R (R Z7296 u85 85) u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4556 u36 36) u38 38) u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1141,(R (R (R Z5753 u36 36) u38 38) u100 100),Z1141,Z1141⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6660 u110 110),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,(R u63 Z3271 63)⟩,⟨⟨Z406,Z4909,Z406,Z406⟩,⟨Z1399,Z5984,Z1399,Z1399⟩,⟨(R u113 Z2635 113),(R Z6885 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3553⟩,⟨⟨Z605,(R Z5129 u38 38),Z605,Z605⟩,⟨(R u88 Z1649 88),Z6136,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u88 Z2903 88),Z7115,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3746⟩,⟨⟨(R u15 Z760 15),(R (R Z5470 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z2040 40),Z6416,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u108 Z3113 108),(R Z7347 u94 94),(R u108 Z3113 108),(R u108 Z3113 108)⟩,Z4078⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4678,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1235,(R (R Z5778 u36 36) u100 100),Z1235,Z1235⟩,⟨(R u49 Z2509 49),(R (R Z6727 u70 70) u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3321⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4969 u26 26) u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1430,Z6018,Z1430,Z1430⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6920 u70 70),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3614⟩,⟨⟨(R u79 Z657 79),(R Z5159 u38 38),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6186 u82 82),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2961,Z7171,Z2961,Z2961⟩,Z3828⟩,⟨⟨(R u79 Z792 79),(R (R (R Z5545 u26 26) u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6492,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3162 127),(R (R Z7443 u85 85) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4202 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4410 u26 26),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,(R (R Z5616 u36 36) u100 100),Z935,Z935⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6547,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3232 63),Z7651,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z4758 u36 36) u100 100),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1330,(R Z5813 u38 38),Z1330,Z1330⟩,⟨(R u113 Z2538 113),Z6767,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3432⟩,⟨⟨(R u106 Z503 106),(R (R Z5019 u36 36) u100 100),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z6064 u70 70),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u118 Z2791 118),(R (R Z7023 u70 70) u110 110),(R u118 Z2791 118),(R u118 Z2791 118)⟩,Z3663⟩,⟨⟨Z695,(R Z5235 u84 84),Z695,Z695⟩,⟨Z1885,(R Z6250 u94 94),Z1885,Z1885⟩,⟨Z3013,(R (R Z7238 u82 82) u94 94),Z3013,Z3013⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4506,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z984,(R (R Z5709 u36 36) u100 100),Z984,Z984⟩,⟨Z2338,Z6590,Z2338,Z2338⟩,⟨(R u127 Z3259 127),(R Z7837 u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4857,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1366,Z5942,Z1366,Z1366⟩,⟨(R u49 Z2596 49),(R Z6829 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3500⟩,⟨⟨Z562,(R Z5072 u84 84),Z562,Z562⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6100 u70 70),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2846 127),Z7065,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3718⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5273 u36 36) u84 84) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 Z1978 40),(R Z6316 u85 85),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z3073,(R Z7304 u85 85),Z3073,Z3073⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4578 u36 36) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1153 u24 24),(R (R (R Z5758 u36 36) u38 38) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6690 u110 110),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u1 Z415 1),Z4917,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1403,Z5991,Z1403,Z1403⟩,⟨Z2654,(R (R Z6897 u70 70) u110 110),Z2654,Z2654⟩,Z3560⟩,⟨⟨(R u108 Z610 108),(R (R Z5138 u36 36) u100 100),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6148,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2921 49),(R Z7120 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3760⟩,⟨⟨(R u15 Z764 15),(R Z5510 u26 26),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2083,Z6440,Z2083,Z2083⟩,⟨Z3119,(R Z7358 u110 110),Z3119,Z3119⟩,(R Z4134 u26 26)⟩⟩,⟨⟨⟨Z178,Z4698,Z178,Z178⟩,⟨(R Z1259 u26 26),(R (R Z5782 u36 36) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2515 49),Z6736,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3327⟩,⟨⟨(R Z480 u26 26),(R (R Z4981 u36 36) u100 100),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1439,Z6028,Z1439,Z1439⟩,⟨Z2700,(R (R Z6928 u70 70) u110 110),Z2700,Z2700⟩,Z3618⟩,⟨⟨Z669,(R Z5163 u38 38),Z669,Z669⟩,⟨Z1765,(R Z6194 u82 82),Z1765,Z1765⟩,⟨(R Z2987 u26 26),(R Z7178 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3842⟩,⟨⟨Z811,(R (R (R Z5549 u26 26) u36 36) u100 100),Z811,Z811⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6499 u94 94),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3166 127),(R Z7587 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4218 u38 38) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4450,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z961,Z5659,Z961,Z961⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z6556 u110 110),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u63 Z3247 63),(R Z7684 u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4771 u84 84),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1338 u82 82),Z5853,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u49 Z2544 49),Z6776,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3456⟩,⟨⟨Z512,(R Z5024 u38 38),Z512,Z512⟩,⟨Z1503,(R Z6072 u70 70),Z1503,Z1503⟩,⟨(R u118 (R u86 Z2795 86) 118),(R Z7035 u70 70),(R u118 (R u86 Z2795 86) 118),(R u118 (R u86 Z2795 86) 118)⟩,Z3686⟩,⟨⟨(R (R (R Z721 u70 70) u94 94) u110 110),(R Z5245 u84 84),(R (R (R Z721 u70 70) u94 94) u110 110),(R (R (R Z721 u70 70) u94 94) u110 110)⟩,⟨Z1899,Z6264,Z1899,Z1899⟩,⟨(R u63 Z3030 63),(R (R Z7245 u82 82) u94 94),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4522,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z995 u24 24),(R (R Z5714 u36 36) u100 100),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2343 u110 110),Z6608,(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z346 79),(R (R Z4864 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1376,Z5960,Z1376,Z1376⟩,⟨(R u49 Z2610 49),Z6845,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3517⟩,⟨⟨Z579,(R Z5104 u26 26),Z579,Z579⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6108,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2859,(R (R Z7078 u85 85) u110 110),Z2859,Z2859⟩,Z3733⟩,⟨⟨(R u79 Z750 79),(R (R Z5281 u38 38) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2016,(R Z6338 u85 85),Z2016,Z2016⟩,⟨(R Z3095 u44 44),Z7331,(R Z3095 u44 44),(R Z3095 u44 44)⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4598 u38 38),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1181 u85 85),(R (R Z5763 u36 36) u100 100),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6706,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u1 Z426 1),(R Z4924 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1413,Z5998,Z1413,Z1413⟩,⟨Z2665,(R (R Z6905 u70 70) u82 82),Z2665,Z2665⟩,Z3578⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5148 u36 36) u38 38) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6160,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2940 113),Z7134,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3765⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5522 u26 26) u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2107 u42 42),Z6454,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3127 63),(R Z7394 u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4150 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4718,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1265,(R (R Z5786 u36 36) u100 100),Z1265,Z1265⟩,⟨(R u49 Z2520 49),(R Z6744 u110 110),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3355⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z5001,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R Z1445 u84 84),(R (R Z6034 u70 70) u82 82),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u49 Z2718 49),(R Z6970 u70 70),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3633⟩,⟨⟨Z678,Z5178,Z678,Z678⟩,⟨(R Z1787 u36 36),(R Z6212 u82 82),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2992,(R Z7185 u82 82),Z2992,Z2992⟩,Z3854⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5558 u26 26) u38 38),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2189,(R Z6512 u94 94),Z2189,Z2189⟩,⟨Z3184,Z7611,Z3184,Z3184⟩,(R Z4234 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22757 ok22757)
