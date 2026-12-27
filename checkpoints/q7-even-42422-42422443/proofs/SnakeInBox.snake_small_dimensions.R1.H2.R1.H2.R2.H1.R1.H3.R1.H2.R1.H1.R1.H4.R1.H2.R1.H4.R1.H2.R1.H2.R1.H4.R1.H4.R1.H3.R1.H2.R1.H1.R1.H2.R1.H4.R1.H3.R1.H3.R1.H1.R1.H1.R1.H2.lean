import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s34204 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 945837293393559572) (lf 57349)) (node (lf 1319055) (lf 1135043458626453624) (lf 1319055) (lf 1319055)) (node (lf 58829979623499) (lf 9150539919346505515054) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177963) (lf 105015306780722) (lf 16175177963) (lf 16175177963))) (node (node (lf 1188963496369373188) (lf 3195245) (lf 1062960569982205988) (lf 1188963496369373188)) (node (lf 101166412513416) (lf 92369445945368) (lf 101166412513416) (lf 101166412513416)) (node (lf 8929206032956583854226) (lf 1080983764853276748) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986798647) (lf 1062970465587003455) (lf 7986798647) (lf 7986798647))) (node (node (lf 26939175854089) (lf 5100560408) (lf 945866977925742640) (lf 26939175854089)) (node (lf 1499191) (lf 1135023662652096536) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 860285394758287372) (lf 121510733439179) (lf 121510733439179)) (node (lf 140754468946140) (lf 990866690986704904) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 12282159251) (lf 1116988376039227438) (lf 990902974870536252) (lf 12282159251)) (node (lf 1423205656265465884) (lf 837769597523804214) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1597603) (lf 129755190755364) (lf 1597603) (lf 1597603)) (node (lf 3326221) (lf 7748542315054057996300) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204359) (lf 3260743) (lf 101158828245028) (lf 1204359)) (node (lf 2214797329) (lf 6715317483540607893520) (lf 2214797329) (lf 2214797329)) (node (lf 59929625469003) (lf 963870381587398710) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194319) (lf 891820491177246788) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033517067) (lf 3252619) (lf 91267250126886) (lf 5033517067)) (node (lf 1392780) (lf 116559507521560) (lf 1392780) (lf 1392780)) (node (lf 7852433477) (lf 9298239993616737894484) (lf 7852433477) (lf 7852433477)) (node (lf 8121147449) (lf 630578721601978376) (lf 8121147449) (lf 8121147449))) (node (node (lf 10805715081) (lf 138549404860440) (lf 7453367409167124955186) (lf 10805715081)) (node (lf 100617327796375) (lf 981877088213221404) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398229021) (lf 122605478903828) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056431) (lf 74774576168968) (lf 2056431) (lf 2056431))) (node (node (lf 1269787) (lf 102265520750650) (lf 891820486144081988) (lf 1269787)) (node (lf 96718788228421268019740704) (lf 954868685393788992) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7449944167) (lf 909832139229970470) (lf 7449944167) (lf 7449944167)) (node (lf 3490077) (lf 81370840072212) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3195219) (lf 97863514603556) (lf 2483200005)) (node (lf 1466531) (lf 9150368766067990708240) (lf 1466531) (lf 1466531)) (node (lf 1504262753983479822) (lf 9298113878533520130106) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 13577380161132323209264) (lf 909835989198389318) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 42333143965709) (lf 107212047581200) (lf 882803388063301680) (lf 42333143965709)) (node (lf 131403384971431) (lf 1135002771930857496) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 860278797419986952) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 882780298319003656) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013723795) (lf 1116982328255512604) (lf 1062947376379822130) (lf 12013723795)) (node (lf 106115288719529) (lf 837755297698627612) (lf 106115288719529) (lf 106115288719529)) (node (lf 1135028616763703452) (lf 1004413777510744084) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1056881) (lf 7231871351402665394188) (lf 1056881) (lf 1056881))) (node (node (lf 33537051025429) (lf 954870336271843392) (lf 909835983359918150) (lf 33537051025429)) (node (lf 55531042086981) (lf 963886879764824148) (lf 55531042086981) (lf 55531042086981)) (node (lf 1621357445551800420) (lf 1004411579963850794) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3309863) (lf 7305712375291212873748) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 129749620326436) (lf 4765048839)) (node (lf 100616656707719) (lf 963849490866470928) (lf 100616656707719) (lf 100616656707719)) (node (lf 102158438020456222141603906) (lf 9298113881832055013440) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16309182643) (lf 122609103339594) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301723147) (lf 1116999919636250640) (lf 120952453562416) (lf 5301723147)) (node (lf 11289920815357227327522) (lf 981890277923356696) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8120885333) (lf 1004423672310235144) (lf 8120885333) (lf 8120885333)) (node (lf 68727732084829) (lf 74774575710216) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10537312403) (lf 131954482937968) (lf 8707854095871248138296) (lf 10537312403)) (node (lf 94905178124558541550665754) (lf 1134992876326453276) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942115) (lf 105015306240036) (lf 942115) (lf 942115)) (node (lf 3285391) (lf 828739304229896204) (lf 3285391) (lf 3285391))) (node (node (lf 88521223348365) (lf 1135020366734786638) (lf 115456506396754) (lf 88521223348365)) (node (lf 15503843527) (lf 9150404811357684154414) (lf 15503843527) (lf 15503843527)) (node (lf 16040943787) (lf 122610311200816) (lf 16040943787) (lf 16040943787)) (node (lf 3227955) (lf 81370840268820) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 548869) (lf 3473729) (lf 1062930883168501780) (lf 548869)) (node (lf 1269903) (lf 819734300642705424) (lf 1269903) (lf 1269903)) (node (lf 99740291233316286277107722) (lf 9150666020136072118318) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16980517101) (lf 1004411580903374904) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731907719) (lf 3285391) (lf 120953259130916) (lf 9731907719)) (node (lf 10994520702000933650442) (lf 864776894657298456) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5704933445) (lf 1135039055815114828) (lf 5704933445) (lf 5704933445)) (node (lf 16712130775) (lf 122610311397468) (lf 16712130775) (lf 16712130775))) (node (node (lf 82208726765350394861289480) (lf 113262784528408) (lf 111058459639856) (lf 82208726765350394861289480)) (node (lf 30239992635415) (lf 1135024762163740696) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675210) (lf 1004411577950584844) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056891) (lf 7453367386077380771848) (lf 1056891) (lf 1056891))) (node (node (lf 14429905047) (lf 878304194132918326) (lf 115455700910140) (lf 14429905047)) (node (lf 516151) (lf 1080963977402253366) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 860280998456541222) (lf 7852597349) (lf 7852597349)) (node (lf 3522833) (lf 8707809035685718540300) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597579) (lf 3375437) (lf 111055640854564) (lf 1597579)) (node (lf 270353) (lf 783718703803252752) (lf 270353) (lf 270353)) (node (lf 51132458639373) (lf 9150512902146787754038) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911055) (lf 945863679390810175) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624254603) (lf 3391869) (lf 882796790993616934) (lf 13624254603)) (node (lf 15839084684) (lf 136350717116440) (lf 15839084684) (lf 15839084684)) (node (lf 51132995510293) (lf 9150666042126304673878) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306077753) (lf 6789068426640514777096) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1812111379) (lf 783715955829489692) (lf 7748524321546269409330) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 6862972507520915324956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820701) (lf 1004396185324437524) (lf 6241820701) (lf 6241820701)) (node (lf 2023647) (lf 666609717644263436) (lf 2023647) (lf 2023647))) (node (node (lf 6107389979) (lf 963877535123947578) (lf 8707773037675025088580) (lf 6107389979)) (node (lf 140750441922720) (lf 1116998271979421760) (lf 140750441922720) (lf 140750441922720)) (node (lf 7449927751) (lf 990896932522786854) (lf 7449927751) (lf 7449927751)) (node (lf 3440927) (lf 747678908983590932) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000343173) (lf 3539287) (lf 891813885987192868) (lf 10000343173)) (node (lf 1315106069256880132) (lf 8043600150440423374864) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13893197967) (lf 927847081589702720) (lf 13893197967) (lf 13893197967)) (node (lf 140753663541484) (lf 990900782491205702) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9887797112474236461060) (lf 878297594512916496) (lf 97864319909936) (lf 9887797112474236461060)) (node (lf 1071961176664227982) (lf 1080963973643681816) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7986667591) (lf 860285394489851912) (lf 7986667591) (lf 7986667591)) (node (lf 16980599027) (lf 74774575611912) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161436819) (lf 107214062026798) (lf 7453367412465659838520) (lf 14161436819)) (node (lf 16711688377) (lf 864776895462899740) (lf 16711688377) (lf 16711688377)) (node (lf 1827035) (lf 1004423673115541524) (lf 1827035) (lf 1827035)) (node (lf 17249050865) (lf 882782497342357516) (lf 17249050865) (lf 17249050865))) (node (node (lf 51129237020685) (lf 1080971125838446656) (lf 8707854103567829532742) (lf 51129237020685)) (node (lf 11953940565910645915652) (lf 1135023665605214292) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 1004418177033715754) (lf 1925227) (lf 1925227)) (node (lf 3244331) (lf 828743699323617300) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355786375) (lf 3162467) (lf 945863679390810148) (lf 13355786375)) (node (lf 127005875364007) (lf 1134986279256686608) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410953392339) (lf 9150666030031676768320) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727329415253) (lf 122609103437898) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9731956871) (lf 107212852920344) (lf 891820483057057840) (lf 9731956871)) (node (lf 12282388627) (lf 113254932774936) (lf 12282388627) (lf 12282388627)) (node (lf 8120885273) (lf 1062954524547579912) (lf 8120885273) (lf 8120885273)) (node (lf 68727329366109) (lf 7748434226463977652232) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 117108525670533) (lf 136352529449080) (lf 891820483057057852) (lf 117108525670533)) (node (lf 138001260109995) (lf 9150566931048665137180) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 12818284580) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 990868890009960460) (lf 3350935) (lf 3350935))) (node (node (lf 720662262378037388) (lf 1117009268907638868) (lf 129750157590632) (lf 720662262378037388)) (node (lf 15503777927) (lf 9150422825756193669166) (lf 15503777927) (lf 15503777927)) (node (lf 9224444023324234301610) (lf 1004403883919212594) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424567) (lf 8117450179329202356244) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286739) (lf 3178821) (lf 828753594659684388) (lf 286739)) (node (lf 1564823) (lf 927820693310210064) (lf 1564823) (lf 1564823)) (node (lf 1053962173398212802) (lf 837769591349788726) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211051) (lf 1062954527768805432) (lf 7584211051) (lf 7584211051))) (node (node (lf 11342520453) (lf 3506545) (lf 7785480228) (lf 11342520453)) (node (lf 11745452171) (lf 1116978477548142616) (lf 11745452171) (lf 11745452171)) (node (lf 64327672045651) (lf 9150566958536455831630) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781975) (lf 14966227048) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035244966473436872712) (lf 117658683621400) (lf 120954064437296) (lf 10035244966473436872712)) (node (lf 93696104730989123407855654) (lf 1135039055815114776) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956382669815962) (lf 1004418175020449804) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974959) (lf 8707745983091911983112) (lf 974959) (lf 974959))) (node (node (lf 1677910025) (lf 963877534855512118) (lf 120954064437308) (lf 1677910025)) (node (lf 1564855) (lf 102265856294970) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 860288695038050342) (lf 7315693637) (lf 7315693637)) (node (lf 3277077) (lf 1062926485121990668) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3490125) (lf 129749620228132) (lf 1089541)) (node (lf 12953329809) (lf 954855489643642896) (lf 12953329809) (lf 12953329809)) (node (lf 12249052438445024641036) (lf 864793388137316410) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1974385) (lf 1004423676336767044) (lf 1974385) (lf 1974385))) (node (node (lf 13624369291) (lf 3539325) (lf 801734196187250730) (lf 13624369291)) (node (lf 26941189349391) (lf 864786790262095896) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510330785941) (lf 14966128703) (lf 121510330785941) (lf 121510330785941)) (node (lf 17181909238) (lf 8117233999950018412552) (lf 17181909238) (lf 17181909238))) (node (node (lf 5570224147) (lf 864780749122306076) (lf 909824988243640370) (lf 5570224147)) (node (lf 35737953558553) (lf 8855220867485170778140) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718556749) (lf 1004400583371014164) (lf 68725718556749) (lf 68725718556749)) (node (lf 9445859000902036996286) (lf 76969840771084) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698127515) (lf 1116999922454822970) (lf 8707809066472044118084) (lf 14698127515)) (node (lf 581699) (lf 117659019165772) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 1062972118746890278) (lf 16577781959) (lf 16577781959)) (node (lf 3195173) (lf 81367887380500) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3440987) (lf 1062950674377408548) (lf 13221666949)) (node (lf 56628540203047) (lf 837748700628860944) (lf 56628540203047) (lf 56628540203047)) (node (lf 1974479) (lf 1080969471202000960) (lf 1974479) (lf 1974479)) (node (lf 7852679251) (lf 1062958376529264710) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537279629) (lf 864780748316999696) (lf 945857082320945200) (lf 10537279629)) (node (lf 62125695688721) (lf 954865381221548056) (lf 62125695688721) (lf 62125695688721)) (node (lf 118211661586583) (lf 1004410478170505224) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315739) (lf 74770817613832) (lf 16846315739) (lf 16846315739))) (node (node (lf 15944596496389) (lf 107214867333178) (lf 8707746009480191049784) (lf 15944596496389)) (node (lf 1531963) (lf 9150449837458353291292) (lf 1531963) (lf 1531963)) (node (lf 193522637176864) (lf 1062972117538930708) (lf 193522637176864) (lf 193522637176864)) (node (lf 17248952513) (lf 76972793659404) (lf 17248952513) (lf 17248952513))) (node (node (lf 85837127537679366701088780) (lf 1135014321366990912) (lf 8707809069770579001418) (lf 85837127537679366701088780)) (node (lf 1026937276495052932) (lf 1080983768611553370) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8255266891) (lf 107764957872176) (lf 8255266891) (lf 8255266891)) (node (lf 3359023) (lf 828743702276407316) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355901063) (lf 3342691) (lf 107759924707364) (lf 13355901063)) (node (lf 8486322024707362447522) (lf 9150539902853831098384) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 120410819158163) (lf 963886874261880908) (lf 120410819158163) (lf 120410819158163)) (node (lf 13724936103172250681428) (lf 1062964973599031378) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 13892706443) (lf 13087604760) (lf 107759119401008) (lf 13892706443)) (node (lf 16308920467) (lf 131948912148504) (lf 16308920467) (lf 16308920467)) (node (lf 991257) (lf 860268902083624972) (lf 991257) (lf 991257)) (node (lf 114852675792889672658419804) (lf 828737102253850632) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1237015) (lf 864786796906020910) (lf 107759119401020) (lf 1237015)) (node (lf 1126004372998013082) (lf 9298275991627431346204) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990887) (lf 122608834625572) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 7748515293456293724172) (lf 3211529) (lf 3211529))) (node (node (lf 990878240020267148) (lf 1117010368419266646) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13356277897) (lf 9298023799943902789678) (lf 13356277897) (lf 13356277897)) (node (lf 68726792478797) (lf 1004411580500721714) (lf 68726792478797) (lf 68726792478797)) (node (lf 3178809) (lf 891794097059708948) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 882798990016725028) (lf 1204357)) (node (lf 2214830105) (lf 1080943082922508304) (lf 2214830105) (lf 2214830105)) (node (lf 8634058124478159274122) (lf 7896071254737473241142) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960527) (lf 108856349286460) (lf 7449960527) (lf 7449960527))) (node (node (lf 2885787659) (lf 3228021) (lf 91263492030502) (lf 2885787659)) (node (lf 102816082649227) (lf 102265856147480) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135158293) (lf 9298122900026426048596) (lf 64327135158293) (lf 64327135158293)) (node (lf 2039929) (lf 630578717038575624) (lf 2039929) (lf 2039929))) (node (node (lf 9731956873) (lf 131954482479128) (lf 828760195756130354) (lf 9731956873)) (node (lf 101717107957927) (lf 864783497901375516) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369947) (lf 122604942589964) (lf 8389369947) (lf 8389369947)) (node (lf 2105583) (lf 945830696323792904) (lf 2105583) (lf 2105583))) (node (node (lf 3825410069) (lf 1135007172595253302) (lf 7748524331441874059332) (lf 3825410069)) (node (lf 35738222010401) (lf 1116994973444538426) (lf 35738222010401) (lf 35738222010401)) (node (lf 6778560549) (lf 882810541465698342) (lf 6778560549) (lf 6778560549)) (node (lf 3424537) (lf 828743699055018004) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630585349) (lf 3457359) (lf 891810587452260388) (lf 4630585349)) (node (lf 352291) (lf 1134999474738790416) (lf 352291) (lf 352291)) (node (lf 61028197556295) (lf 1080966172667117626) (lf 61028197556295) (lf 61028197556295)) (node (lf 70926084186161) (lf 1062957277017636932) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 15944059559947) (lf 3506559) (lf 93466273480746) (lf 15944059559947)) (node (lf 91276186993368266130636814) (lf 963865983540641816) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 990909030104334484) (lf 860268901815189512) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140754200477880) (lf 74770012209160) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10134659219) (lf 927831143905607708) (lf 945853786067976242) (lf 10134659219)) (node (lf 1405189058262908952) (lf 819740899189112860) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 139103053766813) (lf 1004410478975811604) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056893) (lf 945832893064970252) (lf 1056893) (lf 1056893))) (node (node (lf 14698111115) (lf 105564055633984) (lf 990899677946413124) (lf 14698111115)) (node (lf 1630403) (lf 138549740404812) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 860285396771553322) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326245) (lf 990873288056373268) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 111055640952868) (lf 2617319431)) (node (lf 10847144912192639614982) (lf 9150449830861283524624) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16107815056) (lf 9150512907644345892928) (lf 16107815056) (lf 16107815056)) (node (lf 16577880275) (lf 945866985240674378) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140973579) (lf 963877532305375248) (lf 101162854842416) (lf 1140973579)) (node (lf 1369155862660497424) (lf 105558217064472) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1108007568553951382) (lf 1004413776705437704) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846119099) (lf 945830694041813000) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182981046451145187346) (lf 117659019796566) (lf 8707773031077955321912) (lf 10182981046451145187346)) (node (lf 32439015923739) (lf 963856087936237596) (lf 32439015923739) (lf 32439015923739)) (node (lf 876647) (lf 122606686879780) (lf 876647) (lf 876647)) (node (lf 3195139) (lf 801717707270930444) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736230924) (lf 136352529055820) (lf 1062960569982451786) (lf 85837127663781805736230924)) (node (lf 12027664488512300269574) (lf 1135039058768003184) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846266603) (lf 111063492804656) (lf 16846266603) (lf 16846266603)) (node (lf 3244337) (lf 891794094777925652) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13745036271621) (lf 3260777) (lf 108859436351524) (lf 13745036271621)) (node (lf 101716168335497) (lf 9298140877041540218896) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605361344659) (lf 1135023662652096588) (lf 133605361344659) (lf 133605361344659)) (node (lf 2023543) (lf 122609640308818) (lf 2023543) (lf 2023543))) (node (node (lf 7600842263877932630150) (lf 102265520603160) (lf 945864778902454320) (lf 7600842263877932630150)) (node (lf 1507506) (lf 1117005965339246616) (lf 1507506) (lf 1507506)) (node (lf 12765696388745191374922) (lf 860278797688422412) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 139105067180253) (lf 828737106011947016) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5838675991) (lf 963877534318641198) (lf 990900775847247932) (lf 5838675991)) (node (lf 68723570860061) (lf 954858789789138990) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925315) (lf 122609640030244) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 882782500563746828) (lf 3326217) (lf 3326217))) (node (node (lf 221199) (lf 1117024659922944112) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 1135002771931103278) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408036) (lf 1004423675128807474) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506491) (lf 8707773011286746021908) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90117) (lf 3375425) (lf 990873288862040084) (lf 90117)) (node (lf 1564833) (lf 702640708586242064) (lf 1564833) (lf 1564833)) (node (lf 58829979639883) (lf 9298113871936450363438) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980484331) (lf 122607492825138) (lf 16980484331) (lf 16980484331))) (node (node (lf 1188963496839159814) (lf 3244397) (lf 111058459639844) (lf 1188963496839159814)) (node (lf 101166412513416) (lf 783712100156669976) (lf 101166412513416) (lf 101166412513416)) (node (lf 8929206034056095482002) (lf 1117012562409111628) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 1062970471157170268) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143082815497) (lf 10939367448) (lf 990902974870536240) (lf 18143082815497)) (node (lf 31339772698647) (lf 981902372551442456) (lf 31339772698647) (lf 31339772698647)) (node (lf 138003542139091) (lf 882810539720867852) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606910172) (lf 74773770502152) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14429642899) (lf 1116999921649516590) (lf 111057654333500) (lf 14429642899)) (node (lf 1564735) (lf 864791195288076342) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 129757338239012) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375377) (lf 8117477196528920117260) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597575) (lf 3293511) (lf 4026925092) (lf 1597575)) (node (lf 4362346521) (lf 7084252365015470014480) (lf 4362346521) (lf 4362346521)) (node (lf 51132458688525) (lf 1080963973643862070) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194287) (lf 1004411581708681284) (lf 16175194287) (lf 16175194287))) (node (node (lf 9597722763) (lf 3449251) (lf 801731997163995174) (lf 9597722763)) (node (lf 1933482) (lf 117659019165720) (lf 1933482) (lf 1933482)) (node (lf 5704818709) (lf 9298276022413756923988) (lf 5704818709) (lf 5704818709)) (node (lf 70926621122665) (lf 666607514057605128) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 720655664502898824) (lf 138551552344088) (lf 882803390479368242) (lf 720655664502898824)) (node (lf 135801968418983) (lf 1080956280015552540) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 860278798225293332) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056415) (lf 666609713080860684) (lf 2056415) (lf 2056415))) (node (node (lf 3959660571) (lf 107214866579514) (lf 7748542345840383574084) (lf 3959660571)) (node (lf 106115624272032) (lf 963875884648546368) (lf 106115624272032) (lf 106115624272032)) (node (lf 7986815079) (lf 1004413778718703654) (lf 7986815079) (lf 7986815079)) (node (lf 3522845) (lf 81371645378580) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3277139) (lf 97864319909924) (lf 4630683653)) (node (lf 160531180961796) (lf 9297942718657935556624) (lf 160531180961796) (lf 160531180961796)) (node (lf 1504262753983447054) (lf 9150548933142830039098) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 13577380161132188991536) (lf 1004413780866187334) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 9887580933094851559428) (lf 734172510832263184) (lf 909824986230177840) (lf 9887580933094851559428)) (node (lf 855780147877691534) (lf 837769590141796376) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5839151175) (lf 1004393985495842824) (lf 5839151175) (lf 5839151175)) (node (lf 8389615675) (lf 990866690986508296) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161207443) (lf 1116999920441557020) (lf 101162049568824) (lf 14161207443)) (node (lf 136902151184567) (lf 7822257242551085383708) (lf 136902151184567) (lf 136902151184567)) (node (lf 138553297944732) (lf 945860935041040404) (lf 138553297944732) (lf 138553297944732)) (node (lf 8657969217) (lf 765688909446594572) (lf 8657969217) (lf 8657969217))) (node (node (lf 33537051025421) (lf 963877535526600768) (lf 8707773038774536716358) (lf 33537051025421)) (node (lf 11953940565911115702338) (lf 981901278274338900) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1621361843598311524) (lf 909832139498405930) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3326247) (lf 7748434233061047418900) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 7785119780) (lf 9597689991)) (node (lf 127005875314855) (lf 981863889644388368) (lf 127005875314855) (lf 127005875314855)) (node (lf 102157552558725185994768402) (lf 8043744292016778559552) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1126035163082014898) (lf 1062960575552520266) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 5301723143) (lf 1134996725959720976) (lf 6979813424) (lf 5301723143)) (node (lf 11289920813158002606098) (lf 1080969471201902616) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 5839167513) (lf 74773770526728) (lf 5839167513) (lf 5839167513)) (node (lf 68727732084797) (lf 7231925392399170682888) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 117108525670547) (lf 136350717116451) (lf 990893080876646456) (lf 117108525670547)) (node (lf 94905178124558541550600218) (lf 8855392004271011168284) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106994141370981130044981282) (lf 122607492284452) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 8707691942095406694412) (lf 3293443) (lf 3293443))) (node (node (lf 121506840682645) (lf 1135020368882270286) (lf 1062970465587101788) (lf 121506840682645)) (node (lf 13893165191) (lf 7084387489496965791790) (lf 13893165191) (lf 13893165191)) (node (lf 16846250187) (lf 12818645040) (lf 16846250187) (lf 16846250187)) (node (lf 3309875) (lf 1062930883168141332) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 90119) (lf 3506497) (lf 81371645935636) (lf 90119)) (node (lf 1564827) (lf 837748699420622864) (lf 1564827) (lf 1564827)) (node (lf 99740291233317385788735498) (lf 9298239972726016966702) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980484325) (lf 1004418177973239864) (lf 16980484325) (lf 16980484325))) (node (node (lf 11342520455) (lf 3375473) (lf 1062970465587003428) (lf 11342520455)) (node (lf 10994736874783047434250) (lf 85767007469592) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7852433491) (lf 1135043453861691468) (lf 7852433491) (lf 7852433491)) (node (lf 16712130743) (lf 129755190755432) (lf 16712130743) (lf 16712130743))) (node (node (lf 10035172900632860393480) (lf 116553869975576) (lf 115455700910128) (lf 10035172900632860393480)) (node (lf 65424633258023) (lf 1117012562409111576) (lf 65424633258023) (lf 65424633258023)) (node (lf 8191345281055680184474) (lf 909832137485139980) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056879) (lf 7748515291257270468616) (lf 1056879) (lf 1056879))) (node (node (lf 963870385950048390) (lf 864791194952532022) (lf 115456506216508) (lf 963870385950048390)) (node (lf 516143) (lf 1116992774421282870) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 105014500917286) (lf 7047258181) (lf 7047258181)) (node (lf 3391763) (lf 990868890815528972) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1335443) (lf 3391821) (lf 115454224236580) (lf 1335443)) (node (lf 532513) (lf 837761899331797008) (lf 532513) (lf 532513)) (node (lf 59928551661581) (lf 8855392018564662329398) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911023) (lf 945863686705791044) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476787339) (lf 3416479) (lf 990883183661121574) (lf 11476787339)) (node (lf 1933452) (lf 138549740404760) (lf 1933452) (lf 1933452)) (node (lf 64327672045589) (lf 9298276023513268551766) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121131065) (lf 666607515668217864) (lf 8121131065) (lf 8121131065))) (node (node (lf 3422724115) (lf 819744752848519196) (lf 8117459203021131530290) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 7084333436405832597532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369933) (lf 122605479002132) (lf 8389369933) (lf 8389369933)) (node (lf 2023615) (lf 666609718449569804) (lf 2023615) (lf 2023615))) (node (node (lf 10537361555) (lf 981891933633462330) (lf 909834884653596740) (lf 10537361555)) (node (lf 1153027620231119008) (lf 1135012670488936512) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6912794663) (lf 1004423674323501094) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 6567806583544469602324) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221568645) (lf 3211609) (lf 909828284765110308) (lf 13221568645)) (node (lf 1315106069256880132) (lf 8855256889685120040976) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16040714439) (lf 954868679756578880) (lf 16040714439) (lf 16040714439)) (node (lf 1990771) (lf 1004423676470984774) (lf 1990771) (lf 1990771))) (node (node (lf 9731940491) (lf 878301992559493136) (lf 101159096746032) (lf 9731940491)) (node (lf 8781505959233624260750) (lf 1116992771199516696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839052823) (lf 1004400582565707784) (lf 5839052823) (lf 5839052823)) (node (lf 16980599019) (lf 7231889363602151653384) (lf 16980599019) (lf 16980599019))) (node (node (lf 7748434236364146507923) (lf 100066833752118) (lf 7748515317645549535288) (lf 7748434236364146507923)) (node (lf 16711622825) (lf 7822284264148849655836) (lf 16711622825) (lf 16711622825)) (node (lf 1827031) (lf 105013293416468) (lf 1827031) (lf 1827031)) (node (lf 17249050817) (lf 891789696731316236) (lf 17249050817) (lf 17249050817))) (node (node (lf 51131384569877) (lf 1116998271643877440) (lf 1062958370959196230) (lf 51131384569877)) (node (lf 97926681115943859833552900) (lf 1080981569588297814) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315742795) (lf 105014769909802) (lf 7315742795) (lf 7315742795)) (node (lf 3260715) (lf 7231952420594004721684) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11208351879) (lf 3195235) (lf 990899676335603748) (lf 11208351879)) (node (lf 127005338427527) (lf 9150512881256066826256) (lf 127005338427527) (lf 127005338427527)) (node (lf 133605092925651) (lf 9298239982621621616704) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727597867093) (lf 1004423677276291154) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745239183) (lf 11274575896) (lf 909834881834975280) (lf 11745239183)) (node (lf 16308953267) (lf 116553870311448) (lf 16308953267) (lf 16308953267)) (node (lf 991317) (lf 1062972116733624328) (lf 991317) (lf 991317)) (node (lf 68727329366077) (lf 8117369107938839773192) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14295474325) (lf 138549740724348) (lf 909834881834975292) (lf 14295474325)) (node (lf 855786745484361882) (lf 9298140883638609985564) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876163) (lf 107764957872164) (lf 1876163) (lf 1876163)) (node (lf 3482023) (lf 76972793757708) (lf 3482023) (lf 3482023))) (node (node (lf 8117288054694580748428) (lf 981902379597906006) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 118211393151111) (lf 864786791067549742) (lf 118211393151111) (lf 118211393151111)) (node (lf 1941613) (lf 882810542271004722) (lf 1941613) (lf 1941613)) (node (lf 3473719) (lf 882786897804951572) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 91263491948580) (lf 77978150488493595035746308)) (node (lf 1564815) (lf 954842291477086224) (lf 1564815) (lf 1564815)) (node (lf 981897982089117834) (lf 9150422830154240180278) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211047) (lf 105015709433912) (lf 7584211047) (lf 7584211047))) (node (node (lf 11342585993) (lf 3539313) (lf 129750157590564) (lf 11342585993)) (node (lf 15772016811) (lf 1134992876326060056) (lf 15772016811) (lf 15772016811)) (node (lf 51132995624981) (lf 8043744303011894837332) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781943) (lf 129755190820972) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035244966473436856328) (lf 117660831105048) (lf 129749620686896) (lf 10035244966473436856328)) (node (lf 93696104730989123407855638) (lf 1135043453861691416) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 1004423672578670604) (lf 1810525) (lf 1810525)) (node (lf 14093889000144529899582) (lf 882780301540491272) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 2214797333) (lf 1080963977066709046) (lf 129749620686908) (lf 2214797333)) (node (lf 1564847) (lf 954865386858905658) (lf 1564847) (lf 1564847)) (node (lf 7315693605) (lf 1004403883113906214) (lf 7315693605) (lf 7315693605)) (node (lf 3293461) (lf 76973599424524) (lf 3293461) (lf 3293461)))) (node (node (node (lf 872488965) (lf 3539277) (lf 7785021476) (lf 872488965)) (node (lf 105563922071696) (lf 963862688898400272) (lf 105563922071696) (lf 105563922071696)) (node (lf 12249124504285601153036) (lf 7822284280641524072506) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129856946281) (lf 107759119401023) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624500363) (lf 3359103) (lf 7231925411090868355114) (lf 13624500363)) (node (lf 61026184060971) (lf 95662612267032) (lf 61026184060971) (lf 61026184060971)) (node (lf 117112149942421) (lf 14966227007) (lf 117112149942421) (lf 117112149942421)) (node (lf 140754200477880) (lf 666607518621007880) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5570256915) (lf 878307490923020316) (lf 909824989048946738) (lf 5570256915)) (node (lf 66524816023607) (lf 9150368772665060474908) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718491165) (lf 860288693830090772) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105473) (lf 882782497342259212) (lf 2105473) (lf 2105473))) (node (node (lf 12550627475) (lf 1135009371618508858) (lf 945863681672626244) (lf 12550627475)) (node (lf 614467) (lf 119858042454092) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 105014501474342) (lf 16577781927) (lf 16577781927)) (node (lf 3227941) (lf 882786895388868628) (lf 3227941) (lf 3227941)))) (node (node (node (lf 882786900221427845) (lf 3473755) (lf 101162854842404) (lf 882786900221427845)) (node (lf 10846928735012479320070) (lf 9150422809263519252496) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1695889) (lf 1116998268757835840) (lf 1695889) (lf 1695889)) (node (lf 7852679219) (lf 1062972120894373958) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537246853) (lf 878307490117713936) (lf 990893079265738800) (lf 10537246853)) (node (lf 62126769446929) (lf 1080966172666970136) (lf 62126769446929) (lf 62126769446929)) (node (lf 135804116164759) (lf 891817738707189768) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846315707) (lf 882780298319101960) (lf 16846315707) (lf 16846315707))) (node (node (lf 46731190542357) (lf 105564391891008) (lf 882806689819557944) (lf 46731190542357)) (node (lf 33539064487979) (lf 9298023790048298139676) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 105013293514772) (lf 843877) (lf 843877)) (node (lf 1157563659344281792) (lf 1062926485121531916) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 85837127663781805736280084) (lf 117660831105100) (lf 990902975675990090) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 1117012565630582874) (lf 1630279) (lf 1630279)) (node (lf 8255266859) (lf 122608700391472) (lf 8255266859) (lf 8255266859)) (node (lf 3506479) (lf 8707691946493453205524) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13356032135) (lf 3178857) (lf 909835981346619428) (lf 13356032135)) (node (lf 8486285992611741450374) (lf 9298113855443775946768) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 133604958691475) (lf 981901273039798348) (lf 133604958691475) (lf 133604958691475)) (node (lf 13724918087124272316500) (lf 1062972121699680338) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11745222791) (lf 95668450738200) (lf 1062957271447273520) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 136347495530520) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1549304248285167640) (lf 1004384090159480844) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 114852675792889672658419772) (lf 7231952413996934955016) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1677910035) (lf 878307492130979886) (lf 1062957271447273532) (lf 1677910035)) (node (lf 9224227823600260169882) (lf 837765199477293102) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 111063492804644) (lf 1892547) (lf 1892547)) (node (lf 3227913) (lf 8117450174931155845132) (lf 3227913) (lf 3227913))) (node (node (lf 990879889489035404) (lf 1135024766928781398) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1630345) (lf 954858784151928878) (lf 1630345) (lf 1630345)) (node (lf 68727060930661) (lf 909832140035276850) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359035) (lf 891794097865015316) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 93465468026916) (lf 1335429)) (node (lf 2214830097) (lf 1116971880478343184) (lf 2214830097) (lf 2214830097)) (node (lf 51132458688581) (lf 8855301946572114755638) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449731119) (lf 108864469516348) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033271307) (lf 3277173) (lf 882796790993518630) (lf 5033271307)) (node (lf 129205167055019) (lf 105564391079960) (lf 129205167055019) (lf 129205167055019)) (node (lf 6241820741) (lf 8855419056655101018196) (lf 6241820741) (lf 6241820741)) (node (lf 66528440393833) (lf 630578717843881992) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88520417976457) (lf 136350381572120) (lf 882803388063383602) (lf 88520417976457)) (node (lf 135802102669491) (lf 92369446338588) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241869853) (lf 1062972117002059788) (lf 6241869853) (lf 6241869853)) (node (lf 2105567) (lf 990866691792273416) (lf 2105567) (lf 2105567))) (node (node (lf 2214797321) (lf 1135014320695902262) (lf 8117459212916736180292) (lf 2214797321)) (node (lf 70922862567481) (lf 1135009371954053178) (lf 70922862567481) (lf 70922862567481)) (node (lf 15906676933) (lf 1004410480183771174) (lf 15906676933) (lf 15906676933)) (node (lf 3490073) (lf 81367887282196) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409392645) (lf 3490127) (lf 909824986230177828) (lf 1409392645)) (node (lf 417827) (lf 6715398548333900709904) (lf 417827) (lf 417827)) (node (lf 43435743043599) (lf 1116994970222952506) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161132323242088) (lf 1062972120760156228) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 42332338626571) (lf 3539327) (lf 882798992432857130) (lf 42332338626571)) (node (lf 91277957943850287122169870) (lf 981880382318559256) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 120960574963860) (lf 1004384089891045384) (lf 120960574963860) (lf 120960574963860)) (node (lf 17181909176) (lf 801715503818375176) (lf 17181909176) (lf 17181909176))) (node (node (lf 10403094675) (lf 963877533110681628) (lf 990889781536456754) (lf 10403094675)) (node (lf 12953526455) (lf 7822239228152575868956) (lf 12953526455) (lf 12953526455)) (node (lf 139103053717661) (lf 891817739512496148) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067521) (lf 990868890009763852) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698373275) (lf 105558217089088) (lf 1062957271447568452) (lf 14698373275)) (node (lf 1663171) (lf 963883581229940814) (lf 1663171) (lf 1663171)) (node (lf 66528037642341) (lf 882810541734133802) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162407) (lf 81370840170516) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764803079) (lf 3375457) (lf 115454224334884) (lf 4764803079)) (node (lf 100617059377319) (lf 9298023783451228373008) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728595) (lf 7896161332227578953792) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 1004418179181199434) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973575) (lf 981891930814890000) (lf 107756703416368) (lf 1140973575)) (node (lf 1466419) (lf 927847081589604376) (lf 1466419) (lf 1466419)) (node (lf 1108007568553853078) (lf 945860934235734024) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298289549712696230074) (lf 990866690986606600) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182981044251920580612) (lf 117660831776854) (lf 909828287583830072) (lf 10182981044251920580612)) (node (lf 67623924949035) (lf 981870486714155036) (lf 67623924949035) (lf 67623924949035)) (node (lf 942183) (lf 105014769303588) (lf 942183) (lf 942183)) (node (lf 3219847) (lf 7231952416195958210572) (lf 3219847) (lf 3219847))) (node (node (lf 86322065875085) (lf 138551552344140) (lf 111058459885642) (lf 86322065875085)) (node (lf 12027736546106338197510) (lf 1135043456814514296) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726091) (lf 122609103093808) (lf 15906726091) (lf 15906726091)) (node (lf 3326257) (lf 909808493555843092) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9739988966106397196292) (lf 3309929) (lf 945866977925742628) (lf 9739988966106397196292)) (node (lf 101166412513416) (lf 9150666003643397701648) (lf 101166412513416) (lf 101166412513416)) (node (lf 8929206034056162730178) (lf 981902372551442508) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147479) (lf 120953259130943) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 107214866432024) (lf 990900775847247920) (lf 1187857)) (node (lf 12349489300) (lf 963886874261880856) (lf 12349489300) (lf 12349489300)) (node (lf 12765561280206010400794) (lf 1004393985764278284) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 141304224653533) (lf 882780298319200264) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3691175955) (lf 981880387217866798) (lf 108858631045180) (lf 3691175955)) (node (lf 68723839311901) (lf 1080959579355742254) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925283) (lf 120959097602084) (lf 1925283) (lf 1925283)) (node (lf 3195149) (lf 7453376395475658784780) (lf 3195149) (lf 3195149))) (node (node (lf 10551816850932691550222) (lf 1117024662070427760) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 50033081294923) (lf 7822347324439237607470) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429734148749317144652) (lf 105015306682418) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3522875) (lf 909808496374530068) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 8707854076080038838292) (lf 155653)) (node (lf 1826977) (lf 92368640606224) (lf 1826977) (lf 1826977)) (node (lf 99739700883462732043010058) (lf 9150548926545760272430) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 139104396091621) (lf 882810542673657912) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1188963496839159812) (lf 3260781) (lf 115455700910116) (lf 1188963496839159812)) (node (lf 12349415560) (lf 819740897712504856) (lf 12349415560) (lf 12349415560)) (node (lf 1744981) (lf 1135026961187029068) (lf 1744981) (lf 1744981)) (node (lf 16712130803) (lf 1062972122370768988) (lf 16712130803) (lf 16712130803))) (node (node (lf 26939175837705) (lf 5100822552) (lf 111057654333488) (lf 26939175837705)) (node (lf 65424767508519) (lf 1080981565829988376) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510733439131) (lf 1004410478438940684) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105000063196) (lf 1062924286098374664) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 12282159239) (lf 1135002774548742190) (lf 1062960569982206012) (lf 12282159239)) (node (lf 532543) (lf 100066833039414) (lf 532543) (lf 532543)) (node (lf 1876069) (lf 12818743332) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 8707773006888699510796) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1204363) (lf 3342663) (lf 107756703318052) (lf 1204363)) (node (lf 270361) (lf 702640711807500304) (lf 270361) (lf 270361)) (node (lf 59928551710733) (lf 1116992771199696950) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943823) (lf 909834889686761540) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403029131) (lf 3187075) (lf 801732000922091558) (lf 10403029131)) (node (lf 15839084684) (lf 119858042454040) (lf 15839084684) (lf 15839084684)) (node (lf 7852433429) (lf 9150566962934502342742) (lf 7852433429) (lf 7852433429)) (node (lf 8658034805) (lf 666607514862911496) (lf 8658034805) (lf 8658034805))) (node (node (lf 1204243) (lf 92369916755996) (lf 882803391284674610) (lf 1204243)) (node (lf 7010591510958326464662) (lf 1116985077034582044) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820749) (lf 1004393986301149204) (lf 6241820749) (lf 6241820749)) (node (lf 2056383) (lf 666609713886167052) (lf 2056383) (lf 2056383))) (node (node (lf 6107144219) (lf 927848738104918074) (lf 8117477227315245695044) (lf 6107144219)) (node (lf 140750441922744) (lf 981890283158061120) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047274567) (lf 945860936248999974) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 747678905225494548) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3293523) (lf 101159096746020) (lf 4630814725)) (node (lf 160535408844834) (lf 7084369458605781860368) (lf 160535408844834) (lf 160535408844834)) (node (lf 13893198023) (lf 9150666026733141884986) (lf 13893198023) (lf 13893198023)) (node (lf 16175194349) (lf 945864786217418822) (lf 16175194349) (lf 16175194349))) (node (node (lf 9887797105876965343236) (lf 878287698908119056) (lf 945853783786012720) (lf 9887797105876965343236)) (node (lf 1071961176664260774) (lf 100060658843672) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7986667603) (lf 860280996443275272) (lf 7986667603) (lf 7986667603)) (node (lf 8255332411) (lf 74773770305544) (lf 8255332411) (lf 8255332411))) (node (node (lf 12013756563) (lf 1134996726765027356) (lf 101162854875192) (lf 12013756563)) (node (lf 136901614297257) (lf 9150422815860589019164) (lf 136901614297257) (lf 136901614297257)) (node (lf 1135028616763703452) (lf 1004418175557320724) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1056833) (lf 828739301008605196) (lf 1056833) (lf 1056833))) (node (node (lf 33537319477269) (lf 981891934036115520) (lf 945864780378947654) (lf 33537319477269)) (node (lf 11953868503918561476612) (lf 1080980470076670036) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1621361844068098150) (lf 1004413778987139114) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3162411) (lf 8117369114535909539860) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 891820483057057828) (lf 10134560903)) (node (lf 127004935774343) (lf 1080943082922934288) (lf 127004935774343) (lf 127004935774343)) (node (lf 102158438002440724053245970) (lf 9150548936441364922432) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867123) (lf 1062972121162809418) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5301985295) (lf 1135014318145765392) (lf 129749620326448) (lf 5301985295)) (node (lf 11289920815357025861650) (lf 1116998268757737496) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 991319) (lf 105012488110088) (lf 991319) (lf 991319)) (node (lf 68727732019293) (lf 7305712368694143107080) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14295408787) (lf 136350717468792) (lf 1062950674377801784) (lf 14295408787)) (node (lf 94905178124557991190806554) (lf 9298113862040845713436) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892581) (lf 105015708942372) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 828739305035202572) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682637) (lf 963886881576763476) (lf 120954064535644) (lf 121506840682637)) (node (lf 15503909063) (lf 837765193303277614) (lf 15503909063) (lf 15503909063)) (node (lf 16846250155) (lf 14966128688) (lf 16846250155) (lf 16846250155)) (node (lf 3359031) (lf 7453367392674450538516) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155655) (lf 3522881) (lf 1062930883705405460) (lf 155655)) (node (lf 1826971) (lf 864770297587499024) (lf 1826971) (lf 1826971)) (node (lf 129207314800843) (lf 9298276001523035996206) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135039063399416036) (lf 105015709335608) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 92918464454789) (lf 3457393) (lf 120954064437284) (lf 92918464454789)) (node (lf 10994736881380117200906) (lf 954848888546885656) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5704933397) (lf 8855392031758801862734) (lf 5704933397) (lf 5704933397)) (node (lf 16577880279) (lf 129757338239080) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035244958226898321416) (lf 116553870237720) (lf 120953259130928) (lf 10035244958226898321416)) (node (lf 65424633258007) (lf 1135026961187029016) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956933029675162) (lf 1004413776973873164) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007735) (lf 8117450172732132589576) (lf 1007735) (lf 1007735))) (node (node (lf 1677910037) (lf 878307492667850806) (lf 120953259130940) (lf 1677910037)) (node (lf 1581247) (lf 1135007172930797622) (lf 1581247) (lf 1581247)) (node (lf 7047258149) (lf 860285396503117862) (lf 7047258149) (lf 7047258149)) (node (lf 3178773) (lf 8707854071681992327180) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3440973) (lf 120952453464100) (lf 1597587)) (node (lf 10805813393) (lf 864783497096069136) (lf 10805813393) (lf 10805813393)) (node (lf 59929625468941) (lf 9150666024534118629430) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040714415) (lf 1004418178778546244) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624270987) (lf 3473789) (lf 882796794214907942) (lf 13624270987)) (node (lf 1433647) (lf 819750793317302296) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 9298276025712291807322) (lf 64327135043605) (lf 64327135043605)) (node (lf 8658034793) (lf 7231790284410349322248) (lf 8658034793) (lf 8658034793))) (node (node (lf 5570207763) (lf 878301993364799516) (lf 891810589734125618) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 783712102170083356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241755165) (lf 801722101760671764) (lf 6241755165) (lf 6241755165)) (node (lf 1958111) (lf 76969035464716) (lf 1958111) (lf 1958111))) (node (node (lf 10537361547) (lf 1080966176089964602) (lf 8117513256112264724548) (lf 10537361547)) (node (lf 1597507) (lf 113260972589132) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 105014501376038) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 765693307493105684) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 990893079265738788) (lf 10000375941)) (node (lf 1368103) (lf 9150404794865009737744) (lf 1368103) (lf 1368103)) (node (lf 16040714383) (lf 963875879145537600) (lf 16040714383) (lf 16040714383)) (node (lf 7986913395) (lf 108864469794886) (lf 7986913395) (lf 7986913395))) (node (node (lf 10537246859) (lf 837759150552727568) (lf 882806686598234160) (lf 10537246859)) (node (lf 35737416622097) (lf 864793387331960856) (lf 35737416622097) (lf 35737416622097)) (node (lf 12618104419007622332438) (lf 1004403881100640264) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980599003) (lf 765686710423339016) (lf 16980599003) (lf 16980599003))) (node (node (lf 1220629) (lf 107214598897718) (lf 8117450199120411656248) (lf 1220629)) (node (lf 136902151184553) (lf 7896071240443822080028) (lf 136902151184553) (lf 136902151184553)) (node (lf 1827023) (lf 122605479460884) (lf 1827023) (lf 1827023)) (node (lf 17249018097) (lf 909804095509233676) (lf 17249018097) (lf 17249018097))) (node (node (lf 51131384569869) (lf 1116999922857476160) (lf 108859436630086) (lf 51131384569869)) (node (lf 15369674949) (lf 1117010366607327318) (lf 15369674949) (lf 15369674949)) (node (lf 7315742763) (lf 105015306240048) (lf 7315742763) (lf 7315742763)) (node (lf 3309867) (lf 7305739396888977145876) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355835527) (lf 3228003) (lf 107759119400996) (lf 13355835527)) (node (lf 127005875298439) (lf 7896161305839299887120) (lf 127005875298439) (lf 127005875298439)) (node (lf 118211795902611) (lf 9298276011418640646208) (lf 118211795902611) (lf 118211795902611)) (node (lf 112434676557187077582389332) (lf 115461539561554) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13892722831) (lf 11275624472) (lf 945863679390810160) (lf 13892722831)) (node (lf 12550824083) (lf 117653516156952) (lf 12550824083) (lf 12550824083)) (node (lf 696345) (lf 105012488208392) (lf 696345) (lf 696345)) (node (lf 68727329235005) (lf 801715507442368520) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14295408773) (lf 819750800632234030) (lf 945863679390810172) (lf 14295408773)) (node (lf 1126004372998078634) (lf 9150666010240467468316) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876131) (lf 122608700391460) (lf 1876131) (lf 1876131)) (node (lf 3383707) (lf 7305793435686459179020) (lf 3383707) (lf 3383707))) (node (node (lf 990879889489084564) (lf 1080981571400237142) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8486466157489704943750) (lf 7822284274044454305838) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930667) (lf 1004410480989077554) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506487) (lf 8707745989688981749780) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 91266444738596) (lf 1106053)) (node (lf 1826959) (lf 963849490866044944) (lf 1826959) (lf 1826959)) (node (lf 1053955576127045770) (lf 864791189114060854) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211023) (lf 122607895478328) (lf 7584211023) (lf 7584211023))) (node (node (lf 756683911430455428) (lf 3178869) (lf 801731996492890150) (lf 756683911430455428)) (node (lf 12550758539) (lf 95668786282520) (lf 12550758539) (lf 12550758539)) (node (lf 64327135158341) (lf 8855401042256591503444) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 129757338304620) (lf 16577650871) (lf 16577650871))) (node (node (lf 79724190736521) (lf 119859854393368) (lf 7785480240) (lf 79724190736521)) (node (lf 93696104730989123407757334) (lf 783718704608559132) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241869909) (lf 76972793782284) (lf 6241869909) (lf 6241869909)) (node (lf 2105595) (lf 891787499989942280) (lf 2105595) (lf 2105595))) (node (node (lf 31337759285257) (lf 1116992774085738550) (lf 7785480252) (lf 31337759285257)) (node (lf 1581121) (lf 981886984623177786) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 105014501015590) (lf 7852564549) (lf 7852564549)) (node (lf 3326229) (lf 81367081975828) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409359877) (lf 3359055) (lf 97860561813540) (lf 1409359877)) (node (lf 303139) (lf 1080956279210246160) (lf 303139) (lf 303139)) (node (lf 12249124504285601103884) (lf 9150449853951027707962) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 62129856946225) (lf 107764958167108) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 882798990016872490) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 927837185984806936) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510330671253) (lf 860264503768612872) (lf 121510330671253) (lf 121510330671253)) (node (lf 140754200477880) (lf 8707529810309797806088) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5570453523) (lf 89620667269148) (lf 8117513246216660074546) (lf 5570453523)) (node (lf 66524279136281) (lf 9297942725255005323292) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053766869) (lf 1004403881905946644) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067577) (lf 891789696731217932) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111123) (lf 1135014320964337722) (lf 990899677141106756) (lf 14698111123)) (node (lf 680003) (lf 131952670539852) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 122606687518758) (lf 15503777959) (lf 15503777959)) (node (lf 3260709) (lf 891794094777827348) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3490139) (lf 107756703416356) (lf 1105927)) (node (lf 10847144912193109418018) (lf 864770298393133072) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 16174932113) (lf 1135012667535753280) (lf 16174932113) (lf 16174932113)) (node (lf 8255332403) (lf 108864469893190) (lf 8255332403) (lf 8255332403))) (node (node (lf 702640716170477700) (lf 927848735286345744) (lf 101162049536048) (lf 702640716170477700)) (node (lf 1369129474381430800) (lf 1116994970222805016) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1108007568553951430) (lf 1004411577682149384) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250203) (lf 891787497708060680) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182728842672787832836) (lf 107215269986368) (lf 8117477220718175928376) (lf 10182728842672787832836)) (node (lf 33539064422427) (lf 927827290380402716) (lf 33539064422427) (lf 33539064422427)) (node (lf 876645) (lf 122605479559188) (lf 876645) (lf 876645)) (node (lf 3162371) (lf 76973598965772) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280076) (lf 131952334995532) (lf 8707854105766852788298) (lf 85837127663781805736280076)) (node (lf 47834057990151) (lf 1135026964140097626) (lf 47834057990151) (lf 47834057990151)) (node (lf 7181262891) (lf 108864469516336) (lf 7181262891) (lf 7181262891)) (node (lf 3522863) (lf 828743703081713684) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 945864778902454308) (lf 7305658333200028598407)) (node (lf 8486322021408760414342) (lf 9150548910053085855760) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 120410953375891) (lf 1080980466318344268) (lf 120410953375891) (lf 120410953375891)) (node (lf 13724936101522781798484) (lf 115456506216511) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13892706439) (lf 107214061027352) (lf 107759924707376) (lf 13892706439)) (node (lf 12416606357) (lf 138546787221528) (lf 12416606357) (lf 12416606357)) (node (lf 1794139) (lf 105012755988492) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 8117396129536604045320) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1677910023) (lf 95668450983982) (lf 107759924707388) (lf 1677910023)) (node (lf 35738222026781) (lf 864786797241565230) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 122609103093796) (lf 1892515) (lf 1892515)) (node (lf 3260681) (lf 882782499758440460) (lf 3260681) (lf 3260681))) (node (node (lf 270363) (lf 1080983768276009050) (lf 270363) (lf 270363)) (node (lf 1613961) (lf 1080959575597350958) (lf 1613961) (lf 1613961)) (node (lf 68727060930637) (lf 945860937054306354) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391803) (lf 8117477200926966628372) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 93466273333284) (lf 1597573)) (node (lf 4362346525) (lf 1134986279256260624) (lf 4362346525) (lf 4362346525)) (node (lf 59928551710789) (lf 9298023804341949300790) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194347) (lf 120959097602108) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885804043) (lf 3309941) (lf 891803990382477350) (lf 2885804043)) (node (lf 8633913991695749628042) (lf 11274911768) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7852499029) (lf 9150566961834990714964) (lf 7852499029) (lf 7852499029)) (node (lf 8121147497) (lf 630578718649188360) (lf 8121147497) (lf 8121147497))) (node (node (lf 9731940489) (lf 136347495456792) (lf 990889780730888242) (lf 9731940489)) (node (lf 101717107859607) (lf 954855490448949276) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605909) (lf 122604942688268) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105535) (lf 990866692597579784) (lf 2105535) (lf 2105535))) (node (node (lf 3825410057) (lf 864793393975787578) (lf 891820485338775620) (lf 3825410057)) (node (lf 96718788228421268288241696) (lf 105564391178304) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15839568068) (lf 891817740720455718) (lf 15839568068) (lf 15839568068)) (node (lf 3375389) (lf 945837291111481364) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3539279) (lf 945853783786012708) (lf 2483134469)) (node (lf 1368227) (lf 783705505100316688) (lf 1368227) (lf 1368227)) (node (lf 1504262753983479878) (lf 1135009369000869946) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 13577312605488510992432) (lf 107764958265412) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 15944059559941) (lf 107215269134371) (lf 990885383489945642) (lf 15944059559941)) (node (lf 91277957943850287122137102) (lf 1080959575597105176) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 117112082825364) (lf 105012487553032) (lf 117112082825364) (lf 117112082825364)) (node (lf 2056315) (lf 828737101985251336) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 981874339434151964) (lf 990889782341763122) (lf 12013707411)) (node (lf 12416639145) (lf 9150404801462079504412) (lf 12416639145) (lf 12416639145)) (node (lf 138553297944788) (lf 1004411578487455764) (lf 138553297944788) (lf 138553297944788)) (node (lf 1056889) (lf 76972793561100) (lf 1056889) (lf 1056889))) (node (node (lf 8043618171440365453450) (lf 107215269232704) (lf 107759925002308) (lf 8043618171440365453450)) (node (lf 1728707) (lf 1080977171541786702) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044900) (lf 1004410480452206634) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211559) (lf 1062930883168043028) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617368583) (lf 3408225) (lf 120952453562404) (lf 2617368583)) (node (lf 96218610196615) (lf 927820693310636048) (lf 96218610196615) (lf 96218610196615)) (node (lf 63227757764691) (lf 8855392024062220468288) (lf 63227757764691) (lf 63227757764691)) (node (lf 16846315731) (lf 1004423676739420234) (lf 16846315731) (lf 16846315731))) (node (node (lf 3154255887) (lf 1080971122617221136) (lf 108856349261872) (lf 3154255887)) (node (lf 32439284424723) (lf 954868679756480536) (lf 32439284424723) (lf 32439284424723)) (node (lf 9076798001593970114710) (lf 1004418174752014344) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 74773770403848) (lf 2072701) (lf 2072701))) (node (node (lf 10182981046450943836164) (lf 119858043052122) (lf 945857084602859576) (lf 10182981046450943836164)) (node (lf 94902964506261946789871642) (lf 1080949679992700956) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 942187) (lf 12818186276) (lf 942187) (lf 942187)) (node (lf 3227907) (lf 7453313345080875483148) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230805) (lf 963883583041880142) (lf 990907374527807570) (lf 121506572230805)) (node (lf 12027736550504384708614) (lf 7084369475098456277038) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726059) (lf 115461539381296) (lf 15906726059) (lf 15906726059)) (node (lf 3162419) (lf 945837291111677972) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9739988966106397196292) (lf 3342697) (lf 990902974870536228) (lf 9739988966106397196292)) (node (lf 12349415590) (lf 9298239956233342550032) (lf 12349415590) (lf 12349415590)) (node (lf 8043744303020015894674) (lf 1080981565829988428) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147447) (lf 120959097700444) (lf 8121147447) (lf 8121147447))) (node (node (lf 9346855575561) (lf 105564055535640) (lf 1062958370958917680) (lf 9346855575561)) (node (lf 1458324) (lf 1080980466318344216) (lf 1458324) (lf 1458324)) (node (lf 12765696388745191374874) (lf 860280996711710732) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1153060609606910172) (lf 891787497708158984) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 5838659603) (lf 1080959579020197934) (lf 108859436351548) (lf 5838659603)) (node (lf 1423172670715281436) (lf 1116988376374771758) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1990851) (lf 122610311200804) (lf 1990851) (lf 1990851)) (node (lf 3244301) (lf 891789699013197836) (lf 3244301) (lf 3244301))) (node (node (lf 1319067) (lf 1135039060579942512) (lf 1319067) (lf 1319067)) (node (lf 58829174317131) (lf 9150512897748741242926) (lf 58829174317131) (lf 58829174317131)) (node (lf 13429788191944845590604) (lf 122607492726834) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3277117) (lf 8117513229723985657876) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 286725) (lf 3440961) (lf 990873289667346452) (lf 286725)) (node (lf 1269911) (lf 783705503086870544) (lf 1269911) (lf 1269911)) (node (lf 99740291179273090748661770) (lf 9150566940944269787182) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177957) (lf 1004410481391730744) (lf 16175177957) (lf 16175177957))) (node (node (lf 92918464454791) (lf 3342701) (lf 115456506216484) (lf 92918464454791)) (node (lf 1400875) (lf 837755296490422296) (lf 1400875) (lf 1400875)) (node (lf 6241820755) (lf 1117024657037197388) (lf 6241820755) (lf 6241820755)) (node (lf 16712130791) (lf 120959097798748) (lf 16712130791) (lf 16712130791))) (node (node (lf 26940249612297) (lf 13086851096) (lf 1062960569982206000) (lf 26940249612297)) (node (lf 65424767508503) (lf 1117010363385823256) (lf 65424767508503) (lf 65424767508503)) (node (lf 120410684874907) (lf 891817738975625228) (lf 120410684874907) (lf 120410684874907)) (node (lf 140754468831452) (lf 74774575808520) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 14429642887) (lf 837769597188259894) (lf 990907372917112892) (lf 14429642887)) (node (lf 516155) (lf 954863187835650102) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 14966226980) (lf 7315726437) (lf 7315726437)) (node (lf 3490065) (lf 945832894541742092) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335435) (lf 3162443) (lf 108856349163556) (lf 1335435)) (node (lf 4362346513) (lf 9150287701274697891856) (lf 4362346513) (lf 4362346513)) (node (lf 59929625468997) (lf 1135007169977614390) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943791) (lf 1004413780731969604) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476770955) (lf 3219847) (lf 7231952430489609371686) (lf 11476770955)) (node (lf 15839084684) (lf 131952670539800) (lf 15839084684) (lf 15839084684)) (node (lf 64327672045637) (lf 9298140915524447191126) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121131113) (lf 6567707497755597504520) (lf 8121131113) (lf 8121131113))) (node (node (lf 1543675923) (lf 107213659275292) (lf 7453376416366379712562) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 1134999475544096796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369941) (lf 860280997248581652) (lf 8389369941) (lf 8389369941)) (node (lf 2023663) (lf 666609714691473420) (lf 2023663) (lf 2023663))) (node (node (lf 3959644179) (lf 954865386523361338) (lf 909834883848290372) (lf 3959644179)) (node (lf 1153027620231119008) (lf 1080969474960392256) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274535) (lf 1004418176765280294) (lf 7047274535) (lf 7047274535)) (node (lf 3408159) (lf 747678906030800916) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9463472261) (lf 3342675) (lf 882806686598234148) (lf 9463472261)) (node (lf 1315106069256880132) (lf 819734302119346192) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16040714443) (lf 9298276008120105762874) (lf 16040714443) (lf 16040714443)) (node (lf 17248952557) (lf 1004418178912763974) (lf 17248952557) (lf 17248952557))) (node (node (lf 9887797112474035109892) (lf 92369916657680) (lf 97863514603568) (lf 9887797112474035109892)) (node (lf 1071961176664260750) (lf 927841584031383576) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5839151127) (lf 122604673695752) (lf 5839151127) (lf 5839151127)) (node (lf 8255135803) (lf 1062924286098178056) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161240211) (lf 95668787241006) (lf 7305793459875714990136) (lf 14161240211)) (node (lf 12953526441) (lf 9297996768450533867548) (lf 12953526441) (lf 12953526441)) (node (lf 138553297895580) (lf 990896931314827284) (lf 138553297895580) (lf 138553297895580)) (node (lf 17249050873) (lf 76969840869388) (lf 17249050873) (lf 17249050873))) (node (node (lf 33537050976269) (lf 1080969474624847936) (lf 990900776652734534) (lf 33537050976269)) (node (lf 11953940561512599404548) (lf 1117009267095699540) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1621361844068098148) (lf 945860936517435434) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3195179) (lf 801722104512135188) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208302727) (lf 3539297) (lf 909834881834975268) (lf 11208302727)) (node (lf 100617059360903) (lf 1116971880478769168) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438020455122562727954) (lf 9298122889031309770816) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528306159701) (lf 111063493148746) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9731956875) (lf 89620666875928) (lf 7785119792) (lf 9731956875)) (node (lf 12550856883) (lf 1135012667535654936) (lf 12550856883) (lf 12550856883)) (node (lf 712729) (lf 122604674154504) (lf 712729) (lf 712729)) (node (lf 70926889558077) (lf 7453286321284087955464) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10537312389) (lf 136350717116483) (lf 1062950674914705464) (lf 10537312389)) (node (lf 102816351084699) (lf 9150548916650155622428) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 122607894986788) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 882782497342455820) (lf 3326211) (lf 3326211))) (node (node (lf 121506572181645) (lf 1080980469741125716) (lf 1062970466124005468) (lf 121506572181645)) (node (lf 14430036103) (lf 7822257252446690033710) (lf 14430036103) (lf 14430036103)) (node (lf 15772246187) (lf 12818743344) (lf 15772246187) (lf 15772246187)) (node (lf 3408183) (lf 7748515297854340235284) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 91262686642212) (lf 155659)) (node (lf 1237135) (lf 79169937670160) (lf 1237135) (lf 1237135)) (node (lf 129207314768011) (lf 7084387493895012302902) (lf 129207314768011) (lf 129207314768011)) (node (lf 1957999) (lf 122607895380024) (lf 1957999) (lf 1957999))) (node (node (lf 9731907717) (lf 3482023) (lf 129749620686884) (lf 9731907717)) (node (lf 12550791339) (lf 1080949679992307736) (lf 12550791339) (lf 12550791339)) (node (lf 51132995625029) (lf 9150548944137946316878) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880247) (lf 12818743400) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035244966473436872716) (lf 116561319460888) (lf 1062970465587003440) (lf 10035244966473436872716)) (node (lf 93694038668630720082395158) (lf 1117024657037197336) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956933029609626) (lf 945860934504169484) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007727) (lf 882780300735184904) (lf 1007727) (lf 1007727))) (node (node (lf 31337759301641) (lf 100066497495094) (lf 1062970465587003452) (lf 31337759301641)) (node (lf 1564859) (lf 864793394311331898) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 1004400584578973734) (lf 7852630117) (lf 7852630117)) (node (lf 3195157) (lf 990868891620835340) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 6979715108) (lf 7158066364012550996100)) (node (lf 12953329821) (lf 92368641032208) (lf 12953329821) (lf 12953329821)) (node (lf 12249124504285601153092) (lf 9298276005921082507318) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8855513644349823500462) (lf 990899682979577924) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476885643) (lf 3506557) (lf 93462515286058) (lf 11476885643)) (node (lf 26941189349415) (lf 837765192095219736) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510330785989) (lf 14965792804) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121032761) (lf 7748299118475156291592) (lf 8121032761) (lf 8121032761))) (node (node (lf 3422740499) (lf 837759151358033948) (lf 891810590539431986) (lf 3422740499)) (node (lf 1515577) (lf 7822203199355556839452) (lf 1515577) (lf 1515577)) (node (lf 8389369885) (lf 860285395295158292) (lf 8389369885) (lf 8389369885)) (node (lf 1958079) (lf 828739301008506892) (lf 1958079) (lf 1958079))) (node (node (lf 12550643867) (lf 1116994973108994106) (lf 945863680867319876) (lf 12550643867)) (node (lf 565315) (lf 116559507521612) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 1062954526560845862) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 828743699055116308) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 101162049536036) (lf 13221601413)) (node (lf 30239724199943) (lf 9297978747454954586128) (lf 30239724199943) (lf 30239724199943)) (node (lf 8781650092016033906830) (lf 981890277923455040) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255348851) (lf 122608834904134) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731940485) (lf 878304191582781456) (lf 909828284765110320) (lf 9731940485)) (node (lf 62126769446959) (lf 102259682131992) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804116164807) (lf 882810539452432392) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980598971) (lf 828737101985349640) (lf 16980598971) (lf 16980598971))) (node (node (lf 15944596496403) (lf 102265857007674) (lf 882806689014251576) (lf 15944596496403)) (node (lf 1116998273120780456) (lf 8043645193033766928412) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 761889) (lf 1062954525352886292) (lf 761889) (lf 761889)) (node (lf 17249018049) (lf 990868890009862156) (lf 17249018049) (lf 17249018049))) (node (node (lf 85835946946058649289785356) (lf 1135012670153392192) (lf 945866979402203210) (lf 85835946946058649289785356)) (node (lf 14295801989) (lf 1135024765116842070) (lf 14295801989) (lf 14295801989)) (node (lf 7449960523) (lf 12818284592) (lf 7449960523) (lf 7449960523)) (node (lf 3326251) (lf 8117396136133673811988) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208417415) (lf 3309923) (lf 1062957271447273508) (lf 11208417415)) (node (lf 6715398561535624495238) (lf 8855391997673941401616) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 133605361361107) (lf 954876376337989708) (lf 133605361361107) (lf 133605361361107)) (node (lf 13724936103172250681444) (lf 122609640210514) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11745222795) (lf 11274838040) (lf 990899676335603760) (lf 11745222795)) (node (lf 16308986035) (lf 119852807847960) (lf 16308986035) (lf 16308986035)) (node (lf 8120868889) (lf 122604674252808) (lf 8120868889) (lf 8120868889)) (node (lf 68726792364093) (lf 801715508247674888) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 954848892909928580) (lf 837765199141748782) (lf 990899676335603772) (lf 954848892909928580)) (node (lf 1126004372998078618) (lf 9298239962830412316700) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925351) (lf 108864469516324) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 7453367388276404027404) (lf 3178761) (lf 3178761))) (node (node (lf 990879889489084556) (lf 1117010366271782998) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1630405) (lf 9150449847353957941294) (lf 1630405) (lf 1630405)) (node (lf 62129722712141) (lf 891817741525762098) (lf 62129722712141) (lf 62129722712141)) (node (lf 3522871) (lf 882786898610257940) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 93462515236900) (lf 1138821)) (node (lf 8191210140627507527822) (lf 981863889643962384) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053962173196812426) (lf 7600923349557583544374) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584210991) (lf 107764957872188) (lf 7584210991) (lf 7584210991))) (node (node (lf 1138699) (lf 3195253) (lf 828753594659766310) (lf 1138699)) (node (lf 15772115115) (lf 100066832859160) (lf 15772115115) (lf 15772115115)) (node (lf 46734814781461) (lf 9150548947436481200212) (lf 46734814781461) (lf 46734814781461)) (node (lf 9150697582724241866934) (lf 5460866824533992112136) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731956877) (lf 131952334995480) (lf 129750157590576) (lf 9731956877)) (node (lf 93696104730988573316399126) (lf 837761900137103388) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6241869901) (lf 105012756545548) (lf 6241869901) (lf 6241869901)) (node (lf 2105591) (lf 909801898499457032) (lf 2105591) (lf 2105591))) (node (node (lf 1677893641) (lf 1116999922186387510) (lf 7453376426261984362564) (lf 1677893641)) (node (lf 35738222010417) (lf 1080966176425508922) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852564517) (lf 122606687060006) (lf 7852564517) (lf 7852564517)) (node (lf 3375385) (lf 801722100888141844) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483101701) (lf 3408207) (lf 882803388063301668) (lf 2483101701)) (node (lf 319523) (lf 1116985076229275664) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 963872580610654266) (lf 1695823) (lf 1695823)) (node (lf 62129722695729) (lf 122608700686404) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1155085) (lf 3408255) (lf 990885382684377130) (lf 1155085)) (node (lf 61026049810471) (lf 954858784151683096) (lf 61026049810471) (lf 61026049810471)) (node (lf 120960574963908) (lf 1004379691844468744) (lf 120960574963908) (lf 120960574963908)) (node (lf 16712122552) (lf 666607519426314248) (lf 16712122552) (lf 16712122552))) (node (node (lf 82814444134824463330082835) (lf 107212853313564) (lf 945853785262669874) (lf 82814444134824463330082835)) (node (lf 66524816023577) (lf 7084369465202851627036) (lf 66524816023577) (lf 66524816023577)) (node (lf 121510733455517) (lf 882810540257738772) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067569) (lf 909804095509135372) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550627467) (lf 105558217064483) (lf 8707854102468317904964) (lf 12550627467)) (node (lf 1614019) (lf 136350717116492) (lf 1614019) (lf 1614019)) (node (lf 1108016365720617126) (lf 105014769352746) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3309861) (lf 909808493555744788) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543577607) (lf 3539291) (lf 108856349261860) (lf 1543577607)) (node (lf 10847144907794593103878) (lf 7822284257551779889168) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1974417) (lf 7896134310629814681664) (lf 1974417) (lf 1974417)) (node (lf 7718199347) (lf 122608835002438) (lf 7718199347) (lf 7718199347))) (node (node (lf 1171471) (lf 954852740864573456) (lf 1062950674377408560) (lf 1171471)) (node (lf 1369155863667154990) (lf 1135009369000722456) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 999917328870719638) (lf 909832137216704520) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250171) (lf 909801896485978120) (lf 16846250171) (lf 16846250171))) (node (node (lf 83418980732527781374738436) (lf 11275624524) (lf 909828286778523704) (lf 83418980732527781374738436)) (node (lf 67624059232299) (lf 954848888547278876) (lf 67624059232299) (lf 67624059232299)) (node (lf 942181) (lf 105014500835364) (lf 942181) (lf 942181)) (node (lf 3187075) (lf 801717706465624076) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663780156267462668) (lf 136347495530563) (lf 990902976481296458) (lf 85837127663780156267462668)) (node (lf 12027736550504854511682) (lf 1117024660258488432) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040960235) (lf 122608834625584) (lf 16040960235) (lf 16040960235)) (node (lf 3211569) (lf 882786895388966932) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122313) (lf 3228009) (lf 108858631045156) (lf 1122313)) (node (lf 8486322024707295297670) (lf 9150566924451595370512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605092909203) (lf 1117009263874179148) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724936103172250566740) (lf 115461539659858) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13892968591) (lf 107214597963800) (lf 909835981346619440) (lf 13892968591)) (node (lf 12349489300) (lf 963883575726948376) (lf 12349489300) (lf 12349489300)) (node (lf 51133398278219) (lf 122604942032908) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672121417788) (lf 828737105206640648) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3691192343) (lf 954858789453594670) (lf 909835981346619452) (lf 3691192343)) (node (lf 68723839311931) (lf 95668786528302) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990891) (lf 115461539381284) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 8707745985290935238668) (lf 3293449) (lf 3293449))) (node (node (lf 270351) (lf 1117012567442522202) (lf 270351) (lf 270351)) (node (lf 13289160840) (lf 1116988373153185838) (lf 13289160840) (lf 13289160840)) (node (lf 68726792429645) (lf 1004418177570586674) (lf 68726792429645) (lf 68726792429645)) (node (lf 3440955) (lf 909808495569223700) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 97859890708516) (lf 1138823)) (node (lf 270365) (lf 756690508969115664) (lf 270365) (lf 270365)) (node (lf 42336231399437) (lf 954863182198439990) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194343) (lf 12818743356) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885902347) (lf 3342709) (lf 909818389160394790) (lf 2885902347)) (node (lf 15906201741) (lf 113260972589080) (lf 15906201741) (lf 15906201741)) (node (lf 6241820693) (lf 9150666041026793046100) (lf 6241820693) (lf 6241820693)) (node (lf 66528440295481) (lf 7231754255613330292744) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10805715085) (lf 136352529055768) (lf 7305793456577180106802) (lf 10805715085)) (node (lf 135802102669479) (lf 963862689703706652) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605901) (lf 105013292859412) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056439) (lf 1062924286098735112) (lf 2056439) (lf 2056439))) (node (node (lf 84626873552489231146975240) (lf 878307492936286266) (lf 8707755023276515573828) (lf 84626873552489231146975240)) (node (lf 96718788228421268288176160) (lf 927847087629516864) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1892455) (lf 1004411579695415334) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 990873288056274964) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3162451) (lf 990889780730806308) (lf 4630618117)) (node (lf 1400995) (lf 7822203192758487072784) (lf 1400995) (lf 1400995)) (node (lf 1504245711217672206) (lf 8855392020763685584954) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 13577380161132323242032) (lf 122608700784708) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 42332338626565) (lf 89619861536784) (lf 97860561813552) (lf 42332338626565)) (node (lf 96218744414351) (lf 1116988373152940056) (lf 96218744414351) (lf 96218744414351)) (node (lf 120960574849172) (lf 122604673597448) (lf 120960574849172) (lf 120960574849172)) (node (lf 8389615731) (lf 74770817515528) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161191059) (lf 1080953531236483100) (lf 97864320352306) (lf 14161191059)) (node (lf 16711622839) (lf 9297978754052024352796) (lf 16711622839) (lf 16711622839)) (node (lf 121510666338460) (lf 909832138022010900) (lf 121510666338460) (lf 121510666338460)) (node (lf 8658034753) (lf 76973598867468) (lf 8658034753) (lf 8658034753))) (node (node (lf 1286173) (lf 927848738507571264) (lf 8117477228414757322822) (lf 1286173)) (node (lf 1613893) (lf 1117005968560816206) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860044900) (lf 891817740988891178) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227943) (lf 81371645476884) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764852231) (lf 3440993) (lf 6979813412) (lf 4764852231)) (node (lf 127005338443943) (lf 954842291477512208) (lf 127005338443943) (lf 127005338443943)) (node (lf 50033618214931) (lf 9150539929242110165056) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315699) (lf 111063493050442) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301739535) (lf 1116982327450206224) (lf 115454224334896) (lf 5301739535)) (node (lf 63225878437907) (lf 963875879145439256) (lf 63225878437907) (lf 63225878437907)) (node (lf 712789) (lf 990896930509520904) (lf 712789) (lf 712789)) (node (lf 68727732084845) (lf 1062924286098276360) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10182981046451145187332) (lf 131952670957680) (lf 990893080071340088) (lf 10182981046451145187332)) (node (lf 94905178124558541550665770) (lf 1116978477548535836) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 876579) (lf 14965669924) (lf 876579) (lf 876579)) (node (lf 3260675) (lf 7748461250260765179916) (lf 3260675) (lf 3260675))) (node (node (lf 121506572230797) (lf 1117005970372755534) (lf 1062964968028962898) (lf 121506572230797)) (node (lf 14430101703) (lf 8855256906177794457646) (lf 14430101703) (lf 14430101703)) (node (lf 16040943819) (lf 120959097602096) (lf 16040943819) (lf 16040943819)) (node (lf 3195187) (lf 990873288056471572) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1188959098322862084) (lf 3178861) (lf 111057654333476) (lf 1188959098322862084)) (node (lf 11342758024) (lf 9298275985030361579536) (lf 11342758024) (lf 11342758024)) (node (lf 8929188018558074372242) (lf 1117010363385823308) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986896951) (lf 122610311299164) (lf 7986896951) (lf 7986896951))) (node (node (lf 26939175854093) (lf 107215269134360) (lf 108859436351536) (lf 26939175854093)) (node (lf 1507476) (lf 1117009263874179096) (lf 1507476) (lf 1507476)) (node (lf 12765696388745191309338) (lf 105012756086796) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 140754468946156) (lf 909801896486076424) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 5838921751) (lf 1080971124630487086) (lf 945866977925742652) (lf 5838921751)) (node (lf 1423205656064114716) (lf 1135002774884286510) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1990819) (lf 12818645028) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 8707754992490189996044) (lf 3293453) (lf 3293453))) (node (node (lf 1319063) (lf 1135043456478969976) (lf 1319063) (lf 1319063)) (node (lf 43435877294091) (lf 8855392014166615818286) (lf 43435877294091) (lf 43435877294091)) (node (lf 139104396091627) (lf 1062954527366152242) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326269) (lf 945837292588253204) (lf 3326269) (lf 3326269)))))))
set_option maxRecDepth 524288 in
private def p34204 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x401c8dc849723b94ba61d7804302b61f241e4447f8cc211fa96ad2d515514b9e1de83b709794b6e96d8942a5cb06b406681e8a5c71d2430486fea5c3152c34883e509b511fe0a4847ea5bf2bcc0608a1aa5bb2b941ba8ad4a5b727341ba89b0a5b30eec2f38582a5af15cc011827486df0e3c1b747cf8b9a02642b1828b10e220043e752d597520cc45c552d3827e1202968c01d00460252967c04902de4b360108094a59706dc1b852c980ce09d223dc5490a9611ea963c5b30b5e1cc2962c28f06d90b8e11d82e2a5870b445f752c1877a04fc23f52bf8d9e0dba95ecc5316be0dd461d43a78e960e9a95dc3bd08fd4ae62d2805b0b86020495bc87b0eef21643bb51f78e561ca48fb52b581ba0af21b8c38f06e14ace1c786cf06e10b261c982c8a5630e3411783a2a55f162c2e152ad858a4aa631586270b053e3626184f2878b0ebc1e24f85847202641464f7787ee112c1f64f739f0a3ddc7b9841d1f193dde7c292a908363dda955c58b07914aa62108f859f0a3e0c2138f6e9f5f3ebc0cb8ecea54f1c7c38a86b8a54b108c20f91b6a54700fc436525184720284146486d8b220f2a40cc8591031218e0968041093248c43e8d21902b51e4e42c87928f93206c3cac8010f291efe2b785710db51e7e3a28375043a06a41c3885b10ba218c45a88ab10ca1fcc3cf880b24a2074c8f582db029a0cbc17d476b8b6a1daa3c2c2290e82185c1c580dd06a2216c43088b5111e1e943e888b30f0a223495082bd021e044431f8641050e169c02c8099006617342c3828d0f9a1f2442c88a10ec621b43df80130ac609640bd867f03f61c4c0d086bd06e14a8630b838b05a2037415d529f8e960ea294ec73b07394a6e3a08550a53308c41d4470781a20334383806b005d4a5e2c79295806e091a949c58f0dd617f2948c7c50f5d4a3e32984a50256056c17187dd0f194a3636587470e614a2e1dc854d0a960fb2944c19d032e3f2a943c197094a056a942c0a105151f7645287dca50741bc2c79070a5030524241431387120c4a93fc771102549f626f84e715d5494e1c29252a4f700e41e3527986321daa93bc4df09ce2c0293ac0a9082549ce2a59209005e06ac10b5271900649be45a87d0a4db15440e8926b90ba49a6455879e8d971b2c364858284e708f41395267815210523b5c23d0ed50eae1c6874f06860eaa932c38d0755498e36685390e0549860d284fea4bf02a420b525d8da211bc286525b8a721c1292cc22b24a6495e2a8880b24ab2194431525384560e82928c6c703520d82927c38f0dae1874398524d81d607ce118812283e307c40fe81f2a49712b4095815ca49316ac03083dca48f091c922c07f24871ec43b8c8a70ee1490608e80d48a8b1b742a24249846a1ebc12446bb88b612da35bc6bb0e2e1ada91fc8830f6548f611a803d049548ee2e585fa902b2054441c8a1110548e63758674a46f1a540c48328a46b15f42b483d0a4671264096815ca463165c125522f8d2a062426c521b82ba48663da879191121e4290bc1fb109e22ac3d35215840207fc16487270655407631182c890871b3428647658776179c05984148eb716243b887770eb61d9444b887b0ce6156c2e1481f8dae0db240ec13b0272085a001c037006a00c406f81010006486c1db902f103e0f4424290231f2a12d41f79033205a2074813481f806e166c818481d908648a23ddc81f0f75000e08080dd01be03ec06b8037006a48547ca9219243600dc00183b707de00c46af8d5d204e1c1c90b900e800700c406a80a70006161c1f790270b4a48a480e881c858f0e4c16351ef8a9a18b4227470783b607840668217027247ba382c7050e2a1c1a8f7c23d01aa00bc0ed81e123dd1f0e038802e8ed31da43e152178012001c00085ab04ae0f6c3e0882390b2208a90ac0df006e00cc79f9215242d48b63898641116622d44454827914a209a3abc757103940763ab8873243920be40e881f914a21ca3e3c88f105d000e80e80030f8e1d6c40f922907de41e23e2c8a50f8948562c38037006600e4799800900020fbc79a85a507b61a9c40e88a510e6170c2d2921490871a9c376858910862072001c00700061734145522b884243ba421c75710e6225491147618ec2210a914c0090002489e2d283daa44b170c43ac75b10e9488e2e1855b0cd948863ad881ea43f1a9c7aa521d8d4e170a3dec7bd114e1f7a90dc039006e409290cc037205d485e01b80331e790b0e1c982c2a42b0fbc79a5213914a1eea3f8c7bb114a1fc2908c8a10f91483e089920d90c2482e4478784a413060c0c3802ea40f06140c0802e87530e341d452058d9a06c4286476d81ba0b34088476b80e609d21cfc385073d023630b874101ba08a42a8885b10c21db43b5884d0f0a223427f810f084a18fa043c087011a00ba901c71d0e320a44163520189da13ac26f8b06a3ff07fc10381eea3fb2bcc2738c7ea3f706b40d88416a3f347e48ac842b229147e6212841f22a147de0ee81e3042d47d611e80230ae609da123c235048d47ce38e8715052a0dc24bfc71d0e2a06bc1b748c99192272446982d112e52326464897f059a2372464c2cf05a623228f8c06b23df01bc10b51ed859e0b4c5204f23809e0f4274bd1ed1d2e00cc01b8f229d2f47b4751803d1d2d47b601a803b00823a628f5c22b0739) (ReplayFast.packedGroup 6 0x83c80e477b818e170c43a877aa713035c0fc8642a70f093413f53858f72206a9c1d26f0f054e0636383fb09fd4dfe903832aa6fb0394221537b8db214429bcc24d06294dde3038582a6eb033c065802ea6e7144428784690a8d4dc6169934aa6df0b3406e936aa6db013406a536b873e4d44087536981d64d9e14782c6915f17d439b8533034a1b041fd86f7115e13fa458c6f70f471e8c458536583521b1c1b15363835213fa9b0c29d05494d7e0338272a66b4cd42a8535d8362143a457c801115d4d6e93782baa6b306ec36c850ea6af1c9c26d464386c60a1c163463d8c861c2c31e5355843e15429a9c743073d4d463c3880aa69f03ac163534d8e8a0e7a9a5c74524ae0e7a9a4c88d0c814d1e0ea926b0aa14d16366850e9127203444953438aa2224692a8890a68320d43c1533f8c460b1a99ec62d058d4cee30d82bca6731b0427e53378c2a18ea99ac6f711122172999d329241a0442998d0330ca240aa997c8190f514cb63b3885aa63b08bc93252f180c6019410b520fa41e4ca2976c1fb10d54b56087863f0f12224a962c01f01294ad62ca9318a55b0f7c26d52ab8d824982952d0250b2a40ca951c0ef05854a760219318a51f188c16246f58dea163c37b4785871e1e12383c04d0e0d09262ca82488f9f08e43e7479f8a361e7a911c5892445023628b808ca50f0e4c956528584764a3a936c21f24d949ee01b9246a4b34c0c976524b806a4a1a91cc597247148c61c29258a44f0e3c98e5215884a4a928f5c42b254522ee01c92aa91734bc44b448b787164ad245ac393258922ce97992d491570e1494e4863846a218a436c3af10d922a61d7927a914f175494248a584064852450c3b1244d226e0209230911f165c12348658086492a42cc6870d6121562c68246848708d412143a1870a0e8215dc38b05750a3611c828c851708e4145440b8766102a3b6c2270ed90f5e1d883d687bb0ec41ee431587120c5212cc23704b1095611b825484af08dc12b4253846e094a15ec38b05790ae61c582b8880f0ecc203431787120c5a188c38906210c3e1c4830e86bf0e1c1af4245846a0912144c23905110b9611d82e485c308ec170480f870a47aa1cec38507390f1e1d783c687870ebc1e143cb875e0f2a232c3b508c90f661d883d887b70ec41ed4461876a1182231c3b508c51e9640787a4901b203c40647fb901e1fea3f7c80f0fdd1f5640787d48f13203c3c441fb90ca07ea3d0c8650f4120c643288309077219441d480190ca21523c3c8650f0d1e6e432879a8027200400947ff90021ffa3edc8010fb51ee640087b88f0320043c0477990021de23b1c8590ec51dfe42c877e908b2164422488d911e223241cc88f107104de4558136911322ac454484f9156213a415c8ab10551fd645587f490d322d44344767916a1d9a426c8b5109920d645a88348fe722d43f947e5916a1f92438c88911351ff644487fc8fb322843ec477d91421df2425c8a710951f5e45387d68f5b22943d64755914a1d5241fc8a5107d1c4e45d871290df22dc389486b91721c4a434c8b30e25158e43585628f5b21a42b147ab90e2158a3d4c86f0ac507ee3d581fa8f4b1eb40fd478b8f5207ea3b3c7a503f504de3c5813680271d9c00947638ec6004a3afc75f00251d763ae80128eb31d6400947558eaa004a125c2350b1e092a995c051096a0f421b2c38706c90d761c3835c86c30e1c1b04363870e0d8a202c3b3080910261d9840888cf0ed4233530d876e4c3297bc38f25ed210e2a48842874f0e341d352c9847a4b22791c3b71e454b6611f92d8a57f0e3c95f52d3877a4b4a93cc5b524f14ca6114929aa64f1d1492952518baa494293ac3bb24e94a063309280a4bf0eec92f53098b2648f2933c3bb24cd49261d89248a46b013c91a525d8a92497280ec3932039207e1c7881ea40b14e490242c587260b12165c3930595113e2a6844e8a13152428443d1876e0f4220cc3bb0831104e1dd841288230eec208432787220c9a195c39106550cb61c8832c86e70e3c1b9436d871e0db21b5c38f06d509d611e827484e308f41384277847a09da241c3bd090511f61de847c84df08f413744dd8a96137226dc54b09b513662a584d8864b0e44192432987220ca2901c0ef24050bce12082f2853b08fc14e43ed87720fb220ac3bb0829105e1dd841689030ef424044d58a96135226bc54b09ad0e961c683a487470e341d145118a921442286c5490a19142e2a4850a8a1f152428751fb877647ea96bc3b9261111ee1de847a8b03160496b5325845e4a7a917c54b245d48de1c8923691472254339479991461e62991c505042d1e9e3d381faa643010c1e447c98f920f223f4c8a30fd14c5698a8672a63f188c324531d851e0daa98dc1af03d14c66339931787924c5640c889ca62704ac9745311845e0ea2987c79311394c362cd83d08bff17fc3028582a617019c03983f6a61301cc2da83ec8d93090436786c905e54c1e07980ef005d0f261d783c8a60b3ee487081c71e9d47ce0db91f2a607122c25284a11fcd4c0636685390e0111fe1de847ea5ff08741ba81a303a54bf624c91aca5f7087c43392f983a61e8e40787a2a5ef1b3c1b652f58c3e18742c152f3a5e62a6c1998a96a5e70cdc19a8b82a5e323c419b8954a5df019c0248094a5db3fbc24691b2a5d7)) (q (ReplayFast.packedGroup 6 0x33e400b8097016600f498680c71b42107c6cc54c98f6a21c433754c78d4e36caa62c39107260e34a61cbdd066a2ac26c8cdad1b221c74395838d1b661acc354827d175152d632994b51b195306096812b1b4a52ec6c654bf8ce652f62748464a9770e3c1c894b98292198417954b78bb61832a5ac38f0722192c32882f302923692a59c8830bf152c61218d56a95f31a419a8c1aa95b1f5438954a59b5e3654392871d071a52946d954ab8ca604aca5582e30fc61f743c9889502b60cdc33954ab86660cc4a5354a9a61e056aa53c15b261e19caa52c6ff0dd62eaaa51c6370bf5528604c80c69f0b17347c2549f8efa1ecaa44c59b291152760ad921910a9526e2d2949980b60f72a4bc04102b6486412354958e3a1cac35c54938b4a4abaa48c657026a1192a47c247291b19cca45c8710f69522602583d0a90f1c7439586b0a90b0e441c9948380ce09baa0ec617283952061c386c310d151fe3f28802a8fb1d0c11382d326d551ee4068712a70b0f0c9c28246a8f308fc11e82c4a8ef11dc26e53b38e9a192232fc65f276551d636186f6a7ff00bc98393fea8e70104121408d85a20232a38c0c104360752a37c2c705920a4c12f8582a76f03949db546d8e2e1c9c324546ba4aa20042a881f509fd51a601b859728cf0204921d243048d1f0e10b81470f8551960dd86d90a19518e3a386b481cf039c074802ea6a34d441d0436183461b0c1b0545b8e7214642a853d584524f52a2ac68302fe0c525b6c34d16d92d9e11880eb16ce516c163524d8a5e07523fbc7e90fed2d9e1188c43279a03ac926945d0582514405b929f16ce515410f8aab154e1ce4297946111624d9c54c54618bea2a72a2ac23118862d9c926945101a22a02a00c231074531162cc83c898870d245b6c74f24c92d9ea3084f128aa1ce4112823101d64934053945d049a5144143823f016e4f3406880cf272a50641d483a30e2e0cec2c0876b16da2cf40bb855110be1fa418a868328a62d9a5b6d419044a2db462185f51876068c1bc940098871ce411288b1182650840bb885f0fd20c543419453188522c61bc88b096db31141bc8b6ca80350049c7546184620cbc1d14b6d96da3114297938f03465002a2ad24d28c20344a2a546184621ccc1d45455846203aca2e824d28aa0cec1d14cab89e2139c655545fa40e00bc1748328a8bb0b24a2dc719075151660d9945785da0dbaa2ad45101d608c41d4871905921dac2c083a3065e1d3c38b8225249a029c11f929f019e13c45b88c2f191605dc296855110be1fa418a86831956514e90484daa8a308c4a1bc347074550be10f942ea49b49340499436a89f0b6c18b51e9866a05dc33e8314a2cb513c8b286ab23d1513e35386af22cd51361c386c30c2a21a2a25c18909b951261bc9334a88f1b0499a5437a49a4a643a880eb0e320b241189437253e0a4c1d1833b2592159430682aaa3ab3dcc90a91a508564752a22c4f123f9051e0a38143042d510e5cb8bd9271e2c8a5b5c52b0a5a145c5b5544188d21352a1fd43f0a5614bc545543f95ea14b4549543d82d607a2a1dc52b0a5a14945b2543982ee05e46105437858e0b0c38c862b24ca0d1c19d92c8a86b06bc1b8543387e209faa03c17f280d49c693882baa69b08ac9a653638d8e4d8aa18c22725421d0c9378803074150be0d186c70a360d8ca00d40103a94f4610d873701824f429e0c86927814e5e0609396a85b037c9cbc21b272e50ae906810ea79706bc9e55429851e0dc296ac74104524b52a13c17f0d0607ec3f68312a84b03cc13382c8a84711a426c425980b20962a04c62d2811508610f9396a83f1b0437b541d85a218faa0dd40103a55066297852b16bd06060c08324a82f20e443054158312136aa09c7ef0e25504606f80dd17f94cd639c9334a81f4c1c164540d877a0eec285540b8c1e4e22a04c0f70591501e3418312a80b1e9441e53f98682499438b871927f1500e3d181d4a8031e843fc48b183461b0c45881d4a7ff0a4416353fd870e1fcc3b3836102e20b6c19453fb90ea158a9fac25b058a0b0c39393f4a7f3096c9fbc2c927eb083c19553f388d248ba9f8c1a706c14fbe147933d81ee4cf29f6c0c527d71e0440d53e990ea204a9f3c04f26194ed61c793b4a7cb0124978802ea7c74bc404a534b84564d2a9f0c1bb06dd4d069a0844083a3054c0e853df8aa248349cd53dd909e21729edc39f27b307549ebc7a110154f5606f810ea7a74e141e452d58c2a037c96a53d18bea4e8a9cad395051e0ea40fe820127214f3e3909366a79b1d4494c53cb851e4aca9e4c287271b068c9c641ad835606b401753c78bd60aaa9c6c37927194a7e118929ea78b06c40f753c3909e20da9e0c88b0c7d4efe0d792b2a77b1c5c38f87029e9f1cec1bb936a9e9b3d3c7a4841b1e994eee3468730a7730fec9dbc61b08814ed6369836f2767196c39853b1845e4ebe3a883a8a75b186c15d53ab8b864ea643a87b0a72706bc9c953a7a74e10a421190eaa74f43bc20f91028bcb179414e53a58dae0dc29d1c0dd0c2e4b529d0c28f26ce0824959539f83460dd40ea539d86f61cec1cf5341a682043a9cdc0dd059a043a9ccc2db06254e5e29787390aa14e5614787150e320dc410493668f0b0b443c25393851e4e469b3872106e14e3e0d1938d8d860d8a9c5c25b0656) (ReplayFast.packedGroup 6 0x33263d78244998b33b46748cd319ca32f46628cc90b9a0ec42d286a7046a194c9fd85c2a9a72154a68d3a90b81533e2d285c3299b21f4a5ac7b91c1952c67268d6f1bde395401b86530d4e19cca458854a88b352ca228aec9b871ac48fe48799a9613c457640bb8176370c43c54ab85a60b445f5549d95e6351e6a38c249b871c743958db38d62352a6d0c7b910a928f652a8a3d059e29926a5c4c109ca47f26a3c331066a314a697c57105e521e605d872b0562364410884db10f22bb468084f1069631fa43cc71d0e561ae46c48c7e899b4c3c92540bb856202ec1fa84851b4213346978cb919ca33b42d285890d4e170c4398879107e21c466b8cc92976336c261812d0ca2119266bc58919ad34be05d8da1090a016c6d98d4b1aa616942c486a70b8621cc3ab83dd0986350ca5d84af1a5e351c3298df49b67016c2428035032e02043b887b11b8600d402d819701021dd43c88d991b6652ec700812b02b54eae1ee8e5988ca384e3b088209b8f16346d4d3ab10a913361588d91099a334a424c517161513361588d911a76065c01a8e4d0e56084426d84850e3a0e441c686b11caa16243538b0715962b94341817f1b52116ca5d84cd1bde21243f794ab28a936a669d81971caa36a4722408d83521b1c0464da990c635ba6d0c0bb07ea12146c8932b096636a46d08e4d1caa392472285890d4e19446e38d91113e1ee47068d6e9beb16242e1887910e2371e295866c9b431c7410587250a1a1cac3588d910422136c6fa8e7d1cda130c6d08d7f006e13c46e34df580b61c7439586b10b4a37d473b84c307ba20943dc8d851c1b00dc42a4df58b4a162435385c310e61d5c45083dd086e130c67c8e5907f637ce2738b0a9b531c7410587250a1a1cac358821109b636a26e3c05b01021dc43d88db31b873a3c4478d7e9b67016c040876f0eae16946cc83dd098639da6d7c58d0b8636b643e87b9048936a66698ce519da337c66d86a70986368628b8ca49b3b29d42738a1a9a031c741c8872b071a34026ccc5890d4e4ae2693c0e503f5343e504833314193406358834e99e3065c0404cd78ca6362a05dcd9104220e3c1c8872b07260f4400a8017003200c4028804b009e09dc2b785710b3e0a7466b8415082e10dc22984f509b64aec05d8cf11a1e341c65a81970986123457d40bb8e56084426d92bb071e0e441798d99076202ec6a58cb91a3e349c6978d430b1a016c11a8099026a365412340bb87624aec05d80991a02367465e40bb87624aec6628dc71a02130c24680bb14d936761d88099048634043d78cdb0eae130c1eb4d999c9a34ec6b78def1c8a16340958657091a091c2338cfd908a1eda66bc38f07220bcc108872b19fa335c1d9809b1b3236746808e4d1b7e35bc6f7858d0472175412384db0f5e4aec3d686571c8936761d9838f07220bcc108872b197a33146728cc9046a17542c684db048e4aec3d78d3f19b536661d9838f07220bcc108872b1a96347c6938d2f0b1a08d42ea84db048e4aec3d78d431a7f195c3d64d0180b60e3c1c882f31a02356c6b0823902561d540cb876f0101340602d838f07220bcc11a8d010eae1d541ee812d0256342e26092bb1be934063d7947299af34fc7208dc319ae35cc6f983b10472026402d812b1b2a51ca67ecd1719e2341c6808d0b196a33d467e83b1047604ac02d80a110aa36563b187b69b230e441c98d8d8b6a01cc13b4d899b121abc3558e8e9b1338343538e129aaf01040ca949c99f30e441c98411082615bc00f82769983176c92f42b1856236646d994b51aae36b42c68d911b5212743538673113e1ee467c803707ea3302691c01f01a933e642a8d56856336446d482b11a46355c392838f04160e4c02294cd084e10a420d8daf19f236842ed804d0152497c14e850d1b1252ec6c694b10f6a1ff46ce80d5037e36541a9837f0dda36ca6cecd571b2236a4a66841b1b4210a467c84271b5e176c02294b10f6e1ddc93384451b3a03ec08e8cc100b601faa66cd911b5253342538db2a99b355c9c2c0450b324e126c8cd911b59532e0ce80809b4b11143b24d919b2236941588d231aae084438e872b09b2531c6cc84b51b661ac41f786a7091636742618c96a98f1634022848929834f4c1234d919aae16341588d231b224cac6cc8045048e1edc40c94c09b230ac469184b11aae16342b492c11b22366402282470f6e20646ab80450b1a53061e484a11b653646108872b07de136a158cd9105615296280925e85635304a5287b510e2355c02087b70f260574a638db3056252d433a837b1b29531e6ab858d1b595296a398d56a84f06640ad42b1856236526c8c4a51b65362e35384a50ce50ac66d98d571b5a16346c88041048e1ed443887b70f261ebc41f94c1029a0e3c1c1839107260e34a5a82ff05fa0cbc16d94bb1b4a48cc24c8465038e07040e28675247233e41bc8daf181e2f8c14f94271b120ac46c54d919b5a36cc3538d571b5a1634a5282450f6a21c43db877f1a4636441a58db3296a0bd46c68d95071e0e4c1c68c350cde19cc1a983790dd612146c48b511b5e177414f8167261a0a7467c8d99012e02cc01e80c7083e3682a52cd231b2236cca5a82f51b1a36546ab8dad0b1a0e3c1c9838d298e0914a528b8f0f6e1ed41a9877f10e2362433786730bba0a7c1bc8485053a))) (q (q (ReplayFast.packedGroup 6 0x342e1c7839119d304f41794cdf80b632d427183dc997b0b4c1688bec8bdf35ac2f78d7f19be32f46c88d6f1a1633a46b24d0b9b2211741fb4cf98bb6499a65ecd7f10f6206467c8d1f10e636143ab8d911ade16941d7872504160e441c984a111760f241e18cbd000200fc914806708ba0f7467a82771aca13042b88d170d524b046b9851107f6327267cc043079212b46c24cdf9b2235bc2d283af07220e4c2428cdf197a019c22e82771aca33a4439887b0eae20641e48001007e33d468b8d7319f2010c68f4cf987220e4c03382770ae247d411e838f0092059401782f31ac208ec0538d5b0baa1eb43298d8499d3524c3548d8499bf169402d8485075e22ec408875707ba204c43a881b0ef200e4a6e94928bdf36446b78d7f07220e4c34c949508ba0d2c65e826f04e217bc01c8015003e00842b785711ac2337c24283c91b0a205c32988710ce5337e1c78393053a356c11d805b0b4a0ebc66f88110eae0f6c1ee84370982105495d8d731aee175469f4cdf875e22ec4548d85094e12542568d7b1aee347c240816f0a02079c6b9841f19e9336e2569312998b011467c8246996b016c040419580820654a3345f1853e5354683841f1c81117613c9484849311746c882491c4238d46b58e390b4a17c46678037196a091a2f8cd911c421694a4282791ba2381431b86a9048a4ea42df424988ba36442f8865319be09246b78e5129c2364472894e51b42336c2e694d51b7d092666f82491b0201146628ce9290a09e470882470d5233e63d888752925331602285a50ca608ec1d7805b29ae36e43ab87ad07920f1c1ed84a7092a10dc1fe8e831ce2398c2808cf88493337c32982491a1632f42d2823b075e33146b994d51ab61734a6c87a89a171cbc38e872b07260e34a4282790c9235746b286b30c6e1aa46048c6901260b3453d4cdf85b6342a2f8c45d0be235fc6fd80452976353c73645f1875e364466f8d6f1bde394411a8045297639143288495048e1ebc3db87b5103221c445d886d0cea539c2f887ac99bf37fca5d8cdf1b0239c40228d4f892a530266fd4bb0b4a0ebc1c78391072609246bb8651092a337c13b856f0ae20bcc012813d053a347c6ad804304721734697d32f0791337e1d7838f07220e4c02a801f0042019c1798cbd0aee22ec14e88111ab608e49fd45ef871e0e441c9826f04e200846974249808a08d42d283af048e09243db87b1103221d41e483c72926170433385ef0f5911766c88cdf1d1e11740338e3d1caa33b46c28e930072377222ecdff07220e4c13b859f08ba37646b54cb58f6221d42e086371ba111761c78391072609dc2b882f3027a52ec6c88d4f08ba35bc7228cb51a75353e6c08e711a9e32d60228855092e4f4a22ec38f07220e4c13b857105e604f4012859f0ade52ec22e8d771a3e125c02183c9102621d42e086371ab911761d78235008a21543d787b70f624d043ab881910ea53941e483c70b82336c2f78415196a1eb421b845d07ad37fe6c88deb1bde35846ff804510aa16943d888750b8218dc6e64ddda682091a66fc2db19be38d4685cd7f1a1637746724e7d814e0a726eecd7f008a3a2c12387b7103222a420e8e5f29aa0a8a68bc56f0b3e499c21b83da9a1701147458391072647d411e82110416019c13b856f048e1edc40c83c7084e10ac20e8e7d1a2e397c02380a9023a497c01780d50a02079c0a54cdf9a163614a738cdf1bb338e46e886371b6f53441224cdf9b22011466f8ce91ca2521413c8e1110aa1ec443a8cff8d5e524a66fc04529ce539466d94d519be17346db863729a5337ea728cdb1b42192c32b8cb499b70114a738dd8996b01141c8839319fe336c12387b710320f1c1e484270856121466f94db196933fe02294e707220e4c03382770ade091c3db87b1103221d42e086371bba0f1c213842b1bbe529467f4da1808a0ebca73823b1b421eaaa73cd9107220e4c2cf85a504ee019c66954e5883a538e02282470f6e20641e3523b883a48ea685cd911a1553860228d91048e1edc3d88777103221d41e494e10c6e3752a70c391072617042e3859f04ee01542778080998b00e42d2805b083a0f1c408881b10261d5c3bc8cc4a9bf0f74a6ec4e90101536e28080a90902105c010856f04ed536601c85a500b6208c3bb881907ba020427183c8a68300e43db8819115210ac20e934099fb169402d803719f936e601b8db8a683169402d87af0f6e1ec43ab877710ea2284040807f0b82088406f86370c664d02a6bc0370f5e2152a6ac38f072652c62f380b30539376612387b11bb221d4726c6370b81342e71e8e551b0a01146854db99b42206a685c5a500b633f612387af0f6e1ec43ab8777198b21d41ee808109d2170a05dc2b11b220e3c1c88393017615942c285670ad2166c13b8055003e0084033829d05e633141e68cfd1caa3a3c7008d851d26372c1d885a5047600dc2e682470f5e1d5c3d683dd0cae130495d8e7699fb0e3c1c882f307260a7467e8def1ac237ec6dc8dff0762169411a80370b9a091c3d787570f5a0f743288d0a99fb0e3c1c882f304221cac11d865309b64aec67e8e4d2962122c7224e4d8d4e0e3c1c9829d0b4a533c2e18d5b27f621ca67ec6531c9a35fc73680370986122c09a824719fa11929fdc5a507621d5c3d688a10baa173421b84151cc5) (ReplayFast.packedGroup 6 0x192c3288d11289704fc2414d5b9a3233cc021858b09460f2440d87b91ab633daa13c54b0a924f6a9fdc1e90a7d4f6e09f847ca7a70ef494053a986020b8a67dcd0925ae33ea9d3c04519ed4d062a4854d0bb61042997c6d903760dc2989c37b06f22b327a6d3a71e99195632a86c305c94b4e11e827ca55f1d3435c43c387864a4e9f485c0a4ff13c46ce52518b12362a69fc06104ad211604d84231a7d1f8e42287e2a47f071c91951f58d9a1422431c23509321944096886323ea226a90dd21b048d48a62ed8414a3eb1ebc3da883f10e252fa7a7c4f115d53a7e3368e8b8bea16f273ec235113539c62b782729cc7179c20b4e55a752091a728c53d0362151a724c53d0a8e39160d885109c831ed44388d8a87b7169402d83da9bf70c6413a4def8d9e1bfa6eec5a704b137662d285c28fa31f449844d918e3e1c5c37f4d858d2a512a6c0c03d006e3a7a6bdc295036e0daa3d4c13505ca1ea41234d778a024b4a622c04518891ef624288848f531f743d742558f521ebc12385570aa60b8c3de82548f53484c3ee87a89ae7009414e4d65843a4f6a6b0c5991ab701141234d1f9a4e21aa67ac0450b32364412345c9883a172c2fe4251817608dc1c7839304a2093c3d587550b92025c14e4b4781420bf2007c00f05c922162cc8cde8fc302846b58cf51ad235846a18d1f1b0a165432984a10fc2356ca6a8d4f1bb235cc6c085c9083a1bac949867510e222123f0cd850942194c2ca804d1ad21c941c7871d06a61f840028125026a35dc6b28675113a20641e58b4703ce05ac3808c40968f35a41a98725071e1c740b784b11af61c042968b469acb0e3c1c686ed1af6079c2588b4306f630ca3f0c3530ca60b943f187e10fba211490888950cea1bac3768d811af649446b98cc109ea14042338d769a87053417e4be78e7e0e825f1c5eb0545027698b867480bb08dc04e805d0025226619782f88f9b089c7a747698ed2206a3d4c2550ab60b8a050cd431b0a350ca5d8ddd19ea35ac0508d0b1a3e0e3c1c882f3024a35dc24a86510ccf199c33980430f52205c1e447a980861e443b094bd02b5199e0218495262d0286a5d8d77092a19442bb8dd91ab61ea46c086670f9a19d444a883f08ce13d492f8d730142175444c47cda97635dc24a85771bb2356c178857d01760e3c1c98d5d055e35a43768d7b0f9a02846b98cc117c60ddc1bd8be70a6e2ca25f1c38f07260e345f18bed06f214dc59547cd81760abc1d78241046e0e3c1c9838d0f9a2f8c1bc8b2b03ce03340698d1f005e010c0ae80550eaa1e323e6c0bb055e0e5c1bb837b1aca0a2417a87cd1a3e1e4c021815c8fb70e3c1c9838d17d60ddc5f246678f523604a5d800f0cce347c17a8d651ad215dc6ec8d5b1aee125432887db0ce637bc6ae47db913e1f6c44a804d1bb2356c05d8725041622642ea8d730152330428681e701aa03ec6fd8d5c91331f146ec8d5b113202ea3d4c5771bb2356ca5d8d77092a194405d85cd0f52003c6b486eb0cea22543e288999c820a2a3d4c5771bb2356c2e694bb1aee12543288d690dd619d43d48899108a220c2338e4525251ea61d780bb046e1ea42d38d7e9c8b13d420e925f1ae539061578d5c9c37484c12b4ddd9a8637742ca8d6a9bbb36146a1cd430b32165c71e4dd5891a509a6a1cddd1baa350c2518cde9c23006401280d49bff48e4a45824a9a87011412387b7103252ec6a18489079137766ea8d37008252ec71582470f6a21c43d7883f025a38f424c8651297e218a6eacd0b0aee15a417a8dd51a06381402682450f5e1ecc3e287d91bb236ec70b80bb1bba03ec6e88dfb855e0e5c16a4ddd9ba237646dd8e17017608dc38e82af072e0a8c4538ddd1c4a18c466080a90c1a4c0406a4dd5a976375466f4aad86660cdc5564def81760e5c15794c49bbb0abc16b4dd9871e0e4c73e4dd58942122473b4dbf8d5219ca6dcc04527a621526d0c04510aa36463db88191adf128c1e44d4f871e0e4c2ee8e7c9a7f13dc2044d3b848a341e91f85fa99a701fc95b85c0997316942e048bb8f9a1dfca5048a985a20b4c55847ef825a056a351c38f072617ba34dc5770539199e095812d1ac252ec6bb45f180720f2493f807e8bdf0aac15085dd05390e0e0f3816e84931ddc65a40bb81760924158c2b10b1a162c6b542b19c6a16646bf424981760ac42f78249070638d222ec28511650e0e02282470f6e20641e484a11d1d0b862b7860c84930ac405d85ef046a092465c8d3f075e011412387af0f6e1ec43ab87dd0eee206443a845d115222ec24284ad094e12546698d07255e170434d86a30cce1eb430882e100b6537a170c32f056236441c185f11a7636fc17a85d31bde386c38983530fde0b94170812f0629341e6c883910726167c2d282771a76392400a8055004237540b7807f020a079c6834cd39b22334c2d28e4529760be2669cd89255d11762f783910726334c033845d04ee15c468b4cd39b22334c3538cc49a7f09143d888750562364405d8e211a67169490e4d179a2e0bfa676c8750b7d337e02294c0997332e405d8e3c99730ac46c88e55056202ec2f78045048e1edc40c83c909460ac405d85ef198a169402282470f6e20641e487770f5e1d5c66f8ced197211743578d3299db34fc22e8cec9a7f33b41c8839300ce09dc2b88d1785f2)) (q (ReplayFast.packedGroup 6 0x329428b8c7e8d77152c2a685a70b4a368c96b8e428d5b5014220445f8a9615342d385a51b364b5c7114403880e017438d87290d62117c7138e3f0d4e228c6cd86ad0b4e08dc353849d0b120ecc27b8e2d108a100c32586ba914738fc353849d0b120ecc2a585490a9a4b5c71185a50d5a13dc71683bd250221146f684030c9608ec35dc7ad11451ab62a585491be6329222fc7290e361ac4203805d0d5a1a9c64e845e8d5b017435685a70b4a323a356c05d007e162c24d94e11022209c73486bb102621d440d87790eae0ebc394871b0d621cb422f86ad0d3a1abc70a8c93027e21142b88cb3077a15fc1e98d191b6a4c2c1fb804904f24ffc9af4d1989ca4922659ccb3242601746478e57046e1eb42ea85cf0ba21c4c3ea928b07e6015467785c100fe4a8412b4c938a96152425b8e7909ee13946494c9d807e162c2a4855b0b4e16946478d19094e12dca708c9d102e1464a774d19807e509c242931529c1323e2a5854d1b6a4b5c72b445f885200fc2c583af0a96152422f8e690936538440888270d7634641de92811c0608ec3d68c830807152c2a68403191e139ca744d198a9212dc73c84f7193921162a5854928951aee2a585490aba192c422944b1cf1117e01f858b0a92129ca70881710e2117c25b8c9d0a3219da22fc4a70b16152c2a4813f0906192c339440780ba152c2a48e5d1d121624203848508be346471886bb1cd60ef49408df90ca61a9c98c46bb9cba101c02e8e8908be1aec68cc05d1d12162438d872929f639ac35886a719ce152c2a68c6f0986392c96b83f11b56338402c85c310f61ddc273808098df152c2a4854d194a323c1fd8c7e88bf12146738001000a00fc0198e3119c253ec1f88e6b1c96194426193aa880f101c01f80331c620fd467044079d12509c735865100ba162472e809b1a9a34646d98e31092a107c2a585490a9a31c46398c6f0796117c2018407102136ce028930c9a9b509c7358e85084a3a2402e871b0e521ac424586a718ed346611a8d7c99cf152c2a685a70b4a21966d592d71c95101e41383b3080e1d543d6805507aa2192658c58d247921962cf928b1c95118e2a4854d24e90f5e3ab883f08ca118c2ad83fb07ad21462ae840888f713c42a584e7192d01762a585491d2221446e18e37297e1654a798e611d1a106c20f8e7f1a3201746f2853f0a7a06fc0f386dd1a9a010c4328e6f077a4a0423d8dfd0c964c3a432c65129ba48ca02ecdb300ba339c4328dc31c6e01746738039090a2144a5f8e61083e346420d8e7f1d2216546d985490962079c73785430ca21b741e4881710e213c4336405d9b8638dc42894bf1cc2107c68c841b1cfe53cc74685490a9a047422c94c11b8638dca8284851d2216546d98cb10a9615246a684bd25ce010c22d9281079237f4408881b102e1f74438805c9b8721442a4854d2a0e346493a8e61271e3a342108e7f29ee370c1fa8ce6a71f153442885492a0e346493a8e6127ce0fd4673938f1b8639faa83cdb32a0e398421284231d1a39fca818d4d07ea065c6735507a9ea4d04746842d07ea39fc6e18ce68ec313c4647475f8ec21d7a9c7cdb32a0a065c27b8d4d29f639ba6e1cdb3096a21960cb8d4c90a319542788db28cab1c6c2a587291b85017632987950b2a0ebc432812b0cea19cc10c81a50caa0b94171852309fa0de40bb885110ae1fa43fd87a523d201749c755059b661c6c2a587290a921ac427884e7194953f6034928a9bcb12b424a8de51a994c3e2a493e729fa14f429f8e370dba06fc2ca8675261e2192a81c59b2655540620f83caa9ff02dc9fdc205041a15249fd54fd8a96152424284ad093238dc737930d003211f2a7dc4b3284d53e62a585490a9a104c20880250aee120aa76cc6119420b3c60154eb896a14faa50c5490a9a02cc2f384189c9f10ec21c92ec9bcb509c7374db39bca36cc727934129423982a6fc54929d20feca6f54e98a9a53b2a50cde50e361ca42a694ea9c9f52842a494e90dba14f46f28e4f1d1953a6a508de529d23a34a7c94fb1c9f53cc71b84af1cde130c1f78e4ea9f753a4391871b0dfe2bd2a7cd4e9294253de2a4853d0e461c6c37f54f58a9215342098411002e159c1e854f3a97e107473054f18e161542a77c8710cd953a69a08e611bca1c6c394854d29d253ae35894eb07f653b62728af8a9d715246f2871b0e521ac4a6f54e99bca36ce38d87291b65539e30a80df25d953962a5854927a5538621483caa9bf139458554dda61e19d2a6dc205041a1524585851b0a2a2a4457f94d982d607b2a50c71b29421c8c38054c586520cac17582630b05528673f94a10a32145c57a54a19cfe1524586852b15dd383e391871b0e0137966f28e0f0e36152c3948e910d661aac58353ad81ca4eb2938d4a10aa1494e3a2925301ca186c93854c183ce18242a154bf8a92153493a93411a3210ac7465349a6920e82a5ec7412652528644886408ebb1df43ae4de58a9637945515349a69220226f2c72d0e363794324854d0a962bdc2a48b03268252f26f2cde50a961cb410a8b05297e3464a508ce704f20b2455c82cf068e2b7aa5fc54d0a962bdc2a48b0324ea52f657683fb1cc1528605b82150a96081403b8123020a2852a4ac033020a4e9e92180849ab7356c68c858b1a3a12843539495274e4c62a4ac54b0a92) (q (ReplayFast.packedGroup 6 0x323c02085891c82091a231c8730b12117c90e43cba9fa35c445186bb0b1a08d4a728d5b076a53f422f83cb1b82324c67d84631c86175464786510f5a3322649c8a30d76324c6a6858d29ca356c003803d19cd0f2e45186bb0b1a53946ad94fd1b3e019c11e8d41000e220467d8049027a029c01783b71c46011412387b71032354424483ca9aa35284721841b1c96079c6a5c047014e49026a0c8a30d7653946ad8c931a9a01042c68ce7848e1edc3c98cad825a3752451c2db11460be264ec23b2942390c1d982450f5e1eb42e5829f1ca5228ea7e8d71114616341fa8da11c45228e6cf8279000e22044518cfa992753f464e46bb8a9615346c1447ba916091a22fc5a50b4e3544647847b08be368c649447b88f616942d38c8f0d4e1ca438d86b11aa21aec4408aff096a32b235dc47b0b4a169c64786a70e521c6c3588d510d7632b42578afe995b536c67346bb88f616942d38c8f0d4e35442a9855b0ce622743c98d5b192604b46c7447b8e521c6c3588d511a9616942d3859f08f6364c35d814d032e350425e8cc307e232766cf827900ce37ea35dc5a70b4a364c6ad87290e361ac46a8847b191e1a9c3918549000e220467d8c9302d6368c22f84b508c6339c38086bb09ee32745b485331959368e35385530ab6362a6c9c5a50b4e323c3538d510aa6156c2a58549077a4a046a08881192653ec6c5845e9a8316942d38c8f0d4e35442a9855b0ce622543ee8d4b0b3e065c6618d9308be0fc46cf8df11a8204ac9d44d938d4e154c2ad929c9b1f01040ad4d518b4a169c64785a50b4e122c24e84a51ab6339c65988809a9716942d38d8f1ab6352c2458c8e9a97169c2d28d8f1ab635346a58c931102001c67d85530ab615246dc845f08c61aec6478d51112a227c41f87b9048e001423384f719ce079ca754d8f9a96324c44085a70b4a353435785530ab653eca138c8f08be12146c5c0452631352e2d385a51a9a1abc394871b0d72152c2a4854d0332247c6a5812d0256356c9408d839be24b5c6c74d4b8b4a169c6a681990e521c6c35c86af0a962c1c26f85490aa6156c2a68d4b29be1aec93a8cfb191e00eca548d8a9ab7152c2a68da725ae391a6a8c5530ab636fa661c54b0a9a335496b8cc29a9b152c2a68e0925ae364a3d5d4b50f5535163d7888e99f7152c2a68cfa9a8309e49644d3da4261dba649c54b0a9a324a698c779104934ae02c946699e7130c6524c6f9ab63412451c11d25dd22060038cf31a56354402e8c6f1a7234840228d55110215242c6854b11460f2424a8d451a530ef494082fc914715246608d410766163411a88a3102234a43d64c6f800e33cc6958d511aaa22042a48cc11a820174451871b0a961ca49f384850d620fbc35391fd1a7a37d46378d489a53175414f8d289a57001c67985490a9a34c469082351a9a3554440805d114616341d9856310ea34aa20cc5490a9a02a420c4d4d8b9617346a094a11a5134ae4518e4d1a5534c693a8d409103152c2a486510ca621fe6a293d31a611e06353866c8cab1d5c92445ed8452483a2a2c5171959100e2f685bc81934fa41e340c580b249ea003c0072682001ca508009816e0a92003c05d0806031400382350b1a00f40048cb129ee1edc40c8485096a0f247138e3b084a172c04d8cb30a8a121425a8d4c8013032401e805d0b1a32c43db8819001232cc32a8e5b1cd212541e440c980ba1214a81803d0b1a03241e4881b0f7232c2064c03d0b1a117c71f86a71b51001e20180c5019200fc6d58006801332cca818e2d00ba1c6c39486b11c7e1a9c245847b15fd001e02e8cb31b0635e43c08587007e00240038e271ba6117c2e58425294621fc3d686511c7d1e062c38033000235d46af8cbf0b96109431b83f1294635c42d288808193368c6c18403018a540c3c08d6d1b6a03246ba4781880603143c08dab1b6b107c6ba4db1a7d20f226d5d5031ad91e0620180c52a0635b46ba840300ba1e042c4809b1b551e06062840300ba1cb438d87810c92540c7348e3f0136162c20f8dab8c12152429e8543090a06fc1e593eb018d1e0620180c51b46360c7348781083e03223c0d5031c7d032602e858b013615340648459090a03ec9f683ca819301742c5865510361e040644da38bd602dc1554ced99da204a6a6c3b30f5e1edc40c95011c5a38fc22f86510f5915162a487b70f661dfc44180c70bfa06fc2a24d258b4e016412b40c98a92153429f8459037e03ec0644d198a96153402d80591ca64b5c6d84cb38962509a649c5a70b4a31ee6ac92d71ae1195620f83c6818b100c6a0865518f634e402e841f013603143538d54818b34e401f805d0b160f1c409887510361e04451854d0b7a18c422c80fb018931ee05b805d0e361ca46aa93fb0d621a9c637c4af18de130c6a2488190fe22043ab887507ba13942de46559a7a19541f78d388cab100ca7f805d1a82107c01f858b114612141e5881310ea48746aa4403816e081410684031a9235040f586549147152c2a685a70b4a349496b8d3c8cab108c6aa805d0e361ca435886a71926101e28d8b5e8807101c20188a318f6108c32a4c9d8a9647f2649c549190531ee20384031146108ca7d805d0d4e39e427b854b0a92139463d48a380ba39a463f86a7114531fe38d87290d61228ea7d8e5b0a9615241f78e430986) (ReplayFast.packedGroup 6 0x2a22130c26128bd55a62f0829caacf08b40688122a62b07fc98a418581d2061403a5563aac62c3aaaac5652aa9559613f8285067a5532ab1cae5059e2afaab0c2cf1565514ea8d9452aabf08fc152555d980a0b3c6324f779eee16b41fb555b86de0a72aacc5af04fd555e10f93b8aaab159c31744738e421c9c2be866308e600baa96c5732a59553639787210e5a1c64aa655538bbe1052aa8c0a50146085aaa7c52d175d55369638276aa97139457d554985ce4afcaa3c207065155169fc84bca7470ef49d15543804a05baaa0c46b25e954fe9d184d8aa7b01940c5553b8a5a49b2948c2ef252154e62788a0caa6f23fc19a898c8c4f1c9c0c486271b0a0ee4954823d2a6b090419646278c4e18ac39383bd27f24aa411e832caa6715c42bb862ea7c30bbc9f04c7b9c1a31eca4d553188d61362a97c1fd0751210e1038842aa5b15e4317552b87be1352a94c2e706dd506e11e8241064d0d861b083790346506aa93c037248a3832a92c3df2a1d18963148624aa470bbc1b755218e5e1cb440e816eaa3f1c84393846b0cc511be2378508aa3b01340b7551b877a0ee426a53f984820ef4330858286830d049fc825b114954661a383a4aa2f0cfc35955158d8e06a427e551387da0fdaa88c23f047a4a02a87c46b09a954361e98dd4aa17160ca84c46b245d541e07c8216a9b7136ca6d84d4aa0b505c726550189e22f6a9e1ce47278639323d1c7a303a50d7e361835ea9ff13c45db54fd89e22fbaa7bc53926b91d763ae80c6a9e70cbc14254ef85ce48daa75c189065953a63d6876ea5f74bec2a854e184b609f2a2ac73d17ad2f362738bcc9a63016ca4d8d3100fd208e4118d3ea8270e24341941328a9537e17382fc985b0cdc1988c2ca9bb14ec38054db83061202a60c25b297f0cf413e54b389e22a9aa54c2e7257d528e17392bf040e0cb2a50c1771be51d663b88758a61f13c454d52578e8a495c4075243868e4c3a03dd24300f551fe2d28dc6a8ef139c64a52b7a56e32e2a37c81d03154e9e1e6859ca3f300dc9d34f63828a085a7aed1f91ec63d6c20e8f5ca8973c7c78b84251d413b2e7848ecb1e26226c756486d883a21b2a23c1bb03661202a18c0371c1a016c92254279caa32e26d6cdad197150560c4832a9c37386c3d75405868e0a12a01d4b30f654ffe906810a9a7f16ac69f4c93a3b23e4420f91ba8faf1f5c64953fb843a4fb61bd88aaa7d7213c40241f5834a500ca0f41d9909a391a0ebc1d703ea07629f4c7210e321bfa9dcc52f284249ac0ec53ab961e32a62738ca8a73b4e7464f53a9954e13b45e253a388da00ba949d39d161e13b464f508195ca13b462f506fa5264204837841b21154e7e0398272a6e301bc9b847bb8b4e34943dd85c0a6df1cfc111936ea73b13c42758afca7370fcc26d538f80ce01941965381a61609d2411c7c1104649229b8c31d04e94dbe8f4947f07394dae3559090a6333e840cb8ec4a47f111c3b2923ea62b083c09152b7a56e01fa987c23124c94c363168458a5471c6439386b0a53b111c3b24541890a1502949d29320d610848335293883a109c83e5291835e0dba940c0eb058518ee430888d0c754936160862ea48307f41048122a47f18bc9518414a46708b40f45231888e499a90ed293078d486e1168122a41f0b442e04707847a1c1a69dc5931a751ea632b87a88fa300f43e85205a8f24ffa8fed2a928dd47ae16893a2a303089c9b54df98d1a37e26dcc58b1b7145ae28c9446998b162c6624e91843e4932746c22726dd39fe2508dfc9b4308a46d04d598a363562737c03f2a0139a62c593209cc300ec91f45c98b221722693c38b1a4d396e16994309c9b03949dc4e4783524e02720c227273538de114937084c306141304d81808a3602711c68d28ed0d861bc8360939f08749ce43af875e47aa453c239114d203e3a2880e936715249024945939e388c4d983751289388e1bb837b125d273e4ce89cf06f224c2704c01b003a4bd26fec595079137ee28084169bf315fc2be9209005e0f9c26d4df58d2a50526e1c5371b8537ce33e83129be30a3c9974de5814e028c1634dd58aa2505c2214dc388d236da6dfc0250032047c0f280d49b6f06c42864db58e4e1c8433192f483d7081c0ff81ea9b571cbc393854b030e136c6d4c06d042d0986130832a887f037c21f4913867e0d2c13842578b4e095a488c9111226160a6d3c21d044e088c50148798d3221e24f7c4e713dd368e6d18427083a46026d1d16f084245aa312c6250b05368616880dd28564ca26cfc7452461366e06f86150885364e38c87210df9362e3a386b08c87068410486429b0712942518e3e9ab306946abc21f03a9354610e939e9a831d5c3d683fd07b533ee32982e299cf146457a4cc989865242661c041243532769f394f6913708d444d9291114d324e3d8824698f7208c3db43cb8796228e2a5854d18f50f2e1e58cc3006e16341238c8f0b1a117c3d8887524391aee90c8d8e832b16346ab800d0329118e2c68db68833010412343cb879615cc2a5854d191e1624231841925ae0fc46cd86a70942362c6ac44638a96152432886531ab64a0435d44199ae208d46cf8067191e16241e585750ae615c42b7845f08c6228c003888119f6012442284191ab6390c1da87ad0baa3704053802f027a327435d48a39ae2))))) (q (q (q (ReplayFast.packedGroup 6 0x224644893e8a82f114ca964c17a82e4eda59ec335182d2a165428b3ca103420427895a8a6471cbc396922f03124c8a542c33715092dc6a9b8b709ffb3ff424a8fe891232244ac982a10582024c13f55b38e860e82a71c59929c556c619983371589564e44895110c56024c06780cb053e4a0412e959128214f263908719279154deac983372a6d54ce3a1863ea9bb1c8438c94dc91231824a99463d912218f2a99c0932a6556be09e816eab5b272cad5c4f111f956a62758adcab4f1e840e74c97992e139c57f55a391264d4aacbc70d06c5552e27884eb2a95531619e941b29892b36397872d26ea046c566881d05f956461dc83b707ed56160a484bc8f471b0c0d187a2aaff0a3c17792f6aae71b040d2852309f91e8e3d186f6967b2cf41988a90aacb0bcc17e5555851e0a8aaa0c0eb0126559aa9fc33d2a1b024c13d5419858209eaa08c7210e4e00bc5ee82f105fa04fc33153ff905621729e4c5130e014d1ea118542a5870a3ca1a4c1395aa0cc46094c47836a55ca239c0cb019e0edc1e892a926ea0bc42394b71ab22247a5a2cb7106ee0dec5a24b7196e20dd46235243aaaa1c0a513ca2714cd4856295855094d71cbc39685e1053a56140558216949729ac1698a4aa3ab14d437e51a9a71a1fe492a94209ec708a47b14f739ee6475490a842d085246a27b1c0c10a5a4d1a53bc23f0541187653b861d0c8a0aaa6ead3fd10b536760b581f0997b1fcc9e44c698b5a18ba53bd2430e3254648f64a3b94ee28ea605c7210e321c0439393e105de55fc3314c0585e20bf25efc04701a9295e65e8a5718b9288e1118219144529ae52582cd1815295e1668bfe9423295c53782cf147d1c0e2eb860c8c3b1c64a8c8a1114d6188430e87210e322f7c06980cd09e213942758c050c121c0c29d8ab7059a2b72602c2290c1e1c9c63482cd01ba23f45738ad915b62b7c2958c0498d308a4307872711e62b045598ab5157214ac06f8c05a8a60f4cad14bdf8c3a13c45088a6b248608a4310873d016e348cab2807717be482c4308d27287e15425efc229021613c406f80dd1569296e27888c09423187492187271422034c06684f109ca13ac46088bf142a2f7c5094a1194d6188430e873d2486183cab584f109ca13ac5088a07117e280c50a8a1301ca283c2968dd507a6569caa04a439486296a535c7192a3229aa5efd45324120f9ca9f4bdd8bae2b8e305858294ff22243784a7797ba0b4c5ef4a6ba48631a430e4a539ec600ba513cc53059a2fda30ed2430e32546430e8ae31435187638c95190c3a490c53d92c31a4e289c39c862128220894307872714a6034c06684e714ee0b3462c8c5314d6319253bc7390c1e1c9c5fe8bf7180a29ae295950d28a5294e38c9519248629ec6938a270e721884a088225016e348ca0c956500ee29369ff8550944f30341668c6c8c3b490c38c951914f6187c397872d0e4e238452088df0c3a0a1413e804700ce09dc13080cd014a028c11982170312367230ec8df1a4e29fc3108a6b01ca1c64a8c8a590e8a0e2c112861d016e1c843078727065e0cf45268177144e034c066841514ce14ac2a895a310b6219c1e988350ece203472681a1073a29dc1bb85110a1e294c29b836f28a611fa693c60927d1289e51384ed14e2188453588df11c2089439095971a4e4bd4ad3c607274d56961ef8df4983705242404bdd97ba306aaced59d0545551e390872717e30b9caa3836e949731ac1688bf0948b0abc4114a3b948a28ec5254d0fab4a343c19b83351489569652c8a1b066229325eec2d117b9568e39c8dd4ab43007401480d4a587272c166898097bf0b345ef4a3b859e28ea1f5c3eb00e929f65fa82cd18a1290e52182cf14f9349e197833d25c6293453f817706f622ac40587a11a4e35440d28a5327c229da8f6ca7b18d313c44544ae395ca0b3455f4a7b94f62b8c63482cd18112b8e8f692c294f7568453d48a995c622a450682cf140d2b8e5718a19059a2af2ad0d1ed14b1549639395250c4955be15183a9014e07f4ab7559f89ce3012acec0a701a9566e09f84b6804f006c01380d4ab330f8c03a4d23802a348aacbca7f0a5e289aaa0c72709aa546caa0559582c207a2566c1151ec64dd2542ca8906662a12561cacd06662b0aac9d537066623daac8c9cd0662265a921c0932485563e1738d7aab1b0a1c150558b9ec60bf2ac4c2eb05f13d8e397872d02823d8a05ac2950169561e3a1839cab0b02bcab4558393f2272c1678980aab31cfc1ce5243a4861914aac55818a36313a5a0c37716811516a0c8c8b28321512abfc53f09620bf2ab1c13f02dd557639087190a6a1c02aacd2432a67175c22995590c5d52be0bb830ea757558c9d5524388ae1c64a579243195152be22995552a5a54cc39787210e5a1c64393827f047a4b1c2c185e1054a033c0659453241252ba654d55d1952558e27884e5160932a6aae8ca92ac55576aae84f109ca2b7c1678ab8aabb558c273955caafb16b41f6557b859e2fdaabcd2131bb945ae2fa916aaae755cc28855778bea4cd2abacb490bea2d4aab9c50f08e2151aab8c0e900e955be390836f2ad152be039823d0b5a0ee4397872d0e4e114c31792d70bc213641528117023e051c9ba4ac995920ccc5714c2d985a52ba922c037248a090aab6c06f2a9955ae115821f044a) (ReplayFast.packedGroup 6 0x57860b08167260d4cee072933aabbf1a1c3428582abbb18249d94ae38c062b8aaedc34b050957663a7834926394d461139350abaf1a243585351a6a20442aeac2d32b65574e3a386fc810b1a2426d4083810a00040414a2994522dec51a82cd174d295e888849b21e9284652b8a108b6316c43984a29aba60b4c1678a28aba72dd41688a2caba351e4017930700ce0b22ae7cba9146e0b4c5eb42cb847a0b2aae6c22717b90e7e113839e82bf186c9db815f057952b61c5861b295a0af290cd351021d0556020824724320552ae5c20104120344919959502ce039aae4c53b0e09571e39087150c9156fe38a871f0d6155769d693b702bf20ec3e9415982be00140ac5531846a01646cacd9504854ade02d86370b0e4adaa87cb1516460b3c58c550986ee2c5a728ce512466151a0e4c1c9039a3ec2a7bc59b0c19515e05994b128ae00baa6ecb1917560de45c7534385824d0a635c7410e7231aaa50c4ad11094f468788f51083e44126b7c0351add4b2e16893d09d970a5496545e18bc23b2aa0ac5992b7d25860f389609447088451153e18d1a54c29cfc74b2a314df619a94a0a6031b649f052918d1a543a918c61b26f939fe01c8e7e9d931b4c9484e238d9a53da662c6952829320e2da939e959b177c91847c38306388a317c3b90f8511ce1678b76873311cc1cc957e874f320c64343998e421c643808609112211cc56695b701120e9c397872d0e4e0be417f813d2a06046408e812107e60a841cc88b32b7618bca6e930103ba085c0c584d50cc2536a317c72f0e5a1c9ca84955d096213540c58ca9042e0a4414781bc873311cc1f987191d921c843808acd05fe540c30495b70bd60e9c39394152b8e18bc39087190e02144c3079593198a5724a6e929321020e6431f55c98c1e55ac31f93aaab8f1c8438c8701159a0bfca818609074e18bcadd4ec9912211cc0448ec90582047415055bba1b2408486695b989422212641c4f115e1101e2038c82ab271aac35791149a4f12943e84acd9a4e2b324f7d59313de246aac9c4f109ca2442662d0e321b6408c66290dcab2356ec25084a31f7d2b362398acd2aff04741555533aa662c6a61ccc5118720dd45ae553397220dd45ce55118bbe1042926c6a7249950460578367028a06f257dd57f25512b3694f9303065e22443938d8b069e2bec317c7271b1611cc44883f31bea32a4317951101d618ac239808f01122b34a08952185220a8257dc5eb0e4e362c289847307e637d457d93aaa6071c643908700a4b3496498184a309124002a84c0492a4151dea458676a687019c7645317840e143232ac65510212dce5b98b1506ea2dd2313c6271e6149362ca8043095a4c5c33b462f8c5e23c2239c45708e52e560d281a317293a5e07581228b5f16bc1384c6995b2139c6264b0598d22bf426f8b0498d313b4a3b4afb8c1e2beca6e956b0c7f1d049a1863e8c5f13c44b4447388e60aac31785d70e421c6417f87012a063a5c6345071954e406654d82cf15293a5e31782f92b6e22442398727262a175c305862b27f21364605cbcd155213945514bcd89e22f3242cc8592b651d6e17392f68c771d0431d85508c5f11cc15587271b16175c23982a108a63b2c53b93150c164a7c44890190c5e41c4605872709b632a2317d29f08e60a842eb84531d96406453b860b112241c4605862f0b3e1c8438c929f08e64064380851305ea3a5c98a832f112203ec39384db24021d6c75c8edd1dc2224e3538dc68eb7564c922807f205e40cc449875aa0e30d3c175959125514066239931511221c9cadc4ecb8b5e4932760ca9d173a0cc45c24ead9b3e2e72605c5ad089618ba5eec85926a52bee6cf9080912713c46cf8a9a90b3224ca994627a0aa107c82c43a784620e9a239c45727d211cc30580d111221c8438c872705fe1c04a8186b50c4e2f722c0cb7917420b3c5e244738bae114c14f8473250218bc38c885917b911ce39781170e5a047c44885af26e2085c2eb84530c5e0ab411e9231053e182c06880cb019e4a7c36e80fb0e421c64393870108e61a6419f85810ed609d42c180550042192c60581bd0a6a14149f3816f09ba2bec7568ec1110a3b2a57dd2452b8e406401c92b520f2421c7d184c3032e2bea80cd0712a124062ae3d2592606122484344738bae114c2d7862f047a0344313847304ce0d3a7bbcf77069d57162ca9090a0334064453906697632ec42738a9c92b323b42738958ab872a745db833717395706096849725d1505e17f95af05f12f7639087190dfe0a7c94094170bae1c0494f889118d2540c17f82fd069e09045ee4c6987ee114c6344bdd85d60ba45ee93750b5a0612a84c67110e21f2a991c2ff1eef0c6417e407b806e01ea313c5af2b224c2c7bb8117023e09d476493230c4e542429f55bf8b22162c84752a58b1a164c2cc91ba9d9316bc1394ec19d823a8c764804325693c662d38dc69e2700e495a4f0ba54a165c2cc90f49d5f182c9f44ead9e163ab475784951d6d3c2e78584ad092e3c62785cf1309323c2aadec6530ce956ee87a84a51f65258602684b12ac525563288674929325844a482cf12a956e6196834ea4e31d049384ac786662b1aadbc7190e4e1ad2adac59324f5294e1208a52ab53010c25692b4ab27016c02c909c9837198460d553780823ab2a96c593048d)) (q (ReplayFast.packedGroup 6 0x1bfa37ac52d15e51a063408e3516251a063118b0f0e321a0450d82d315ca546455446819552188c5878e2f152238e4940942110ce203442e888924d2216c297821f0e82183c156891d04b62b2c33f8ad5272a2b941bd88ab1c0a0a8233fc7f30a5e1b0c0d1938d06f25204a3a86f51d2219fc34087ce9c730a1c14791a915a938be3118b0f0e421c6498892c315ca2b5411582d31c5e0ddc3618a1b266a03449e34e358c462c3c1cc8e3194360b4c572939f155138be3118b0f05a6286c5548e2b11222c4a715c52b15e5389695883471551388625f8dfb0979385e328812d294d381657280b701a22a146accd511ab22b546f88b0a9bd722cc1978de181260a126e8c2ab016e35426ddcc2d161d044e02495f6821b04340fb81129afb0e240bb87a49ad7127c24e8fbe9a93081c1b74d3f81be51f269dc51707f6341a69bc68f05d60cb2683c55127ba13fa681c41d2455333e1a48ad096571d3c1a683a49217242c57f8b298e9e0d241d2490b92162a82568c75107492436369952292170d1c5948a1316562a3439e95f5160214bca8c875115fa4ca442e888912162b441bc91a928ea0a1c5f1490b9652284c486890b272a1e1455b4b2984622ca2621c23118852dce02c8b318b1617c231ec63d26512cae1178b2987460d1c55047f78fee0c52483c9bd137200ba3eec907120600ba171c13505c51f6e2c682448caf176c20b45fda8de085a239cb9d08e62ed21cbcc1b05f10b96158955e85bb16642c6914e85ab162cae242cb807a091ca4f80c2856315ec2b6860c851315e42b5860c84af08fc1654255a45e1daa129cdf519063312128c68b0651073697a8648801f003c1518d6b1ba207346818393071e52c4712800f1c7210942e582430c6e38d2121c5931a0e4c220e6c00f1c720e4c1c794b11c4a172c1d980b70142385c6b58b471bd6164c12287af0f721f740e68243084238bc0f38d4b199e00dc4b08e2b0cae0942121cdd1001e38e42c982450f66220c1c7838d1a7617f416786dd0dde38bc0f39575046f0de461841cd9ad6385c0078e390b2609143d9888307260e3ca588e250b9607343ed85fc839b02ec70b80b7001e38e45a38393071e52c4712824d071a108471781e716e6352c13f400f9c2e37441c78393001e35242ee829f053a340c1298d6b007a352412187af0f6e1ec43dc87930efe21d412a8deb046e095c0df81cd1c5e1f741c9838f296238941d99543096238f471585970ca6094609a825105c5095e6b5803d07260e3c6a494b11c4a026c05d80c305a238d415885a70b8108de1c9838f1a9252c4712809b076602ec11b820307220e3469b92e5038e04ac0618755059a093c59b4255871e0e44a5c82f51c5638f47308d3684a737440078d49053e340c17f8d6b007a38141298deb05b60be2129c38f072252e46858e2b1c7a192c24595fa801f374405d8d6b1c2e09341c78393071a003c6dd94b10bba0a7c712829d1a060ecc04d825504a638141cb827d16e9095601e838f04060e4c1c68d3725ca071c1218b2b16520ddc1448b3505a6182459842539a0600f405d82f51bd6095c12182550f5e0034909825284af340c01e82430f5e484c3ee82d504ae194c71e42d5817600f412187af242634fc71082dd2a620fcc66742898f661f643db877f05aa0dd4061425781760b9400682571c69003e6b58287054202dc0508deb06a638f42cb8653048a1ebc3e287dd001e0a226a4c0bb055e36ea670cae30dfd072e2e685fc8393072479281cb1e8d2d5e5ab852f18f10ebe1d78d7c90cb041495b43af80ba35241d78e310a9a0fd422c8ce101f62194a934d499a92163402e4d498c6201741d78e3108be1704439887d0eae1ee41238e0d000201046708d4907e253ec7258e6b09860f721d7cde10c620ebc670859900ba117c72ed4d11c1937861d78ce110ca1664022854d248e11621d7c599008a0ebc02e845f048e1ec443a85c10c62344e2a6811d08b10ebe6f08ce1075e0fd471843af9a2600f42cc82470f6e20647428e6f075e3972742c4a11d110ebe1d793411d09378674485971a26219401e82470f6e1ddc03f81051bc121962a5854d00b2016c432561f80ba5876261949a88f7165c23d8954ac37166ca5b5619809e0352b0bc1b50295533e2c694ce9c37386c12356158ea21922b09c68909a9583611680d103dd06e60dc960cabf3011cafc4d6581823592206c6d50b061034287561183761b641b752ad8d124ab2b07c05107a158360da802e881f11a4948944109ae1c7c34882072412160c2078510ac171b34288537b83764dea36ac6d10daa160aabdd57b190d58262cb84910dda2552b03ce1307b158160588416ac07006c015816eaa87005caa15601809e02a406a55ff8bb2176c28455fd8ce6212c44b55fb8d563fe2afcc0a9005d57de09f802e813f1f1404f828d034e1d52171c65705c557d63a583a4abe7172c20455f1806e0354923c0fb248d52d6a5a8824abdf14bc1bd8e36abdb1bac2c785f882bf03940af52578456495aaf5c6790e4e0c5412682c8a6ef18049bb4e638166398a8f8d1f104ed57a634884daa91f09d418f87309ff3165ca474feda00a3fb420d8ff8abcf03cc13a55e58cba196439855e38d1a1cc432e84dc99f703bc16342d799621ecc3ec82d68faf1f5c16b47e38ca604d467d87e308c9) (q (ReplayFast.packedGroup 6 0x1094890842d020a525403f81970336002c02d80c3223e369489190b30c6e17347c283610bf1208602c94ca880710ac07e83f3223e448c2d28821080621f2410c5870b8218dc86047a7837e0b2a2b1c7b901fa10ac8918cb1206d095612a92d688071ee420140b9891a02e2201d309206d0ed63b282a48493105c0ab8e7082fb00cc43241579cc64cf420940ad815a112420940fd849210941fa80fd22623b9c899903b02071a9ca6740fd87ea09240ab83b51f8e3a9c07e8fc32c3a52d47cb40fd8492016c0198157085a3f1469683b108b614047318f971f5608d404c85cd2862535ca5a8755020603f404f949b02fa04de09b87a6876b0fd412483d3084a10b402883b5227a3bac89d858f002244d4259813f07a215a463d43b584924cac25a85850ace15a46bb83b5226e4104412913f007a016c261848b0ca235143ab883f07b2118421b84f508210ed61fa8249076a00448218eef296a5872008c4c30b4a0ec4353848b0ca22104008800d07ba20843ab922110e221cc2b184030cd90ed681e8ee9299e1a9c89c424982ae109421683b50b0e0fd41f78ee51f8244ac893932b096a15a489790390d4e38343da87b110e221d42e385f52446122c6bb912882af055c12483b587de44b2124c42d0492055c1da84850076161c1fa83ef1dca2c3c89747958ca23fe21dac3b5095e38121dac3ef2251055e124848500760ed425787951a4e355c1fa81571dd1355e09688418ca216942c784c30d4e1194420883f10ea225474f4d27a26e02e4412c3f51dd91e5612483b5095e121489c80b90ac30fd477743b5885a44f42168d57085a0924242805b207e065c2c78d2682af219486240b9832e04b41da803b00b6130c6ac85610ab60f7441287950ef2004c0ab80b900f935660cb812d0076016c26184651c4a211a6abc3f51dd5349e73e807b0f6e03043c98158961f1a9c0cb8e16849310942168b0f1ab20064092802507a2159c12481971aae349c8998dfb2279355e81f8dfb207509266ac8b0f07de049401d81971aae12341244d579aae1f448204d599c62356458783ef1aae44dc8208197025a1f426abc03b032e355c81c903d00b6130ca4d812d104a38963ca877902ae030403e4d599c4a35645878425257632f42608e2a9c4b3564587842d1c6a44d495d84c11c4938d671284c31c0b0fbc8954c7ba576130463d8cbd1c0a40fa63dcc7b207538c66ac8b0f007610942168197091a092495d84c11c4a32f4715d03b07de44c463dcc7b224d389681f83ef2276381663d912a849340f41f791372252383412487b69ab32c3c212842d0aee15a41e880171ab2129424683ef2266105c702913b0a0244da702c577082a105c21b8e050a0244f2702d03d225237aea5a83da9ab315a41e880170aee192c5878425085a35641f7913b226244b46fd8415082e016c89b843709ea04b4261960708cd356658781970ad20f4400b85770c9610942168d57207e40ec20b83ef09ea40e46ac8dfb2079356609684671c2658726abc587007638343db91f90f261ddc0608081001a055a587cb0f07ea0fbc7768ee50b4a3aec2c98eef26121a9c3da87b110e221d47458676961f0fd45874cbd8a021202587c4a51ddd2c2e2948d9e95ab14cc4588a910bd61e7465e82a295970cc416788589523068c1bc81d483eb148c0fa44fd843e146c94d93dd09f9203e51c82d317551a061578d24842b1a044078215253e2aa49b48acb25ba2a42565c215101e4a7c5728af30d0203ac1648aa904b637ac92b852d15235504548480f901e2c3c71882149237152c9dd480f842a190e3a485f78c124c7a10acb131aae2b943218215152214bc1bd942110ba49a496f8d58842b355c5728aa904562c4c340891f037e085410082c926ce097456a86c306ee2c2c15581e503c2034c57992050a56049499a905d1fbe17dc0aa42159aae2b945548b13123e246c5658209042a57840f442158c86286c06b8d5715ca2aa41698b0f04562c4c39c80b715e614ac2a88a4d10ce01dc406821504121a0448f891b04fe0a1412f82bf065e0a8c40793770c8e0ddc9da8ad4959708ac39c86810726247c48d82c9058e4d9c126825b04ba0a4456a8acb0d860ddc58582ab01a62bcc93992050a562c1c0b0855124ae05fc341885f065e1fa4a2782f6961717ac579852b2669190e7028a91162638ac6ab8ae51c4a08ac39c855110b61fcc116868101d60b1c1438393123e246c9b4829101a2559c56a86c306c6190c0d48b0b0a9256549f292329c4b1a041bb936915a93816589868101d638e41634d5796261ce49ca8ad51c0a216c42e87f324d222247128a910a5e0de40d1938d28ea355c717c287001317ac0044e059c0a38945484e05a8422c4a57dc65f05e524762b4860c8deb3abc57d46818dea2c4c71586810c462c3c3a087190c1e247431f85510bd62184433920b101a38bc7028ae49c5f1bd458986810c462c3c3909353139e0ddc54892c315a9381637a8b130d0218b457c871926224a645488a1b1c7200249ea491d843e08ac548931115c91bd63408623161e183c9e486f50bd618fc114822b14364a7c57246f58dea2a449e48623161e18b457c87410e32183c9318b0b15e61f3c9e58ad48f9f0fec36381a91c8e341c42981f71072110237ac21f0d02188c58787210e32183c37a863f0bd6) (ReplayFast.packedGroup 6 0x19e443443438a2624dc462834311ba1d449ca88cf11b64c7c10f85eb0c1251244724343926e231410f926311aa144c30a87410aa249544e188e10e9e0ee41de9395119e0e1c46d886b0cf20d0c1d488cb03fe1a0c26e88d893871d042898937118a087c93188d50aa2495430a83b9077a4e54467838711b621ac33e867b1196361446c48db87760ef435e86c30d8e239446d874b2a5e14424d1c1fd24c924deaec8a5b11c10f0605f89370781263639e874113f524de9d89282878302fc014801d01aa0f023ebc3b7077a12da21cc4e711d10f06155843924c60f043eb48bd87760ef48fa47d785121d443119395072615f401185790ae64ebc56881fd04020814a06901d0db6523a30cc6c306f2447a21cc439272a0edc1dd86191ee60a9c4ed893726a6268a30cc28909f31d44a8c4439a4c60aac1e0c60908b10b5e3a5952f257d07667c78f1d020a444205fc0bf0c464a0a05fc8d324c626fc4de83b707720eec1de822905ae144c05f89c526f6267c0ec83c113a21ce4361855110ba49a444484f9087218644e68669126614dc4e0866b0de210748d0466981822a4230cd28324c626fc16b851311a608a41e089d10e72154442d80bf138a037c30c898d254a0ef41dd937b133e0e1c0bf876709be068c4e0853712651866345866889f30b5c28988d304520f044e887390aa2216c1de83bb017e27149bd899f2506520433c84f9139a18644e18683131a19a63a695168c3319e4a8d44f987720ef433e867b131a36144e143c1877a0eec05f89c526f6267c2a482d70a26234c4de928307261d244d986cd0a6a24cc39889c10182068c1e089cd0e7a49b40a988fe87831a2426f89c283b302fc4e282d70a26234c1149263137e26f406f8029003a0eec1de87d703b210c41e0873909f10f064699263137e26f416b851301be08a43eb81d9086617ac21880bf138a4a0c014801d07760ef42a8885d24d20f0427cc9d1136614d406a89c109123e021e0c3bd07764dec4cf8513152224cc7228715263d076693189bf11a6037c4de822905ae144c3eb80bf138a4a0c45e83bb077a03044998e230a6e39144e889c10d7a1c5439c855110b6217441a8889087e11042d4861903b217ac98f41d98c620eb41dd83bd085e1bc41e084950cd619a43d688730b7a473a05fc2d70a26234c1149263137e26f494180df117a0eb427a83fb03b217ac3eb8433085e02fc30489d10a7a1ce4a2d86c1090a216c42e8835109a222421f844109f21bc42d486190ca2165469747d790521f1c41a886129e211020ecc9bd05ae144c4698229250607647c185510fae216a7c1c733263d1f5e93189bf109a391c4cf828f054d07664698229137a4a0c014801d03b2035216bd263137e26f494182ad00520edc00e83bb05ae035491189c50a2e0fec88187d72349076698f851724c626fc39987150aa24b0c42d81d9133d1f5e31891d320fa162c02287d685af498c4df8631055a0edc1dd8f4d276a271428b83fb1f06474c16b907ca76b0eec1de937b24465034284899f12660824366933f13a24d4e14391a8a68f488c4e252df85ce0be296ed263137e0ef44d993cb138a267c28b87cea56f135c4e152a5a456270a943c37928e94a0e22c92638c5a498a939c99f0d824dec4e2526387720eec07b844ea48f081c0ff81eca46315f401682ff05fa0cfc179522b8d12546a310c3b907761884227522383625032910c2cf269547be27884e723de27a434489e4a3df139ca8d89e4a29703dc8f7497f92fe4c42128c2e704a10d0e1a183a487570d0c345832903fe0eaa89cc1ab02c207b289bc5f50c7d44d619d8ad0a2630cfca774f479e8e2ed2896c6fb0df21cc2895d3470a8d44a6af28480a07340e4517512785ce0cb205ac1b7016944861bb9474a23f14bc10f93349edf3dbc79b803f20cd3dbe01e80451edd431628186daa16714ac2928bc896eb2dd49188b9ea07f1594306503d8bae1764398503b87be302a81ccb9d059a2dda81bc5271771251e4a988c7059a251a7e3d5512a0d3f162788fc3952a0b445024fc189e22aaa7d5ce0507513e5e0ff820f28b90b862b282e09e8f2e741698a2e9ddb2ea45cc837717b53bae14782a09dd34aa42c185dd058d3abe2758eae9dcf0cfc35b4ee58e2a198a771c68b28c53aee2eb85dd269d3abe55084f1178d3a46a0495531d213a9e25190089d3f058417e4e918eca0b1264ac4e919293a2e5028a9b05a62a9a443c46d0306221a744d2a5282a4a0a742c4f117ad39c6a0487649cdf0b4c5d04e6b964a39862788a809c972df41688a369c7b53fc54e4e398306136271ad14b0916454a718cfef093a3fa253eca7d14c938ae28084bc988f311c2a14cdb8b2a336a07ec57701f938961dc83e52a15385e2728c4c9c0b08041644d8f85d248da23bc3b907ca060c26c84770b0535de2788a9c9ab3413c35390529aaf058406a4d45819a550a696c6230c392b76155815d814e0a8a094c1c102520572485c90b15b9063630482a2824f06340938d8e9a4f12244424c7b8c4255f2587c6890d7122ee07582c8910f1a2426c48658d8213f60d284fc9083087c28d8550904b1d2498f47c98f9205623bfc69529d5158e2808c1a880722ec7c240fd85264a1a005c563110e03f4215903721824c243db877f0eee1ebc3e2859301fa10ac2018ee30066)))) (q (q (ReplayFast.packedGroup 6 0x83c1dd951b0e4e113c103871f0a2205c433c922b1b0a130401680230052007448a88f7123e242447487dd043e069439e83fb0aa234ec42f885b0e1e1fa441a83171c9a208c21e48b987760ef497f87fb13524dec4f547fb843a06940e94795807a1e523e7d19907720ef444290748e131a2c19344dd835e0daa1a0d26516e10c961cc934e85131d3c1d241d185ce0c9c192871f1a910236046802d004600a400e8453120e0d044e281d113a20a2410388bd0a6a27041dc83bd09be4ada1a0c9bf011a07444e880bf12e60ee41de851707f639349e18837106a267c427885b04ea24cc9df81af050e5834aae80d10a76270422b89490126137c98a92b684eb49843848840811b07444e88341117a271404680b7017e09d44e4897311a600b40118029003a368428b89068683023405b82751392234c05f89730a263682046c2751392234c05f89730682144c6d088d303a227441de808d138a26cc26e408d91a61f3c27a80bf12e609d44e488d30a264ca442d926f25420a1c0e889d1137a14fc04693bf133d1f3e0e889d10a7613764de80c112650d0613a89c903a227441db83bd117a0d044e285eb09ba145425b89c084eb00b40118029003a241c13a88b885130eec1de960a84eb0a24289827503a227443a480bf12e618243e789c5278637bc4cf47cf83a2274430480bf005215e41dd83bd0ff50a2613a81d113a218241a0427583a22744014801d01aa182413a95c9138109d613a84eb139909d60e889d10c124fa4aee41d184ea074449985130a324d1a13ac2750bd61ce40e88933017e25cc14487cf04ea17ac36e80bf005215e41dd83bd0a7a4dec14e82a28ff74dec9b047cf84ea074449980bf12e61fec29b89bd138a17d44e488d511a611544df95050f9d235613a81d112661fec4de85f5139214dc4e28739017e25cc11488db0aa11fee13a85eb0e72074449980bf12e60a269118341138a02dc3fd88d3045236842a889c910b620d446a89bc84eb26f414489c903a224cc05f897304ea488c4e287cf11b7216c41a88d59c9a22e622889be84eb1b7413a84f50a7a074449988af82d64b9a3e7c52b0e721f3c2a84275937a14ac39c81d1126609d41dd83bd138a4dec29b89c1115e154442e88890de219ac4e688b903ce48c245cc0bf005217ba457c28913921f3e114845711a50a2636e863105120aac3e7851309ba1fee0e880d112651f3e31881d112661b7491189c50a32137414480d10681137605f89730c2e18c446988c9068708a431f427587760ef4361927283a31b740e8828908a20d0a0e8c2750686074422a89c88687087c39c89bd0a6602fc4b983bb077a26fc2a8885b10ba20d493488891c9a4edc4e2937b133e2a44212928684eb087c39c89bd0a6606fc36e8029076e00741dd83bd11a603547b985510a8621749bd92690cd2267a0e8c9bd017e25cc965845311a502fe05f84dd03a22d9c49989d1068627243e78275133e1b0c4de85f5223d09d63e781d1017e13745b389d10686272493189bf126600b40118029003a0eec1de937b04ea27123e7c343017e13740e88b6713a224cc2b58379133e4da4381955484eb22bc48341d1817e2d9c3e789c5117a1b341dd83bd0a2207f429a81d109ba02fc075802d004615cc00e839905924d3c14f8e97012609d40b793228f9f07443e7860913911f3e93189bf137a1374499851b017e18543a087cf0ff6267a0e8c02d004600a400e890724c626fc26e89330a5a02fc3fd899f0346087c22b89c90c2a1d0494d885d24d21f3c4e288bd0a6a270410f82ab016e074447f47fb87324da226ec0bf01d6498c1dd8b67137e03449c9899f09ba388c4e287fb068226f42898e47109a216c22b89c911fe089494d47fba4c602fc5b389bf09ba18244e48615137a1d0496e44dd86860a2405f8b6709ba27144e8834313921cdc93189bf0c2a03ac9c9899f01a20d0428987cf1379137605f8b67068608b406880eb07260edc2b983bb077a152472281b1042e1c844de954105120b249b892a711723d721a1c457017d0d061db83bb1ee626f205fc0bf06860d043fd84dd124e13c4595894289bb576418080230ae60ee41de92b126220d1c38b82751f2e13744ad84e512d11fee47492b1068e23c21a0c343017e1fec1a0833b2562249a467d20b10c215423fdc92d25620d1c4a645f7863e09d21e0c22f16d90d0e05f83c10686144c2fb87fb119e0ee41de88d51336361427389f291ab23541bc86c30436447ca1082a7a35217ac42e828724d20a9c05b8a9091ab4e544c4834112a1233e3fd93950686086c2899263004615cc1dd83bd06020e240bb88cf11aa269406f942110b61d9c0d081a51356144438a87212a320ea413a8e0491ab144c93188d509e2139c4ef922b13b923560d181770712086c06f876703f61e743fc8a91271a02dcac648cf8436278c4da80df034635f4433932909e227f46678a008ff70d0c93187fb01be24223fdd3950686086c28987fb124623dc47d86c306f2068c89a833b074a246438b8dd526511fee9ca87fb034623ea3fdc7fb10ce508449147fb87120c049ca821b0afa008c2b585790ae60ee41de87fb0f4a05c40bf88cf04ea248c47d8911271a137414387270589233e2be856b0af215cc1dc83bd1222137438b95189197483499445f7817e1d2c2fb9282918b) (ReplayFast.packedGroup 6 0x4ee2011ce35094212248ae40138026137c0e980ed0ad615e4011860d005a101421c402d83a6004c076856b0af2008c30684e709ca137c2608513078a14d401688c10182070a016c45312120c4c48a40238026139c27284df03a604dc16d8513076e0ee41fb845108ae01dc1d6821f004627a44ef88e101be0304526802d0e720fec500853513ed008e1dc83b707ee01dc01185731182102405f808d07564b4413b834d04f91026060821f0e8a293406f80dd09e90eb600984e7075a23a2202c53b08cd0eb600988af07890c5e3a182cf0c81074e263801281db0edc1dc83bd01da074c18b8425075a3dc2076c3b9077a03b421d841f1f12130c7bf43ad89863db218bc3b707720eec1de831683a710ac20e802c81db0edc1dc83bd2362130c8cf40e38b1a1ea2016c3b907760ef47bd84c31f01004e076922b002600b40118029003a038c3ee41358c2a18ea071c4f113b103869158404802704dc07681d3037e0ee4a8d872707760ef426b820f089e081c38f851110460e240b8922b0a260eb41db853f090a102410c84f113ee277c1fd8f6f0026214c426883910b64edc2a889830e8a02fa009c1a50476498427d870f026a5244356884701c2038c009440984760eb41db83bb123e2454484873d043e06941fd88411ede216c426876709f6038407181350ebe52420e9d22b03a6101627684eb123d074e1dc951b0e4e0eec1de84d7041e113c103871f0a22208c1c481710cf248ac28981d311d2243c48f891512121cf429d83fb12461b04a3587ed10d6186c47a80bf066657aa0e9c2db09e20ee4a8d872707760ef426b820f089e081c38f85112456144c4a189f713be234c42d884d1c8e0dbc4d840ed83a609d4457893b026e144c1dc83bb0d32102404684c513e614d44f589d306261d144ee840511b203b41cc844e898b0b6c1bd83b7077a12f417c814d065e22e49eb93fa881322bc49d8699072a13144f9958d08111316289853513d60c4c42744098dba24ec1dd83bd235226a49bd854284eb15f42b585790ae6102209bc275026e1314265893a881310244f844cb915e074a263c02d004600a400e84e70fb9131626f84e7121e04dc457843888cf139c487443d8c2e18fa21dc3b907760ef48e884c3238504de09b84e5026e09d42be856b0af215cc204c4f11221101629a89eb034a144c06087cf24d904de13a813707ab074c1e2c4df06c347bc48741d38afa15ac2bc857313ca13b4488413784ea144c1dd83bd087a04dc4f5821f26f614d44d489f30f9e0d8209bc43d090a04dc0e1c3b7077a070c2618f39110a3dc20e1c3b707723db44428f34826f12141db83b907760ef40e981370386221418bd1a30986465a0e1c3b907760ef483984c320f504de09b84c3090a0edc1dc81c320ca1e548d041c381360ee401f841f078a204441384090aaa157495a8cdf20f104de24283b707720ef409b9075110a466209bc09b038e070c10f83bd0992132c09b8739062e00fc20f8885078a421c40892b5104e214218bc09b076e0ef48348e29236600f4371888f1ff21ebc2ae88271c9e102a09bc3b7077a04dc83491b3007a165ca3b888e826f026c1d683bd007e107c1e28811102e209c4388409080a15542ae855f07aa10ec33687551cea04da0e9c21f090a144c1dc83bd062e026c263803f083e0f144088817104e20fc43884092be615542ae85cf0ba2074c99a866d2315074e10f84850a26130c26284671c3204b409981d30f3a21a48be87390cd9131e1db83b9077a45b42619168887b10f413a8513043e235426389f113ba498c4bc862106f60dd44f989a90e8e1b3c97186ff13da17ac464c617059e18fa310d26312f2188446c8455244227b2310d26312f20b349a544c784ea10f446a84e711b6131c27ac90924c623d2263c4e70a260ab426388dd09ea242431080ed118118861ca83b907761884227872728c60cbc6cf8453119123763a2821f034a144c97d87cf829a4b9a263c0dd0e8a0e1410f81a5090a131c3b3885b1081131e1db83b9077a131c26587ce91b71d1410f851313be114c93188e11306276406093de91ab144c05f884f09ce00b40118029003a23d44848453118211443ee88371231213e05f897913ba114c46c845113a627b441bc0c11b4120064f693cd11b113d61bd8922887b13d40df82750a260c4c2a1431787720eec1de9177098645fa189c1a5043e0c4c2be802d004615ac01485790ae6007448887dd07f60c5c47a80bf0e8a1544683885b0e1e20d4426843d098613ea18bc3fb0716393430d80e5106e1ab442784c709f50c4e10f81a5076e0ef427389f113a612f40a68313017e02344bc83491c9a0394771883d1afa2642189c3fb043e06943a2855124da216c3cf80c1106a26a446c93b707324da44bc42758a260ee41dd83bd1b0a546c26b922b0cf21c5c38f872702e2081c0ff820f0a22113c1a0882306261fb418b89f713be20044a189d907f609d2400d22b07720ef426b820f0776546c393844f13be081c38f851113ee19e40b8882306261fb441d88010a2627647268e4713064b0c4d848d389da08948f7853b28b6280218bc3b9077a135c0ff820709e213ac4878317287a23a218bc513037e0c5a45ec3fb2555208e1dc83bd2456361447b84f1132d0d06197834084eb49544008274862f13c41dc83bd09ae)) (q (ReplayFast.packedGroup 6 0x241c5823f06b20c240c6830c88ab08ac114821f126215e4461430d8e8a1cf43a089c70ebe27e20fac9310a5a26e20ebc63b001100b6004802d253e10e2016c1f512a6002411f82a30c1229dc05b81f5005a075c1ba892483eb10e411e8a77023a09fa0ebc00904ae15b411f801b215e0b3c49f89d5285e14b44fa90b70a6a42e44f383d1094242d2016c241047e002497b892f048208fc00492f7133a009e10f8241047e002497b8257054617ac30489a1135a14b44644009861a07d4969832f047e0a8c53b800904ae0e2c120833d0696075c22a873b06f620bc233894511ce2504495836d06d605dc33e86bd034200b4013893888cf29dc11f82a308aa0ddc26e851c88ab02dc12b8999124227fc11181770e7e19f422a80d111c60b341d0880b0f0e390222ac00904ae0e2c120823f128a0db41b586bd034200b44f08027804e115415841d78eb208fc15185eb14ee1cec0eb882f1156201437088890de6119c37b46e1848208fc35e86c306da147647c84f1135d119e53b81d7105e22ac40187f304ae0e2c12086e105fa119c28f851d10461fec0d487cd06c6239c4a0892b02ee4dbc15a87669047137449a446794ee075c417882308ce137449e482f844e088c45f80d111cd208e12082fd03ae1fec411892b132a19ac3e6482384820bf44118941093a1f32411c8ab100e1e6412082fd029a08f433587cd11ce05dc0cf807704fd1f3653b80b704ae03440b588d701ba0b343e647fb925e23e44d7816b09de269a0ebc23f14ee02dc120821d27f6202c3d081d70a660bf40a681cf0342068c1b589a083af09046a181d6861b07d4186867986964b4a1cfc257048208f411f90b1217e0abc851430d8012272c00495aa83eb00244a981f50012095c1c582ad048208f411f896b129e1fec39d8823128e231c84c90af217e0374113839f056e0d64405880303f652040b8830d0cf20cb44a5482394ee02dc39d80d112ae249410e8ad4902f08ac11288fc9003108478647fb92d60ddc4a747dd845250ac2a847d78e12261a0fac96b048208fc1b581af001207d44a9837b124907d60048241047e0dac0d7846712a62574492873b043a07d2004c57900111f3e2f591ea8013002412082f880130d1c004479583fe4992298c22f278900262988257047e231c4af896b05a208a430b87951b42002431f47958a56255a298c751262210e212bc531047a08fc94082568ebf09041a482f88eb3248427889fe8e1315fc120856d0af608f42ba877f0e120cfc4f74709848208f43bf857f0ada15ec2ba870913dd095e29882570eb21162185c34b2b590c261ad830906164bb23acc23d047e4a3a310c8d1119a0dd446145d1845618fa1cfc377073d095e07b862d04ad14c62e88971047e1884494821d0a62261439d837b054207d405b897b12ea119c56a896e8a6318ec29841f5847e0a8c15085eb016e07d2298c5311252188612082fd11e605ac27689768a6314c42b9896f0ba225c44be8743048208740d1837505fa0be40a6832f073a202c3d087588a6326142e889710a6224a41bd821d048218849f6880b0f420bf40a6875f12de119c4bd85230ff51d7e2e8897106f608740d18759839e02dc53b46218ba225c4120823d065e23cc19b83310eb22602298c2411132261426e896f0d8617444b8837712fa1d0c120862105fa05ac4798977044622ac40288890dee14c44ba47598e1225b226ec241047e137237ac52d269519b60688a768c7708fc0c645d18ba224a447995d909e22602310c5f512e917460df85cf847e15e401382a08afb08f484c4579847e4a7c9e682b10545119e0dd84668ae7090411f92f68ad71c7c38b89a306dd157e00986f48abb1c7c6c54555868e4ac227dc1e709eb02a49b644cb9ad63ee2263c95712be17d44b544c58942122c8d64487893a126c24391b2839307249824467848208fc36c83728877087c29680c1149910e60138a7688132f147378a30880b1d0c9a443d5869637821e2c22923d50ef63a686b08777551c9b443b98eda4e0c45b43b7859a4cea1d6c68b06550eae36792e286c3443c681910286bf1c7c380434da36a3dd421191a68683368c8c291730836463a189c75901010bee30b922c84eb0b3c199932683a720bc6ec41c3873222ea09bc22d01a23a5a076c28705b60d7a070c751263902fe19b93fa811b0b9c17d402d8c36347a00eca7f10b9004e1db83bd0026007425b836080534534442904c803b038400987d707a9004e046802d078a004c01483b7003a0ee41fb811d115e0352046c3b9077a135ca8d87170026023439383bb041e1c7c103851107720eec22780d108b219240f3860925ce14f2046d51b0e3e0eec1de83b909ae081c28887170026150c04692b3053e1bfa046d22b0052004c00e80d508ae2634a8d8717253255ac04683b9077a135c0ff8d85068202dc28980bf10160e7496d855109e2217447488fb24d2354205fd2550aa100b6016808d01da1d2c05f80130052007494c80d481db02fc016808d002602dc07680fb100227cc39c893b043e144c1dd83bd13a6150c2fa937b116226a2076c0bf2b42004a05fc01303ce4b9c1ea402d899600b44f9893b04ea1a640098513005200741ea853501aa27ac229831313b900b649d85790ae615ac2be89110446004c05b83b7077a0dec1ea84bd029a) (q (ReplayFast.packedGroup 6 0x20a47138e650852343422c8d1301f633646ed857b053e37122bdc05d08c635d2157c05d0206153422c83ef07ea390c66c80fb286235d2081c1030a9a15242bd84110c62175471383f519b2017422f854d0a9210441578d748bab040c2bd85d48797016402d83ca8bab01742c5854d0a92104422f86311aea0114a694463806e2154a1887af0d020f2a081c1030e5a1c6c32441038836108c1d9863100ba117c231857102060fd46828d6d053e235471f82351b7a17042ea887310fa1eb43dc86511cfa38b4422888082071a1c02e845f0206331c6af82af8b1a3972081c05d0e5a1ca408183cb049a16dc1f7829f19a235b46de858d055e1eea081c57100ba117c46a85c110fa1ee40818245197d040e02e845f11aa170443d877710e61d5c02d805d2c3a066c44088451cf2040c6bc468780ba117c6378cb707de342402d8d1d0b121704439887b0eae1ddcb0e819b1a2253ec440446380ba117c00484230af618c42318c6f0b360fd41f78503196e34243258cf7076608d42c685c11a8221ca231c05d08be106c318868707ea118c6b6468780ba1a1c1e5824d04fe152c39483bd18151a1e004857b07a60fdc2cd8503053e192c1e9805d0c121eac46b86868f5753eca7282fc8d0f117c1d988d919ba35e411c85d50b1a1eaa2bdc56f0aee15ec39e868691af152c2a488d691b3152c2a48dc11b92235e27b84c30a56329a340d2130d0123562c4858d1b0d234e328865311a338b4a728dec8d0f1c6c3434829884e108471346878ace15ec2bb81cc8d0b1a1468d84231cc91a1621684211a1913fe2b785490a9a53e493a841309fe007ca7a928b0d0a10b46848d1d1a22163c008805c8d0b144c68d8007029a12ea27fc4ff1c7610b468244ff884e10a468d44418d0e1a14393873d276510c60d283fb086220a441a884d08821c3c27f461b8a56367a15dc0df0c360b3415d4795834a037c90b83c48ad74c4c543837715110ca619d856b17e20ca438a8794919b011c9f148c98a56495a463c8c7156e13c460048c789d613b455f48c59d5e230e5e384ed15511d863b08af909ca2bda3b0c4e70ec1125e096849708c902762cc8045092a0272404c4b31b65190699782f28be7202444687370c2e57bca0e85f30c81211e295934a906f08a4087477b8a46211a334c21b0a6619a234ec52d106d17ce2f982d10c2e08a42d880dd0e820e2c405880324aa1e1c93785510222043c95082bd0dca00cc04c85a710d21a743bd44798da211e46db48c1aa96480464b48bf80e236a245ec74126a922e60dd86d92a5122c60dd86d928ca11fc1b748af8a564a6a44cd18308424632448c74b0e01215e07a802e90a7205c6c8485181a6033428e484388d2508c29a8842909f06941bd9339108e215c0cc92f8908f069499c93eb27f520e6114933280030004006815a905f1b3437f45c78e6e17d4a0f45c5846a36522d8c52b226d154e2e385530b89066e01a8cf0820f041c0cd80828b5b16b42d840138026515a411c0131dd1205e0098ae28ff7004ca0740fd802603f2089c01302251f5e00995f88f9f004c670440d8026103236ac0130da9103e009840e839b004c0e641b9802606e23e6c0132ba106b600981ac8f47004cae5476d8026577a3afc0132bc11d66009937e8e7b004c9bb47098026294a383c01329891bce009952484c3004c130462580261892370c0131b691b2e009920481cf004c0734679802647f2336c01328bd18ee00992a88c43004c9f245ff80264dd22e7c0130bfd160e00992f48aff004c383457d80264a322bcc0130d9515d600992068a3b004c90440878026021a017c013005d140e009858282af1d940ab951119f5137632e8503090513162bf856d0af615d44f744678ca63fe222ac689255d075e2b481d68873127426243c58a3e22f21cfc73b22410c5e30b831686b71b348ea4251867e094216ac59905a90d6611395d4861b1a146c5430b8e8a31aa184c013055a095c98342b786f21e8a159c21f25f507d61148a4c83af15c4aa241d5872a2a120d5c1ab2b2900b607a9598804f0cc49b74009801219b40134009801218ec0138009264a00b20c6c741078900b612b82ad005a28a433c88a909e2560a016c18d005a08f40ea92d304fe0cbc1a58077102e56cc405878703ae095c278876d117d075e12b876d11bd07563a18257047e231c1158a77054602dc3e7418d92be090417c8917069613c44fc40278b9e009c016c95306164b4a013c18d005a0dd4013402d848208fc00492f7031a1d1422a81d703aa00b412b838b047a24bc49f835306ae185c16782a3212a17ac9e0830510b107560ea818d048208fc00492f70b9e262c0fa862112a608f4a9f41f581f610e20eac1d50e1224aa0eac241047e002497b818d06ea1f5a0c6c23f00121c240ea892b0b9e06344c5825713260b3c37a898e83ab090411f800925ee075449781f50b9e26720fac241047e002497b825703ae26b416786f5134107560168257047a0adc0ea82b321310756120823d056e428c0168359047e0c2415184550012182421c8a770af202dc49881f5138e0754935929a8613090411e82b7214600b41ad83590afa1d1411e8d97017611540048257071608fc167843914ee0a8c0eb80b712be24fc4ea88910a5a0754855879d118a44b215bc02d08aa0e7c12b82b5056e) (ReplayFast.packedGroup 6 0x15fa208c0070af90f2e003924e875f001c40e42af800e1cc210bc007042d083626f8ade832b065427684e71781065655084df154504c63b686b482071624098409d96d60aba02ec03f2569001e1068195077e027408183af0e5a1c6c02e8007079632cc43e88811cd2204c43a84111a26182432443cb800e06541e5820d09860efc08183af0e36152c3948d7908be079c35884bd1181117e0ca8103075e15243de853e800f0f2c10684c302060ebc22f8881000e32cc688445f832a175402e845f1b0e1a9c414445f910a0652208c195077e360c021858b08be027408183af0a92344c2a18631037e16f427487c88797017420885d5079510461f9809c879735c46dc8194841b08341e5854b18fe48042088195110a35d2208c54b18fe131404e871b0a9215349a084110ace15dc3c78093039a11623c7c54b18fe302a106c71b0a961ca42a6820d0d6a0d2c5dd43cb8a960f2c63f94448d030dec92b45d5832a0efc43e43cb8a9615241fd83cb18fe32921e5c54b0a9213c45814195832a0fd404e420d8a9615343b0419590fa38fc469805d08be1624353813190aa19ca04ec5d5013a04c408183af041a12140ce8885079638fc25a8d55032a01721e5c13128d20f2c02e420d8e520274197871b0d6a2122098c1311a4232fc04e832f02060ebc38d854b0e521ad46c388c124021a0435584b51e2635b2098ccbf013a067409887ab00b904c665f8035013a0674197820d1af21234656878d0f1e1d5c41f8771109620840988d8690531a04ad447ab9ada162cae08d7929ca361c66d8d628e471ec443a8cb8813b02742eaccef0baa32fc2a5872319761294020954b0f56194c32888288f573fe465f4723997e165c2ea8103075e32cc66e865109161c8c339889f0f721eac65f8103075e3274a818cb7261233aa3d5ccbf19a2011442247238a96552a2eaccbf090a33bc2ea888519a1175665f8103075e12d465d804111a1027663f8849090a027408183af10fe1c8c63f854b0baa2c1c0cb8d548bab1eac6c388d70ba91eae08183af095e39e46c38d55025a130c01b819702b6323c3c787710f5521fe04e887e8e4712d4391487f82060ebc2788723096a12bc73c8d871aaa04b401b815b0f1a0fbc3ab961f1cad175671f8d55097a166497494e50ba91c8e44b8d86813b027439182f5029a21fc63f8103075e152c90088c1096a23544518d631ada00e473f92b5102220fc272949091ab00dc468c05d08be224a391c8d110fe31fc2a592010e4600dc2cb82470f6a21c433986a700b91c8e6908035032e1c8c3c9889d24a201723f1c4c30fc5234608183af0a9631fc65988c1095e234446a8d211ada065c66d48d598fe234408183af1966152c46084af2402235446bc19711ad235663f854b2402235446bc8851a7123562cb854b240204aca4b48d182060ebc2a588c1095e4804a72845b1ac62214468487f98fe040c1d7854b0a92155c32586810ca6194446a887f240223040cb887b11ae120c257812525d2234a46bc8d510fe065c01b8d5b1b32017243fc54b0a9221fa46ac103075e32cc17a8df69147040c1d78d791966348244bc8851c7d21f608183af1b0621f471f8d55091232cc73c487d9b06040c1d784a1091634e46598e2c89ef00dc6e3409d813a33346b384f7006e21f470388970eea1e441068e0b025a12340ad420d82060ebc38d854b0e5212bc1064897806e1eac65a8d4c90fb1664ae08e0b29ca385466d8de8813b027469a487b806e34aa04ec71b0a961ca41068103075e32cc7058d670a9212d470a8e070ca2027436e816b0a85215691288969093152c46046678ca204b42c58666908b334495a8cee9053152c2a48ccb27a633723f7c42b29c51eae01b8059010104ce01f83c8826332bc328810311461eac02d8f8d08ca0f6403e86a5026204cc06f8229265a15423ddca1509ca286a3d5cd790986228a391cd790fde348237ec4c30dfa384ca4846fd89864922343c03d1ff11a162cb95bc8d0319443298d7929ca358a2eac12b1c0513de0cb819919990f6e0208dc6841b1ad4460420589ca328a081c1030a2608141068e0f29b20f6a081c4f7020515eeac08b488a2b29a428c8a6288c72ee428c8bb28207040c2a4846289ff49f457684ed18e113de2898e0e88c7118c29385151909118e63c851918e510066738aee87b7040c2a482af855e2d8428c8b5a855f146c2978c84820713fc081854d055e108c20d857b07b631bc22c8d1301f6334402e8dd3053e36f42318d6c87b715ec27f82af0846040c1ed805d0a9a11641f783f501f633546848dd7053e37042318d7087b713fc15783db07ea0ecc02e845f0e361ca42a4854d19de1ac42c486a709ee3374a7d94e51102332c11d865319ae22543d683fd0802324227bc54b0a9213da1edc57b09fe0abc02e81030e361ca42a683db1102202446a86b108b203ec2ea854b0a92361c6bc86a709ef13dc67945d580b600dc03f8d310ef2130c43e8d331cf10f6e27f82af006a053402e805b0766144c38d854b0e5215240cb86b11182212425d86a729ca066c701876f047604ac3ab875507fe0f6a2bdc4ff055e106c210805d0206144c391871b0d0a38ec68983ef19d6394c68c86fd1d2a235c2c486a71ce63764a7d887b11021ddc0cd44ff8a9215349a084ff08210abe081854d055e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x419c214907c960f12f417e81490c82120a581c00912ae37e439e4afba0963cbc20f904695ef433c7a2841f2199278e173836c90472a1402480950eb20bd49c747fb83fe07a22f9c2d30be5171e00488228473088c11c451f8a3e171a2afc5730abd1b4ea3c87fa81fb159c07e41d78aee075a33cc0090cf106de36989e281df03bc0db48218e96208220bc501095e159c20b80250ad21202571c09101162b56004802e898b09342624acb8bb6388211cc617159500462c48010813f08e404f45d18c2a1742564c2d32b990ee616683b88cdb506c336472983ca077c3944aa38c0e002439e85830b6d2a4e05b82ff05f207840ed80a10e5127de1a78457150a002404a899b00c6019c80e89f6950f14b42958b26950b005c9624a7f81f2085a53bc4d51181298e0b5936c9303126c4c049b38bce26cc009449f893e38c252dc0cd005d17a600485e894b3385c629498189422602529d4fd156129365d08a31059a2de2500cc550a5e2d22254c5110a1e12bc2a3442f885e4ffc2a84493892612a48d949ff89760f424fecbc717420cdc55049fb84d240724fccdf5181527de89385ee8a0b151c2a1850509791d66a0d875893eb110495749f3883a45524f8cc0b118a514c26c83e7274527be0a2821692df25bc5dc49ed959e2bd48d48a8a935726ac55049eb8012039a4f4c9eb13d125b64b68aaa93d753741bd8375173527a659395091631279e0d985fe93cb0bb41b549e385de0db24f0d51f0b05277e382882f0a7d27762a184b10daa198a4e9c9d31e01276e28e84d88bd3160c2f449d9844a2b624eac0af053911de01584768a434bac29092fd091d14a6a1d852889bb137425f49d3a31a4174a67917892371d3448d452996ae149c2948b6093a352e417e49cd8a5614b45a949cb8f46559a48dd2a30c91007639c801d0aa111be289846f0139181634592ae8b9f18143a485cf0af2246a4aec95d055d27263b68d8a938f0f2c17949c58d9a0aba4e1c16102ce00ba1f4c3e91379270610388cd0bfa0bf2262c0bb098926fe28b852d164126f61c88575005e085c0a2832c936b24b410b49b3837258124d8c0e5295926be17e931b05e526b67d2909b2b5242824d5cba106622e1a4d4cbcf09ce2aaa479c4df11e5269e4d28b1b0a4a2c724d2c5292a9d17562ea95e90a05268e34885b69343140c4abc69112ad267e7a5841f21ed26767a78c76933715d41a749999bea51124cbc3e7005d26565ce8bad24a62dda4c9c52d1b3d137626e84bc932315ac54943db8b4e0f6a2a6c54d05f1263ea3692ae931b039c90d498b80863e524c4d49d109256c456c48499092351a4a2c11b1289261e0cc819d1d492616347832c8bd317a428147c39bf211dc3e149839536139c5d14945822a0ebc043437386e61b4c4a24981893e401a4afc0a9089d0f2e1c782af0796257a4bec72b0422136a4bdc165005d1ac63b686b092f31db41de492d803e24b24bbc2030426048a4bac9730afe06f247ec27f050a0cf447e4973823e045c10b4971a81211624b7cb1b23522e424b6c331171925aea808aaa895312a42474521891e12b497544318a4210c24b4c5d912bf1b4c281495d92361a44281495b95ce139c633420d841a242c2738c5a922f245c636495787ca16da106c4ed0419254669e8080929f299c5078a55004e291a4a6c3f708a24b5a4a4d53914b1251e1128a0c928b1b5c2814943833a066475a494187be230249fc147257521264248335182924f662e8afd066230aa49dc93b095212ac8a9493ba29a12b48b14939894e3f3a49bc4f114e1127e25184a5093e46e2347c6930d1e140a3ddd27f0f7524d60dc850e9267178c15749318aee1a5a497c5dd0a0524b6012818a925752e425e492987be1162493c0090af223ea492c0ab01f1248649086af0d564652491cbe106622afa490d1450d4e450a48fd2412465246647d871f28c502c60589228922f307419a8ae6922b00242fbc20904021d7c0f445b38b6617da488c74927d21922487c4a31d55242612680bb0a9a0c8c483c6b50a0523fe6fa8ca891fb36341fb48fb8e8e1bfa47cc209040207b23c8c1e503be085a3bac7750f22056247bd33d08b123d62a682fc91e7062c10b48f19cfe1a9c425881288231db420848e9889e1162473c0450b32509a472d4cd1971238e13c935e91c3162c90e48df867a363246ec0590b4e334a46dc4c504ed2366176802e91af04f401748d58dd21bbc87348d3a20243dc84f86fd21851aee35d947291a31b5428448cd8282062a45fcc2d159236ea451cc59066230a244bd48b12a922062c98597201921fe28e84d688cf00f4233487d8daa143a42ac1b3005d212e43a855290930cc419b8c24908b305ca104329a65e306a14cc2e7065106de14c81b7272120a6037806b042d12462ca9320891f20a42479001094e3f9a247c48f09223fba414cffd200d20863678700903b02bc10b47c986961ada130c33d04c11eae20a84130bc614323c7c78f033a065c7cc478f9d7a066475147318b260912003c007117d1cb600393e28e53001c46645ad800e16b238dc0071f8d1ad6003903c8cbf001c894462f800e44b22fec0070bf918860038afa8bab001caf1457f800e55422bec00723e11536003865e8a97001c3174147800e051a2a4c0070c41137e00392f0898b001c963445f800e) (ReplayFast.packedGroup 6 0x9161f98244838f018c35b84470d46573c7458063038e13bc233cd59110a453c3539152888f018c35b803b00c60fcc1228a852452111c32b800906fa119c2f788b9260222cca418817219a40844d192011109119ea0492ef05fd0df65818a8500761a8c17f8ad300921f342f7896712c62df45eb8bdb146e2aa43c28221115d091657b93d10d5e0df42c682450f6221d42e185a5133e43a21becf2d204a107c81441c78d4622cc17f804910461c9c0e342e58eda518a106ce9118ed052ea6d88c080c70aac1f9806306760d241c686a3041a023c0448b6704624a7c17282a125320a1c38b87150232052c0128ecb015e23cc26a845b118a50f44328a8e829700bc2f79453028e0ebc17681b31382052a106c06306760d243518a85041a176c914865706fa0a82106c20d07e6018c1a486a308b2452c16bc7ff1f8a52ca106c2ab00c60d2419d803b05ae2d9c229948305421d945b593d10d4e083417a84670893121446242d787e6018c1a486a3067600ec54282a10bba116416b865706fb111c224837d0bde584417a8e2111890df62ee82c906fa40fc96442d786763d349e8914b290617bc16b82f504190b5eb0882d712fe150a106cb6b0d4e56444fb8c2880c70aac10680490d4600ec5b6806300120fcc19f95bf2546071c0448121023211f415088bb0906158a186c30d102d158e2c084ed20324ea2241c14d067e34040b2816b005e543c76580af0a5a17f434495d71b16510439989e9172a0aca106cb6d00c60fcc19f82fd041a023c04482a100ba12f4b098194841b1a8c581891d1451018e031957f00c62db410682f500763c2c04780fb0d320a84229876516d6119c242848b094243b47a4902521d6558c04d87a688cf27dc7a4902508ce4302106c03b16da018c17e80090112023c19f82a10bba017425e84530eca3d3472880e38c162722031c2ab07e62c0c5428b6d00761a8c647820d00920bd404a8065010a018c15085ef0bba0d44b08860d0cae15a49e88b6b0906038c2508c2d1641018e024809500c6019495195bf150a1d1c6c5870123ee4b3c29a84590cae113a106c6a316da2a145818c8f0bd60fcc19f832f2b220bf415085ef06ce0bbc4d686571596158c4588c6b0419158e17e8689010a13540ff8563135e0724546cb3b16962a345b18239165d26b6ac88699183e520c951803b0d464f444d68459089e0804396803113ee3212647d2a3067e1f34024891d87264a8c17e82a10bba0a3c31082f30e8e2472642cdc720493206301868f18f131fe0178291195131e61cc862e96db2db41a7496d92da2eaa1b3c3670d371a6c1794bad85262eb2336c68b0cd930b60228c2c97232e445ce837717712f865538be1174d307e05d8de3183e35723bdc77b16b931de7319611296131ce5fb84f1156500ee01d82aa98e308241634c5998b22eaa637ca9906ee2aaa62cc2cf16fd2e165bb8b9d176a2a7411c8b8497832e4c5d0837717912d965d08bc906f62c725abc2f5097d00ee01d86b71c79295e62c8a56838f2a1458187cd145100ee01d8e3d06920cfc35181c701120464951847305923aec2d992c91b1640fa4cac3990e05071e01d8e3d06921a8c7a3403b87ea38f4951803b011e02241a4833f065e0fcc090811908a60a8414381c708fa22ec4ca447da90a520c1d786ca838f0cfc17e805d097a584c27f405d847e0524a5c8295005d00ee71e92a307e60fd45818a850d322eec15085dd0076012417a80950f9a019414e808506a258440e3847d09061214325805c838f038c0e394e300ba128481941c796ca038a01dce3d0d320cfc15083f517762c0c19785eb00760bf4ac8805d0c96071c179828f29062d5c6378bc117e531be25f8c6b8a26367a62cc4a1093a43ba02ecc591e5a40cc02e902498b3538c7a4868721e930a68128c1f21352d96a71933096872d0c5b283771695132e6b584cb094a444260fc5a707b6371c01e8f249783307c11c8aea95a7564c86a86a721b12a3e5928bdb23522e62432cc0b28822a3c2788e61154a21945554a8f89e22c4456991a9151d1ffe7258bd686fb1d2c6148faa838f00ec5e082fd1e160bcc1a887ff1e9240947d98cb1038e1ed43fe837c8fff538c1e38f2d1f2a206c0e387ff06f900ee62c8f4900763eca62cd4e3185b00fc7964c298e962c0c1c692ef29064d0c9ca862105f9307650784f114cd305e75d934f073218325f0c33717ad2f3ea1286ca978f0b9c1b7871f224d038e7a49025007a038a5e0d02329c6436a3dfc7bf09892eee87894e3205d2eb6134850297372d74644837b18a12e362ee82a0970f15dc48e4a61941e299c2748a6096070064966477b991231443bd8c808d471a8c155499993320d3a2dec58d1caa16f2351c2a10d46177400486070c8e1ac2351c6a308ae191454282ff05f20124977813d1606302a411d2ef10452dc61eb878c96db0fcc4fc4b21a7a2038c4fbc885164240a2071d0252182038c87646a393ee0d3c30386450542177422b8a850d4600241f98647275e07fc2ea8c0a96d743d4884841f1ea927de1508457150a1a8c30385dd0c8a191c1f9800906761a3c4fb8049264623d45514b57935a2d5c84d902507b63eca4d6c55b0b4e26b25adc88520fd2d5e2c58ced07912c86442841f1e592c6658c8b2120d6108c7994b218836107c79d4b199e6e)) (q (ReplayFast.packedGroup 6 0x36046198c848b5f320c13785af00d6113a647c76b1c4a4b5a4d7c857089d21ae30b886a835706ac4d7485781e2215a642c247110a1ebc8b890a92af23bea0ebc2f503ad2d1616a8885168a19d444e8819026639fc74c4c819e6222147b34c7f8e3216da1afc71706bd078e59d84d883bb078c0ee82168cbb1be432e90c498fb003c4428d6898df0e443058c8098b7165ca648246968b2d1479f4c0f902e18942db45d58baa2db66078b6c8bab15ac27785d49883002430585790e0130f62ba832c98670b542cb858d237930b64798529090d30a658c8d811ac2091c2c6834c890f4174442916e8873121c21c432986520b9c60fcc1f13d2303a60fc9e916d9303e24d849d22e92e561a78489a45e23021b6d32f18360db221cc439237212248ee4b6da32212848b7436d86da0dac32e944696a306c428543e187c20fda247c71f0e4e2572194c2f50652123a1f0c3e108b12d2e060810c82670b540994b45883e420a5a1d0a922d2446c37e916c96771c7c393872b12b90ca619494b8840b081464c49e398360bf240ac0b306d20a7236bc6d713c5178e2f192668e3707940ef871a8bf720542fd4b378daa1442584d037175d2c0e328810295af001c10b80ab005d2076055881c866b0cd46074a2d88ae40e250fca39145a0ddc51549f7a1ce439437490e0848b091492f40f5830e03d24f9c9e90681257e051895e922f1ce448b49e180122782106c0b304190fae0f3936c81eb03d41f5493b945a287c1bd8a38927324ec7e589391fa907560ea8b3715120cd45a849dd8a56007240ac815078d26764ce8b03084e27ca4cfc71f0b6d26768a891610836456223bc229043e280a124c6b70492002414183f70c8e191460588c50c02181c3048957198a1cf4346846b27c211dc1e584bd096e0844310816b13b90926141824892fb2c242728b1292f7267427684eb15e5237662988d989e22b6243dcecb11b20db22e0cecb06da0bb41b8802f040e082403a42739a4609ca124c5c107ee11444a6930b12fa320c3b585b504aa115433086231b1e1b2c00b88c52b8e00249f9859d04922eb42f445c1a8da4abc2e08c0b198a2b4445944cf897a134426745c187ee51b49578c0b07ce231431885c115a20024744859d10f605b40b28add005d21ee1fb83e5090a002431889f70a0603f443d8885133e1e3c82790111d7a2b5c46e487b9de6429c823897b10f52c8617994b91c71269658e8ba1134a367a581d14d0842452257dc2330afe035257bcc6f15352b9e56b8a0495cb188c5e74adf85f233a417f4ad795360b3454a4acb82c2117a549cba9059a2df2542c04d1bca03540b186ca94e312cc26a4a6d8c461b4a4fbc46b09790c8e19182f693df500c12340f981f20eba4c8c56b09e217522b5c56b13222b9c1ba8ad68bab2d142ea49c5a2ae1a9c8ad493f8836441a269c4d3127d27064428ed292fb25f44a649ad940a28dc19b8a2c8b83425c76790d5219a169c462858b007217042428db0899f12f425f84cf2255261e4c38fae934749dc584407d800201f24cfc03900863aa24c0c4a109463f524bfc5df05e525f61fb92370ed519de1d7951c8ce3029ca2945578cee155c338497ba5123bca4b3c16d12f5146628c945b1072216c0fc884d2671258e129826f190609c40c395e88bab175461a837918d924ceac7885506d52476adf88fa893f260424f48ff987a31541ba8b6091e723cc5a18c6106f230ca479cb4306f60dd462048b194da284c2748a7090cb325464f4823891612947ce47fb8ff64784246900a8ff7122c2528ffe8da339149bd86d105e50abe34483990e8e157415747cd8f9a1fec27084e912151fee57284e318bd1f366328adf09de316a1edc6a707b5038e30180e28e5349dc64c45d5968a2d42290c2eb05f9025656f84e515c901a610387fa80cb06e4288403b80ca047401d4065950a148401d804701aa0194a4385d480cb00ec023809500ca0fd454280d500d2148404280b7168e1ca425f81948f4f50d417941818722177c0c0452187ea00ec08e85208d470ebc2ff45fd805e177e0a089ee8a4300ec02380950a420e342ef85fc8caf1bbc84645fd8a4200ec02380951a460e3401d8047012a019498887290e2e4e6c25f88c08bbf348c2eac04703b6078439645218a4200ec02380951a462a4c01d4521869e00ec023809500d227e2255c5670539124e95188ba891f148424784ab0925170e6fd85771979120e5b586a727a111f65788c7d09d2321a064d023110a436a01fc58b292600fc064437d9f862a9a165c74b13890a2671584be848b177c49941c7845a4c6a090c32f0d6d046609e958480770fd401d40b5a6ae1752031c60b026100ee031803b0d460a241d294010e322a1458180b505fe01243e682d6816b00ec03195f528020e9438c828906f9023e1f988e8811325f44ae403b8556018c35b81c708a6111c0e382450d4600241f98089011e018c150803b116637d417c82e918fd00ee0e3824502420464351800907e6022404780fb00c600ec05a83990c162bec15085dd00120be417f813d005e1b2c04b82cb282e543c242852d110a00a4654800f0df61be44ae42cb85ba06fc0b58e230596306c7ad8f61298e3d7a05ac2a10bba183417c82ff0ad2342c1d7802f016a0a4447f82f2848b071c031803b048a114c223c7650541) (ReplayFast.packedGroup 6 0x1c4049847908b218b438c8077065e00ec30e95190012182c22c862d0e421c6430785eb091e1bcc27287bb2756037438087bb0a2620e2247d2930f2a420223cc0710126296c22c803b273e0024301860b14fe02dc23c87e10e3a1c9400788850112480223cc60b0126002453f808b012209e4301848f0b6e18bc40b8ab9089e29ac3eb847919812ae60048201041e215c89c8afa891f002438b835f091e2ae42278a6b0a72330255cc20f15f614ec4604a7f84f20a8434386cf052a51645714a6b801238443eb4093812600ea52dc3f300e1292e59c8b4915162d7411c8b2c9487237c13f49c19496290a4c1c983110a42d48b48a452151195644283c90caa409a4d2cb9b266e32124c1d0172026291482b486591620d34169886492830dd461f44e189c22852479c0b7001e2d1c3f087bd2a39139647984e5157d23ce278959e8f47566c25f479584562162343d409054217bc35186868eeb05ac46046a39ce252c2343c0ab089d189e3ba80808bfb0b8464882708bc31c3c31f455f86120b0a282c2c10d9507ce12e802e82672f6c2978b2480e304cc1a3833b0abe4a7c1708b6704e24a6438a8b870462310c1c6807105fa07cc14f80d1019e032c00481170bbe17fc17985c10a0a0f9c46041f396ce0024150805303e6177405580e705da0a72038c133068e157c5b392990e2e08c4621838d05ea178400480708bc34a6438a82a103e649042ee80ab2ab501c61fb80cb019e045c1d785ff00e227c22ead00f110a426a2b1cf0d110a3b0a2afc45907ee0f7c0998b2918160d1c09944e589ca13c455c43e9976e1a745be43e182ee1e521a6cafd14260b4c485430d85a6312a139c2e104e5032686d90e7094203220cac8f3019105a62af93a0826717542b18195047e0a7c18683e902d212141f09315248203ec2ee845307ee18343b28c830b0a17ac19781330d3256fc19f8b850bc22c644428687069917862a19373194a01544d489830bc20dec52d86268bc3543c30d4133869e2f1c18081328bab158c0ca823f053e0c341f483e1262a177430589c907ee0d3c641868f18de2d5c1964563832a0c341f083e90ac60a44147829f0ba904ce4f481328bab08fc0b484850baa124c4f48c81069d17562fe83f68ac7182c2ee823f08a60fdc64781c287d30fa41f08195053e0c3411f832f0baa158c3d1921a8bab038c46243e9832a0a3c186813707c20fa42a38c1f1859152e19f876a87d30c340ca829f08a61d941fb80eb07c225dc2ee823f0c1627241a78399059250942da854b175905a6920816924650f863378195053e0fa413f829104ba096c1f043e98696065418683e90cde04dc14785470baa30b21f4c195061a09fc22985e107d219be13f88df07ed192e63c86fb16750fa614f84530eca182c13f89770bba08fc075829104ba097c33c841107d225dc30580eb0cf209fc12f825d08a6152e32586dd07ee0fb43468c7912f62c646148c330f6a21c42a5834d0cde46e48d584231ef119be353866e8a972d14250849b14fe3e3a225c96711e90f8611f83e087d3075c2a5430d88960fa41fb8a29061a11641ef832f13522ec430d898287d3065414883f708960fa44b885fd847e49e4985854b92ce0bf21f4c3f7089625c43b5833f07d1112e19e834b032a09fc14f823f07ee4c2c46f829107d20f864b3805305fa017425e4329841202aca5485ee861b0ca40ca823f07ee0f8418683e9928211621f1c23f0c4a55b41778a6a86db093405d823f057e097414885fc8653065411f85dd0c1611641fb89c907c20f7c1f1844b102e075c17e816d02ca1b2c46f827f181506560ca86a325020a8413f80d1019e032c1f48009016e0cbc1fb8117023e0db45a382fd0a0a26942a383290b01141625f84bd0a0a152a1b6c0d100120cbc4e089a50a8e16045b6843906da27a24e0c14d01a203ec05b848502ca34042ff8055000e068465b8f0b13823ae48128b31205d1a8e15081950d4600241fb930b022e047c46f85ff2b164d3a351c2a1032a00243514a5ba4f6221477d49c1a4f62702351c24d01764c2c08b811f0d45261606680d3005d065652d898504fe0fa41fb8459170e0f7c0ca8b07067e302a52dc2f5054201344c2827f07d2002419783f71966116451483df07c632ec52d89a499770134242816b02ca34040648afb26da27a4ac7818a930b0fdc22c933d11bd0fa61508cbd019e032c65d827f0c06182c00483f7022e047c4c289c9069e148434783e9102d261606780cb04fe002417a89c9133626141a74c0f8c06182c00485210d1e303a65eccbb04fe00241fb83e108b20c3481d4a5b9d3e296a65dc60b19752b2e12680bb159532ee1fb88df267a305c22c48df91be320a65bd50f08e60c2ca9d4cb3a67a4a0422c4a01a046438c7688deb21b927364e68a0094ff107c8eb4663a5824f6c2b8887c863b20a418e8a7e8af3205c2bc8662995f3cb44428f48995b096c13f4ca78a7607c20f4c209040207a2652c2e12a25295e12680ba8ac7158c4d2416982c605a44c64a3197922f145188ba12bde2c724d2c54714ae269264ed2a306120b1a64bd02d29c643ba52ccd9f14b1324674b88f68d0f36044428f191b8e3d04856855b0d0d3216624837b16a91da63b4905e99030c0409947698d4e418a099cc81190a417c80990551d7e37743b48132990b))) (q (q (ReplayFast.packedGroup 6 0xa3c378d36d05411a1e17980ef04ed199e68780c103a918ae53382d3190d09a630586030d1e552417f9589282e550c40b804d0bde18ac13493f68c5f0bfca0b8049050918a6165862900420cec038874b188215c4410859b021e0bf2314c0210e96180c165838d001201c42cd86f90c5e12bc17e847f27f2257431484588c5f180c038859b00421d2c00483a903fe078c0108347181517f60f188c0859701c42cd960f02d60b2a2e3c3e509a90b2e038859b00a20b2c70896010b8e1c0c20f45c7aa060144981841e859701c42cd960f0042540c028838d02ca0a842ee860d06be4c0c1658e63083d123600c80512ac9012e6268c571832319c5a6804b18c50f861ba8b628583208c843848d1f45043e17994b9003227fa078c39106361ad2071ca6918aa0b4c644404b87120f82010c0090096038c17080710b360d2c19f85af122618342ee8b872b7e0b043eb80f10bd60a849f3804f05fa008425d94b9286a348c43d402185fa521cadf8513009e02dc00483bf07de2e142e0843505e620cc01081411b7e38442ef87890e36035c21b8a01143e2bdc110810e8583012c1a582c1145116be30682e1170e03f4af385c68583002416087d7067e0d2c038859b01c618341708b870bba03f42e382010bf907263b5914b0b5d012e0e4834f0c5e012c0788071079e166c381961b05fa0ba420f462f81e207241a7807107de4c8c607845883930724225c44b00e1189e06a8e11014a0bcc364837087c7065c31341c9867a012c03881c901e20f8c14f82fd079e166c333961b0e060b843174667879e199c25d9303297205249df9601083d199e12680bb0a761be437d8d2311b50f8e1e7859b08b20f8c150462f84ee008420f43e38012177417e860d194e08cc1f1862f0976017432ac26527f118be12680bb0df21bec31784c511ea257434b41c980e20724225c3f504fd07260e482c1853e23da0e4c04b0542002407880710b36097412f83930bba0a4416082fd0c1a140c9fc844b0df612ea025c04b00e2166c9f380f10392195223cc80f17b107261a794df0b360f4400b93e70012180c290868f264617bc40b863b07de16da025c1c900e2166c1e8804b04fe00549f380f100120cf403881f105421774a7b86f90df611e2331c3ef1be90726038859b27ce072432acb8d0c1918761698b4883930cf4038859b07a2012c13f8019002a4f9c07880090bd60bf415086c908f21c5c37d82fd07de29dca5c816923da07242658a8c88f3093405d88db098a1f3c16088f481e317dc0b580f0883f00241f789af08b10ca6aff860c84db487c7a840f180e217dc25980f10012107c071805105ea059434c84850b36183417085dd103e3274514891313d2438c84c90df21ce169c58140f1883e01c42fb84b300a2540c004834f05ea0c04136829f1a4603540788933014628a4b00848507de0ca44f4930309b90ca686f90e7217e1f8c86e426d80e217dc20f834f05ea0a842cd80092a0612cc2ee860d089a15c4981805107de11e45d6826d065226cc26e45798af244322fbcdb300e1175e9ed81b10cc509be15f826e8a0b097428245d584ba1b2a2bccedb205a533c87d44dd87de23a2226c35f0af1107e03883f504fe0bd419e807100a2166c20f83d1089a05ac26e8d2301aa5804051954d11d11376028859b07a2202413f950300120a842ee94f706be4c0c2bc826512ce26cc05588e8891f09745964483827e21fa23cc35f0b6e15e2226c25d01e1107e13f8a4300e603c603880512a0600242cd83d1165a2a14981870280e301c401d834701e10f6e05982a081e311e41708071083e238c07883db065e00ec2eb82e10e42183c2f592a3247e187424787a315c611347a6829f014a03341b88991019111361d3879511b9107e078807101264c321edc0f1254601c401d8091011609e423c80f10012107c14f83db0906490c30e844d01921c8443d899102d603340f2870905f9120e049897087b703c4038803b04f2107c14f860f0bd60cbc65983da883f01c401d80f1012617ac197848308f203c424280710126296c22c862d0c3a32bc150929d04f2144c5c38727065e0cf42ea819505fa12c426a841f14b1120e30784590c5a0f6e30e848e81e301c43eb80f0858b0b14164829f03d106562ee8a7f1ae60bca078c07100760d1c19e80f104f2296c23c832f0122022c5c382e1012600242f582fd05b60654a5c814900ba21ec9978ae30d96278c150871f0d7a25a426e8cc10146033424284bf016e1614260939b089e144c0b884830baa0f6c32a88851315120e53d89c11476260c6f987350fda1f9c3f588311112223437886a7134a10d44429077202a291480d419585fa024c25e9259032a0a7c1628a11090617541ed88851f2a40ac3339032832b02440498009054229fc17980250bde21fc16485f710ca0652241d0f1110a40ba078c0710076296c04980f11572028c05488e881e30bd4038803b011609e452d8479170e024c00480f108b1107e5b593d10906234c2d38103083e194487640f1854208342278687041203c4b08836f12ce1c7c0a541b983722cda2afc09115c60a442af4b2daa42259a58cc71703c52c1eaa1956313b50f6e87890f5204a0f6c7d94ab98122355c5714a7f852a0bb4571486590ca1f324d9c9b30d9e52c223cc47900e21f5e1a5803a88f3) (ReplayFast.packedGroup 6 0x8cc4b3887f10520684a2287bb09ca0274ab581d909120b3423b895b00961b8c37387611a762b82244d10d0d4e15e2025d56b09ce012a1b4c38f05fa23d41b484c50e7911ae0c587070d22002423586070c021cb2235c009069e4ebc0fe81ff121a1cf49708c0a83171c1c303800908d609fc1a3833d049a02ec247829f0912013456580d515f6384469182331a8a0294051818b267e290c2be840f0e111226383827f0c02181c00482fd29721a3c06680d30db64f9c4a6826909122c8236dc4bb0a6e1b6a247c46b068e1c1c30086070d22002415087330cde08cc24789910a8e36cc5b68c2c8cdf0bd413f816702d63a7c1e881f30cdd123e13f824d01760cf42478a4301560fdc1348a708e6711ac19e87070c02181c348800905fa52e43ca80690e6619b439a88c08f2b11ac19e868f85fa1c1c347827e8e6b09a426c47338db609fa235c6910e0e11ac1a786010c0e0024396cc0b118a38946fa446ba75e07fc3a886010c0e002460592e103c61cf423588c48de3258c4ab40ab853a275405589b48a2b1bc428a468f849a02ec00486470c8a23d4310873d004a384434746db849a02ec30086470c8a23d439e86db09891c2632387be8def10d437b87c711591bf688e918722f21bf485546f18a56145c53c44778de23c02131c26308ed1c1e348808e8de304147b4469180121a44303860112f11a4635b8b2900411a3e12f85ee8d1b180c30582e48d0f35141f5467f857e2492336c5371b39104630184108ccf145c5a745239686221481a901320ae1bf482d40f9aa8603e40b742f385e6228a22fc52308bd0d9e6918a6a815f02bc1b3465d88ae2652317c33f0cd909be035826e8b8f1a442e346298bb219722f3c5e71029071e06881c681fb002407e45db867a00ea120c24111ad175e11f892e8b5f1ce433f4573823e25d2244c5690f85004e11f801288df11bc29444778482242222fc223109d10be2b98852874b00e447043a389b223021cbc51b17a50db623589a08613175c2b492c085e70cdc59e42eb92462fba16bd3950ffd0b2ea188f008357089423b40c984b63312047c0090192023c01082cb068e0cec11792e503560a7c06982fd26224c9438b8715170e50d4179814113e106ae04782cb01920084117833b03564c945c34195861218ec163408f81920bfc0b588c505f2023c17f80c902c2059c00481950ae20bac764832105420b5c14881f315c609ea190cacb019a2ae413d42d78bde007c13b827c832b0be40b088171a2e0a1413e826304be117c0ca82a084cf29fc142408f81924ac45c380c905fe05840b380091a2e0db4150808f05220a3c0178adf0167509413387270eb1023e06482ff02d6231405980c905fe2e1c68b836d05420be40b0828505ae09f40ca80ab064207740b5839726ba1c840474397872e12221b6c16b1b6605840b3800903c203340ed8549005e001c1fb40b3970e345c17c82ff019205ac6d981610bb60db415094b101660b9c16b88b30ccd0db68fd816102ce002456581e1019a499c13e872d005e03d43ba432b87ce514a16bcae3050909ce28b8b0c84d31c5c59d40c9885e2e1c064800904d201c4165833b0b360bf430685d90bba0a847088d23009e21ec179426986da09a4064842f07460e940ff87170e2a09cc15085dd0c1a166c16b803b07ee2b4c22c8aa907be2f32139c2ff170e0024691829f04e6013443d832b15bd10be06486292be90db613480c900120db403886290676166c2d7436da72a0e94afa82ff05f21c645c3813d15be2f3c0b688c484d303241a380c9074a0bfcafa82f9085e0e8ca7082e70e3208041348285054252c4047426989ea023c14240c98042032417f4253a45e302a064c0210c5e0db406482531815032601082f90c5e0bac09e80090192166c028868681930db401082f90c5e0bac09e800904d205b4064860b0d0f18ec5e7426980420be4173836d001209a42a38c1f146118be1b680210c5e1a1c514803b2042436476795bb0de2165c01b8db309661b741238485112e4342343c02106da0024343859b265616bc02882f9027a00241af930306121b4c16386cb052201bc4f846878c5e0db43438485004256ec23395ce8d0f0db44624667945256ea317c36d1165189e296851716d111ee4ed851d16310db61b68021170e345c17f82f9027a08cc317816d085e1cd457d828505422074571442f970e04f4179842f050a29fc150442f970e04f41708d2326da1a1c13e436d8cce182c01082ff26560d7c30182f90d1a008417f8db304661214305932b260612cc02886dd05f204f42f586c90e021ccc38e8627054210bc1b691ed204243647a290d1007a11ea1b6c36d0da510beab583bf13120754296842f07f2107a313cdb304660144691936d053e2bec5428627014a24b42b892910afa50ca333c60b0c06008417c80090cce1a3c346c7350e0d199e34682a100420bfc384816d090a0be409e86672b760a14571829123d9199e15082331312199c65791ed08b20db4a04468d80420bfc384816d05f204f49b688f315f61a3439ac32104f91a36052829f256623cc57d802105f224b431394b90d1a24a426a4709804218ba0f9c29103e51bc60108b8705c200240648adf0b3618344b485dd1d961bc2064c2f90e120b9c4f489212b9e0322384c13d11660bccadd8a2901de)) (q (ReplayFast.packedGroup 6 0xba418c85ff0a2a302a057c0cb00120bf42ce82a30bbe08f42ff80af0d36001c14b890d021d07660cb8fba836f0d2c0b3416d8e2e3b920b3c1d9001206dc0b6816102ce26320b6c32903b2115c2fb832903b206dc1a38165001205b4ab585eb05ea0cbc22b82a100e209fc0f99241262a31dca81880907de142c26b84cf08be13949d5861710b20e6a0eec22d03de05840b381dc86530aac0dbc1d907e209fc08b811f075e0bd4004804d08ae03442ff82cb00e20a7c0b7806f04ca12d425981b7089a0ca42b943f183b20d1c17a827f022e047c1d78009009a032c06885ff054601cc0b7805500de09741328c77274e0fc498544898be2158a1f8c00908ae03ec25a84b309ae1c14468809d07e232a424443a3aaf6314a185d4e321e50bc64ed88c08597166c0384241895e0f420ecc57d08ae01c42cd827f00120cf41a583470cba076430182cb0df21bec3258240859715f413f833d06960d1c0ec860308ae01c42cd82fd00120d7c17888df08a6012c1859241262a4d1426d93d309760b2c1e8430b8b36045c08f80cf01964f9c2ef802f0caa12ea178c35f0c060bf42cd827f0012115c075825f04ba305c33c93f9053e0a441789315005e0b2e1e783a283b3115c038859b0cba0efc00485eb065e03ec17094f70ea62e1c2eb8ebb0bb2076446d82a10282237c00a806f016e034420784d72ad6150c04e845b0596117c2fe84350f8e218418545fd88ae292c3bd88dd06f60b3c5fc45ef8d921bfa05cd1df017240221edcecd1d8a3c5c759889b1e4108f611e85df07b60a8a2bec2ab023e045c13f823d0afa09742ff859f8bbe0bf22bec33d0556047c08b827f047a0a8c17e85df07b70f6c03785fe8af7004481545458c6e0b62291c6891b15145628e83e72ae10c2e1858550899f115c65444bf8dda235488b448fa21e1bac88842898512398a23bc4532a2507764f581dc872f0e5c592446ba1de46d431b91b688cf398c0e44073847a01cc01742cba2f24634165905c887755c4a9a89bc887311cca9d950e836f207c0db410f821e140a214c4291eea3e442138f8a885310e48dd842923c510e6216842b236910c62cb927a880f16243c043f19e3a4234ada91e6836f06dc28143db842e177c05743bd8c4e101a1cdc57b0a5a199a1b6c5ff0245098e1158262865b22148184321945e28d42fa8a38852f0a5c151431d801215d418e832c815702ac17a8029064102ae1b484bd097e00a400480ab055603340f2853703be0bf406993d3023252ec428802f15ae137c1fb40ab86d200a41558d4b28da24441fb83bd099e02ac605436980520a8a190c2ab15ba298c17e430f9e22200478442e7884e10747fa42c5804a11b44ed42b784b65022131c229128d090626281d884071eac28541d991ea1a5c48341959b4e2a220c5cac715b505069f382a0827f2b6457882d3141d042e110810a821f1c5c63f40f987ea0a1205ac5b507ed02ae4a6827e81130b34272404ba4ce111a014c6910052182404740298d221c1c0258077032a022c048808915a20bfc17c814d048202ac53f82e705424cbc05b83211a8a0fd424285430052343c0ea8989013a02d4243839b122d02d621d81f92a7500a601484670a8902ae0ca8707011209f417f82f9027a181c12680bb0c8e191413186208113012c0ca809101161c1c0048347021e0bd4044838f031635ec1478ae312ce0584119845101f1022608782f5032a012c13c809101161c1c30086070d2200240558e9f035a05ac5718d4507b604fc0b586470c8a0fcc04481ef23fe0c2410180b4811305ac3148089118104fe30386e10c02191c1f9813f0a7a47fc2fe413f966e267c72240ab821e0bd40ca8347009609e42ed809101161c1c30086070d2200241198141101204fc08995630abe12140ec80ab13c20db2055d53d015615fc15041d9932231f20a0c3f5028212dc21c8c2c8283151c24283f31322148a087c195009609e4048808b0e0e002417e810f14fe0bbc43d871f07e62a8a087c04b0bb6065417e94b9068e09e4383860700120504311855f251e0b1417886a303b21cf40878c4707e2267a0a0c04b07ea1c1c0258195068e176c17e94b9056e09e43038691001212f40a081f1019a2b8c178873d0b06255c4604141811614f418780b7019a2d1c571814108a21c6a187d4b9054217bca5880250da10ade1fa81d9897a49642a38c2c832b00ec025418b86d635ec42a404b80960a1402582ff05f204f438386070d2200240c582ef0e7a160c15b829f009a06540ec42b785420a3c0ecc6f11815062e17f814d05f204f456885eb0316059c0b58db304920fdc9858c830c8a1b2a0c5d56b13d224844b58b2502662ea45cc873b056d012e0c5832f0e0e1a442f5800908d609fc1a3833d049a012c14f81b70e7a167c12f82650b6a0fdc22883bf27ce013c0ec82f51af6259a0ecd32f016e0e3c00482fd05b60bb401780cd0a862bec25d817108b6076404e830f06d210c422fc489222110c6080845f059a2aec5418ab308622ad222fc8dd15c22a242188ada86d3065c03c8f9f2006224c803430f9e363b0c78e86a71b5d07664a48c1d0a2a10d441687e9061e28845048a4f08be2922025c70708d609fc19e834703160e3c303869100120a84775829514860fdc323864508a20da417a866f1b6612cc25a80512c22) (q (ReplayFast.packedGroup 6 0x1d242a2853c874b0fcc7f983f51f463fbc805863111cd0e4e0ce823c87230fbc7f7406f849a02ec691806b00de1e421c7ccb920910e3601780070a3a36ac269435393ee12fc2474329884e24fa139c4010a5609ca16cc1e70e09084e01c83a4841728f4a558a7c81430ca44b08213001e02dc3f08d610f6e20642cc80450652079c05087250e3a082c1c6838f05b2387c3d483531b96353ca6a8e930dfe399c288854110d90e3e24a8884871b084c00780b70fc239dc2508db91cd90ca605b82130142003c3f080450652379c6e68ddf094e223c3da88710d0a1bb46e743298652084c21c8e1d016e0284743871d0e4a1c041c9838d071e270437582f900e23a0a1c7c0d11c3a1c743928701071e0e344f482f906962642194c213001e0ca4213838d072610e405b87e10e3a1c943808391087614b429294ed02d650fc59f8b3516a608e45b743298426003c05b849b065110ee293852b2709084e21d804d042608441c8872b071a521c1a78d89019625944f84213887610e4392838f0e3a0e4c1c68a291bce084c0f38ddf1b9e1c0424e816b1781084e21c872f0426580426e443b87ea4e1c05d44398e5e1c74116864885bf1b1416f93f083bb247c920931503b90b5628b8462818b031475e904f208e2dcc80840c585ba221477980c5214d059e0db82848097114c67c804b253e04c41af809308ae17c4038829f0196033c1f78d8b05aa09fc52b816685ab0d7c6c5811f022e0024680899b069e0ae43ad843b264604ec25991f50ae5012e35b929f02624c0c05b85eb0126115c07d86030be20a7c065934f050a114c71e956b08be012c16a81a108be38f41af82f905fe04f40a68439089626fc0de90d32a9222ca225d1f508d2302a16ac009090a4d144df855105fe21744b3882b00aa10d41df82d50911078e1cc854c826304c412680bb0df21bec26280090126180c30581e32616192c23b41e38262078c00486f90df6131440b86b701260fbc94882851815078e098824d0176024c0db86a282631bec22586b10c160024301813103c51ac622586a38c16180c94f80090df61ac4637834e8897115c225950c83c70bfc1cc86fb00121be425886030c16302c0f1821112b91a6e1cc88f483df1c7c38b84c503dd1a5e39e96148d234f3c45a45618d221a5c1ba85608d2f2b3c11bc2372a660d2c27892bc846f1a442b083750d4608dc47f87050a261a5c95e8c31066e1a6c528891118720d64405925526511a8e014869b81260a14a994697846e23fc004868d046e246447f469195161a442738b588d2308dc47f869116be1a24a31834b2a650cce3a18385066619f4a3d83588d2313c454545b58e8e277a2b0c56111b24af22b0c23711fe00242b088fb0c16180c3b6946306962e722b0c2370aba23fa11bc23716822d2211bc37b046d12462568490888b03ec2ff805524f50f1e6ec949b09d232d216cd0c9078e450489f863705b242942d390430b26534482183c70e6245021e3d04305b242942229125227e0f1c2d38d610f6221d43d792130b32349490780c4888b0b64852904307ea44fc77783ef0b1a169c01b8059225e031470d82d10cdd0f1e0e58eee85b3432489f83c70c6e0b621e3c3c705b3450434782d8878f0f1c821913f088a44bc3378560888b0fbc1e3c2d901f6410c89f858d224a01146b087b70f661ec440c888310ea48ec65c9133225e36e41e387ef084e3d6489e844509f649d42a2c50124b10b6682190c9227e1a448928d610f661f6434b869b1dde50c4a93912f00aa16d4641876b055a0b642a28631228200a423b8071246d1a6e82190c9227e1a448928d610f6221d42c683f3012644bc0148cb90c6e450234bc691224a1a5c77782792232410c89f8d610f6221d41f98cff225d1a5e82190c9227e1a448928d610f6221d43db87771b72380403b8083050a06dc01491410c6e13bc2a946918ac2410c89f943107de44ba347c0fb005119be2c688e48ccf163439184188cbf16342fdc05b04790e9631b8587074a15642fd41cb812600a2063c09924221df44418f85018e0de40e5465d8f961ff41bf44d99182136432ac00910a201a2322c57d05fd18a656e8ae28c4f17c4382457d8be215f4382462195c600ea2bec5f10af917f600489ca83d30bc401480d103d2540cb0683f5248107a6178802901a207a465394892acd0bc6155870503ce57246c8925b0012362c17e8c1b019a034c17845f7a8a60b144cb45f1801200a42e7c0931395083610682a28b6700a41554109844e04222bec1e70555158e825841d20a114562c989ee85cf3fb41738fe908423f92287c977036d04e609c897289af1d4498f44d389b6135c38b871f0a1e197a267c4d3042d113630a861717f90cae6ac86af26d50ae608e81b7133625ca055c4570155048e143824d0571039e014864880a301442268165099e0024073823100760ea409187170bfe032c19544cf8692302a22fc74128a911361a488c480a3014402682aa80a3115c0288070851b173414643f1859e568c18b439b84562762194c00f270a1f8218fc27900750a5e29a8704847b00dca33422d88ae00a20f9c6450b9d07660ec8edc83df0c7c138410f905216ca057c2ab022e047c087833b16ce0ea4057811f021e0ea438b80cb019e00240db83ef28a6302a087c0cb019e00240db834f05fa) (ReplayFast.packedGroup 6 0x1ec0ad807d1fd6003c78784a5023a06fc94b87b70f260e0208ec13b083a056c03d800100fa3fac00784a51e1e164c73e87b70f26047407d81970719047606a80a717c5003e7f584a5023a3fac09c86510ca646bc891800f1a962f7c85d80971cfa1ebc3e2828d06a252e42ed82fe801f0524004800f03be079426f92e5005d04e60208dff22e101f609d841d0002003c03d815b03ce04e41c18485096246bc328807d07e61cc48ce87af09860f5c00683b280fb164c00781e702720e0c25891af0ca212147878037048e1ed4438923922e1000603d815b0b26000474783f51e4201f41f785fb239901f60cb8213096a079c02fc1392a3900061fa8277094a056c02085eb0b2601ec120813b0b9639f43db87b50f661e4c3bb8871110600042ab85f90d321aac02f80fb0326065c03e419399ca02bc77b40018b261bac78184a51cfa1edc3c98197000208f202fc13b02b601ec13b83ef03b2129473e87b70f26049c3da88710f5e1d5c020804f0b2617ac2fa86390c6a19d42ab855b0c9e193402f8193032e3c0a0c9c04f0325017e094805f032705640df959c80bf065c0c984e91e2a338c1ee805f25d9076673e87b311061ed443884a50b26090402785cb21c61bac91c95ed0c9e19340ec8e7d0f6a21c425285570d4a1edc3c9800102b206fc06a80a7047a338c17d83da8703065c0ac437f8b26218a13bc3ef00f6090413b83f51d6509de0ad859300f609047f8804f0276016c1bf8277090a12bc1ff8ffe86ff00dc2c985cb004a3eec93d82472be21ed43d981bf0ffa220c7f095ed0dd60b4c1c0427780f648d40ad8593048209dc0df8fe1252e1bac3da88710ffa092c1bf8fff06a24aec6fa89d084ef01ec7918565246a056c2c982411fe2013c09d85cb08c213046fa805b006e091caf887af012e007c05387c50eae3eb41459249055a09dc7d4446180b6056c2c9813b25763ffc3fd83ff8ca2130c1d987af25290906027824080f704ec210815b083a46d403d91e507ea3c6c01b83ff033a457c44c92970dd61ed443882f52276194c34284ef18b50ffe09d8421083a46d40ad859307de17ec8e3407b8276107421091b520060fd478d819723ca12940ad859300f60034a4b407b827610840ad84251f163c6c1ff841d236a013c2c98461008239ec2e5824700f61edc3da879310e2056433a8557037e193c32686a501aa029c85e85151136185c168922c88c303ec24743ff82761084375918c82b704ec210815b21110ece3ab883f07b20fec230415b827610740ad906c85e314ec29c8c1a82b7056c1fa8ec482b704ec2128f3d009e056c120c4b50142079c09c816e82b704ec7d0815b04770fbc83b415b884a3cf41209091094a01dc2b685690b0a013c1e9815b210a12bc11d86532082052423f8c1b05e2198c32086890ce108ee03b931921221294240832f00b600d42e583b3092a1a6435282f1208208ec095928524961e343c987570f5a1d5444e85ab0b520ffc33a83d90dbe504a178d319090235fc848804f0bd6052423f8c1b0cc6190405780a720be035437582f116011256252849508fe1304afe84f2892b1294820867302561332240c6b706562bfa0add091094a056a120c4251e7a013c1e8824107de1214842907702b704b401a819709862dc40ad413b82764f1a125c48b12a904ee12591a7084e474c09d8ff719ea41fa1c6c00100f504ee72f804d03ce04e40b7848516b504e609d81391c21092e2408ff720fe0e3425991cf096a474c8ed8495006e460c125948b2c11120683f8481092b0fd478b448f80f6003435d44818b260fbc2404489832e17ea1c6c04f07a20fd483f83ef0b0a15b478b91c100b61224247838d032e08f21c6d1db23a61ba424e8e5f0bd63fdc24a81db03c21c1494b87b502c203344388b01071a155c2748c98892b38440b7448fa382016c24484810d0e3fda244c0fb24f512060cb85fb238111de050894488c7164491d410f8e56043a162c019058906ce0d989e4889701ac33f42cb8c0e0b2a0eec45703b9112600485c08877580c58341eb90a207aa200c457080110e61a58918881b115c06884018556077415042a78a5e50841538618853f11041a592ae847f086410d821d1419077607d85dd053e08fc30694f705961adca00809312ee059c1fb81dd11661dac22480c483bb25dc0b39401050e077435b840112424b7c5474401a5be27a211fc093053e08fc4bb8166847f182c2ee823f13920a7c01d93150c16302c46292e127c2175a1c8c2cb0c190b961728391080218240388029253e182c30183ef001227244cc44018052012c01480930a1d0e4630482e500e200a404993e70a1e2ebc2768a9c85cb00a46f0860b0c0600241728e3c82fb05f43a1873b191105f6628873718a9051e7d1817d201a0e447f78d530fde538c4428f2b083a121492c849f1ff602b6a5285010aee02b42408dbf028d05f60be839100e23f547f78fa30b3200a407d80931d6e06748fc43a5a4ba10321c8c21307ea3ada109cfbf2016084c806863707de3fcc3378fa284271a3c1f78ff328623e8a0bec3a51d6e08b48068fbf08023cac805817d1fe60e44215821288033e8c2008fef074a3adc318900b0cde0fbc7f94401845a40341d28eb70c62220401b82470f66220c91d8ffb159a0efca718885084e401c242822d0c92))))) (q (q (q (ReplayFast.packedGroup 6 0xd2c0be80e3065e046c1698c530cfa00a4aaa8c3103461b0ca738c49267a5024143824d024d09065238a5114ce299452e867d2899054e07f8203051604fc0a9824b029a046caaa8add05560354027892b05f908de10180d7067a039a101c2370482144c08d862301ce0024321809d0052114498f95c7240625ec9d3829f041203cc101896708e20bfc11f83cf01550a7e073811b267e19e43b2846e85230cf4064424181fe09042b0823701ce046c00488dd288a25ec014820b263e0b149018ae3050a0cbc92b424181ce046caaa86470c02181c3118009051e4d9c947820904be140c1e5865b06e508de073834b042300244fa41c1843a2b620cfc0e702360d1412d868b114a4e2c04380d681ff046c5b3811b01ce0d1c07f418181d6002410841519846009c643408781d600249fa825b03020a4445d80872831035e06b80e7023603fe2aa951924060a145ef85b281af046c07380d7001209f412e83690522270c17f40d782360904073811b2982035c09f82370d6e039c07f894e81af039c08d94e1027e035c35b8848829f30541698c2282171a3421c40d781ae308c09f8c5101ce046c0149555046e1adc643802701ff093413e40d7851604fc11080e702360b4c60a80d700ee041413d824d0052576caaa8c53046e30c48f481a30fda065cad340d7827e05dc1c482d313760a2c11080d71d7a042c3f6879b01fe067c0e08ef08217039c13d824d027e0b4c8f495db18a503fe110879b03f6067c06c80db02a2053c2e240d7827e05dc1c489bb0516088408d80d7033e05340a8814f01de08dc61881a302160a1c1488bdf01fe0a7c0fd87f8853f068c1ae82db05ed03fe07f80d901b61714797410b8346088408d933d1892037c3b38783021602dc15040d7827e05dc1c4828b0442046c3cb87990fca1fcc16180d701df0a3c077829e81af05dc1c4811b046e30c40d1878b01ae4e24164870d26f10b0e390862d1892037c3c581a1034650a461842bd88fa0b4c530429f97be056a145cb5d0c3a289213bcacb0555092e63a830d14bd09060149554847f175436940e79aee039a11ec52f0d0108d63449422828f077438240e7976e051c07392a30076046c0759567269e4d9c143896e81cf08f408d874d0c46039a0a3c147033a051c5db8235047b2ca47a3423582364d3c0ee891c828f4a8c5db411b828e08d40a384f9028e046c59483a68237046c0a38b2918e5046e08d82d1145e051c5958c1c8237051c08d8235953a2ca4a7f411ba8a2051a08ac0a1001211dc08a811b0b3e021a0a3c14711ba08d40a383a309e255841d341eb87ee136c26a84af096607aa11ac235028e237211dd573189d08d622b823509e2051c513423595660b34507420b88ae00a4a36419d8c121d243244147833a082c0ce814713720a7a0a3c147059a0674004834b046a27d451e423587aa0672109c34b25bd018e3a3834b0872180c0314147833a051c105c3d5041506765168472828f095c14f41019b1a48bc96b40ad9fc204047f18147033a3aac7cd80ad1fae0fbc3378fd8833b02b41fa8fd6828f18dc7d840ad9f3602840808fe329c6349c44287ef084e10747ee84851e4e3f7c0568fda820300a4200802901263aac0ee845701f600247cd81011fae4f9c2cd8147009610c42cb870300b2016c2228453269e3e9c7ec92d71b1a1a5416241019f360efc2cc810123f206747e44211851e0b1c161825d0e423bac4f3837083bf312c63085f518b907661c5886a838b0a3c1b582090d21066e000908e832b2b745ef82aa83170b4406e88368273003c8dd412d85e6062c57c40bb8ca204b426181388143028405d824d032a0fd413f8d00832b028405d824d04221c74395827d07de1ae426d8c0a832708fc511819482bf10042d9415b80520a92050c0a102b616ca050c0b70141056e049897682b3220c23140a181422d1a09dc03507c504e672c9498825f34b4b0a412b88ae2a9a094c6eb2499049e3fb938c823b08745f341078d4e051a080c22d00e1025e31b88f080fb185c15e4031867e0eb2005c00507de003c2168097001600c48e3932b082e41dc8e2848b261219443da8871247245ea005c00b07de0fd478a400b80fa10b400784a5032e0fbc8e391c50a0212bc83b8c1b0fa204ac005409787de473203ec499025a065c3e8823a80630fbc7f84005800a3cf200bc417095e0f4400b80190b85001600780311e520fbc7be807d1f26164c00283f5012e016c75040058b26121425a84b31f163e1c37486510496225444f883f0f7211940028246812f0fbc7be807d076208d468a83f907ea583c7508567006e0e4c1238f610f5e1edc3e287570eee0f6492483dd05ea10dc2ac85a91eae1d9420a8f43012e027c3aa828b025e057c07281070d5901f626084c31f0e12cc96085692c1d01ee3bc819a80630fbc7be83f51d42065c02d85930479003e09d841d084a00047ba815b0b26003c79483f507de3e4c7508f7d006e016c1c98f612a5a1ed443882f51eae194c7b586eb2472316c277823c801f0fd41f78ea109123df2000c00f0062056c09d841d000201347f591bd008e45c42c982470f66220c2e595ed0dd61ed443887b70f263c3c252819702b2049c09492390aae0714327864d0d4a3c3c719859321e218d41c6810125d9003e09d841d000246f409d841d0002) (ReplayFast.packedGroup 6 0x1ac17e862703ca1914018840d264a00840f480cd05461674036814b11f61b3c05085e504de25c20a5d32500620d3c322406d8ae2249c1a7406b8be20b62018c009062200c403682ff0146079c4e1835f00d61d62036c0310622028c1008209081a002403681e702c20bd43af835f10ae067a036c33f00620c4405182010412002417e852103da0c6c17485390a7600bc036814a80630c44107820104124c9402682fd264607b417f82f1006214ec5ca4311801217c406680d30e0a15d40bf430d8b4a427217dc6b3254e1a2c3d342f3801203b2166c1e700bd0b1e0cb865e8587109c01342bd8b2a37f495a88130ab6489215cc457069e0bf43a980f0856f0bf417f833f014109c69a7816704e10abe0b08856853f2094a36912a852313fc22a897a85170cbcae186051d81092e823842b20a1060692f856f24be24c40c04245844e4862120c58108120ab40754147918e051c1208b29149909064638257028e03ac1208a1108824abc1a588c6828f231c090814684832de459588c6828f2fcc1208b2f028e2fb45bc83c1118d09060a38bed118e06fc29683490442151c8694221869257d20a3c24117fe4c9c405925501d628fc55b82212652144c0148705028d090646380eb147e1d142288bfb01be4d4403b95db16f108de03882aa84333c8c1fb4147980622bc5f940eb822a086412b8b79175e03ac01d9567046e2c74550822308ae2f143a183950a5a4a6c42e8867111220341ce89fd1356051c5e485f50a3e18645e188b91725051e0a38c6f0b6908de58e839516ca0dd40b48b92822b1004065811502cd086611b8219188609020a3c147064909061ea8ba0846f13c4485421998be2d9c6004217963a2e8411e8bc8842b09fc46f8284814302844bf41e38142078a0b3c0a102cd080e050869a83e7028426741cf81420ae20e1c0a103e506de05081b68383028433b40af814202ba0cfc0a10639064e050841083030284122417f81421e420bec0a10bbd05c605082ae82a702842b940078142001a0a8c0a10b59053e05086b4827f02842bf41278142152208dc0a1075d03fe050821681df508c234931681db02840ed89c303c2001a073c03b00a2247a06bc52f043e50849358a9080bf028402f4027804e03fc07380d70f92314a06bc02701fe2362043c97b058a5112013c11b01da115c043802712f6035ca2240ed810e046c07f8027081a18ac09f84ef057a092c06bc029001205ac151865505264f8497093a70a0502fe16d937c810f1f240734027829e0544013812701ae115c07f80ef02fa046c0768153070e05c410c81a3010e30546138c252872308436180bf0cf6202c40181fb29021fcca05408782a203fc06b845701de049c01380ed02a605c410c817d01ce046c12d88bb0c1e05fc3f987f510060604629839d065e22940434181870e060462a8c4d0d8619ec4374181866e55620bfc0d70236039c12d88bb0e4e4a04143815301fe115c0778127004e0544076817103460d7416d833d064d05c60be80e702362d745a48b6116722d7c5ac8223056e0cdcaac867b16aa5134401415381da054406b80e70236054c12d9281051e30ec2748c3682a7009c06b80e70236060460840ed804e035c073811b01da0604073811b05223042076c19301fe05440a98027024e035c22b80ef02fa039c08d81711692088c1ce8b391006096c3bf87f301da4a020b8c19301fe05440a9802701ae05c40bf4193804e03bc073811b0522309a0bfc02701fe039c08d8291182905c6073811b27f6200c3f9938d050e4a0412d84f11849054e073811b065e03244244151804e035c22b80ff01de05f4073811b15162bc456c8ac515ea0e1415b825b033e2ba494082150c2a0a1c1478acf0d864e343f987f5100621bc9fd867b065e0324576402781fe035c0138a8b038203bc57a8ad908ae049c0be80e702360604567815107aa08520a8c45715e20c0433e95b102a2200cac341518fe6046c9c68287269e183ca40402781fe009c46e814f81ae0f54073402781ce035c09383d5004d049e06b80ff01ce046c0c08560804f0cc411180d708ae03fc077817d02360e7440187f3004e4a04143828f09e22d7c645938d1875009e19880d702ee115c07f80ef02fa088c1ce88070fd22014444880b0f42200c1268027295e0c545af8c8b05b61c444eb811b01d60ab434885af187503be06b80ff01ce046c00481810ac203bc19281c308020a1c0ee824d04ba02dc2ff8439024e2a2c5a4802716bd049e180898908ae046c0938af115b2085456781c12b0e19f40d188071016200c07e87e90f421fcc0b8817f0622073c9b28aed05b6053457784752c2d049e180898908ae08640bb88dd004e049c61d81a301f9049eac3815081fb201c40187e90fe6565c18a40ef81fe046c07380d70302158419281c30802077412d80b7087226246088b39182a309410e955910161e846a880e38a261c1206bc0ff01c6046c10181690ac2039c06b833d05ca0aac56e936d02a602b2071c237040603fc0be80e30516035c073811b069604fc07e8a4714ce295405f837b004e200c126940904fe03bc12040fd81fe080c07380d7027e064c1a582370516046c004814f024e31445cd8c8702a213bc126847d049603f413f80910abe00a49d3802508da11ea093c0ff01ce035c09f81770712)) (q (ReplayFast.packedGroup 6 0x27c1808259062e0fc4202888b065e1a849378869254222dc1ab824d03a22b3a04fc61701ba2b64113838515e61cfc4808905004e262456283591cb64d4412283331016200c04c85d3006649bc45b824f01020c4c3b7817b013e07ea12cc61701ba1cfc35785b906b24d441228803006649bc45b805912a20962164c3f50d6e009c5698285176d0ae63c1870b26b50ade1439364856b024c1b34195812606520adc09300520652091c15b02460a02158cd0f0332262445f869d03a90a866be8866853b28ac5c782d3172d02360468b8e84e301340af42558052094e22b804a8203114c08083f684071dac5e78c8283df1a2c9538bf083c700840b641b98daa370a0dacec7110a3c420c2c7192add054615a81fa829f009c87141419a5212f2098c07307ed03c60788afd059e242a078c0eb069903a60e5878f032e221477940c5866e2bf2000c001201102d656c8af1141e34fc574409d95961d7c1644065801201947228d22812b14246db960080e30b545d9852b17a9017e00791e280ab42cc584404b8036012c35b401b809600a4049828500be006c15881dd01f603142fe82a1016e032c06782ff282e05344b3805500e227a499792df013a22cc77a9245209901c6490896b2aae2c9202fc04b280200a2025c04b165200a4025807107de006c15881dd01264a640a08717079e0a840659453036e302a025c02900360b2c38180b500e252dc1c882b1018a012c3a9814f0bb20fbc01481dd012606dc1a781ef00be1b5c078818502820bf424283cf101224d404e89910df9012e03880290126006c1658703072217640db8699016a0fbca5b82e105622e1c0ee80c512260cfc025805f013a274c4f48449079e050202fc09501a23672025d5ff10fa06d4320880905f9006e305860300be01c402583d100362724305805f00e200a402583d1003636cc1f7929f012603140db834f06be4c0c7bb85210b6e205a025c0290096100202fc2ff005217c40ee82a10096017a062c029012603a40989503018a1bec37c81510012078c40b40c5805203a409885f10a8e12c4a8184850d6e500407d809307ee114c1428255018a094c459415182a20fda098c2ff01d317c401481dd01260b2c03883ef2a06080c09883cf095e150c1c882b105c252dc38181b926f62cdc07481fd040e01d414e833b04e10a7607481b7170e0adc15c4203aa060b2c0ee85470a7e0f4437d932f003631bc101848c84df0a74137429f809e057606a802902b9092603693ab05a61eea10ac2ad042908b602382aa840b2aaca308aa683eb150cae384a88397072c7e98f990b2608b47e583f50409072e7cc81cb1d5207d4116cf99130222120facfcb03ea16347e842059d5207d61f78fcd19fa3f420e9c1d32c3906f61bb88c881c3115c00481bd0052082c070812d85562b74069826081c306f4105845108ae00a4116832f01c200240108d0f131204b4155824901be2b7405b80d300e609f414280f904ee01dc571945305ee07d40a485130a56149425c8204853b2b0c19b833484df304c61a42498e8a245a116c22d065e263a0dec32f042206f4116946d00120aac56e80d30aea27c2119caab066e2eaa0dec32f256222ca0ccc2eb155a530a0c4d5a510f105b654584f116be05b435b8b5e82db0d2c58d413fa1e6340c87540b583ba4d3a051c6a7008239f46e387b50ab621c4928408d95320cc45c04087804e325a039c3ef08ae00a4ae380731c2204fc22883f304022b741518da5010e09fc96b844b042a135c412828f011a081c26893730a8612e405a408d88ae135c119882528da03fc14f816d0379021e22b807307de023401482a31b4a2b7406a8e111a4604fc2288201014607f410393af069e24440c48c831a6e021a0c4c1fd275e082410382a315ba51b44fd828f07da06f4895816da84602d64c8834112f5028e22b807307de00a41518da5050e2b74ae38d2308a2028c2b883ed016a135c412828f26e6150c4f9896e816b15dc486829c8147115c03983ef011a00a456e80d5027e021e22b8029065e02ac2ce89110a8e382424f9615042d01ce1f78457011a00a474480d3019a0fcc9d881bf027e11441008009016a09fca36802125ae01cc4ed82c5024a021c23a84130a7a41bc1738cc302aa128c05140b5869e266c605869513e1028e0cb830e811b11441f783f304924b5c051845107de0fcc12492d7016a04fc100845702da00a4a3695c7050a4e04641818909ae209414f808d082603bc462408d9c7a267417388c50332023454384850ad6121a0b6c45107de0fcc124930b25ae00244c28d8f050a1daa09fc45107de0fcc22b8009027e09240b680ed26d905b696b80a38146029c99f828512c504fe1f7820104de115c014859d015607840ed800703ce002407682f5014e02a409f82d905e223042ce83e50c921c540b685e885e3134418442d9801231ec26886e084df02ac02f4201845a246a0f8c0090b06271a0cfc563208d052e3b282a2814300dca9b405381a6014a04ad3e71b6607c2047c2ad04ae18ea036c09509ce13c4632406b80d6262c812406b808a01047d940319f663edc20e8fbc80431914018840d0afa0084035853b011e364417e82f109b101ae010840d011e1c12018c5f1122100861a58645004224443048021881a4c9401082ab081a00c401489108063) (q (ReplayFast.packedGroup 6 0x1162012c025090504ee02d813a81670d147714015802a02ca050c34705fd011602280a0805700ac16240eb81d6051a0bdc0271d5905462c583c2829b08a428c41338c16064a079c65903e5039e0db834e81cb3e44002842881c74cf4233940880cb019459280e717b6038c5cc80e517ae1b0c1bc821f038503960328b2501c62e640d180e717b60de439c845701e628da071c0e700ca2edc0a6813308ae039402880e282672edc0998b7d01ce2f6c0328b2512ca28dc34e80dd17ae4e5c54980290ea24ebc15581fd053e24342ce81cc81cb04cc5be815101ca06a20a8c0e700ca115c071823107521c545ed8b25043e2f5c457814d0076219c5548299171635f40d0837103ba02ba0a6c13301ce01940a68a3708ae5004071414d96fa039c5ed8065164a1a7406e8bd7272e2b44549413381ce2f6c0328133164a4e545d480e306f6115c51b817b2695039e03280e7029a05440c681c51752071c6f8828f072e367c3ad88b2838f039c0a88bd7146e01941f48b24838b054451b814d01ce2f5c0328b25272a0fa20c6c2d72b9d05460a680e717ae4a7c5d48151059e05a45be4151a53e2ea40328b25043e05340c69327100649bc1cc936916fa07141cc936916fa201c3f4880b031a4a7c5d4838515520a1c95992f70eb6068416d8b8b295e05dc0a841c5a75a06a62298bbe831b4a7c1978063116505364618b99176e039c5eb814d17524a7c51b8065164a1a742968b7d117a216cafa884d067601e45e993631c8e0fe45df81c9281105360328b250346039c22f8375176e14b41599257029a04de19782fe81cf039c46240f39ec62eda073c0e717521d14304874900ca2c9410f835b077a2f4c1d585510f3e2e62073c60912ca4ebc0ff88c518164b849f093e90d2d01e636685351121019603c8ba900ca00845ed80e716fa03cc4238bb681cf01e45d4822b00ca06345eb802117b6185c2d88bb680f3039c51b822900ca06345eb802117b600a455482ab016e2edc29585f50b6217b4818863d0c2601e46e34065831a2f5c0108bdb12ca04dc98892b10e2a1c640738a370ffe08a49ca8b9906761b0c014815f054602dc04e80d3050e2edc29585f5115e216c42e87f310560bf421982db29720fe41b2806503522f4a073d2b101a2039a0e1cbb7037314acabb413797ae2ea4ae782cf16fa00ec09b418d80422f6c22b93b1146e2ea45db818d152603cc07088c881e7259477681c527260bb40798985122906360108bdb176e4ec45d480e10c35062639c921482f703ecae78029051e4cfc10495c72851038e5eb8b2517522f6c07185f52b8608f2071cbd7164a2ea45ed837b043a38f48b588c90c322f4c45988b91731032630b83b8816b0bfc13894168037009c00d80b5287e05ec56c8af502da0dec9a540b580362bd40bd8ad9031202d41bb8acf051e2acc071839b01922bc4480890525361e142068a0e8313038c0bd8ad9004e4d2a071c0b5050e05ec56c838501922bc400d8af50e6e009c28982730a4e2bac07184370c2a1d949ae8b5126b21af42348acf15da0ddc9a6880b100620ec3f9886906c613240fc844281c7006c57a852715d6144c07180b71b39038e00d8af503121b9437782730362144cb06802702f62b649a688030fe6202c3c380b5050e006c57a80c915e2283c41b85f303f2038c559418995d202d40bd8ad900362bd40648af108a6283c0c4837703722b3c05b828f031a2aca0c4cae908a6283c00d8273031202dc0dc418982f62b6400d8af501922bc4013934d0be62acc40187f315921c3c05a82870e6e46040fc80e386c637c456740b5816a06e40c4817b07362b640648af1004e1744574863f0c2e038a0dcc01b15ea149c57585131b3906262f582a9016b05ec56c80c915e2006c57a8737016e06240688a0f016a06e474680e2837302dc0c4801b15ea032457880d1016a283c3778da101c502d6507817b00362bd40648af1004e2ba405a93d50dde232a0c4c0b702f60e6c56c801b15ea0324578802703722ba430a85d125aa2f742938a0f03122baa0dcc0b701922bc499e8ab3031a0344507417b82f6514454e417b80362bd40648af11202241450781b9272a2acc3c29421265205b429395d902f62baa0dcc01b15ea2b3c0dc816d13da186471780d683734ac41a38a9c82f705eca22410980ee04220c4c01b15ea0ddc1bd8acf02da05ac0e340e3a67a2aca00dc2e50372006c0c495c315b2009c04fcc6b0e09006e0c4801a80c75624aa48693085d006e03180c9141e006c32281b915b22bc417280e30ac2555404f8ab281c7038c71b40639206018c0dc89030386262420080cb019e098438b871f05ca1bfa0e1c0fb0036009c172809321ae3b3c04187710f621cc4810401b83c606e456c832f004e4c9c405925501922bc43a1884115de2c2c5758d9f0a26006c0c48af280371b3434c8879003603bc38b835a83734e7c54e418985ca2472064ca9d09f2009c56c874503720cbc0e1828b02422bcc4c494450d4206249f994ef019233145748aef159e2acc12686c71361070e0dc832f052106e656c8027264e202c92a874508ae283c1138201288a25ec0dc855102f7240c289827308d2171c0bd83cd096d06e6100944515b2240c0138d9f0a26067430f81c31b2505ee13981b9287d027e30b8ad9044e0e14579873f004e) (ReplayFast.packedGroup 6 0x3b41bd8e6a81db0e54032840d08ae13c4540823d0a5e0cbc979934b20e2061c1dd80ec830f10341ca956b00ca13c41538a8081db03b454c418384a655520aec33b2801044e08a819c811b25b41bb808c81cf0f4c5ba4051822a060c08983ef04a627e4049805101ce0572028c09302ba0144057418387de310c0c6808503fe083c0c381830342024c4a9836c8343044c0c6866307de02140ff819d0306061c107809306da095c4a5823911d9067622b8068831b044c0c68c43077e2ec44d489590162173cab5815f016e10d43e3886103110636095818c832740c488b911301463ef20c6c06502260fbc129869922ca27e40abc093253e039a089c3ef022606343318115118a01941e783cd032638f40588065118a114c049845709e223b454f840f253e2a9407388b315360fec6cf89c502ae41c20c9c45709e208120c6c1130126059c605411388ae1adc0898069031a2ec42fa812b1351063635b811307de024c22b80850a4607fc10781870306131c1b64181995625f20bcc72909da268a0bbc00f192505c6142806482d31624a4687da828b02640bc84028247012c9b6411d84aa18a2089c093036d042e06e82d1107104262708a1a81fb092c79740df83f61f4c03e40d18bea14ac31e40c589c613bc53a40bf96220fc456040b384aa0a8a014c06901fa00a4062832f072a051449e818d021100a60148c9f069600a464f80090216048a014cafd192a0514537802916c6086c57e811d193e044c40387e9016602fc068813e8167047464f8113100e1fa44058afd070a3284059814514de00a45b1821b017e0cf406f40b395fa0514537802916c6086c05f80b301bf30ac0bb80df03f5047608e85231941048e650811d805208f45b141138e7e0e540a28a6f00522d8c10d811d27f60e745088123194100a60b4813f028a00a462e81450302044c50880212aaa32840de8c3e82d357649494145881a05141978169280231720b4cafd066e01a41ea8c9e828b051462e8c4325250516582814515fa05c42788c9e828b2d8c11e8ca082670954152412382d22502089c61b00423282068c0c101a102ce099806915fa02cc64f83370246044c61f4133abea3172091c64516c6048c01083e12195048e1ca8241067a06fc05a4113a952081c128939c81bf037c07ecc5d16524a4a06fc1f703f229bc06e80eb01be32349f78c3f2812093499e828702262d8c316814506020e541ba893d001203f445595591942327c09984388227060401085551942317439d837701fa0e7205fc1a3034a30fc64d88b92c2202fc615410994de002434c8b2b032631745088ca1044e0674084873b187e0e841bb8803228641143ed858d0f6221d42df85a30b425202084c19d0012064c650869902122d8c1bd81a0821306741ca8a1114de089c004819319421cec1d0880324de202c3c380eb01ba00a40848c8d160a2c3c1ef808510a2584c8f981870caa044c09141a1a28641143ed884b0f61067653780eb01ba0e54508822700120cbc0c080c516c6064c650837b139e24f4401868b042630fc36181a327f9064e3468918818b031464f410981ba0aec1db8287049a0aa414080b702110636a60806883030cbc9588c5d001224f457e833700d2327c34582550259051612f9408823708240fe811b028a0bf20bcc5f50cba0a3209fc13f175e0d2c4bd413f8d6e25ea095c255123903feaf7816c81ef2ca407640d386c20ca409f40cd81a603343174069a7522a9c742818117b204ac51a8229176a02c40c4885d10ce49a44068069164619a45cb8b29174e03dc4e78bd11be228a2034d5d9174e04ac51a822903022f645da818910c2482c07f8e4116f60024553816b031a2f440bc806910a2221c04283e7130906360b582fd0a6e37c425d8ee7297103fe05b80ff0cda2f4207fc0b700d304ac51a822903022f645da818910b620d40b58069154e05e49568085177a0f4c07f4179825628d4114818117b22ed40c4885f0fd22f2c0bc818d0d6d06060c0812b005224720c0ce85154d03de0958a35176a2e9c5ec837b037e06940c094710f3a1fcc42683c5177a03dc316933d26ce0a1ca21412b8256064c5d38c4301d9064e09584f100ca04840048253176a02c492b891d17b20dec2e78b22831b0cbc19f8b8905fa1a0c9cc418181f628a45d38bb50e7602c46b241638fb63584a398fea812b0254155416180960aaa0aed165024f1adc0324005800a3e42087c8cf169503fe1fd843e81e734b40ce40b181620084859852b0162144c079807081eb08bc0d88531009607b2079c16b135211a425d40b1950e144c29689bf134e1b3405895d31cd502c654080290d9a139c58f84690a1a47d422980b081db13c403240d18a664fec1bd93d8812b012c026815c80972b2c066804b0012076c0f08161024e09fa025c0d1019a0024026804b012a4ec41a782f500522b2ca368c3c812b033401d8009012a03b41fb409587de025402680cd0012514c0258774812b03340268459009607840ed803b0012079c38b871f0e4e043c07f816b02c2270c0b180f3083e03d404a818081ff076c0f080cd009a1164004857501fe058e004804d055d012e100818d08b2033402592a32b7e058c2278acb05ea08320b1c04d03b600ec025800910ae03dc0b1813d054608641b784aa831b03341794147ab4a)))) (q (q (ReplayFast.packedGroup 6 0xbbc2ce81f0830f061c12a82ab015a06d69d881f6815b010405681b4830f061c020834f0cc6302a0c3c04100ca058456880ac82c3010403284f10389049ea2583f502ed02b627881d080a301942788a94808308040208b29030d01061088255008205840568b29024e0844100833f05fa52e402840ad808256fc961404183da07fc1008b29042206843eb80ad032e01020ffc2552aaa2ca448e89e883db049c1088255040209c41078236824f084419f8b2904220954aaa83ef0402095448e81ed055608040ff86c300d21cdc1df8255065e02dc0138095016217d437b843506ee20b417e8b830fd20b6ca5c94072c262e8c169812684230be417f813d04e209540af8211042709dc1074211ab6e1b4a0fac38b01ba1e92003c007029d067615f8678820f041c7dd415987de409a052d06f05ce106433387b3233646fc0ac91c8812f095422883f7041202940ce81f5017d01167448045211642248468ec3012e41aa022c045048e1edc40c82110426400c6b791b48427084c0988068842718dc2358d6f200908467868cf51d61001e0038936801300242fb420f800e5672106c007049108260039618804b00240124095800e02520a3c007028d07fe003829c83f7001c15841f7800e0a7a04ec009013907ce0048984825b002409641eb801207aa0f7c00908f501be003806e83db001c23c41e7800e098a0f1c0070641078600391ec83bb001c22541db800e13720e9c00713810746003837c839f002442b41cd801209a20e4c00707d506ae00381aa838f001c27a41c5800e2b9a0e1c007127507060038a1e8107001c04141bd800e26b20dcc00910fd06de00489da836b001c3ff41b1800e1eea0d6c00709f506a6003936c8347001cae741a1800e3a2a0cec0072c01063600481ac830f001c5144183800e343a0bac007115105ce00486f282d30024a294167800e29ea0aec0090c49055e0038e1082a7002428e40d5800e03520a7c007142504d60038a18824f001c5194123800e28ba08fc0071415046e0048502822f001c50e4115800e29ca089c007140904260038a068203001c52040fb800e285207ac007141103b60038a1a81cf001c50140cf800e2832065c00714a903160038a16817f001c22c40af8a6e03d2041c8b1018a04245094041817e00bc2c380cb1df6010474e8ed10c6e3afc65887b110ea0fbc65c8efc8083001c75f82551e0a3b440418f01004e010477d8d61083a1edc77f881909f6243c622404181063c0412a8f05005e3b4431b8ebf000e0a7c0f38f07015a129435380410b7a156c0b4408384aa3c140178ed10c6e3afc00380cf1df6009c21080b11dfe0a141f780af01063bf2067ced104aa0b0c78240cb9d7e56e478340bf84aa3c1205dc5e718ed02a612a8910810b003c78f407580ea09548304075a78e00bc2c385eb000e0fbc82b80a920ba02ec791807520c61da43828421093a1ba465190590d6e58040579247010a05e205dc02f0b0e0fd475f80bb09661da40e9905a8177418c01783f51d7e02b401a81971b3102a601785a507ea3afc83180a9090a12d425780ad0176416a054c769005e0fd475f82cd015a00d40cb92b880eb0f34831849d027d00be12a9193005e03b41fa8f03005e02dc12a9193232a163c0a7800b00b6417c871810524f500be065914304aa464c0038f6b01ce02bc05680cf232a00bc00b918906fe417a017c0070196450c7b580e7015e02b48ca84a5019e0fd478181972c0207a41f7804f04aa464c8c686e916020f3425d827308d202bc92388f9015200242a782730302141c23880f5040200bc4ad845900ea02fc13583a4819f033c7b540e784aa464c007814e8197039c06594f281cf0cbc07340ed81da45c2065c3f522e2417c07d8f6b01961fbc8c940fb87ea033e067917081db10ac0a740cb8bd6032a073c921024d033e00390e3004e032c213918d001e02a41f580ad232a528482f40cb84aa464a033c0cb04aa057c11682a315ba09dc17b80e100760844033845700120954a3683f308a20fd41309453288a1d9422588cd02fe2672065c27d0075018603088a0816b037438992ed0faa0c0c45b40af8152048a049c17302ea1d8a041c6670159014692c8050803b178400e4051897a0902003c15f000e09542068093022e047c05a8051038202ba028c0cf022a020c00380b502ae0e6494f80090196073c08d8bcf133609543828d91081a0144049853502a6537ca518961020102d612a891d0105001e17c82ff027a020c004840d00a2024c20080b5023e17fc12982a30e0a14d4a08800707ed020e0498167081a039c0418c43022603b420680e7164e020c621956b0226094caaa816d13d22c5c36181b881db2c9cab584572a1e2c5430b85b102d9039e073808318862eac089840d00a2024c07689e901f631641fb86b70a96124a076c0831886039c5d5811301da04d40c18c58826b367c2968bb881db0cbc07640fb8dea2ee2076c1ef12d9039e073823d065e1adc04140e7a842216c42688350106310c08980510126114c5cf8b9d078a17d45d28619171e37c407383f6810703b4032930f081a044c3a080651f820144049845701f62d9c0ae825508a613c454088eb11de2a5454b943f0036081454f821f284213ac33e8135036a211492a81d90b7616e404183fd0d7e53a2076c96b081a) (ReplayFast.packedGroup 6 0x13c05b8039065e11fc0a4814702a6073c0f9834f02fe00b412e84cb01d6077c002811480df019c12a8085009e0fd41f7802f009607dc01093110e9e1c5c38c895f02d20602036c06704aa0fd41f78085005e012c0fb8021009e01b4988874f0e2e1c644af8009030101b6033825507ea0fbc042802f009607dc010804f00da4a8c4af81850f9226a2036c3cd00ce09541fa83ef010a00bc02581f70042013c03784af00e60602017c039005600bc0368ea5020e533c7da407382e6257c0dc406f80020f34025806703ee095404283ef07ea013c47c924709760bf40a4866102ba076c4af8ad5054600b496c82651eed01b601c802b005e028c77082c721fd00be88a86eb005d019e1fa86b715a605c202fcf55085a444202dc1612229014e0f482088033095414b8053009a0bfc0008053009a013c00c80bf00b61d2c12a82fd028256942f7405b800204ac1a781470281014e12a8021041d012e00080be808f00045f085f504662c4a01cc04721e600e41fa8ede808f445c250832c807340c48898039008e445a01cc039061640c201cc039222e40c488980478d4e0fbca6790fc807343cc8188599008e3ef46b7881b0f7240c42cc8039048d011e818804b008e43f402980d315ba0722029cda50545012e87990310b323d4c0258c4510361ee491e404b8942445a023d0f30b32016c042839321ad0006000815e808b14b4087402593020102000c025000200ea015d03120461bac819402582620804000802503ee00ac02781b5069e2b94056832f0cc65114054806d0c360602015d3b10402012c000834f05d20bf2012c20102620094000804f008a02b43118de50416302c0158169040629b2022c001030d00960008187000202b43118de5004a011c13880a900aa013c12a80530a8e0112023c0e101a900960128ad1000202b43118de50152085c0d482090a8e24e2012c001015a188c04e82fe8003000402f8067050900060af8631004a02a42a3852902ae01cc02f800104aa0a1407c8047056a3a24043816f0149017e02f825502be021401280a9000218c4228807300de14a40fb809705463a240438765014901be0af807304aa02140128201041601bc92384db118101be037805f82be009405481f908a2052c0448e4900be050c08e405f804a0804105805e8113057c0ad802504aa0214100820b248e017e9cd88c0804b057c12a802500be0a14042c04b009a083a02fc15f004a017c025815a80bf057c012804d04aa019c1074025804a0bfc1fa80aa804b01bc0af8085009e0954107827f079a01cc0448201004a082c47c924709b6017c1518505180a19e2044c15f010a07dc037815f00e6082c92384db040202a412a8353030101be0af827f00de114404481e504aa0a8c0f981dd02fa3a7a044c15f015201cc04b40858262057a03fc5a70619017e03680890361001606e8e4105720912000c08506961144000844700be04bc0138255000200141f780f3010a032c007812723b2472c019810500b6026c03f87730efa030c0df854703a212bc05c400180be0fd41f780010109017e097802704aa04cc8dd81390166476420d805f0546029c84781c91d4e221209cc255025e009c228844702ed04ce0978027001e02ce2288765016504be2288255025e2eec09c813a825f02141f783f500020954228813b1ea2444c31881330eca04ba09dd113076a003a09cc25522261144042807300020fd45dd814b001d04be88285cb048640ba042c2850416019c042825508a20fd4957812f01e604e415a83b4827305dc09c800f23b2106c02f819b0f7a151a097d11321e2003c21582b51ea10216164802717750006042802700023b72042c45104aa00040a5808480030fdc027820108a209541058add03ee052c0b481bf00964804a22800f000204ec8e54111827a1882020c11100824334823914f04aa454431b82dd229e0fcc6d6914682230fd4020cef7050a3b3c02080650d4e3be2065c00f000a017c21191d880b3016446c820118a5016646e8b9d003601645f58c6909da1a2409f802b254608fc05f933d079e09c41ef8289229501660658229004e0e2c06e801b025e1e2402c811103221e92097c0cb18a231a446e81eb04aa219c41e93291b36144c624812f07be05344e64059804e032c4dd89b718a231a446e86890c2e03743a082290faa1e2495088b7106e044404c80590066362c62a81ff10b6222ca10941d0806069c3ae41ff8036032c62884ed027e31a446e868903d620d44268d9b18920f7ca95814d2882116c11d816c812735f43b38ddd01261f020f5c3d303fe05b40a6c01b18a2032c01388dd18d213b43449613027e510422d8c4f1b1631540a6807703d507fe00d83d30196037462887410452237463484ed0d1237d409f9441182a313c42081a50541031e2e6809900660204189876f0ee61f143d680c705be0a32097c55d2ba5009612a812e803f00640124015803e00520d1c041034507e612a95c6829733e40a541f184aa277a0f6c2552aa907462a384b50155037e1c58305060e037a01fcf2d205e409401f9026838b49b40fc87dc830f2b4c03241858d1205a20b0d0331eaa445c984803d0fde1ebc3db87b121ea1d5c3bb887507de0fd487f83c71dc102b6056818702c209541558add054651b43a89615226a187c0c2956905da)) (q (ReplayFast.packedGroup 6 0x2a9402b8021150100b600880ad00d2028c001861701322aaa008c255054615540af8347014e06a417f4003805a0044001402d8f92014200ec52b01fd005e17c8add0221000e00b800318190046016801d00220102016c01d00a24e7c5f7401d872a007401b8021166600b4197819900c62fa41ba86f517ed00b61ca801d006e095404f401d804213c4541839509e200f43a28255118e139403e801d003621044c9879f065e2ab40318aae803b301c2788aba802f000c0504011800602849cf80508007000c052810080070144001855500222fbc01b8017045213945fb85b10c361134ad28198802300b40228a53002208a4278801b0a5617d4068861b0d520072022c0030aaa0142008c00300a21554039400380062ccc2788a828007000c0088045000657bc02c4045800608a402282a717c9011602883472a321c54a1b81fd06de0bb408e8284800714bc114825500a203040c480d710ba20ac001804505a617d421a83bf010200dc5f482a3052a2afc1a3815f032a06a4276894301d102062788ab104aa01441a381950509000e0018045802e00b6278802c80071ce402293970006036c06c80c1285a14bc0e282290312217441585f501a20d0c00e843508661c3c3088491095a204440d82bd104e20fc3bc866508160204274849709f90296278802e814708a4112802e814313c4560405180a2095403480ad007204ac5bf85f516ed02360498ec1011a211c4b6406d80c62a62023c32f08ba096c141403384aa570c0368093037a0b4c0108039008e17d4019409b84aa028401c802101360224050803b02d6261a050c05f09e2016a04dc02104aa026c01784f100be0216042803881370cbc04982d31b3e026c6e184690e3e0276a95804a81370084038404584520112049d30f00ca024c0958baa8127095402f806901362e72020c4f1156100be0518093013a033c02580a101ce087c055802f2536216c3f98041018a4fbc08f933d06ea0ada04ec02f0142039c10f80ab021200f421e4093812602740764093812604ac08b409d8146033c04981170142039c10f801b015600bc94d8867101a095404e811f2aaa042401e8275132603d41978062813b0284073821f003602ac017929b10b621343a08041018a0e1c36393632a2a0fe422d809d10d218cc00740a38126045c052874b2a3200640af4093805e006c05080e704aa02ac02086dd0bea024c2a186191d02047c9ca80a3015102960a784eb014902ae02080c50142146c07340a98082031436080a1005e1d04073884109fa216c22d8869013a029659480ec813b19f433d80f5245e03ea020c0a50082045c04e80a101ce06ac153811f0db206ec1b8836f02260d1c13340418082053c09584eb01d9029600d80a5022e09546f8811f0152033c3a5882e81530284073821f0a5a00bc94d885d24d209546e840a5814206ac0738df1054e047a051c617021102860508021022d028604995d901da0284275814e814305ac04980a10225024e00d852b005e17d4067809310ba22241cf811f03da027601781090c2e00f40f380998b62006a049c02f03ce22ba03ec535277a210a019c4f10139009694d885b24de495443386170c7e49c43a08da102164a8445b8033028a0d541ab81f503b200940c7869f06721fc46ee40438d12508c23480ef008647fca9585e2808711a411a82070a15010612a8296804b185c06e82d10716037c05a402380ee0104011888500ee010401281cb0086008c12a90510b220f2440988752042413c1f98637071d009603b80410046221403b8041004a008c12a83f32092413c2d2809300fa0542049c3bf01fa067c21381ad209901f631b9020804b008c03b804104aa2214828402380ee01041df8255004a128424d91670046414c8b18077008225843f78f64802702ec009400b8016006a02bc74110822184446920b10b61fcc9378867034a146c114838b0c2e1a7406e81f500fa4a840c5810b283a52f402b85a7013202f42c38093018d00fe05b87ef085600fa04ec021065e048404e92b118d902760108121066230bc032832f04aa027200ac015019a0aaa04ed4bf025a09dc191409b8bea00e2000c001041900a6000802880d300040344097800207ea044c0010409021e00080f0810b00040f1407380020782037c00103a501b60008be080cf000445f405f8002068a02dc001034100f60008174806f00040b3402f800204d2016c0011579005e0008c08802300045fa400b8016095401c400b800a00440058f2d000a09b400b83f51d35005e01b83ef28fe3d2a008c02d000a002c2c38425005e00f40088e0d0f5e1edc3da87b10eae1ddc4388875078e016c00b83ef21f243fc35386510916154c2fa840680b70fbc87b4011884a00b4008805f07ea005c76b401180220fd41f78ed48023001400585870bd6004402d405f87ea3b62017c425005a0014005802f206615ec0ac402f802e40a2005cf51205e4c243d7883f005a002c00780172216019c88a837f09163eec66482f5218d00b6002802d07de3d2c2f580e507ea3a6c13685a509ee3cb2016c42d221a0fbc02f86a707ea15e2002c06f00da019c12a83f507de0214017804b03ee00840278add000a06140bc400584aa2b740fb8021010a0fbc02782fd000a06e40c0400580020954151828715ba07dc010808507ea) (q (ReplayFast.packedGroup 5 0x3603082550072014402b804302520132002c00502bd002e022801500c21214028800b0076022c048831f0bb600f42d3804304aa1a9c08186510ca6009c027805d0545002e12a803900c2161c0258035090a065c005805707924ba440d800d00f50066011804500aa017c1428018802f0ab40124003802e000a015c0470005003e007802a80e706740014071801e01d2037c00f058101b6007832a80d70ab40394069855a01ba032d4c10005018eaaa8002806f0ab401b4061801e40ba02fc00f209d016e149800280b3003c8474057801e409202ac00f20a101460078f94809f003c80f404d801e408a025c00f1d71011600790208087003c8194041801e3cb201ec00f201d00ce00790268063003c845402f801e424a016c00f2051009e007902a804b025c011401d8696004200dc00f0dd6195a009c347002100260e68008801f004412a801b00260aac007827b009a084a00dc255012a004e17e80110026003ca0240138022004c007828502be00140278255069609fc18c8add07de006caaa8072803752e40dc8000803318dc03440138022004c007827f04be0a1412a859d003232b4a5c834b0546067432d82f5097a0274460401985de046c047829b18e24e9200bc9e31be252e2009c01111fa003e0078013002b095404a4013801e095400b400f87ea0fcc008809101160bfc0b187af0eae0d1c13c87d704aa012c21b9409002a057c0ad81bf031a07cc1518125002601cc744819300d600c40078cc302aa01fc2778dc6802b09e401394e3177643a4030909a8023005407b8010802b024c00c8069002a048c0138e3d1772006caf78ec102da00745c8934b1762144c038804300a900768988bb0802b09540088093044601a400c80b12536216c937801d066e017c9a5801513d2070c1518287051e4a8400140158022024c11181bf0162006400e833700be4d2c034802d004a000c032832f04aa00bc00a808c805f3b240d7828f2586489c0d9871505f500b600880930032088c00e833700be0954042401d80d202c494d8867101a095404983592b66495c05695550381006e049801900d2048c5dc817b003a015404d8bb0803304ac0af801911890046051802d0022006c540939515320a9c555874b02be00640f8401b805e0194016801100d2028c12a93952562008454c8aab0d86006c04480b1253600e44ee885b0cd62134043833b015e038c5528e47153d00be594802d805e04ac02d8255005900be017805b0126006c0588d9f065e00cc4598a8106f60dd40368aaa805f016c049934b0162006a016c089007100460018011015a00b411088c511de23ac034802f00f2) (ReplayFast.packedGroup 4 0x400180052561000e00180070012012400080112a32047438b816508762302004c005050a0042003c2ff000b004c000c0010007007435b400180020cbc003800300da00da001c00100c200143578007065e000c1268011050a01dc12a827104ee0024ab195af004e013c0058301246e0b8c04187cd0fbe21d4064855280170cbc00b400980020cbc002801100120a12003c001065e095400282710006001c0088065005609dc0c1806705a60fcc005816f003e1f32005c0110013059408e400780020cbc001800504aa00e4030806304ee004435780650056060c13781d500ee0fd41f98057006600fca498041021a21cc43b81c70f061f14441802d0fe61724453938c800b04dc000c25500020062001c27d0021000600a800100220cf400282fd00d6001c001806e800f00a484082d3000d00060008255274e0a8c56e82fd03ae04640088ae307ee09fc10a8072800309540af8add00a60f3c12a807115ba0a8c9d38005001600bc02c80090d4e1bb401b803100b612bc0f78000801709549d38005079e002400d84af000201ac02d81ee801301a40c0805b00110016002800b04aa003c0108add001a09c4ab18d91036e2302007c00500ae018400582550086003c35384a11945)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34204 : (runProg 6 (evenMask 217) (s34204,get4 s34204 0) p34204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 51] [30] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h44 h48 h76 h82 h86 h88 h90 h94 h100 h102 h104 h108 h112 h116 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s34204 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R Z7162 u122 122),(R u1 Z3 1)⟩,⟨(R u79 Z744 79),Z4732,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1879,Z5492,Z1879,Z1879⟩,⟨(R u86 Z2783 86),(R Z6446 u122 122),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3811,(R Z7270 u82 82),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z1020 u82 82) u116 116),(R (R Z4904 u20 20) u76 76),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2134,(R Z5808 u102 102),Z2134,Z2134⟩,⟨(R u63 Z3036 63),Z6693,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z359,(R (R Z4085 u76 76) u102 102),(R Z7540 u88 88),Z359⟩,⟨Z1341,(R Z5041 u76 76),Z1341,Z1341⟩,⟨Z2326,Z6050,Z2326,Z2326⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z6835 u94 94),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z550 79),Z4362,(R Z7708 u94 94),(R u79 Z550 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5235 u20 20),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2539 113),(R Z6226 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3380,Z7010,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3647,(R (R Z7203 u82 82) u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z763 15),Z4755,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1932,(R Z5619 u102 102),Z1932,Z1932⟩,⟨(R u127 Z2840 127),Z6534,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3854,(R (R Z7319 u88 88) u122 122),(R u1 Z213 1)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R Z4930 u20 20) u76 76),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨(R u44 Z2150 44),Z5851,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u44 Z3081 44),(R Z6728 u116 116),(R u44 Z3081 44),(R u44 Z3081 44)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4118 u76 76),Z7589,(R u104 Z397 104)⟩,⟨Z1381,(R Z5068 u20 20),Z1381,Z1381⟩,⟨Z2357,(R Z6104 u82 82),Z2357,Z2357⟩,⟨(R u127 Z3254 127),(R (R Z6882 u116 116) u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z618,(R Z4478 u102 102),(R Z7740 u122 122),Z618⟩,⟨Z1631,(R Z5261 u20 20),Z1631,Z1631⟩,⟨(R u49 Z2595 49),Z6262,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3456,(R (R Z7050 u82 82) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3699,(R (R Z7224 u82 82) u116 116),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4811,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2001 u40 40) u47 47),Z5692,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R Z2884 u40 40),Z6570,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z262,(R Z3976 u76 76),(R Z7491 u88 88),Z262⟩,⟨Z1168,(R Z4965 u76 76),Z1168,Z1168⟩,⟨Z2189,Z5966,Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R Z6754 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4182,(R Z7632 u122 122),(R u65 Z446 65)⟩,⟨Z1425,(R Z5129 u102 102),Z1425,Z1425⟩,⟨(R Z2397 u112 112),Z6140,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z6922,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z677,Z4528,(R Z7773 u116 116),Z677⟩,⟨Z1729,(R Z5292 u20 20),Z1729,Z1729⟩,⟨(R (R Z2670 u20 20) u36 36),Z6316,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3505,Z7098,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R (R Z7246 u82 82) u94 94),(R u1 Z104 1)⟩,⟨Z951,(R Z4870 u102 102),Z951,Z951⟩,⟨Z2104,Z5737,Z2104,Z2104⟩,⟨(R u113 Z2958 113),(R Z6620 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4044,(R (R Z7518 u88 88) u94 94),(R u15 Z315 15)⟩,⟨(R Z1257 u26 26),(R Z5007 u76 76),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u44 Z2245 44),Z6016,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3183,(R (R Z6805 u88 88) u122 122),Z3183,Z3183⟩⟩,⟨⟨(R u90 Z491 90),(R Z4244 u20 20),Z7683,(R u90 Z491 90)⟩,⟨Z1470,(R Z5164 u102 102),Z1470,Z1470⟩,⟨(R u49 Z2522 49),(R Z6182 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3324,(R Z6979 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z708,Z4646,(R (R Z7841 u116 116) u122 122),Z708⟩,⟨(R u100 Z1797 100),Z5441,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2739 113),(R Z6388 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3557,(R (R Z7125 u94 94) u116 116),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3617,(R Z7170 u116 116),(R u1 Z7 1)⟩,⟨(R u79 Z748 79),(R Z4738 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1896,Z5506,Z1896,Z1896⟩,⟨(R u86 Z2794 86),Z6460,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u100 Z174 100),Z3823,(R (R Z7287 u82 82) u116 116),(R u100 Z174 100)⟩,⟨(R Z1044 u22 22),(R Z4910 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u44 Z2138 44),(R Z5815 u102 102),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3050 127),(R Z6700 u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z374,(R Z4092 u76 76),(R (R Z7545 u88 88) u122 122),Z374⟩,⟨Z1355,(R Z5046 u76 76),Z1355,Z1355⟩,⟨Z2342,Z6068,Z2342,Z2342⟩,⟨(R u63 Z3232 63),Z6840,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4424,(R (R Z7720 u94 94) u116 116),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5244 u20 20),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),Z6234,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3399,Z7025,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3671,(R (R Z7207 u82 82) u88 88),(R u65 Z30 65)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z4769 u20 20),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1942,Z5630,Z1942,Z1942⟩,⟨(R u127 Z2849 127),Z6545,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3874,(R Z7343 u94 94),(R u65 Z227 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R Z4935 u20 20) u76 76),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2154,Z5860,Z2154,Z2154⟩,⟨Z3086,Z6736,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z411 1),Z4130,Z7599,(R u1 Z411 1)⟩,⟨Z1390,Z5090,Z1390,Z1390⟩,⟨(R u48 Z2361 48),Z6112,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3258 127),(R Z6898 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4492,Z7746,(R u15 Z634 15)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5266 u20 20),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2606 49),Z6278,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3463,(R Z7065 u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3724,(R Z7229 u82 82),(R u65 Z63 65)⟩,⟨(R (R Z888 u20 20) u26 26),Z4833,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u104 Z2007 104),(R Z5717 u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6586,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R Z273 u22 22),Z3992,(R (R Z7500 u88 88) u122 122),(R Z273 u22 22)⟩,⟨(R Z1180 u88 88),(R Z4988 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2197 44),Z5978,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3151 127),(R (R Z6763 u82 82) u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4196 u20 20),Z7644,(R u65 Z452 65)⟩,⟨(R u90 Z1433 90),(R Z5139 u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6156,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3292 127),(R Z6949 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z689,Z4544,Z7792,Z689⟩,⟨(R Z1736 u36 36),(R Z5297 u20 20),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2700,Z6328,Z2700,Z2700⟩,⟨Z3521,(R Z7107 u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R Z7251 u82 82),(R u65 Z118 65)⟩,⟨Z961,(R Z4875 u102 102),Z961,Z961⟩,⟨Z2110,Z5750,Z2110,Z2110⟩,⟨Z2971,(R Z6628 u122 122),Z2971,Z2971⟩⟩,⟨⟨(R u79 Z331 79),(R Z4052 u76 76),(R Z7522 u88 88),(R u79 Z331 79)⟩,⟨(R u90 Z1264 90),(R (R Z5021 u76 76) u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 Z2252 44),Z6022,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3194,Z6812,Z3194,Z3194⟩⟩,⟨⟨Z503,(R Z4248 u20 20),(R Z7688 u94 94),Z503⟩,⟨Z1491,Z5185,Z1491,Z1491⟩,⟨(R u113 Z2527 113),(R (R Z6190 u82 82) u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3328,(R Z6988 u94 94),Z3328,Z3328⟩⟩,⟨⟨(R Z718 u94 94),Z4668,(R (R Z7852 u116 116) u122 122),(R Z718 u94 94)⟩,⟨(R u100 Z1801 100),Z5452,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2750,Z6404,Z2750,Z2750⟩,⟨Z3575,Z7133,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3632,(R Z7176 u82 82),(R u1 Z15 1)⟩,⟨(R u79 Z752 79),(R Z4743 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1918 u102 102),(R Z5589 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2808 63),Z6486,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u100 Z183 100),Z3831,(R (R (R Z7291 u82 82) u116 116) u122 122),(R u100 Z183 100)⟩,⟨(R u86 Z1052 86),(R Z4919 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2142,Z5830,Z2142,Z2142⟩,⟨(R u127 Z3061 127),(R (R Z6708 u116 116) u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4098 u76 76),(R (R Z7563 u88 88) u122 122),(R Z378 u40 40)⟩,⟨Z1363,(R Z5055 u76 76),Z1363,Z1363⟩,⟨Z2347,Z6080,Z2347,Z2347⟩,⟨(R u63 Z3241 63),Z6846,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u44 Z574 44),Z4448,(R (R Z7729 u94 94) u122 122),(R u44 Z574 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5249 u20 20) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),Z6246,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3417,(R Z7034 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3677,(R (R Z7213 u82 82) u88 88),Z35⟩,⟨(R u79 Z792 79),(R Z4777 u20 20),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1946 u40 40),(R Z5654 u102 102),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2859,Z6556,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z238 65),Z3879,(R Z7412 u94 94),(R u65 Z238 65)⟩,⟨Z1132,(R Z4955 u76 76),Z1132,Z1132⟩,⟨Z2169,(R Z5942 u116 116),Z2169,Z2169⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),Z6744,(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z421 1),Z4146,(R Z7609 u116 116),(R u1 Z421 1)⟩,⟨Z1400,Z5099,Z1400,Z1400⟩,⟨Z2365,Z6120,Z2365,Z2365⟩,⟨(R u127 Z3263 127),(R (R Z6906 u82 82) u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4508,Z7757,(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5279 u20 20) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),Z6288,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3489,(R (R Z7084 u88 88) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3737,(R Z7236 u82 82),(R u65 Z70 65)⟩,⟨Z935,(R Z4840 u102 102),Z935,Z935⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5722 u102 102),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u49 Z2920 49),Z6594,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u86 Z287 86),Z4006,(R Z7506 u88 88),(R u86 Z287 86)⟩,⟨Z1192,(R Z4995 u76 76),Z1192,Z1192⟩,⟨Z2230,Z5992,Z2230,Z2230⟩,⟨(R u127 Z3162 127),(R (R Z6795 u88 88) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z470,(R Z4208 u20 20),Z7650,Z470⟩,⟨Z1447,Z5146,Z1447,Z1447⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z6164,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u127 Z3299 127),(R (R Z6956 u88 88) u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z693,Z4552,Z7806,Z693⟩,⟨(R Z1763 u102 102),(R Z5304 u20 20),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2717 49),(R Z6362 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3536,(R Z7115 u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,(R (R Z7256 u82 82) u122 122),(R u65 Z129 65)⟩,⟨Z965,Z4887,Z965,Z965⟩,⟨Z2116,(R Z5796 u102 102),Z2116,Z2116⟩,⟨(R Z2988 u26 26),Z6666,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4056 u20 20) u76 76),(R (R Z7528 u88 88) u116 116),(R u79 Z341 79)⟩,⟨(R u90 Z1271 90),(R (R Z5026 u76 76) u102 102),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u48 (R u44 Z2261 44) 48),Z6030,(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,⟨Z3198,(R Z6818 u94 94),Z3198,Z3198⟩⟩,⟨⟨Z512,Z4326,(R (R Z7694 u94 94) u116 116),Z512⟩,⟨(R Z1497 u94 94),Z5192,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2531 113),(R Z6200 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3352,Z6995,Z3352,Z3352⟩⟩,⟨⟨(R Z722 u94 94),Z4688,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u100 Z1848 100),Z5463,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2761,Z6416,Z2761,Z2761⟩,⟨Z3581,(R Z7142 u116 116),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R Z7192 u82 82),(R u65 Z21 65)⟩,⟨(R u15 Z759 15),(R Z4748 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1923,Z5602,Z1923,Z1923⟩,⟨(R u63 Z2820 63),(R Z6497 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3845,(R (R Z7309 u88 88) u94 94),(R u1 Z200 1)⟩,⟨Z1063,(R (R Z4925 u20 20) u76 76),Z1063,Z1063⟩,⟨Z2146,Z5842,Z2146,Z2146⟩,⟨Z3071,(R Z6714 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u104 Z386 104),(R Z4112 u76 76),(R Z7577 u122 122),(R u104 Z386 104)⟩,⟨Z1369,(R Z5062 u20 20),Z1369,Z1369⟩,⟨(R u48 Z2351 48),(R Z6092 u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3250 127),(R Z6873 u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4466,Z7735,(R u44 Z581 44)⟩,⟨Z1618,(R Z5256 u20 20),Z1618,Z1618⟩,⟨(R u49 Z2551 49),Z6254,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3434,(R Z7041 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3684,(R Z7218 u82 82),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4783 u20 20),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1989,(R Z5677 u102 102),Z1989,Z1989⟩,⟨Z2874,Z6562,Z2874,Z2874⟩⟩,⟨⟨Z249,Z3885,(R (R Z7443 u94 94) u122 122),Z249⟩,⟨Z1150,(R Z4960 u76 76),Z1150,Z1150⟩,⟨(R Z2184 u108 108),Z5958,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z6750 u82 82) u88 88),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z4158,(R Z7622 u122 122),(R u65 Z434 65)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5118 u102 102),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2384,Z6132,Z2384,Z2384⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z6911 u82 82),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4518 u102 102),(R Z7765 u122 122),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5284 u20 20) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2652,Z6298,Z2652,Z2652⟩,⟨Z3496,(R Z7091 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R (R Z7240 u82 82) u94 94),(R u1 Z91 1)⟩,⟨(R Z941 u20 20),Z4857,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z5730,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u113 Z2952 113),Z6606,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4028,(R (R Z7511 u88 88) u122 122),(R u15 Z302 15)⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R Z5003 u76 76) u102 102),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R Z2238 u108 108),Z6000,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3166 127),(R Z6800 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4230 u20 20),Z7665,(R Z482 u26 26)⟩,⟨Z1464,(R Z5159 u102 102),Z1464,Z1464⟩,⟨(R u49 Z2514 49),(R Z6172 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3319,(R Z6970 u122 122),Z3319,Z3319⟩⟩,⟨⟨Z697,(R Z4616 u102 102),(R Z7815 u116 116),Z697⟩,⟨(R Z1787 u36 36),(R Z5311 u20 20),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2731 113),(R Z6370 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3547,(R Z7119 u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z152,Z3797,(R (R Z7264 u82 82) u122 122),Z152⟩,⟨Z1004,Z4897,Z1004,Z1004⟩,⟨Z2128,(R Z5801 u102 102),Z2128,Z2128⟩,⟨Z3018,(R Z6672 u122 122),Z3018,Z3018⟩⟩,⟨⟨Z349,(R Z4074 u76 76),(R Z7533 u88 88),Z349⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R Z5034 u76 76),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨(R Z2316 u47 47),Z6038,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3211,(R Z6828 u122 122),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z519 15),Z4348,(R Z7701 u94 94),(R u15 Z519 15)⟩,⟨Z1510,(R Z5215 u20 20),Z1510,Z1510⟩,⟨(R u113 Z2535 113),(R Z6212 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3359,(R Z7000 u122 122),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z732 15),Z4722,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,(R Z5480 u102 102),Z1871,Z1871⟩,⟨(R Z2775 u22 22),Z6436,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3595,Z7150,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,(R Z7167 u116 116),(R u1 Z4 1)⟩,⟨(R u79 Z745 79),(R Z4733 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1885,Z5493,Z1885,Z1885⟩,⟨(R u86 Z2788 86),(R Z6448 u122 122),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3813,(R (R Z7271 u82 82) u122 122),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4906 u76 76),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2135,(R Z5809 u102 102),Z2135,Z2135⟩,⟨(R u63 Z3037 63),Z6694,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z364,(R (R Z4086 u76 76) u102 102),(R Z7542 u88 88),Z364⟩,⟨Z1349,(R Z5042 u76 76),Z1349,Z1349⟩,⟨Z2327,Z6062,Z2327,Z2327⟩,⟨(R Z3227 u94 94),(R (R Z6836 u94 94) u116 116),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z551 79),Z4364,(R (R Z7709 u94 94) u116 116),(R u79 Z551 79)⟩,⟨Z1553,(R Z5236 u20 20),Z1553,Z1553⟩,⟨(R u113 Z2540 113),(R Z6228 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3392,Z7012,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3649,(R (R (R Z7204 u82 82) u88 88) u94 94),(R u65 Z27 65)⟩,⟨(R u15 Z764 15),Z4757,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1933,(R Z5622 u102 102),Z1933,Z1933⟩,⟨(R u127 Z2841 127),Z6536,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3861,(R Z7321 u94 94),(R u65 Z221 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R Z4931 u20 20) u76 76),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨(R u44 Z2151 44),Z5852,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3082,(R Z6731 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R Z400 u88 88),(R Z4120 u76 76),(R Z7594 u116 116),(R Z400 u88 88)⟩,⟨Z1382,(R Z5070 u20 20),Z1382,Z1382⟩,⟨Z2358,Z6106,Z2358,Z2358⟩,⟨(R u127 Z3255 127),(R Z6884 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4480 u102 102),Z7742,(R u15 Z621 15)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5262 u20 20),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u49 Z2596 49),Z6264,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3458,(R (R Z7052 u82 82) u122 122),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3703,(R (R Z7226 u82 82) u122 122),(R u1 Z44 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4812,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R (R Z2002 u40 40) u47 47),Z5696,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R Z2885 u40 40),Z6572,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R Z268 u22 22),Z3978,(R Z7493 u88 88),(R Z268 u22 22)⟩,⟨(R Z1176 u88 88),(R Z4979 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2191 44),Z5968,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3128 63),(R Z6760 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4184,(R (R Z7640 u94 94) u116 116),(R u65 Z447 65)⟩,⟨Z1427,Z5131,Z1427,Z1427⟩,⟨(R (R Z2398 u102 102) u112 112),Z6146,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3273 63),(R Z6943 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z679,Z4532,Z7774,Z679⟩,⟨(R Z1733 u36 36),(R Z5293 u20 20),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6318,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3506,Z7101,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R (R (R Z7247 u82 82) u94 94) u122 122),(R u65 Z115 65)⟩,⟨Z952,(R Z4871 u102 102),Z952,Z952⟩,⟨Z2105,Z5738,Z2105,Z2105⟩,⟨(R Z2961 u122 122),Z6622,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u15 Z318 15),Z4046,(R (R (R Z7519 u88 88) u94 94) u116 116),(R u15 Z318 15)⟩,⟨(R Z1259 u26 26),(R Z5009 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2246 44),(R Z6017 u116 116),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3184,Z6808,Z3184,Z3184⟩⟩,⟨⟨Z492,(R Z4245 u20 20),(R Z7684 u122 122),Z492⟩,⟨Z1471,Z5175,Z1471,Z1471⟩,⟨(R u49 Z2524 49),(R Z6184 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3325,Z6980,Z3325,Z3325⟩⟩,⟨⟨Z710,Z4648,(R Z7849 u116 116),Z710⟩,⟨(R u100 Z1798 100),Z5443,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2743 113),(R (R Z6390 u88 88) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3560,(R Z7126 u94 94),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3618,(R (R Z7171 u116 116) u122 122),(R u1 Z8 1)⟩,⟨(R u79 Z749 79),(R Z4739 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1897,Z5507,Z1897,Z1897⟩,⟨(R u86 Z2797 86),Z6472,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u100 Z177 100),Z3826,(R Z7288 u82 82),(R u100 Z177 100)⟩,⟨(R Z1046 u22 22),(R (R Z4912 u76 76) u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 Z2139 44),(R Z5816 u102 102),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3051 127),(R Z6702 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4093 u76 76),(R (R Z7554 u88 88) u116 116),(R Z375 u40 40)⟩,⟨Z1356,(R Z5049 u76 76),Z1356,Z1356⟩,⟨Z2343,Z6070,Z2343,Z2343⟩,⟨(R u63 Z3234 63),Z6842,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4426,(R (R Z7722 u94 94) u122 122),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5245 u20 20),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6238 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3403,(R Z7031 u116 116),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3672,(R (R Z7209 u82 82) u88 88),(R u65 Z31 65)⟩,⟨(R u48 (R u15 Z768 15) 48),(R Z4772 u20 20),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1943,Z5635,Z1943,Z1943⟩,⟨(R u127 Z2850 127),Z6546,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R Z7349 u94 94),(R u65 Z232 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R Z4936 u20 20) u76 76),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨Z2155,Z5862,Z2155,Z2155⟩,⟨(R u44 Z3087 44),(R Z6737 u94 94),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u1 Z414 1),Z4138,Z7601,(R u1 Z414 1)⟩,⟨Z1392,Z5091,Z1392,Z1392⟩,⟨(R u48 Z2362 48),(R Z6116 u88 88),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3259 127),(R Z6900 u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4496,(R Z7747 u122 122),(R u79 Z645 79)⟩,⟨(R Z1657 u88 88),(R Z5267 u20 20),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2610 49),Z6280,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3465,Z7069,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3726,(R Z7230 u82 82),(R u65 Z65 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4835,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u104 Z2009 104),(R Z5718 u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2912,Z6588,Z2912,Z2912⟩⟩,⟨⟨(R u86 Z276 86),Z4000,(R (R Z7501 u88 88) u94 94),(R u86 Z276 86)⟩,⟨Z1181,(R Z4989 u76 76),Z1181,Z1181⟩,⟨(R u44 Z2198 44),Z5980,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3152 127),Z6783,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z455,(R Z4202 u20 20),Z7646,Z455⟩,⟨(R u90 Z1435 90),Z5141,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6158 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3294 127),(R Z6950 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z690,Z4546,(R Z7794 u116 116),Z690⟩,⟨Z1737,(R Z5300 u20 20),Z1737,Z1737⟩,⟨(R u49 Z2706 49),(R Z6346 u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3522,Z7108,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,(R Z7253 u82 82),(R u65 Z126 65)⟩,⟨Z962,Z4881,Z962,Z962⟩,⟨Z2112,Z5751,Z2112,Z2112⟩,⟨Z2977,Z6660,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4053 u20 20) u76 76),(R Z7523 u88 88),(R u79 Z334 79)⟩,⟨(R u90 Z1265 90),(R (R Z5022 u76 76) u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u48 (R u44 Z2254 44) 48),Z6024,(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨Z3195,Z6814,Z3195,Z3195⟩⟩,⟨⟨(R u90 Z504 90),(R Z4250 u20 20),(R Z7689 u94 94),(R u90 Z504 90)⟩,⟨(R Z1494 u94 94),Z5186,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2528 113),(R Z6194 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3335,(R (R Z6989 u94 94) u116 116),Z3335,Z3335⟩⟩,⟨⟨Z719,Z4676,Z719,Z719⟩,⟨Z1809,(R Z5455 u102 102),Z1809,Z1809⟩,⟨Z2753,Z6410,Z2753,Z2753⟩,⟨Z3577,(R Z7134 u116 116),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R (R Z7177 u82 82) u94 94),(R u1 Z18 1)⟩,⟨(R u79 Z754 79),(R Z4744 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1919 u102 102),Z5596,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2811 63),(R Z6490 u122 122),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u100 Z186 100),Z3832,(R (R Z7292 u82 82) u122 122),(R u100 Z186 100)⟩,⟨(R u86 Z1053 86),(R Z4920 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2143,Z5838,Z2143,Z2143⟩,⟨(R u127 Z3062 127),(R Z6710 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4100 u76 76),(R (R Z7564 u88 88) u116 116),(R Z379 u40 40)⟩,⟨Z1364,(R Z5056 u76 76),Z1364,Z1364⟩,⟨Z2348,Z6088,Z2348,Z2348⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6847 u122 122),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u44 Z578 44),Z4458,(R (R Z7730 u94 94) u116 116),(R u44 Z578 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5251 u20 20),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2548 49),Z6248,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3418,(R (R Z7035 u116 116) u122 122),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3679,(R (R (R Z7214 u82 82) u88 88) u122 122),(R u1 Z36 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4778 u20 20),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1948 u40 40),Z5656,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2860,(R Z6557 u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z239 65),Z3880,Z7413,(R u65 Z239 65)⟩,⟨Z1133,(R (R Z4957 u76 76) u102 102),Z1133,Z1133⟩,⟨Z2171,(R Z5950 u122 122),Z2171,Z2171⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6745 u116 116),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z424 1),Z4148,(R Z7611 u122 122),(R u1 Z424 1)⟩,⟨Z1401,Z5100,Z1401,Z1401⟩,⟨Z2368,Z6122,Z2368,Z2368⟩,⟨Z3264,(R Z6907 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z656 79),Z4510,(R Z7758 u122 122),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5280 u20 20) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6290 u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3491,(R Z7085 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3738,(R (R Z7237 u82 82) u122 122),(R Z87 u82 82)⟩,⟨(R Z938 u20 20),Z4847,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5723 u102 102),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u49 Z2921 49),Z6596,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u86 Z290 86),Z4008,(R Z7508 u88 88),(R u86 Z290 86)⟩,⟨Z1202,(R Z4999 u76 76),Z1202,Z1202⟩,⟨Z2231,Z5994,Z2231,Z2231⟩,⟨(R u127 Z3163 127),(R Z6796 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z472,(R Z4210 u20 20),(R Z7651 u122 122),Z472⟩,⟨Z1452,Z5147,Z1452,Z1452⟩,⟨(R u49 Z2509 49),(R Z6166 u122 122),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3316 u112 112),(R Z6957 u88 88),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z694,(R Z4600 u102 102),(R Z7812 u116 116),Z694⟩,⟨Z1765,(R Z5305 u20 20),Z1765,Z1765⟩,⟨(R u49 Z2718 49),(R Z6364 u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3542,Z7116,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R Z7257 u82 82),(R u65 Z130 65)⟩,⟨Z966,Z4888,Z966,Z966⟩,⟨Z2119,(R Z5797 u102 102),Z2119,Z2119⟩,⟨(R Z2989 u26 26),Z6668,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4062 u76 76),(R Z7529 u88 88),(R u79 Z343 79)⟩,⟨Z1287,(R (R Z5027 u76 76) u102 102),Z1287,Z1287⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6032,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3199,Z6819,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z513 15),Z4328,(R Z7695 u94 94),(R u15 Z513 15)⟩,⟨Z1499,(R Z5210 u20 20),Z1499,Z1499⟩,⟨(R u113 Z2532 113),(R Z6202 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3353,Z6997,Z3353,Z3353⟩⟩,⟨⟨(R Z723 u94 94),Z4692,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5474 u102 102),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2764,Z6418,Z2764,Z2764⟩,⟨Z3589,(R Z7144 u122 122),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R (R Z7199 u82 82) u116 116),(R u65 Z22 65)⟩,⟨(R u15 Z760 15),(R Z4749 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1929,Z5605,Z1929,Z1929⟩,⟨(R u63 Z2826 63),(R Z6498 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3847,(R Z7310 u88 88),(R u1 Z201 1)⟩,⟨Z1064,(R (R Z4926 u20 20) u76 76),Z1064,Z1064⟩,⟨(R u44 Z2147 44),Z5844,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3073,(R Z6717 u88 88),Z3073,Z3073⟩⟩,⟨⟨Z390,(R Z4114 u76 76),(R Z7578 u94 94),Z390⟩,⟨Z1371,(R (R Z5064 u20 20) u102 102),Z1371,Z1371⟩,⟨(R u48 Z2352 48),Z6096,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3251 127),(R Z6878 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u44 Z583 44),Z4468,Z7737,(R u44 Z583 44)⟩,⟨Z1619,(R Z5257 u20 20),Z1619,Z1619⟩,⟨(R u113 Z2573 113),Z6256,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3437,(R (R Z7042 u82 82) u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3686,(R Z7219 u82 82),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4800,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1990,(R Z5678 u102 102),Z1990,Z1990⟩,⟨(R Z2880 u40 40),Z6564,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z251,Z3886,(R Z7450 u116 116),Z251⟩,⟨Z1153,(R Z4961 u76 76),Z1153,Z1153⟩,⟨(R (R Z2185 u108 108) u122 122),Z5960,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z6751 u82 82),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z437 65),Z4168,(R Z7627 u116 116),(R u65 Z437 65)⟩,⟨(R u90 Z1421 90),Z5120,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2393,Z6134,Z2393,Z2393⟩,⟨(R u63 Z3268 63),(R Z6913 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4519 u102 102),(R Z7766 u116 116),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5286 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2658,Z6310,Z2658,Z2658⟩,⟨Z3498,(R (R Z7092 u88 88) u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,(R (R Z7242 u82 82) u94 94),(R u1 Z92 1)⟩,⟨Z948,Z4858,Z948,Z948⟩,⟨Z2083,Z5732,Z2083,Z2083⟩,⟨(R u113 Z2953 113),Z6608,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z305 15),Z4032,(R (R Z7512 u88 88) u94 94),(R u15 Z305 15)⟩,⟨Z1235,(R Z5004 u76 76),Z1235,Z1235⟩,⟨(R Z2240 u108 108),Z6006,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3175,(R Z6802 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R Z483 u26 26),(R Z4232 u20 20),(R Z7666 u122 122),(R Z483 u26 26)⟩,⟨Z1465,(R Z5160 u102 102),Z1465,Z1465⟩,⟨(R u49 Z2515 49),(R Z6174 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3320,Z6972,Z3320,Z3320⟩⟩,⟨⟨Z702,(R Z4620 u102 102),(R (R Z7816 u116 116) u122 122),Z702⟩,⟨(R Z1788 u36 36),(R Z5312 u20 20),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2732 113),(R Z6372 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3551,(R Z7120 u94 94),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3799,(R Z7266 u82 82),(R Z162 u20 20)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4901,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2130,(R Z5802 u102 102),Z2130,Z2130⟩,⟨(R u63 Z3024 63),(R Z6689 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z353,(R Z4076 u76 76),(R Z7535 u88 88),Z353⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5036 u76 76),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2317 u47 47),Z6040,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3217,(R Z6829 u94 94),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z524 15),Z4350,(R (R Z7702 u94 94) u116 116),(R u15 Z524 15)⟩,⟨Z1516,(R Z5219 u20 20),Z1516,Z1516⟩,⟨(R u113 Z2536 113),(R Z6218 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3373,Z7001,Z3373,Z3373⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4724,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1873,Z5481,Z1873,Z1873⟩,⟨(R Z2776 u22 22),(R Z6438 u116 116),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3596,(R Z7151 u122 122),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,Z7168,(R u1 Z5 1)⟩,⟨(R u79 Z746 79),(R (R Z4734 u20 20) u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1893,Z5497,Z1893,Z1893⟩,⟨Z2790,Z6454,Z2790,Z2790⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3814,(R (R Z7280 u82 82) u116 116),(R (R Z167 u20 20) u36 36)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z4908 u76 76),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2136,(R Z5810 u102 102),Z2136,Z2136⟩,⟨(R u127 Z3045 127),Z6696,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z365,(R (R Z4087 u76 76) u102 102),(R (R Z7543 u88 88) u116 116),Z365⟩,⟨Z1350,(R Z5044 u76 76),Z1350,Z1350⟩,⟨Z2328,Z6064,Z2328,Z2328⟩,⟨(R (R Z3228 u94 94) u122 122),(R Z6837 u94 94),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z555 79),Z4366,(R Z7710 u94 94),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5238 u20 20) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2541,(R (R Z6230 u82 82) u122 122),Z2541,Z2541⟩,⟨Z3395,Z7014,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3651,(R (R Z7205 u82 82) u88 88),(R u65 Z28 65)⟩,⟨(R u48 (R u15 Z765 15) 48),(R Z4759 u102 102),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1934,(R Z5623 u102 102),Z1934,Z1934⟩,⟨(R u127 Z2846 127),Z6538,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3866,(R Z7331 u122 122),(R u65 Z225 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R Z4932 u20 20) u76 76),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R u44 Z2152 44),Z5855,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u44 Z3083 44),(R Z6734 u88 88),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨Z406,(R Z4122 u20 20),(R Z7596 u122 122),Z406⟩,⟨Z1388,(R Z5071 u20 20),Z1388,Z1388⟩,⟨(R u48 Z2359 48),Z6108,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 Z3256 127),(R Z6887 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4484,Z7744,(R u15 Z622 15)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5263 u20 20),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2597 49),Z6270,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3460,(R Z7054 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3704,(R (R Z7227 u82 82) u94 94),(R u1 Z45 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4827,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u104 Z2004 104),Z5705,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2888 104),Z6578,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R Z270 u22 22),Z3980,(R Z7495 u88 88),(R Z270 u22 22)⟩,⟨(R Z1177 u88 88),(R (R Z4982 u76 76) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2192 44),Z5970,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u63 Z3137 63),(R (R Z6761 u82 82) u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4186,(R (R Z7642 u94 94) u122 122),(R u65 Z449 65)⟩,⟨Z1429,Z5136,Z1429,Z1429⟩,⟨(R Z2399 u102 102),Z6148,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z6947 u88 88),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z683,Z4536,(R Z7784 u116 116),Z683⟩,⟨(R Z1734 u36 36),(R Z5295 u20 20),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6320,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3517,Z7103,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R Z7248 u82 82),(R u65 Z116 65)⟩,⟨Z953,(R Z4873 u102 102),Z953,Z953⟩,⟨Z2107,Z5741,Z2107,Z2107⟩,⟨Z2966,Z6624,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z320 15),Z4048,(R (R Z7520 u88 88) u94 94),(R u15 Z320 15)⟩,⟨(R Z1260 u26 26),(R Z5010 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u48 (R u44 Z2248 44) 48),(R Z6018 u116 116),(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨Z3185,Z6809,Z3185,Z3185⟩⟩,⟨⟨(R u90 Z495 90),(R Z4246 u20 20),(R Z7685 u116 116),(R u90 Z495 90)⟩,⟨Z1473,Z5177,Z1473,Z1473⟩,⟨(R u113 Z2525 113),(R Z6186 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3326,(R Z6981 u122 122),Z3326,Z3326⟩⟩,⟨⟨Z712,Z4652,(R (R Z7850 u116 116) u122 122),Z712⟩,⟨(R u100 Z1799 100),(R Z5445 u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2744 113),(R (R Z6392 u88 88) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3572,Z7129,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3619,(R Z7172 u122 122),(R u1 Z9 1)⟩,⟨(R u79 Z750 79),(R Z4740 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1911,Z5508,Z1911,Z1911⟩,⟨(R Z2800 u102 102),(R Z6482 u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z179,Z3829,(R (R Z7289 u82 82) u122 122),Z179⟩,⟨(R Z1048 u22 22),(R Z4914 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 Z2140 44),Z5820,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3056 127),(R Z6704 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z376 u40 40),(R Z4095 u76 76),(R (R Z7561 u88 88) u116 116),(R Z376 u40 40)⟩,⟨Z1357,(R Z5050 u76 76),Z1357,Z1357⟩,⟨Z2344,Z6072,Z2344,Z2344⟩,⟨(R u63 Z3237 63),Z6844,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u44 Z569 44),Z4428,(R (R Z7727 u94 94) u116 116),(R u44 Z569 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5246 u20 20),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2545 49),Z6242,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3412,Z7032,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3674,(R (R Z7211 u82 82) u88 88),(R u65 Z32 65)⟩,⟨(R u79 Z786 79),(R Z4773 u20 20),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1944,Z5650,Z1944,Z1944⟩,⟨(R u127 Z2852 127),Z6548,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3877,(R Z7361 u122 122),(R u65 Z233 65)⟩,⟨Z1129,(R Z4953 u76 76),Z1129,Z1129⟩,⟨Z2156,Z5868,Z2156,Z2156⟩,⟨(R u44 Z3088 44),Z6738,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u1 Z415 1),Z4140,(R Z7602 u116 116),(R u1 Z415 1)⟩,⟨Z1393,(R Z5093 u102 102),Z1393,Z1393⟩,⟨(R u48 Z2363 48),Z6117,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3260 127),(R (R Z6903 u82 82) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4502,Z7755,(R u79 Z646 79)⟩,⟨Z1659,(R (R Z5277 u20 20) u102 102),Z1659,Z1659⟩,⟨(R u113 Z2632 113),(R Z6282 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3467,(R Z7079 u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R Z7234 u82 82),(R u65 Z66 65)⟩,⟨Z917,Z4836,Z917,Z917⟩,⟨(R u104 Z2013 104),(R Z5719 u102 102),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2914 49),(R Z6590 u116 116),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u86 Z281 86),Z4002,(R Z7502 u88 88),(R u86 Z281 86)⟩,⟨Z1190,(R Z4991 u76 76),Z1190,Z1190⟩,⟨(R Z2215 u47 47),Z5984,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u127 Z3153 127),(R Z6790 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z459,(R Z4204 u20 20),Z7648,Z459⟩,⟨Z1438,Z5142,Z1438,Z1438⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6160 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3295 127),(R Z6951 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z691,Z4548,(R (R Z7795 u116 116) u122 122),Z691⟩,⟨(R u100 Z1752 100),(R Z5301 u20 20),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2707 49),(R Z6350 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3524,Z7109,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3769,(R (R Z7254 u82 82) u116 116),(R u65 Z127 65)⟩,⟨Z963,Z4883,Z963,Z963⟩,⟨Z2113,Z5752,Z2113,Z2113⟩,⟨Z2986,(R Z6662 u116 116),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4054 u20 20) u76 76),(R Z7525 u88 88),(R u79 Z335 79)⟩,⟨(R u90 Z1267 90),(R (R Z5023 u76 76) u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u48 (R u44 Z2255 44) 48),(R Z6026 u122 122),(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,⟨Z3196,(R Z6815 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u90 Z505 90),Z4318,(R Z7691 u94 94),(R u90 Z505 90)⟩,⟨(R Z1495 u94 94),Z5190,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2529 113),(R Z6196 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3341,Z6992,Z3341,Z3341⟩⟩,⟨⟨(R Z720 u94 94),Z4684,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1817,Z5457,Z1817,Z1817⟩,⟨Z2755,Z6412,Z2755,Z2755⟩,⟨Z3578,Z7135,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R (R Z7185 u82 82) u116 116),(R u65 Z19 65)⟩,⟨(R u79 Z755 79),(R Z4745 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1920 u102 102),(R Z5599 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2814 63),(R Z6492 u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z188 u76 76),Z3842,(R Z7307 u88 88),(R Z188 u76 76)⟩,⟨(R u86 Z1057 86),(R (R Z4922 u20 20) u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2144,Z5840,Z2144,Z2144⟩,⟨(R u127 Z3063 127),(R Z6712 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z380,(R Z4104 u76 76),(R (R (R Z7565 u88 88) u116 116) u122 122),Z380⟩,⟨Z1366,(R Z5058 u20 20),Z1366,Z1366⟩,⟨(R u48 Z2349 48),(R Z6089 u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3248 127),(R Z6853 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z579,Z4462,(R (R (R Z7731 u94 94) u116 116) u122 122),Z579⟩,⟨Z1606,(R Z5253 u20 20),Z1606,Z1606⟩,⟨(R u49 Z2549 49),(R Z6250 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3420,(R (R Z7039 u82 82) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3680,(R (R Z7216 u82 82) u94 94),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4781 u20 20),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1950 u40 40),Z5661,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2863,(R Z6558 u116 116),Z2863,Z2863⟩⟩,⟨⟨Z244,Z3881,(R Z7434 u94 94),Z244⟩,⟨Z1141,(R Z4958 u76 76),Z1141,Z1141⟩,⟨Z2180,Z5954,Z2180,Z2180⟩,⟨(R (R Z3120 u108 108) u122 122),Z6746,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4154 u102 102),Z7619,(R u1 Z426 1)⟩,⟨Z1404,Z5101,Z1404,Z1404⟩,⟨Z2380,Z6124,Z2380,Z2380⟩,⟨(R u63 Z3265 63),(R Z6908 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4512,(R Z7763 u116 116),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5282 u20 20) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6292 u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3493,(R Z7086 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3739,(R (R Z7238 u82 82) u94 94),Z88⟩,⟨(R Z939 u20 20),(R Z4850 u102 102),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u104 Z2066 104),(R Z5724 u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2930 49),(R Z6598 u122 122),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z295 u102 102),Z4020,(R (R Z7509 u88 88) u116 116),(R Z295 u102 102)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5000 u76 76),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R Z2236 u108 108),Z5996,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3164 127),(R Z6797 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4212 u20 20),Z7663,(R Z480 u26 26)⟩,⟨Z1455,(R Z5157 u102 102),Z1455,Z1455⟩,⟨(R u49 Z2510 49),(R Z6168 u122 122),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3317,(R (R Z6958 u88 88) u122 122),Z3317,Z3317⟩⟩,⟨⟨Z695,(R Z4610 u102 102),Z7813,Z695⟩,⟨Z1783,(R Z5306 u20 20),Z1783,Z1783⟩,⟨(R u49 Z2719 49),(R Z6366 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3543,(R Z7117 u122 122),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z139,Z3794,(R Z7259 u82 82),Z139⟩,⟨Z967,Z4892,Z967,Z967⟩,⟨Z2122,(R Z5799 u102 102),Z2122,Z2122⟩,⟨(R Z2990 u26 26),(R Z6669 u122 122),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4064 u76 76),(R (R Z7530 u88 88) u122 122),(R u79 Z344 79)⟩,⟨(R u90 Z1317 90),(R (R Z5028 u76 76) u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2295,(R Z6034 u82 82),Z2295,Z2295⟩,⟨Z3200,Z6825,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z517 15),(R Z4334 u102 102),(R (R Z7696 u94 94) u122 122),(R u15 Z517 15)⟩,⟨Z1503,(R Z5211 u20 20),Z1503,Z1503⟩,⟨(R u113 Z2533 113),(R Z6204 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3355,(R Z6998 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z726 15),Z4698,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5478 u102 102),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2767,Z6426,Z2767,Z2767⟩,⟨Z3591,Z7148,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R (R Z7201 u82 82) u122 122),(R u65 Z23 65)⟩,⟨(R u15 Z761 15),(R Z4750 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1930,Z5607,Z1930,Z1930⟩,⟨(R u127 Z2834 127),(R Z6518 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3848,(R Z7311 u88 88),(R u1 Z206 1)⟩,⟨Z1075,(R (R (R Z4928 u20 20) u76 76) u102 102),Z1075,Z1075⟩,⟨(R u44 Z2148 44),Z5845,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u44 Z3079 44),(R Z6720 u94 94),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4115 u76 76),(R Z7584 u94 94),(R u104 Z392 104)⟩,⟨Z1375,(R Z5066 u20 20),Z1375,Z1375⟩,⟨Z2354,(R Z6100 u122 122),Z2354,Z2354⟩,⟨(R u127 Z3252 127),(R Z6880 u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4470,(R Z7738 u116 116),(R u44 Z585 44)⟩,⟨Z1629,(R (R Z5259 u20 20) u102 102),Z1629,Z1629⟩,⟨(R (R (R Z2593 u82 82) u116 116) u122 122),Z6258,(R (R (R Z2593 u82 82) u116 116) u122 122),(R (R (R Z2593 u82 82) u116 116) u122 122)⟩,⟨Z3451,(R Z7047 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3688,(R Z7221 u82 82),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4804 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z5679 u102 102),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R Z2882 u40 40),(R Z6566 u122 122),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨Z258,Z3930,(R Z7483 u116 116),Z258⟩,⟨Z1154,(R Z4963 u76 76),Z1154,Z1154⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z5962 u82 82),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3124,(R Z6752 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z440 65),Z4170,(R Z7629 u122 122),(R u65 Z440 65)⟩,⟨(R u90 Z1422 90),Z5125,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6136,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z6914 u82 82) u116 116),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z669,(R Z4520 u102 102),(R (R Z7767 u116 116) u122 122),Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5289 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2668 u36 36),Z6312,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3500,(R Z7093 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,(R (R Z7244 u82 82) u94 94),(R u1 Z100 1)⟩,⟨Z949,(R Z4868 u102 102),Z949,Z949⟩,⟨Z2086,Z5735,Z2086,Z2086⟩,⟨(R u113 Z2955 113),Z6616,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4040,(R (R Z7513 u88 88) u94 94),(R u15 Z308 15)⟩,⟨Z1247,(R Z5005 u76 76),Z1247,Z1247⟩,⟨Z2241,Z6008,Z2241,Z2241⟩,⟨Z3177,(R (R Z6803 u88 88) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R Z484 u26 26),(R Z4234 u20 20),(R Z7677 u122 122),(R Z484 u26 26)⟩,⟨Z1468,(R Z5162 u102 102),Z1468,Z1468⟩,⟨(R u49 Z2518 49),(R (R Z6178 u82 82) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3321,Z6974,Z3321,Z3321⟩⟩,⟨⟨Z704,Z4628,(R Z7839 u122 122),Z704⟩,⟨(R Z1789 u36 36),Z5432,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2733 113),(R Z6378 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3553,(R Z7122 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3800,(R Z7268 u82 82),(R Z163 u36 36)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z4902,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2131,(R Z5804 u102 102),Z2131,Z2131⟩,⟨(R u63 Z3025 63),(R Z6690 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z354,(R Z4078 u76 76),(R Z7537 u88 88),Z354⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R Z5039 u76 76),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨(R Z2318 u47 47),Z6042,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3224 u122 122),(R Z6830 u94 94),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u15 Z525 15),Z4358,(R (R Z7704 u94 94) u122 122),(R u15 Z525 15)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5220 u20 20),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2537 113),(R Z6220 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3375,(R Z7006 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z742 79),Z4728,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1874,Z5486,Z1874,Z1874⟩,⟨(R Z2778 u22 22),(R Z6440 u116 116),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3602,Z7159,Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3616,(R Z7169 u122 122),(R u1 Z6 1)⟩,⟨(R u79 Z747 79),(R Z4736 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1894,Z5501,Z1894,Z1894⟩,⟨(R u86 Z2792 86),Z6456,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z173,Z3817,(R (R Z7282 u82 82) u122 122),Z173⟩,⟨Z1023,(R Z4909 u76 76),Z1023,Z1023⟩,⟨(R u44 Z2137 44),(R Z5814 u102 102),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3049 127),(R Z6698 u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z370,(R (R Z4088 u76 76) u102 102),(R Z7544 u88 88),Z370⟩,⟨Z1351,(R Z5045 u76 76),Z1351,Z1351⟩,⟨Z2339,Z6066,Z2339,Z2339⟩,⟨(R (R Z3229 u94 94) u122 122),(R (R Z6838 u94 94) u122 122),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z556 79),Z4422,(R Z7719 u94 94),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5240 u20 20),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),(R (R Z6232 u82 82) u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3397,(R Z7024 u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,(R (R Z7206 u82 82) u88 88),(R u65 Z29 65)⟩,⟨(R u15 Z766 15),Z4766,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1941,(R Z5624 u102 102),Z1941,Z1941⟩,⟨(R u127 Z2847 127),Z6540,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,Z7333,(R u65 Z226 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R Z4934 u20 20) u76 76),(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨Z2153,Z5856,Z2153,Z2153⟩,⟨(R u44 Z3085 44),Z6735,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4124 u20 20),Z7597,(R u1 Z408 1)⟩,⟨Z1389,(R Z5072 u20 20),Z1389,Z1389⟩,⟨(R u48 Z2360 48),Z6110,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3257 127),(R Z6890 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4486,(R Z7745 u116 116),(R u15 Z630 15)⟩,⟨(R Z1655 u94 94),(R Z5265 u20 20),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2598 49),Z6272,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3462,(R Z7057 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3706,(R Z7228 u82 82),(R u65 Z62 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4829 u102 102),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u104 Z2006 104),Z5707,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 Z2899 104),Z6580,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R Z272 u22 22),(R Z3982 u20 20),(R (R Z7498 u88 88) u116 116),(R Z272 u22 22)⟩,⟨(R Z1179 u88 88),(R Z4983 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2193 44),(R Z5976 u88 88),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u63 Z3140 63),(R Z6762 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4194 u20 20),Z7643,(R u65 Z450 65)⟩,⟨(R u90 Z1431 90),Z5137,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R (R Z2400 u102 102) u112 112),Z6154,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3291 127),(R (R Z6948 u88 88) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z688,Z4542,(R Z7791 u116 116),Z688⟩,⟨(R Z1735 u36 36),(R Z5296 u20 20),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6326,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3519,(R Z7104 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R Z7249 u82 82),(R u65 Z117 65)⟩,⟨Z960,(R Z4874 u102 102),Z960,Z960⟩,⟨Z2108,Z5742,Z2108,Z2108⟩,⟨Z2968,(R Z6626 u122 122),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z328 79),(R Z4050 u76 76),(R (R (R Z7521 u88 88) u94 94) u122 122),(R u79 Z328 79)⟩,⟨(R u90 Z1262 90),(R Z5011 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u48 (R u44 Z2249 44) 48),(R Z6020 u116 116),(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨Z3190,Z6810,Z3190,Z3190⟩⟩,⟨⟨(R u90 Z502 90),(R Z4247 u20 20),(R Z7687 u122 122),(R u90 Z502 90)⟩,⟨Z1490,Z5181,Z1490,Z1490⟩,⟨(R u113 Z2526 113),(R Z6188 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3327,(R Z6982 u94 94),Z3327,Z3327⟩⟩,⟨⟨Z715,Z4662,(R Z7851 u122 122),Z715⟩,⟨(R u100 Z1800 100),Z5447,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2745 113),(R (R Z6398 u88 88) u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3574,Z7131,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R (R Z7174 u82 82) u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z751 79),(R (R Z4742 u76 76) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1917,Z5587,Z1917,Z1917⟩,⟨Z2806,(R Z6484 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u100 Z180 100),Z3830,(R (R Z7290 u82 82) u116 116),(R u100 Z180 100)⟩,⟨(R u86 Z1051 86),(R Z4918 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2141,Z5826,Z2141,Z2141⟩,⟨(R u127 Z3057 127),(R (R Z6706 u116 116) u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4096 u76 76),(R Z7562 u88 88),(R Z377 u40 40)⟩,⟨Z1362,(R Z5054 u76 76),Z1362,Z1362⟩,⟨Z2345,Z6078,Z2345,Z2345⟩,⟨(R u63 Z3238 63),(R Z6845 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z573,(R Z4434 u102 102),(R Z7728 u94 94),Z573⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5247 u20 20),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),Z6244,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3413,(R Z7033 u122 122),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,(R (R (R Z7212 u82 82) u88 88) u116 116),(R u65 Z34 65)⟩,⟨(R u79 Z787 79),(R (R Z4775 u20 20) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1945 u40 40),Z5652,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2855,Z6554,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z237 65),Z3878,(R (R Z7400 u88 88) u94 94),(R u65 Z237 65)⟩,⟨Z1130,(R Z4954 u76 76),Z1130,Z1130⟩,⟨Z2167,(R Z5886 u82 82),Z2167,Z2167⟩,⟨(R u44 Z3091 44),Z6742,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u1 Z420 1),Z4142,(R Z7604 u122 122),(R u1 Z420 1)⟩,⟨Z1394,Z5095,Z1394,Z1394⟩,⟨(R u48 Z2364 48),Z6118,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3261 127),(R Z6905 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4506,(R Z7756 u116 116),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5278 u20 20) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),Z6286,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3488,(R Z7083 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R (R Z7235 u82 82) u116 116),(R u65 Z68 65)⟩,⟨Z934,Z4837,Z934,Z934⟩,⟨Z2029,(R Z5720 u102 102),Z2029,Z2029⟩,⟨(R u49 Z2917 49),(R Z6592 u116 116),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u86 Z285 86),Z4004,(R Z7504 u88 88),(R u86 Z285 86)⟩,⟨Z1191,(R (R Z4993 u76 76) u102 102),Z1191,Z1191⟩,⟨Z2229,Z5990,Z2229,Z2229⟩,⟨(R u127 Z3154 127),(R Z6794 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z460,(R Z4206 u20 20),(R Z7649 u116 116),Z460⟩,⟨(R Z1445 u76 76),Z5143,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u48 (R u44 Z2467 44) 48),Z6162,(R u48 (R u44 Z2467 44) 48),(R u48 (R u44 Z2467 44) 48)⟩,⟨(R u127 Z3297 127),(R Z6955 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z692,Z4550,(R Z7805 u116 116),Z692⟩,⟨(R u100 Z1753 100),(R Z5302 u20 20),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2712 49),(R (R Z6358 u88 88) u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3525,Z7114,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R Z7255 u82 82),(R u65 Z128 65)⟩,⟨Z964,Z4886,Z964,Z964⟩,⟨Z2115,(R Z5789 u102 102),Z2115,Z2115⟩,⟨(R Z2987 u26 26),(R Z6664 u116 116),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4055 u20 20) u76 76),(R Z7527 u88 88),(R u79 Z340 79)⟩,⟨(R u90 Z1268 90),(R (R Z5024 u76 76) u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2258 44),(R Z6028 u122 122),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3197,(R Z6817 u122 122),Z3197,Z3197⟩⟩,⟨⟨(R Z507 u76 76),Z4322,(R Z7693 u94 94),(R Z507 u76 76)⟩,⟨(R Z1496 u94 94),Z5191,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2530 113),(R Z6198 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3351,Z6993,Z3351,Z3351⟩⟩,⟨⟨(R Z721 u94 94),Z4686,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5462,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2756,Z6414,Z2756,Z2756⟩,⟨Z3579,(R Z7136 u122 122),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R (R Z7191 u82 82) u94 94),(R u65 Z20 65)⟩,⟨(R u79 Z757 79),(R Z4746 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1922 u102 102),Z5600,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2815 63),(R Z6494 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z194,Z3843,(R Z7308 u88 88),Z194⟩,⟨(R u86 Z1058 86),(R (R Z4924 u20 20) u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2145,Z5841,Z2145,Z2145⟩,⟨Z3068,Z6713,Z3068,Z3068⟩⟩,⟨⟨(R u104 Z383 104),(R Z4110 u76 76),(R (R Z7566 u88 88) u122 122),(R u104 Z383 104)⟩,⟨Z1367,(R Z5061 u20 20),Z1367,Z1367⟩,⟨(R u48 Z2350 48),(R Z6090 u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3249 127),(R Z6860 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4464,Z7733,(R u44 Z580 44)⟩,⟨Z1617,(R Z5255 u20 20),Z1617,Z1617⟩,⟨(R u49 Z2550 49),(R Z6252 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3432,(R Z7040 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3682,(R Z7217 u82 82),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4782 u20 20),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,(R Z5674 u102 102),Z1977,Z1977⟩,⟨Z2872,(R Z6560 u116 116),Z2872,Z2872⟩⟩,⟨⟨Z247,Z3882,(R Z7440 u94 94),Z247⟩,⟨Z1142,(R Z4959 u76 76),Z1142,Z1142⟩,⟨(R (R Z2183 u108 108) u122 122),Z5956,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R Z6747 u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z429,(R Z4156 u102 102),(R Z7620 u116 116),Z429⟩,⟨Z1413,Z5116,Z1413,Z1413⟩,⟨Z2381,Z6130,Z2381,Z2381⟩,⟨(R u63 Z3266 63),(R Z6909 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4517 u102 102),Z7764,(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5283 u20 20) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2645 u116 116),(R Z6294 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3495,(R Z7087 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3741,(R (R Z7239 u82 82) u94 94),(R u1 Z90 1)⟩,⟨(R Z940 u20 20),Z4852,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5726,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u49 Z2932 49),(R Z6600 u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z300,Z4022,(R Z7510 u88 88),Z300⟩,⟨(R (R Z1204 u20 20) u22 22),(R Z5001 u76 76),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R Z2237 u108 108),Z5998,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3165 127),(R Z6798 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z481,(R (R Z4218 u20 20) u102 102),(R Z7664 u116 116),Z481⟩,⟨Z1456,(R Z5158 u102 102),Z1456,Z1456⟩,⟨(R u49 Z2511 49),(R Z6170 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3318,(R Z6968 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z696,(R Z4615 u102 102),(R Z7814 u122 122),Z696⟩,⟨(R Z1786 u36 36),(R Z5310 u20 20),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2727 113),(R Z6368 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3546,(R Z7118 u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z141,Z3795,(R (R Z7262 u82 82) u116 116),Z141⟩,⟨Z969,Z4896,Z969,Z969⟩,⟨Z2125,(R Z5800 u102 102),Z2125,Z2125⟩,⟨(R Z2991 u26 26),(R Z6670 u122 122),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4072 u76 76),(R Z7531 u88 88),(R u79 Z346 79)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z5030 u76 76),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨Z2300,(R Z6036 u82 82),Z2300,Z2300⟩,⟨Z3201,(R Z6826 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z518 15),Z4342,(R Z7697 u94 94),(R u15 Z518 15)⟩,⟨Z1504,(R (R Z5213 u20 20) u102 102),Z1504,Z1504⟩,⟨(R u113 Z2534 113),(R Z6210 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3357,Z6999,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z728 15),Z4704,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z5479 u102 102),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨Z2770,Z6428,Z2770,Z2770⟩,⟨Z3593,(R Z7149 u116 116),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,(R (R Z7202 u82 82) u88 88),(R u65 Z24 65)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z4751 u20 20),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1931,(R Z5618 u102 102),Z1931,Z1931⟩,⟨(R u127 Z2837 127),(R (R Z6530 u94 94) u122 122),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3849,(R Z7312 u88 88),(R u1 Z211 1)⟩,⟨(R u86 Z1112 86),(R (R Z4929 u20 20) u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u44 Z2149 44),Z5850,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3080,Z6721,Z3080,Z3080⟩⟩,⟨⟨(R u104 Z394 104),(R Z4116 u76 76),Z7588,(R u104 Z394 104)⟩,⟨Z1376,(R Z5067 u20 20),Z1376,Z1376⟩,⟨Z2356,(R Z6102 u82 82),Z2356,Z2356⟩,⟨(R u127 Z3253 127),(R Z6881 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z586,Z4472,Z7739,Z586⟩,⟨Z1630,(R Z5260 u20 20),Z1630,Z1630⟩,⟨Z2594,Z6260,Z2594,Z2594⟩,⟨Z3452,(R Z7049 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3697,(R Z7223 u82 82),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4806,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1999 u40 40) u47 47),Z5690,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R Z2883 u40 40),(R Z6568 u122 122),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z260,(R Z3974 u76 76),(R (R Z7490 u88 88) u94 94),Z260⟩,⟨Z1167,(R Z4964 u76 76),Z1167,Z1167⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z5964 u82 82),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u63 Z3125 63),(R (R Z6753 u82 82) u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4178,(R (R Z7631 u116 116) u122 122),(R u65 Z441 65)⟩,⟨(R u90 Z1424 90),Z5126,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6138,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3271 63),(R (R Z6916 u82 82) u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z671,Z4524,Z7772,Z671⟩,⟨Z1712,(R Z5290 u20 20),Z1712,Z1712⟩,⟨(R Z2669 u20 20),Z6314,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3501,(R (R Z7094 u88 88) u122 122),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3760,(R (R (R Z7245 u82 82) u94 94) u116 116),(R u1 Z101 1)⟩,⟨Z950,(R Z4869 u102 102),Z950,Z950⟩,⟨Z2096,Z5736,Z2096,Z2096⟩,⟨(R u113 Z2956 113),(R Z6618 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4042,(R (R Z7516 u88 88) u94 94),(R u15 Z309 15)⟩,⟨Z1254,(R Z5006 u76 76),Z1254,Z1254⟩,⟨(R u48 (R u44 Z2243 44) 48),Z6014,(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨Z3182,(R Z6804 u88 88),Z3182,Z3182⟩⟩,⟨⟨(R Z485 u26 26),(R Z4242 u20 20),(R Z7682 u116 116),(R Z485 u26 26)⟩,⟨Z1469,(R Z5163 u102 102),Z1469,Z1469⟩,⟨(R u49 Z2520 49),(R (R Z6180 u82 82) u88 88),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3323,Z6976,Z3323,Z3323⟩⟩,⟨⟨Z706,Z4644,(R Z7840 u116 116),Z706⟩,⟨(R u100 Z1796 100),Z5440,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2738 113),(R Z6386 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3555,(R Z7124 u94 94),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3810,(R (R Z7269 u82 82) u116 116),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z4903,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2133,(R Z5805 u102 102),Z2133,Z2133⟩,⟨(R u63 Z3031 63),(R Z6692 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z356,(R Z4080 u76 76),(R (R Z7538 u88 88) u122 122),Z356⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R Z5040 u76 76),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨(R Z2319 u47 47),(R Z6046 u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R (R Z3225 u94 94) u122 122),(R Z6831 u94 94),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u15 Z531 15),Z4360,(R Z7706 u94 94),(R u15 Z531 15)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5221 u20 20),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2538 113),(R (R Z6222 u82 82) u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3378,Z7007,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z743 79),Z4730,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1875,Z5491,Z1875,Z1875⟩,⟨Z2781,Z6442,Z2781,Z2781⟩,⟨Z3604,(R Z7160 u116 116),Z3604,Z3604⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34204 ok34204)
