import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s31648 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 7231952429390097743908) (lf 57349)) (node (lf 1400875) (lf 981863889644453904) (lf 972892976018292818) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 1116991671688069172) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110016824881924623630630956) (lf 107764958265412) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624270987) (lf 3187075) (lf 891803990382575654) (lf 13624270987)) (node (lf 64325524299827) (lf 117653516156952) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672078421) (lf 8855365002464456196160) (lf 64327672078421) (lf 64327672078421)) (node (lf 8121147447) (lf 801731996492808200) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 810743601377476654) (lf 990889780730888242) (lf 1237015)) (node (lf 136351858475188) (lf 900805692481929244) (lf 136351858475188) (lf 136351858475188)) (node (lf 121510733373595) (lf 105014500835336) (lf 121510733373595) (lf 121510733373595)) (node (lf 140754468831452) (lf 115456506216456) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 1319055) (lf 131948912214083) (lf 972885277557686332) (lf 1319055)) (node (lf 1614019) (lf 927851479636181036) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 1004403883113906214) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473693) (lf 882786895388966932) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1204359) (lf 3490135) (lf 7305793448880598712356) (lf 1204359)) (node (lf 59926403964965) (lf 102258474057752) (lf 59926403964965) (lf 59926403964965)) (node (lf 7315628109) (lf 9298276004821570879540) (lf 7315628109) (lf 7315628109)) (node (lf 110620845065368920025317422) (lf 115461539561554) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5301985295) (lf 878297594512916496) (lf 990883184466690086) (lf 5301985295)) (node (lf 99517816152213) (lf 1080981565829988376) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104419557713690646) (lf 927851480038883400) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 66528440393833) (lf 990885382684229640) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 84626873552489231146975240) (lf 1080971125033140276) (lf 8117540267814424346674) (lf 84626873552489231146975240)) (node (lf 1126004372998013082) (lf 9298140883638609985564) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 51133398294557) (lf 12818645000) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023663) (lf 7231862348601457147924) (lf 2023663) (lf 2023663))) (node (node (lf 2214797329) (lf 702640709660016656) (lf 115455700910140) (lf 2214797329)) (node (lf 98531217785703672605851654) (lf 117653516222508) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 1004423674591936554) (lf 1892455) (lf 1892455)) (node (lf 3309867) (lf 891794097059708948) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1220741) (lf 3195235) (lf 945846089486581796) (lf 1220741)) (node (lf 16040452263) (lf 98961684070424) (lf 16040452263) (lf 16040452263)) (node (lf 647241) (lf 1080963973643927606) (lf 647241) (lf 647241)) (node (lf 13577380161132323242088) (lf 12818743400) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1812111379) (lf 113260637044760) (lf 972870983906459690) (lf 1812111379)) (node (lf 135802102669463) (lf 963856087935975452) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603545) (lf 1117005965339246668) (lf 48934106603545) (lf 48934106603545)) (node (lf 140754200232120) (lf 972878680487821320) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 12550627467) (lf 1080966176089964602) (lf 101162854875192) (lf 12550627467)) (node (lf 68723839311917) (lf 98961147199532) (lf 68723839311917) (lf 68723839311917)) (node (lf 16913244378) (lf 945860935041040404) (lf 16913244378) (lf 16913244378)) (node (lf 17249050873) (lf 8707610881700160389140) (lf 17249050873) (lf 17249050873))) (node (node (lf 1466531) (lf 7379508356586416799760) (lf 7969903274725300846660) (lf 1466531)) (node (lf 4899528773) (lf 9297996778346138517550) (lf 4899528773) (lf 4899528773)) (node (lf 8121032805) (lf 1004418177973239864) (lf 8121032805) (lf 8121032805)) (node (lf 3359031) (lf 1062930883168501780) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 3408241) (lf 8117333095634495160358) (lf 13356032135)) (node (lf 102816619602099) (lf 900825483422728216) (lf 102816619602099) (lf 102816619602099)) (node (lf 1089990970954113218) (lf 9298086856935755857978) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1126035163082014898) (lf 1062930883167813640) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 46731190542357) (lf 95668450738220) (lf 8117540263416377835562) (lf 46731190542357)) (node (lf 8120639543) (lf 819740899189112860) (lf 8120639543) (lf 8120639543)) (node (lf 136903762043081) (lf 9150666037728258162766) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727732084845) (lf 945863679390810120) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14832345243) (lf 1080973872671359048) (lf 945857083797553208) (lf 14832345243)) (node (lf 1564855) (lf 900822184887795756) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 882810541331480612) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 7453286327881157722132) (lf 3375377) (lf 3375377))) (node (node (lf 819750800901554310) (lf 7600959357463881646096) (lf 107759925002308) (lf 819750800901554310)) (node (lf 57730333745161) (lf 7379562419573154644020) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943787) (lf 12818645052) (lf 16040943787) (lf 16040943787)) (node (lf 3408193) (lf 765702100633337892) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548869) (lf 3293515) (lf 8117396144929766834212) (lf 548869)) (node (lf 58827831877675) (lf 9298140877041540218896) (lf 1062964968565866578) (lf 58827831877675)) (node (lf 981897982089117834) (lf 8855364995867386429492) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 110016824881924623227781164) (lf 1004423676470984774) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 10537279627) (lf 3416479) (lf 91267250225190) (lf 10537279627)) (node (lf 33538930286629) (lf 138546787221528) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327403610133) (lf 1116998268757901376) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986667575) (lf 891803990382395400) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159251) (lf 900827139535339566) (lf 7453367409167124955186) (lf 12282159251)) (node (lf 33539064487979) (lf 9298059818845317169180) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407790235) (lf 105015306240008) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007727) (lf 118755041148936) (lf 1007727) (lf 1007727))) (node (node (lf 1269903) (lf 1080983770423492698) (lf 107759924707388) (lf 1269903)) (node (lf 1613893) (lf 1117002666804314156) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1004413778718703654) (lf 7047258181) (lf 7047258181)) (node (lf 3440927) (lf 972858889278554132) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1335435) (lf 3490139) (lf 8117450188125295378468) (lf 1335435)) (node (lf 1351139265865949226) (lf 113254932512792) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 5302181903) (lf 7379562420672666271798) (lf 5302181903) (lf 5302181903)) (node (lf 16175194287) (lf 122609640308818) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892722831) (lf 900827137522073616) (lf 7231925411090868355114) (lf 13892722831)) (node (lf 101167217918100) (lf 1117024657037197336) (lf 101167217918100) (lf 101167217918100)) (node (lf 119311441649815) (lf 9298086864632337252424) (lf 119311441649815) (lf 119311441649815)) (node (lf 66527500640313) (lf 97860561813512) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 84628054252200188107194376) (lf 837769597188259894) (lf 8707854092572713254962) (lf 84628054252200188107194376)) (node (lf 35738222026781) (lf 837765192095219756) (lf 35738222026781) (lf 35738222026781)) (node (lf 6241820749) (lf 860277698713649172) (lf 6241820749) (lf 6241820749)) (node (lf 1958079) (lf 738671709728833556) (lf 1958079) (lf 1958079))) (node (node (lf 532513) (lf 810727101253910544) (lf 1062968266563715132) (lf 532513)) (node (lf 113812943986823) (lf 138546787287084) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449927719) (lf 1004411580500721714) (lf 7449927719) (lf 7449927719)) (node (lf 3440941) (lf 7969939277134040809492) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221666949) (lf 3342691) (lf 972867687250853924) (lf 13221666949)) (node (lf 16174817455) (lf 864791188308672536) (lf 16174817455) (lf 16174817455)) (node (lf 7583932489) (lf 864793388137316410) (lf 7583932489) (lf 7583932489)) (node (lf 1990771) (lf 738671705165299720) (lf 1990771) (lf 1990771))) (node (node (lf 10134659219) (lf 117660831105048) (lf 93466273480746) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 1134992876326191132) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106505241) (lf 131948912214092) (lf 48934106505241) (lf 48934106505241)) (node (lf 8255135803) (lf 101162854842376) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286173) (lf 927847087293972544) (lf 8117450199120411656248) (lf 1286173)) (node (lf 68723570810909) (lf 1080962874132037676) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827035) (lf 105013293416468) (lf 1827035) (lf 1827035)) (node (lf 17249018049) (lf 765693304540315668) (lf 17249018049) (lf 17249018049))) (node (node (lf 6778363941) (lf 8855247882485865283600) (lf 8117513256112264724548) (lf 6778363941)) (node (lf 4899528713) (lf 9150485876150976970798) (lf 4899528713) (lf 4899528713)) (node (lf 108807751488355205487820872) (lf 101162049593400) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522871) (lf 6567788577942053109796) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1677860873) (lf 3506545) (lf 801731997163995174) (lf 1677860873)) (node (lf 133603213615283) (lf 1080969471201902616) (lf 133603213615283) (lf 133603213615283)) (node (lf 8929206034056095482002) (lf 900825483691229248) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867061) (lf 801730896981164040) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 83418980840616371656237074) (lf 105564055535660) (lf 8707854088174666743850) (lf 83418980840616371656237074)) (node (lf 3825639449) (lf 7600896313666168111132) (lf 3825639449) (lf 3825639449)) (node (lf 136354006221000) (lf 1135024762163740756) (lf 136354006221000) (lf 136354006221000)) (node (lf 68727329235005) (lf 1062957271447273480) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14832345237) (lf 113260637044812) (lf 972878681561825336) (lf 14832345237)) (node (lf 11806492703664705601592) (lf 1080966172666970156) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876163) (lf 909832139095752740) (lf 1876163) (lf 1876163)) (node (lf 3178773) (lf 801722104512135188) (lf 3178773) (lf 3178773))) (node (node (lf 8486322024707295297670) (lf 9150485859658302554128) (lf 1062958370959196230) (lf 8486322024707295297670)) (node (lf 13490503876) (lf 9298023803242437673012) (lf 13490503876) (lf 13490503876)) (node (lf 1941613) (lf 129757338239036) (lf 1941613) (lf 1941613)) (node (lf 3522881) (lf 7969759141945038684196) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548875) (lf 3162451) (lf 882795691481989156) (lf 548875)) (node (lf 102816082649227) (lf 864776894657298456) (lf 118755041280088) (lf 102816082649227)) (node (lf 5167996997) (lf 1080962874132299828) (lf 5167996997) (lf 5167996997)) (node (lf 1135039063399416036) (lf 972888583004946506) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9664807044) (lf 3408255) (lf 8707745999584586399782) (lf 9664807044)) (node (lf 64325255864357) (lf 1080977167783411736) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 9298239982621621616704) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130743) (lf 91266444738568) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429905047) (lf 1116988376039227438) (lf 882803390479368242) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 981870486714155036) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029609626) (lf 107764957872136) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105591) (lf 129749620686856) (lf 2105591) (lf 2105591))) (node (node (lf 1564823) (lf 864770297587499024) (lf 108858631045180) (lf 1564823)) (node (lf 97926681115941660810297348) (lf 117653516156972) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 105014501376038) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 81371645575188) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 891802893152731172) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 136347495268376) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071978770998051014) (lf 9150449851752004452406) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911023) (lf 1062968272133914712) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706439) (lf 1134996725959720976) (lf 7231952432688632627242) (lf 13892706439)) (node (lf 31339772796967) (lf 810733698323677212) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571270) (lf 1135017065582329928) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955257345633878072) (lf 97863514603528) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 6107144219) (lf 1080963977066709046) (lf 1062947376379822130) (lf 6107144219)) (node (lf 68723570860085) (lf 95663149137964) (lf 68723570860085) (lf 68723570860085)) (node (lf 6241755165) (lf 1004396185324437524) (lf 6241755165) (lf 6241755165)) (node (lf 1056893) (lf 6567788569145960087572) (lf 1056893) (lf 1056893))) (node (node (lf 105563922071696) (lf 900799095143497744) (lf 120954064437308) (lf 105563922071696)) (node (lf 127008023109831) (lf 1080983764853276716) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 122607492726834) (lf 16577781959) (lf 16577781959)) (node (lf 3457327) (lf 945837293393559572) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617319431) (lf 3195245) (lf 1062939679261524004) (lf 2617319431)) (node (lf 16107700398) (lf 1080963973643681816) (lf 16107700398) (lf 16107700398)) (node (lf 598033) (lf 9150449853951027707962) (lf 598033) (lf 598033)) (node (lf 7852679219) (lf 828743699054886920) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013723795) (lf 89620667007004) (lf 8117450191423830261802) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 7379508363183486566428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385241) (lf 1080983764853276748) (lf 5973385241) (lf 5973385241)) (node (lf 16980598971) (lf 115454224334856) (lf 16980598971) (lf 16980598971))) (node (node (lf 10478020867438799962132) (lf 1135012670153392192) (lf 7969885253729721565240) (lf 10478020867438799962132)) (node (lf 95509714830349899516968988) (lf 864791188308672556) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1056861) (lf 105013293514772) (lf 1056861) (lf 1056861)) (node (lf 3219847) (lf 7969759133148945661972) (lf 3219847) (lf 3219847))) (node (node (lf 1026919682161262724) (lf 9297996761853464100880) (lf 8117540277710028996676) (lf 1026919682161262724)) (node (lf 7047028805) (lf 1135002771931168814) (lf 7047028805) (lf 7047028805)) (node (lf 7315742763) (lf 1062972119954849848) (lf 7315742763) (lf 7315742763)) (node (lf 3506491) (lf 7305658340891777351716) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1138699) (lf 3277173) (lf 7231952430489609371686) (lf 1138699)) (node (lf 8929061900174174208146) (lf 927851479636181016) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 48933972369429) (lf 9298059838636526469184) (lf 48933972369429) (lf 48933972369429)) (node (lf 112434676557187077582389300) (lf 891802890870751240) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 99516339626131) (lf 113260637044780) (lf 828760191998033970) (lf 99516339626131)) (node (lf 8120705081) (lf 9297996768450533867548) (lf 8120705081) (lf 8120705081)) (node (lf 50033349713947) (lf 1135039055815114836) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792886373586534460) (lf 1062958370958917640) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270351) (lf 963883580894396494) (lf 8707854095871248138296) (lf 270351)) (node (lf 12953526433) (lf 105558217064492) (lf 12953526433) (lf 12953526433)) (node (lf 1892547) (lf 990896932388569124) (lf 1892547) (lf 1892547)) (node (lf 3375385) (lf 7231952420594004721684) (lf 3375385) (lf 3375385))) (node (node (lf 3825524745) (lf 981863889644388368) (lf 990902975675990090) (lf 3825524745)) (node (lf 1663051) (lf 8043681235024925491252) (lf 1663051) (lf 1663051)) (node (lf 68726792478765) (lf 1004413780731969604) (lf 68726792478765) (lf 68726792478765)) (node (lf 3227973) (lf 6789203550022498926628) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 990882084149493796) (lf 1204357)) (node (lf 1053937981793255562) (lf 1134992876326060056) (lf 1062970466124005468) (lf 1053937981793255562)) (node (lf 59928551710789) (lf 9150566944242804670516) (lf 59928551710789) (lf 59928551710789)) (node (lf 138554573168868) (lf 1062972121162809418) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 1171471) (lf 107212047581200) (lf 8707773021182350671910) (lf 1171471)) (node (lf 64325524299797) (lf 131948912214040) (lf 64325524299797) (lf 64325524299797)) (node (lf 47834326425623) (lf 981894675969966152) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781943) (lf 882798990016725000) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759285257) (lf 900827139937992756) (lf 8707773027779420438578) (lf 31337759285257)) (node (lf 138001260044443) (lf 8855364982673246896156) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241869901) (lf 111063492804616) (lf 6241869901) (lf 6241869901)) (node (lf 2056439) (lf 6272631656766815633428) (lf 2056439) (lf 2056439))) (node (node (lf 2214830105) (lf 79170474541072) (lf 990902974870536252) (lf 2214830105)) (node (lf 1026930679425286276) (lf 113255335444524) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676933) (lf 860288695306485802) (lf 15906676933) (lf 15906676933)) (node (lf 3424553) (lf 8117450179329202356244) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 8707773020082839044132) (lf 4630585349)) (node (lf 11745452199) (lf 864790088797028376) (lf 11745452199) (lf 11745452199)) (node (lf 8781650092016033906830) (lf 9150485880549023481910) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 1062972122370768988) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1224996691971784712) (lf 95668450738200) (lf 8707691958588081111082) (lf 1224996691971784712)) (node (lf 101717107957911) (lf 900805692213264412) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 9298239987019668127816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140754200477880) (lf 882806686598234120) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12550643867) (lf 900827140340645946) (lf 972878680487854136) (lf 12550643867)) (node (lf 35738221977645) (lf 819754091852234796) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725718556701) (lf 882810540257738772) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034753) (lf 7748380189865518874644) (lf 8658034753) (lf 8658034753))) (node (node (lf 417827) (lf 1080943082922672144) (lf 7969885260326791331908) (lf 417827)) (node (lf 8486430125394151096454) (lf 1135043453861691436) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642343) (lf 882810542673657912) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227955) (lf 972858891157831700) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208351879) (lf 3342701) (lf 765703200144965670) (lf 11208351879)) (node (lf 32439284441139) (lf 102259682131992) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033618231379) (lf 8855337977568157040698) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 945837291111350280) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161436819) (lf 89620667269148) (lf 891806191687614506) (lf 14161436819)) (node (lf 4362543159) (lf 9150395794262824747036) (lf 4362543159) (lf 4362543159)) (node (lf 8120901705) (lf 963883575726997582) (lf 8120901705) (lf 8120901705)) (node (lf 16846250171) (lf 129749620326408) (lf 16846250171) (lf 16846250171))) (node (node (lf 10478164998020038606868) (lf 109962102210632) (lf 909828286778523704) (lf 10478164998020038606868)) (node (lf 516151) (lf 1080963973643681836) (lf 516151) (lf 516151)) (node (lf 942181) (lf 860280998322323492) (lf 942181) (lf 942181)) (node (lf 3318163) (lf 765693308298412052) (lf 3318163) (lf 3318163))) (node (node (lf 56628540203047) (lf 864770298930003984) (lf 990899677141106756) (lf 56628540203047)) (node (lf 57729259970569) (lf 7379535397975390371892) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846266603) (lf 122608834625596) (lf 16846266603) (lf 16846266603)) (node (lf 3309885) (lf 747687705076613156) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1269899) (lf 3424633) (lf 828753597881057318) (lf 1269899)) (node (lf 31339638579237) (lf 1117002666804314136) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135158341) (lf 1080969471202000960) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187076642734132) (lf 90166933094408) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 98966516703378) (lf 136350381572140) (lf 891810587452342322) (lf 98966516703378)) (node (lf 136901614297269) (lf 864776895999770652) (lf 136901614297269) (lf 136901614297269)) (node (lf 121510733439179) (lf 14966128703) (lf 121510733439179) (lf 121510733439179)) (node (lf 140754468946156) (lf 1062960569982205960) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 516111) (lf 117653516222499) (lf 1062950674914705464) (lf 516111)) (node (lf 565315) (lf 1080969471201902636) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 1062954526426628132) (lf 1925283) (lf 1925283)) (node (lf 3490073) (lf 8117396136133673811988) (lf 3490073) (lf 3490073))) (node (node (lf 7046897701) (lf 8855364976076177129488) (lf 111058459885642) (lf 7046897701)) (node (lf 58829174300683) (lf 927840484519936052) (lf 58829174300683) (lf 58829174300683)) (node (lf 68727060930605) (lf 1004423676336767044) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162439) (lf 8117369123332002562084) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90117) (lf 3162443) (lf 7305739405685070168100) (lf 90117)) (node (lf 32438747504683) (lf 1080943082922999824) (lf 990907373722501202) (lf 32438747504683)) (node (lf 129207314800843) (lf 1135006070465986612) (lf 129207314800843) (lf 129207314800843)) (node (lf 110016382146554406048989228) (lf 122608700784708) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476885643) (lf 3219847) (lf 909818389160493094) (lf 11476885643)) (node (lf 29140480991253) (lf 119852807847960) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133264076821) (lf 9150512907644345892928) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986896983) (lf 828753594659684360) (lf 7986896983) (lf 7986896983))) (node (node (lf 3691192343) (lf 819750800632234030) (lf 97863514685490) (lf 3691192343)) (node (lf 136352328261814) (lf 7600959364060951412764) (lf 136352328261814) (lf 136352328261814)) (node (lf 138003407855819) (lf 122606686879752) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056891) (lf 990910671452045320) (lf 1056891) (lf 1056891))) (node (node (lf 1564833) (lf 131954482479188) (lf 990899676335603772) (lf 1564833)) (node (lf 1630403) (lf 109956800512044) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 122606687060006) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 891794094777925652) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335431) (lf 3359067) (lf 7453367401470543560740) (lf 1335431)) (node (lf 59927477723179) (lf 105557411594264) (lf 59927477723179) (lf 59927477723179)) (node (lf 59929625468997) (lf 7084387493895012302902) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194347) (lf 122609640210514) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956875) (lf 878301992559493136) (lf 990883185271996454) (lf 9731956875)) (node (lf 101716973625493) (lf 1117010363385823256) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748167) (lf 7896134315027861192776) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528306077785) (lf 93465468026888) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 84628054252200188107210772) (lf 1116991674574110772) (lf 8707836078174203740210) (lf 84628054252200188107210772)) (node (lf 9224227823600260169882) (lf 9150666010240467468316) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605901) (lf 14966128648) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023647) (lf 7748371182666264117268) (lf 2023647) (lf 2023647))) (node (node (lf 4362346521) (lf 702640711807500304) (lf 115456506216508) (lf 4362346521)) (node (lf 98531217821732469624815622) (lf 119852807913516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 105014769811498) (lf 7449944167) (lf 7449944167)) (node (lf 3326251) (lf 8117477200926966628372) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1351813) (lf 3228003) (lf 8117540260117842952228) (lf 1351813)) (node (lf 131403384938639) (lf 963869282075574296) (lf 131403384938639) (lf 131403384938639)) (node (lf 925775) (lf 9150666024534118629430) (lf 925775) (lf 925775)) (node (lf 16175194349) (lf 14966227048) (lf 16175194349) (lf 16175194349))) (node (node (lf 3422724115) (lf 113262784528408) (lf 990885382684377130) (lf 3422724115)) (node (lf 100617327796375) (lf 981870486713892892) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401673) (lf 1135020364117164108) (lf 5973401673) (lf 5973401673)) (node (lf 2056315) (lf 990893079265738760) (lf 2056315) (lf 2056315))) (node (node (lf 14698111115) (lf 1135009371618508858) (lf 7453367412465659838520) (lf 14698111115)) (node (lf 68723839311901) (lf 98961684070444) (lf 68723839311901) (lf 68723839311901)) (node (lf 14832844956) (lf 1004418175557320724) (lf 14832844956) (lf 14832844956)) (node (lf 17249050865) (lf 747678909788897300) (lf 17249050865) (lf 17249050865))) (node (node (lf 1351717) (lf 810727102864588816) (lf 909834883848290372) (lf 1351717)) (node (lf 57729259987013) (lf 9298023799943902789678) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121098345) (lf 972882535221231672) (lf 8121098345) (lf 8121098345)) (node (lf 3424567) (lf 81371645935636) (lf 3424567) (lf 3424567)))) (node (node (node (lf 891803995751956615) (lf 3441009) (lf 765703203097755686) (lf 891803995751956615)) (node (lf 100617462112403) (lf 105558217064472) (lf 100617462112403) (lf 100617462112403)) (node (lf 981902380672499858) (lf 1080966172667183162) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727597867123) (lf 81371645247496) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 46732801155093) (lf 98966985670700) (lf 972870984980430890) (lf 46732801155093)) (node (lf 66524279136281) (lf 7084387479601361141788) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564376776) (lf 9298239990318203011150) (lf 14564376776) (lf 14564376776)) (node (lf 70926889558125) (lf 972885277557686280) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10805813397) (lf 1080973874818842696) (lf 8707809059874974351416) (lf 10805813397)) (node (lf 1564847) (lf 102259682132012) (lf 1564847) (lf 1564847)) (node (lf 1892581) (lf 1004410480049553444) (lf 1892581) (lf 1892581)) (node (lf 3440913) (lf 7748434233061047418900) (lf 3440913) (lf 3440913))) (node (node (lf 1035927981531652258) (lf 900799095949033488) (lf 1062957271984472132) (lf 1035927981531652258)) (node (lf 119310502125765) (lf 864790089602433076) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846250187) (lf 14966128700) (lf 16846250187) (lf 16846250187)) (node (lf 3440961) (lf 7231889378995314442276) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 90119) (lf 3178833) (lf 828752498369429540) (lf 90119)) (node (lf 58827831894059) (lf 9150666003643397701648) (lf 8707854113463434182744) (lf 58827831894059)) (node (lf 1053955576127045770) (lf 9150512901047276126260) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104396091627) (lf 108864469794886) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10537279621) (lf 3539325) (lf 7453367402570055188518) (lf 10537279621)) (node (lf 33538930286613) (lf 113255335444504) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327672045637) (lf 1135012667535818816) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130803) (lf 909818389160312840) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429642899) (lf 95668451049518) (lf 7748515314347014651954) (lf 14429642899)) (node (lf 32439015923739) (lf 927827290380402716) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675210) (lf 105015708942344) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 974959) (lf 120953259130888) (lf 974959) (lf 974959))) (node (node (lf 1564827) (lf 1135039058432458864) (lf 909835981346619452) (lf 1564827)) (node (lf 97926681115943860034904130) (lf 1135017065582231596) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258149) (lf 1004418176765280294) (lf 7047258149) (lf 7047258149)) (node (lf 3490079) (lf 990873288056471572) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597579) (lf 3539291) (lf 882795693897973796) (lf 1597579)) (node (lf 1351139265865949220) (lf 5637505048) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 131405532717255) (lf 864791189114060854) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943823) (lf 990910678095855704) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222795) (lf 89619861962768) (lf 801734199140040746) (lf 11745222795)) (node (lf 99517749035156) (lf 1135039055815114776) (lf 99517749035156) (lf 99517749035156)) (node (lf 135804250415255) (lf 981894675970031688) (lf 135804250415255) (lf 135804250415255)) (node (lf 113643749955258445950812216) (lf 882803388063301640) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1269787) (lf 900827140072210486) (lf 990889782341763122) (lf 1269787)) (node (lf 68723839311931) (lf 864786790262095916) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389369941) (lf 1004392886789505044) (lf 8389369941) (lf 8389369941)) (node (lf 9445859000902036996286) (lf 8707601874500905631764) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10805813393) (lf 819734300642869264) (lf 118755041148988) (lf 10805813393)) (node (lf 127008023060679) (lf 1080981565829988396) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 972882534818578482) (lf 6912794663) (lf 6912794663)) (node (lf 3457325) (lf 8117513229723985657876) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221798021) (lf 3178857) (lf 990882084955062308) (lf 13221798021)) (node (lf 16174669969) (lf 900819985864507416) (lf 16174669969) (lf 16174669969)) (node (lf 925773) (lf 7600923351756606799930) (lf 925773) (lf 925773)) (node (lf 7986913395) (lf 747678904554258440) (lf 7986913395) (lf 7986913395))) (node (node (lf 10403094675) (lf 131954482479128) (lf 7453367404769078444074) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 783712102170083356) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882073) (lf 136347495596108) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599027) (lf 107756703416328) (lf 16980599027) (lf 16980599027))) (node (node (lf 33537051025429) (lf 927848738507571264) (lf 882806689014251576) (lf 33537051025429)) (node (lf 68723570745373) (lf 1116991671687872556) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827031) (lf 122605479460884) (lf 1827031) (lf 1827031)) (node (lf 17248952513) (lf 7231889370199221420052) (lf 17248952513) (lf 17248952513))) (node (node (lf 88255274414894044026257412) (lf 9150395787665754980368) (lf 945863680867319876) (lf 88255274414894044026257412)) (node (lf 57730333745223) (lf 9298059828740921819182) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925227) (lf 105015709335608) (lf 1925227) (lf 1925227)) (node (lf 3359035) (lf 6789149506826970382372) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4899086345) (lf 3539313) (lf 8707664934791293583398) (lf 4899086345)) (node (lf 6863008549520194945170) (lf 1116998268757737496) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51133264076883) (lf 7600959383852160712768) (lf 51133264076883) (lf 51133264076883)) (node (lf 66528305913909) (lf 828752495148040200) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 83418980840614172431630340) (lf 109962102112300) (lf 990885384295252010) (lf 83418980840614172431630340)) (node (lf 8120639541) (lf 837755298235498524) (lf 8120639541) (lf 8120639541)) (node (lf 16644776136) (lf 1080983764853276756) (lf 16644776136) (lf 16644776136)) (node (lf 68726792364093) (lf 107759924707336) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 990879889489084564) (lf 10939433036) (lf 8707836081472738623544) (lf 990879889489084564)) (node (lf 96718788228421268288241696) (lf 1116994970222805036) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876131) (lf 1004413778584485924) (lf 1876131) (lf 1876131)) (node (lf 3277077) (lf 8707664924895688933396) (lf 3277077) (lf 3277077))) (node (node (lf 3825524773) (lf 9298059812248247402512) (lf 108859436630086) (lf 3825524773)) (node (lf 118760746303684) (lf 900818886621462580) (lf 118760746303684) (lf 118760746303684)) (node (lf 62129722712141) (lf 12818743356) (lf 62129722712141) (lf 62129722712141)) (node (lf 3547567) (lf 8117333094534983532580) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195219) (lf 891802890870947876) (lf 77978150488493595035746308)) (node (lf 129205167055019) (lf 85767007469592) (lf 1062968267100749912) (lf 129205167055019)) (node (lf 6241755211) (lf 1116991671688134708) (lf 6241755211) (lf 6241755211)) (node (lf 131957302051044) (lf 1004423676739420234) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10470162570) (lf 3441023) (lf 882796794214907942) (lf 10470162570)) (node (lf 64325255864341) (lf 1117005965339246616) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632852) (lf 9298276011418640646208) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880279) (lf 1062940778772611080) (lf 16577880279) (lf 16577880279))) (node (node (lf 963870385950048390) (lf 1135002774548742190) (lf 8707746006181656166450) (lf 963870385950048390)) (node (lf 102816351084699) (lf 1080949679992700956) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 122608700391432) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105583) (lf 7785480200) (lf 2105583) (lf 2105583))) (node (node (lf 1826967) (lf 900799095143333904) (lf 1062958370958917692) (lf 1826967)) (node (lf 97926681115943859833552900) (lf 131948912148524) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 122606687420454) (lf 7852564549) (lf 7852564549)) (node (lf 3260709) (lf 7453367392674450538516) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1089541) (lf 3408225) (lf 8707755005684329529380) (lf 1089541)) (node (lf 11142328850567594852390) (lf 138546786959384) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 999912930287337614) (lf 9298023804341949300790) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040714415) (lf 118760074543192) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892968591) (lf 89620666875928) (lf 7305739408983605051434) (lf 13892968591)) (node (lf 93696104730989123407855638) (lf 819740897712635932) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191327264458147414166) (lf 9150548940839411433544) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775325369) (lf 1062947375842476040) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6107389979) (lf 1080971125167358006) (lf 882806686598266936) (lf 6107389979)) (node (lf 33539064438813) (lf 1080959575597105196) (lf 33539064438813) (lf 33539064438813)) (node (lf 8389369885) (lf 1004400583371014164) (lf 8389369885) (lf 8389369885)) (node (lf 8658067521) (lf 6789149498030877360148) (lf 8658067521) (lf 8658067521))) (node (node (lf 303139) (lf 79169937834000) (lf 129749620686908) (lf 303139)) (node (lf 118211393151111) (lf 1135026961187029036) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781927) (lf 122607492825138) (lf 16577781927) (lf 16577781927)) (node (lf 3506479) (lf 8117540251321749930004) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764803079) (lf 3244397) (lf 90167738957860) (lf 4764803079)) (node (lf 16107552912) (lf 1116992771199516696) (lf 16107552912) (lf 16107552912)) (node (lf 925713) (lf 9298023806540972556346) (lf 925713) (lf 925713)) (node (lf 8255332403) (lf 81367887151112) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161207443) (lf 783715955829489692) (lf 882798992432857130) (lf 14161207443)) (node (lf 1515577) (lf 810733699934355484) (lf 1515577) (lf 1515577)) (node (lf 66526426865737) (lf 1135026961187029068) (lf 66526426865737) (lf 66526426865737)) (node (lf 16846315739) (lf 118753161871368) (lf 16846315739) (lf 16846315739))) (node (node (lf 10478164982626875818004) (lf 109962102145096) (lf 891813888269008952) (lf 10478164982626875818004)) (node (lf 1564735) (lf 100060658843692) (lf 1564735) (lf 1564735)) (node (lf 1585337443753328672) (lf 122605479559188) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3252619) (lf 8117333085738890510356) (lf 3252619) (lf 3252619))) (node (node (lf 1026919682161262724) (lf 7379562399781945344016) (lf 972885278631592004) (lf 1026919682161262724)) (node (lf 4899512329) (lf 6863008549512073887796) (lf 4899512329) (lf 4899512329)) (node (lf 7449960491) (lf 105015709433912) (lf 7449960491) (lf 7449960491)) (node (lf 3522875) (lf 7453232293481722200100) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2885804043) (lf 3309941) (lf 7305739406784581795878) (lf 2885804043)) (node (lf 8929061901273685835922) (lf 109956800512024) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995625029) (lf 927847081589702720) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676557187077582258228) (lf 909817289648668680) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 99516339626117) (lf 117658683621420) (lf 7969822200036403380274) (lf 99516339626117)) (node (lf 66524816023577) (lf 7379562406379015110684) (lf 66524816023577) (lf 66524816023577)) (node (lf 12765696388745191374922) (lf 1135043453861691476) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 139105067180253) (lf 108859436351496) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 221207) (lf 1080977171206242382) (lf 990893080876646456) (lf 221207)) (node (lf 17248559289) (lf 927847081589604396) (lf 17248559289) (lf 17248559289)) (node (lf 1892515) (lf 1004423674189283364) (lf 1892515) (lf 1892515)) (node (lf 3408153) (lf 7453313349478921994260) (lf 3408153) (lf 3408153))) (node (node (lf 7046897703) (lf 1080943082922934288) (lf 8707854105766852788298) (lf 7046897703)) (node (lf 50033081294923) (lf 8855337974269622157364) (lf 50033081294923) (lf 50033081294923)) (node (lf 59930564993069) (lf 945863686705791044) (lf 59930564993069) (lf 59930564993069)) (node (lf 3260741) (lf 801730897652367396) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 90166933291044) (lf 1335429)) (node (lf 1053944578863022218) (lf 95660598984728) (lf 129750157590632) (lf 1053944578863022218)) (node (lf 59929625469003) (lf 9298140896832749518900) (lf 59929625469003) (lf 59929625469003)) (node (lf 1957999) (lf 122609103437898) (lf 1957999) (lf 1957999))) (node (node (lf 3154255887) (lf 734172510832263184) (lf 945847188998209574) (lf 3154255887)) (node (lf 64324987297813) (lf 136347495596056) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104419557713788998) (lf 1080973869248512072) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16577650871) (lf 891806189405683720) (lf 16577650871) (lf 16577650871))) (node (node (lf 48929945329673) (lf 98966985867316) (lf 945853785262669874) (lf 48929945329673)) (node (lf 855786745484361882) (lf 981870486714220572) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8389369947) (lf 122609103093768) (lf 8389369947) (lf 8389369947)) (node (lf 2056431) (lf 6567779561946705330196) (lf 2056431) (lf 2056431))) (node (node (lf 2214830097) (lf 963849490866044944) (lf 111057654333500) (lf 2214830097)) (node (lf 125357547602052) (lf 1080977167783411756) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906676901) (lf 1004403883382341674) (lf 15906676901) (lf 15906676901)) (node (lf 3522857) (lf 882786897804951572) (lf 3522857) (lf 3522857)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 7969939285930133831716) (lf 2483200005)) (node (lf 11745452175) (lf 900818886352863256) (lf 11745452175) (lf 11745452175)) (node (lf 647245) (lf 100061195894838) (lf 647245) (lf 647245)) (node (lf 7584211053) (lf 122610311397468) (lf 7584211053) (lf 7584211053))) (node (node (lf 1187983) (lf 102265520603160) (lf 882798990016872490) (lf 1187983)) (node (lf 135802102669491) (lf 85767007600668) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777753) (lf 113255335444556) (lf 1777753) (lf 1777753)) (node (lf 1153058410315055288) (lf 891813885987192840) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14698127515) (lf 102265520750650) (lf 990893079265771576) (lf 14698127515)) (node (lf 35738221977629) (lf 837768490630152236) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718491165) (lf 1004410478975811604) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056881) (lf 7969741118750436147220) (lf 1056881) (lf 1056881))) (node (node (lf 1351843) (lf 1116971880478507024) (lf 891820485338775620) (lf 1351843)) (node (lf 8486466154191170060422) (lf 6862999539014284247086) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584161895) (lf 1004411580903374904) (lf 7584161895) (lf 7584161895)) (node (lf 3277107) (lf 990873288862040084) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355835527) (lf 3211631) (lf 7231889380094826070054) (lf 13355835527)) (node (lf 92487031319406406334308386) (lf 102260219002904) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 102158438002440724053245970) (lf 9298059835337991585850) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315731) (lf 972858889278226440) (lf 16846315731) (lf 16846315731))) (node (node (lf 7748434236364146507923) (lf 1080953531236483100) (lf 8707755008982864412714) (lf 7748434236364146507923)) (node (lf 35737953558553) (lf 9297969746852769595420) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973286937) (lf 981897974504915022) (lf 5973286937) (lf 5973286937)) (node (lf 16846119099) (lf 7785119752) (lf 16846119099) (lf 16846119099))) (node (node (lf 10478164998020239958036) (lf 109964249694280) (lf 8707773031077955321912) (lf 10478164998020239958036)) (node (lf 516143) (lf 1116992771199516716) (lf 516143) (lf 516143)) (node (lf 876647) (lf 860285396368900132) (lf 876647) (lf 876647)) (node (lf 3326211) (lf 801722101559345172) (lf 3326211) (lf 3326211))) (node (node (lf 100617059360903) (lf 9150449830861283524624) (lf 8707854102468317904964) (lf 100617059360903)) (node (lf 7047159881) (lf 837768492375031860) (lf 7047159881) (lf 7047159881)) (node (lf 15906726091) (lf 122609103093820) (lf 15906726091) (lf 15906726091)) (node (lf 3326269) (lf 8707610890496253411364) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1400971) (lf 3449251) (lf 8707691956389057855526) (lf 1400971)) (node (lf 64325255864371) (lf 1135017065582231576) (lf 64325255864371) (lf 64325255864371)) (node (lf 46734814781461) (lf 1116998268757835840) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147507) (lf 1062939679260966920) (lf 8121147507) (lf 8121147507))) (node (node (lf 98966046916740) (lf 136352529055788) (lf 909824986230259762) (lf 98966046916740)) (node (lf 136902151184567) (lf 8855301932278463594524) (lf 136902151184567) (lf 136902151184567)) (node (lf 138003542139091) (lf 122605478772744) (lf 138003542139091) (lf 138003542139091)) (node (lf 140754468946140) (lf 111058459639816) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 10551816850932691550222) (lf 117653516222531) (lf 891820483057057852) (lf 10551816850932691550222)) (node (lf 581699) (lf 1116998268757737516) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 105014367256612) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 828743702276407316) (lf 3375389) (lf 3375389))) (node (node (lf 7046733833) (lf 9150512881256066826256) (lf 1062960570519355466) (lf 7046733833)) (node (lf 58829979607051) (lf 98961684267060) (lf 58829979607051) (lf 58829979607051)) (node (lf 62129722466349) (lf 107764958167108) (lf 62129722466349) (lf 62129722466349)) (node (lf 3211591) (lf 801730900605157412) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 7453313358275015016484) (lf 155653)) (node (lf 58827026571307) (lf 1134986279256752144) (lf 990907374527807570) (lf 58827026571307)) (node (lf 120410416439435) (lf 927840484922605620) (lf 120410416439435) (lf 120410416439435)) (node (lf 110016824881924623630434348) (lf 1004418178912763974) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 13624369291) (lf 3375485) (lf 91266444918822) (lf 13624369291)) (node (lf 64324987412517) (lf 131948912148504) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610181) (lf 9298086860234290741312) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986798679) (lf 91263491948552) (lf 7986798679) (lf 7986798679))) (node (node (lf 5838675991) (lf 837765199141748782) (lf 1062947375842558002) (lf 5838675991)) (node (lf 136352328261812) (lf 8855337961075482624028) (lf 136352328261812) (lf 136352328261812)) (node (lf 120410684874907) (lf 105014769303560) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056887) (lf 118754235842568) (lf 1056887) (lf 1056887))) (node (node (lf 1826977) (lf 136352529055828) (lf 107759119401020) (lf 1826977)) (node (lf 1663171) (lf 963880277192015916) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 1004410480183771174) (lf 7315726437) (lf 7315726437)) (node (lf 3522845) (lf 909808493555843092) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597575) (lf 3391835) (lf 7748515306650433257508) (lf 1597575)) (node (lf 59927477723173) (lf 109955994976280) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695823) (lf 837769591886659638) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 1062964973599031378) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956871) (lf 837759150552727568) (lf 1062940778773151782) (lf 9731956871)) (node (lf 828761849185206420) (lf 1135024762163740696) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 119311441748119) (lf 8855365006862502707272) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528306077753) (lf 1062942977795899400) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84628054252196339615170568) (lf 1116999922052169780) (lf 972875383832248370) (lf 84628054252196339615170568)) (node (lf 35738222026805) (lf 9298239962830412316700) (lf 35738222026805) (lf 35738222026805)) (node (lf 51133398229021) (lf 7785144328) (lf 51133398229021) (lf 51133398229021)) (node (lf 2023615) (lf 7969732111551181389844) (lf 2023615) (lf 2023615))) (node (node (lf 270361) (lf 7600761199080276983824) (lf 990910671452045372) (lf 270361)) (node (lf 118211393167559) (lf 131948912214060) (lf 118211393167559) (lf 118211393167559)) (node (lf 7047274567) (lf 122606955954218) (lf 7047274567) (lf 7047274567)) (node (lf 3375405) (lf 909808495569223700) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1613957) (lf 3260771) (lf 972867686445547556) (lf 1613957)) (node (lf 8781505959233624260750) (lf 1080962874132037656) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 647185) (lf 9298276005921082507318) (lf 647185) (lf 647185)) (node (lf 17248952557) (lf 129755190820972) (lf 17248952557) (lf 17248952557))) (node (node (lf 5570207763) (lf 13086916632) (lf 93465468174378) (lf 5570207763)) (node (lf 135801968418983) (lf 1080949679992438812) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120901719) (lf 117653516222540) (lf 8120901719) (lf 8120901719)) (node (lf 8389615707) (lf 101162049536008) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698373275) (lf 105564055633984) (lf 7748515317645549535288) (lf 14698373275)) (node (lf 33538661785629) (lf 963869282075574316) (lf 33538661785629) (lf 33538661785629)) (node (lf 138553297944732) (lf 972882532805312532) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050817) (lf 6567806583544469602324) (lf 17249050817) (lf 17249050817))) (node (node (lf 3557138469) (lf 7600869285471334072336) (lf 8707773037675025088580) (lf 3557138469)) (node (lf 40136939708425) (lf 900815588086579246) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161865) (lf 1004421476508172344) (lf 7584161865) (lf 7584161865)) (node (lf 3473719) (lf 1062930883705405460) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1677795335) (lf 3457393) (lf 8707628905994274553894) (lf 1677795335)) (node (lf 133602945179827) (lf 927847081589604376) (lf 133602945179827) (lf 133602945179827)) (node (lf 1089988771729391762) (lf 1135009369000935482) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867109) (lf 747687700647411720) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 46732801187861) (lf 100066497314860) (lf 8707836073776157229098) (lf 46732801187861)) (node (lf 4362543157) (lf 7379535384781250838556) (lf 4362543157) (lf 4362543157)) (node (lf 16644776150) (lf 1080981565829988436) (lf 16644776150) (lf 16644776150)) (node (lf 68727329366109) (lf 990899676335603720) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506840682645) (lf 1117002671837872200) (lf 945857084602859576) (lf 121506840682645)) (node (lf 1581121) (lf 927843783054671916) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 891817740586237988) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 7969795161945964691476) (lf 3457297) (lf 3457297))) (node (node (lf 1035923583015338118) (lf 8043681215233716191248) (lf 972886378143219782) (lf 1035923583015338118)) (node (lf 118760746303684) (lf 864790090139303988) (lf 118760746303684) (lf 118760746303684)) (node (lf 16846250155) (lf 129749620351036) (lf 16846250155) (lf 16846250155)) (node (lf 3473729) (lf 7305676355290286866468) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 155655) (lf 3211601) (lf 8707691955289546227748) (lf 155655)) (node (lf 90068884478223274941366282) (lf 9298239956233342550032) (lf 990910673062690904) (lf 90068884478223274941366282)) (node (lf 1053962173196812426) (lf 963869282075836468) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104396091621) (lf 1062972120894373958) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 85771571773572) (lf 3359103) (lf 7748515307749944885286) (lf 85771571773572)) (node (lf 64325524332597) (lf 963883575726948376) (lf 64325524332597) (lf 64325524332597)) (node (lf 51132995510293) (lf 9298140903429819285568) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 972868784883023880) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159239) (lf 1080959579020197934) (lf 7969876243231931924530) (lf 12282159239)) (node (lf 67623924949035) (lf 85767544733724) (lf 67623924949035) (lf 67623924949035)) (node (lf 8191345281055680184474) (lf 4228349960) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14093889000144529899582) (lf 1062970465587003400) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1826971) (lf 79167790186512) (lf 972886377069330492) (lf 1826971)) (node (lf 97926090784102505085681668) (lf 113254932774956) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852630117) (lf 1004421475300212774) (lf 7852630117) (lf 7852630117)) (node (lf 3522847) (lf 81370840268820) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335443) (lf 3244381) (lf 8707745998485074772004) (lf 1335443)) (node (lf 1433647) (lf 117653515894808) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 7600923349557583544374) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943791) (lf 118760074444888) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706443) (lf 927831143100301328) (lf 801734199945347114) (lf 13892706443)) (node (lf 101167217803412) (lf 1135043453861691416) (lf 101167217803412) (lf 101167217803412)) (node (lf 118211661586583) (lf 1080973869248577608) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643491687329514818043960) (lf 945853783786012680) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1946378251) (lf 927841589735833654) (lf 1062947375842918450) (lf 1946378251)) (node (lf 33539064504365) (lf 900815587817930796) (lf 33539064504365) (lf 33539064504365)) (node (lf 6241820701) (lf 1004393986301149204) (lf 6241820701) (lf 6241820701)) (node (lf 8658067577) (lf 738671710534139924) (lf 8658067577) (lf 8658067577))) (node (node (lf 12953329821) (lf 837748699420786704) (lf 120953259130940) (lf 12953329821)) (node (lf 118210990497927) (lf 1117010363385823276) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 1004423675128807474) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 945837292588253204) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1105927) (lf 3211625) (lf 8707854084876131860516) (lf 1105927)) (node (lf 16174817425) (lf 100060658843672) (lf 16174817425) (lf 16174817425)) (node (lf 630801) (lf 864793388674187322) (lf 630801) (lf 630801)) (node (lf 8255348851) (lf 765693303332175880) (lf 8255348851) (lf 8255348851))) (node (node (lf 12013707411) (lf 136352529055768) (lf 7748515309948968140842) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 6862999529118679597084) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385289) (lf 138546787287116) (lf 5973385289) (lf 5973385289)) (node (lf 16980599019) (lf 108856349261832) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569883) (lf 1080969474624847936) (lf 8707746009480191049784) (lf 51131384569883)) (node (lf 95507501207548606221221916) (lf 1135006070465789996) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1827023) (lf 1062954525352886292) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 7453250299084138692628) (lf 3162371) (lf 3162371))) (node (node (lf 98967120789636) (lf 819734302656217104) (lf 8707809066472044118084) (lf 98967120789636)) (node (lf 57729259986953) (lf 95663149383726) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 122607895380024) (lf 7449976939) (lf 7449976939)) (node (lf 3391803) (lf 747687702123823140) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4899151881) (lf 3178869) (lf 801732000922091558) (lf 4899151881)) (node (lf 8929061901273753084066) (lf 1135012667535654936) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48933972369477) (lf 8855337980866691924032) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727329169461) (lf 90163980304392) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83418980840616371454885892) (lf 109964249595948) (lf 1062942977796407338) (lf 83418980840616371454885892)) (node (lf 66524279119897) (lf 8855274910680699322396) (lf 66524279119897) (lf 66524279119897)) (node (lf 1794139) (lf 1135026961187029076) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 972886377069330440) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270363) (lf 131952334995532) (lf 972878682367131704) (lf 270363)) (node (lf 11806492703664705601568) (lf 1135009369000722476) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925351) (lf 945860936114782244) (lf 1925351) (lf 1925351)) (node (lf 3293461) (lf 801722105317441556) (lf 3293461) (lf 3293461))) (node (node (lf 2617548809) (lf 927820693310636048) (lf 972888577166475338) (lf 2617548809)) (node (lf 14497161414) (lf 7600959377255090946100) (lf 14497161414) (lf 14497161414)) (node (lf 62129722712109) (lf 14966227004) (lf 62129722712109) (lf 62129722712109)) (node (lf 3178821) (lf 765702103586127908) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3293523) (lf 909817289648865316) (lf 1106053)) (node (lf 837765199679471754) (lf 1080949679992307736) (lf 1062970465587101788) (lf 837765199679471754)) (node (lf 7315497035) (lf 1135006070466052148) (lf 7315497035) (lf 7315497035)) (node (lf 138554573168874) (lf 111063493050442) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 10470113412) (lf 3506559) (lf 891803992664358950) (lf 10470113412)) (node (lf 33538661720085) (lf 117653516222488) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 927851479636213832) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 828755793682972680) (lf 16577880247) (lf 16577880247))) (node (node (lf 13745439023113) (lf 837768497676632116) (lf 882803391284674610) (lf 13745439023113)) (node (lf 138001260109995) (lf 1116978477548535836) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810525) (lf 108864469516296) (lf 1810525) (lf 1810525)) (node (lf 2105567) (lf 129750157590536) (lf 2105567) (lf 2105567))) (node (node (lf 1564815) (lf 79169937670160) (lf 108859436351548) (lf 1564815)) (node (lf 125357748953282) (lf 136347495530540) (lf 125357748953282) (lf 125357748953282)) (node (lf 7852564517) (lf 1062972118746890278) (lf 7852564517) (lf 7852564517)) (node (lf 3326245) (lf 7748515297854340235284) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409359877) (lf 3440993) (lf 7969903257133114802212) (lf 1409359877)) (node (lf 11142328850567594852366) (lf 95662612267032) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770998050958) (lf 900819986133090358) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8855513644349823500462) (lf 122610042962008) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7600842263877932630150) (lf 10939105304) (lf 7969822195638356869162) (lf 7600842263877932630150)) (node (lf 93696104730989123407757334) (lf 837755296490553372) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571222) (lf 8855419050058031251528) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956054201) (lf 97864319909896) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10537361555) (lf 1135007172595253302) (lf 891813885987225656) (lf 10537361555)) (node (lf 68723570860077) (lf 1116988373152940076) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718556749) (lf 860288693830090772) (lf 68725718556749) (lf 68725718556749)) (node (lf 8658034801) (lf 747678906030800916) (lf 8658034801) (lf 8658034801))) (node (node (lf 319523) (lf 927820693310373904) (lf 7785480252) (lf 319523)) (node (lf 8486466157489772093634) (lf 1117024657037197356) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15503777959) (lf 105015708975160) (lf 15503777959) (lf 15503777959)) (node (lf 3522863) (lf 972858890352525332) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2617368583) (lf 3260781) (lf 6567806593440074252326) (lf 2617368583)) (node (lf 16107700368) (lf 1135007169977434136) (lf 16107700368) (lf 16107700368)) (node (lf 12396716463577138528272) (lf 900822185156345914) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 7718199347) (lf 882786895388639240) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013756563) (lf 819744752848519196) (lf 8707746001783609655338) (lf 12013756563)) (node (lf 3825655861) (lf 810733700471226396) (lf 3825655861) (lf 3825655861)) (node (lf 48933972287513) (lf 1117024657037197388) (lf 48933972287513) (lf 48933972287513)) (node (lf 16846315707) (lf 120952453562376) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280084) (lf 927851479636181027) (lf 8707755016679445807160) (lf 85837127663781805736280084)) (node (lf 532543) (lf 100061195714604) (lf 532543) (lf 532543)) (node (lf 843877) (lf 860278799299035172) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 765693307493105684) (lf 3285391) (lf 3285391))) (node (node (lf 1368103) (lf 864770298393133072) (lf 8707836088069808390212) (lf 1368103)) (node (lf 57730333745221) (lf 7379517383576880857140) (lf 57730333745221) (lf 57730333745221)) (node (lf 7181262891) (lf 122607895478328) (lf 7181262891) (lf 7181262891)) (node (lf 3178813) (lf 7969741127546529169444) (lf 3178813) (lf 3178813)))) (node (node (node (lf 5033517067) (lf 3252619) (lf 7969822193439333613606) (lf 5033517067)) (node (lf 1482805) (lf 963880277192015896) (lf 1482805) (lf 1482805)) (node (lf 64327672045651) (lf 105558754033728) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434528969722038816768052) (lf 972867685371379720) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 810733704834072708) (lf 119857706909740) (lf 828760195756130354) (lf 810733704834072708)) (node (lf 8120639513) (lf 864776895462899740) (lf 8120639513) (lf 8120639513)) (node (lf 12765696388745191374874) (lf 9298239996915272777818) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 141304224653533) (lf 972888576092618760) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 221199) (lf 1080977173353726030) (lf 1062950674377801784) (lf 221199)) (node (lf 17248559265) (lf 105558753935404) (lf 17248559265) (lf 17248559265)) (node (lf 1990891) (lf 105014367158308) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 7748461254658811691028) (lf 3424537) (lf 3424537))) (node (node (lf 7046750217) (lf 1134986279256686608) (lf 990902976481296458) (lf 7046750217)) (node (lf 58829174317131) (lf 9150485879449511854132) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129722662957) (lf 1004418178778546244) (lf 62129722662957) (lf 62129722662957)) (node (lf 3293509) (lf 7231925407792333471780) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 1062939679261163556) (lf 1597573)) (node (lf 8633913991695749628042) (lf 98959536521240) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6241755205) (lf 9150666023434607001652) (lf 6241755205) (lf 6241755205)) (node (lf 7584210991) (lf 972892981051457618) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301723147) (lf 89619861700624) (lf 972868785957175334) (lf 5301723147)) (node (lf 101716973740197) (lf 138546787287064) (lf 101716973740197) (lf 101716973740197)) (node (lf 12617969311018801217558) (lf 1117002666804346952) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 9150697582724241866934) (lf 909820588183601160) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 48932092846101) (lf 107214463991860) (lf 8707809056576439468082) (lf 48932092846101)) (node (lf 1126004372998078634) (lf 1080949679992766492) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6241869853) (lf 118760074313736) (lf 6241869853) (lf 6241869853)) (node (lf 2056415) (lf 6789140490831622602772) (lf 2056415) (lf 2056415))) (node (node (lf 4362346525) (lf 1080943082922508304) (lf 111058459639868) (lf 4362346525)) (node (lf 1630279) (lf 1117005965339246636) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 882810541734133802) (lf 15369543845) (lf 15369543845)) (node (lf 3162411) (lf 8707745989688981749780) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3539297) (lf 8117513238520078680100) (lf 4630683653)) (node (lf 16040452267) (lf 98961147199512) (lf 16040452267) (lf 16040452267)) (node (lf 7583948877) (lf 1080963973643862070) (lf 7583948877) (lf 7583948877)) (node (lf 7584194665) (lf 129755190755432) (lf 7584194665) (lf 7584194665))) (node (node (lf 1319057) (lf 109964249595928) (lf 891806189405831210) (lf 1319057)) (node (lf 101717107859607) (lf 927827290380140572) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401685) (lf 963883575726948428) (lf 5973401685) (lf 5973401685)) (node (lf 136905708208312) (lf 909828284765110280) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 12550627475) (lf 927843788759089210) (lf 101162049568824) (lf 12550627475)) (node (lf 68723839311925) (lf 864790088797028396) (lf 68723839311925) (lf 68723839311925)) (node (lf 105181121517887267174711324) (lf 1004411578487455764) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 8657969217) (lf 8117315071340380995604) (lf 8657969217) (lf 8657969217))) (node (node (lf 1368227) (lf 1134986279256424464) (lf 8707755023276515573828) (lf 1368227)) (node (lf 8486466157489704943750) (lf 7379508373079091216430) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121032807) (lf 1004413779926663224) (lf 8121032807) (lf 8121032807)) (node (lf 3309875) (lf 8707854076080038838292) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208417415) (lf 3285391) (lf 7305676356389798494246) (lf 11208417415)) (node (lf 92487031301390908245950482) (lf 1116994970222805016) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102158438020455122562727954) (lf 102260219150394) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315699) (lf 990873288056143880) (lf 16846315699) (lf 16846315699))) (node (node (lf 1220629) (lf 1080971123422527516) (lf 909820590197129258) (lf 1220629)) (node (lf 66524816023607) (lf 6863008536317934354460) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901657) (lf 1080977167783460942) (lf 8120901657) (lf 8120901657)) (node (lf 9298289549712696230074) (lf 891820483057057800) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361557) (lf 963880284506996808) (lf 7969939296925250109496) (lf 10537361557)) (node (lf 1581247) (lf 1135007169977434156) (lf 1581247) (lf 1581247)) (node (lf 942183) (lf 860288694903832612) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 7231925398996240449556) (lf 3211529) (lf 3211529))) (node (node (lf 127005875364007) (lf 9298023783451228373008) (lf 990899677946413124) (lf 127005875364007)) (node (lf 5973286921) (lf 9150422829054728552500) (lf 5973286921) (lf 5973286921)) (node (lf 15906726059) (lf 118760074313788) (lf 15906726059) (lf 15906726059)) (node (lf 3350935) (lf 747687705881919524) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1663115) (lf 3506553) (lf 828753598686363686) (lf 1663115)) (node (lf 33538661834789) (lf 113254932774936) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327135158293) (lf 1135012667535753280) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147495) (lf 90167738400776) (lf 8121147495) (lf 8121147495))) (node (node (lf 810733704834072708) (lf 138549404860460) (lf 945853783786094642) (lf 810733704834072708)) (node (lf 136902151184565) (lf 9150449837458353291292) (lf 136902151184565) (lf 136902151184565)) (node (lf 121510733439131) (lf 105014366601224) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606910172) (lf 972892974139195400) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1319067) (lf 117660831105108) (lf 909834881834975292) (lf 1319067)) (node (lf 614467) (lf 1135012667535654956) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 122606553301028) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 8707691946493453205524) (lf 3391773) (lf 3391773))) (node (node (lf 7046897673) (lf 9298086833846011674640) (lf 8117540285406610391122) (lf 7046897673)) (node (lf 99740291179273090748661770) (lf 981883680853688372) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68726792233005) (lf 122608700686404) (lf 68726792233005) (lf 68726792233005)) (node (lf 3227975) (lf 801730901410463780) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 7969822192339821985828) (lf 286725)) (node (lf 32438613270539) (lf 9150548910053085855760) (lf 115456506396754) (lf 32438613270539)) (node (lf 1053962173398212802) (lf 8043708256622689763380) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 110016824868412175078228012) (lf 1004421477447696454) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 13624500363) (lf 3391869) (lf 1062940778772791334) (lf 13624500363)) (node (lf 64324987412501) (lf 136347495530520) (lf 64324987412501) (lf 64324987412501)) (node (lf 48933972254741) (lf 1080969471202066496) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 882796790993436680) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838921751) (lf 864786796906020910) (lf 97864319991858) (lf 5838921751)) (node (lf 1531963) (lf 9150485866255372320796) (lf 1531963) (lf 1531963)) (node (lf 138003407855771) (lf 122606955347976) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007735) (lf 1062968266563715080) (lf 1007735) (lf 1007735))) (node (node (lf 1269911) (lf 1080981571400237142) (lf 1062957271447273532) (lf 1269911)) (node (lf 1728707) (lf 1080973869248479276) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 1004411579695415334) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 945837291111677972) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1204363) (lf 3440987) (lf 7969876235535350530084) (lf 1204363)) (node (lf 1351112876580225060) (lf 5100634136) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 5302214727) (lf 9297996782744185028662) (lf 5302214727) (lf 5302214727)) (node (lf 16175194319) (lf 115461539659858) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745239183) (lf 878307490117713936) (lf 801734196187250730) (lf 11745239183)) (node (lf 101167217918116) (lf 1135026961187029016) (lf 101167217918116) (lf 101167217918116)) (node (lf 135804250415303) (lf 9150512912042392404040) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528305946681) (lf 93466273333256) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 84628054252200188107210760) (lf 1135006073083625524) (lf 990889781536456754) (lf 84628054252200188107210760)) (node (lf 35738222026797) (lf 9298275991627431346204) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725718605853) (lf 12818743304) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958111) (lf 8117306064141126238228) (lf 1958111) (lf 1958111))) (node (node (lf 270353) (lf 8855139796094808195088) (lf 118754235842620) (lf 270353)) (node (lf 127007486189767) (lf 136347495596076) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274535) (lf 882810542271004722) (lf 7047274535) (lf 7047274535)) (node (lf 3391789) (lf 8707773011286746021908) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074183301) (lf 3309923) (lf 8707836070477622345764) (lf 11074183301)) (node (lf 12953444497) (lf 1116991671687872536) (lf 12953444497) (lf 12953444497)) (node (lf 630857) (lf 7379562422871689527354) (lf 630857) (lf 630857)) (node (lf 140753663541484) (lf 129757338304620) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5570453523) (lf 117658683621400) (lf 1062942977796046890) (lf 5570453523)) (node (lf 135801968320663) (lf 1116978477548273692) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401625) (lf 119852807913548) (lf 5973401625) (lf 5973401625)) (node (lf 8389615675) (lf 1062950674377408520) (lf 8389615675) (lf 8389615675))) (node (node (lf 8043618171440365453450) (lf 107215269232704) (lf 7969876246530466807864) (lf 8043618171440365453450)) (node (lf 68723570810925) (lf 981883680853491756) (lf 68723570810925) (lf 68723570810925)) (node (lf 16913244316) (lf 1004423673115541524) (lf 16913244316) (lf 16913244316)) (node (lf 17249018097) (lf 6789167512429386874900) (lf 17249018097) (lf 17249018097))) (node (node (lf 3020201989) (lf 810727103401459728) (lf 7969939303522319876164) (lf 3020201989)) (node (lf 7047028807) (lf 8855337970971087274030) (lf 7047028807) (lf 7047028807)) (node (lf 8121032777) (lf 1004423675531460664) (lf 8121032777) (lf 8121032777)) (node (lf 3506487) (lf 6272640672762163413028) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1677795333) (lf 3482023) (lf 765703203903062054) (lf 1677795333)) (node (lf 102816485367955) (lf 105558753935384) (lf 102816485367955) (lf 102816485367955)) (node (lf 1089990970752647314) (lf 9298276008120105762874) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727597867093) (lf 765702099425329160) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 83417800140907063963435012) (lf 102265520603180) (lf 972870985785737258) (lf 83417800140907063963435012)) (node (lf 35737953542169) (lf 837755297698627612) (lf 35737953542169) (lf 35737953542169)) (node (lf 136354006221000) (lf 1117010363385823316) (lf 136354006221000) (lf 136354006221000)) (node (lf 68727329366077) (lf 107759119400968) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14832378013) (lf 1135017068199903304) (lf 8117540271112959230008) (lf 14832378013)) (node (lf 11806208975238779568160) (lf 102260219002924) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990885) (lf 1004411579561197604) (lf 1990885) (lf 1990885)) (node (lf 3490065) (lf 8117369114535909539860) (lf 3490065) (lf 3490065))) (node (node (lf 1035927981061849222) (lf 8855337954478412857360) (lf 8707854103567829532742) (lf 1035927981061849222)) (node (lf 118760746303684) (lf 9150449850652492824628) (lf 118760746303684) (lf 118760746303684)) (node (lf 15772246187) (lf 129755190755388) (lf 15772246187) (lf 15772246187)) (node (lf 3506497) (lf 7453250307880231714852) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155659) (lf 3244369) (lf 828752499174735908) (lf 155659)) (node (lf 90068884532266470469812234) (lf 85764859985944) (lf 1062968266563846232) (lf 90068884532266470469812234)) (node (lf 8634058124478159274122) (lf 981883680853753908) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135039063399416036) (lf 122608835002438) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 85771571773572) (lf 3383707) (lf 7969876236634862157862) (lf 85771571773572)) (node (lf 31339638464533) (lf 981897974504865816) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327672045589) (lf 9150666030031676768320) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130775) (lf 990883183660941320) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429642887) (lf 1080971124630487086) (lf 8117450195821876772914) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 963856087936237596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675162) (lf 12818284552) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105595) (lf 120954064437256) (lf 2105595) (lf 2105595))) (node (node (lf 1237135) (lf 810727101253746704) (lf 990900775847247932) (lf 1237135)) (node (lf 97926681079912863791333380) (lf 5637767212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 1004423674323501094) (lf 7315693637) (lf 7315693637)) (node (lf 3178789) (lf 1062930883168141332) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3318163) (lf 882795694703280164) (lf 1597587)) (node (lf 25841409253391) (lf 131948911886360) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532717199) (lf 8855301946572114755638) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911055) (lf 122610042863704) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222791) (lf 1080971122617221136) (lf 828755793951522858) (lf 11745222791)) (node (lf 1499191) (lf 783712100156801052) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 1117002666804412488) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445145505848) (lf 972875381952888840) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3959660571) (lf 981884785264377910) (lf 97864320352306) (lf 3959660571)) (node (lf 33539064504349) (lf 95662612267052) (lf 33539064504349) (lf 33539064504349)) (node (lf 8389369933) (lf 860280997248581652) (lf 8389369933) (lf 8389369933)) (node (lf 8658067569) (lf 6272640663966070390804) (lf 8658067569) (lf 8658067569))) (node (node (lf 12953329809) (lf 864770297587662864) (lf 1062970465587003452) (lf 12953329809)) (node (lf 127007083520135) (lf 1135024762163740716) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040911015) (lf 97863514710066) (lf 16040911015) (lf 16040911015)) (node (lf 3440943) (lf 8707809040083765051412) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1006706695) (lf 3178861) (lf 990882085760368676) (lf 1006706695)) (node (lf 12886327440) (lf 927841584031383576) (lf 12886327440) (lf 12886327440)) (node (lf 925769) (lf 8855301948771138011194) (lf 925769) (lf 925769)) (node (lf 7852679251) (lf 801722100888010760) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161191059) (lf 138549404860440) (lf 7969876238833885413418) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 7084360458003596869660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901717) (lf 1080981565829988428) (lf 8120901717) (lf 8120901717)) (node (lf 16980599003) (lf 111055640952840) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569877) (lf 1080971125838446656) (lf 882806689819557944) (lf 51131384569877)) (node (lf 95509714816837451367415836) (lf 837769590141796396) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 761945) (lf 1062972117538930708) (lf 761945) (lf 761945)) (node (lf 3187075) (lf 7748398204264028389396) (lf 3187075) (lf 3187075))) (node (node (lf 125355399856260) (lf 7084387473004291375120) (lf 945863681672626244) (lf 125355399856260)) (node (lf 5973286981) (lf 1080959575597416494) (lf 5973286981) (lf 5973286981)) (node (lf 7315742795) (lf 1062954527768805432) (lf 7315742795) (lf 7315742795)) (node (lf 3440955) (lf 7231871364596804927524) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79791760533807327459983364) (lf 3228021) (lf 828753594928267302) (lf 79791760533807327459983364)) (node (lf 8929043885775664726162) (lf 109956263641112) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610195) (lf 9150485886046581620800) (lf 64327403610195) (lf 64327403610195)) (node (lf 112434676557187077582389332) (lf 882795691481792520) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 83418980840616371656237060) (lf 10939367468) (lf 1062942978333311018) (lf 83418980840616371656237060)) (node (lf 4362543129) (lf 9150422815860589019164) (lf 4362543129) (lf 4362543129)) (node (lf 51133398278219) (lf 1117024657037197396) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672121417788) (lf 108858631045128) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270359) (lf 113255335444515) (lf 990893080071340088) (lf 270359)) (node (lf 11806492703664705568800) (lf 900825483422728236) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990887) (lf 972882533879054372) (lf 1990887) (lf 1990887)) (node (lf 3326229) (lf 828743699323617300) (lf 3326229) (lf 3326229))) (node (node (lf 7046750245) (lf 79170474967056) (lf 972888577971781706) (lf 7046750245)) (node (lf 14497161412) (lf 7896107282434980642868) (lf 14497161412) (lf 14497161412)) (node (lf 68726792478797) (lf 1004411581708681284) (lf 68726792478797) (lf 68726792478797)) (node (lf 3195205) (lf 8707628904894762926116) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3342675) (lf 972867685371576356) (lf 1138821)) (node (lf 1053944579064422562) (lf 1116978477548142616) (lf 120954064535644) (lf 1053944579064422562)) (node (lf 51132458688581) (lf 9150548929844295155764) (lf 51132458688581) (lf 51132458688581)) (node (lf 138554371817700) (lf 122609103339594) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10470162564) (lf 3539327) (lf 909818391173873702) (lf 10470162564)) (node (lf 64325524299813) (lf 119852807913496) (lf 64325524299813) (lf 64325524299813)) (node (lf 48934106587207) (lf 109956800544840) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781975) (lf 93462515236872) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143619751945) (lf 900818886352986164) (lf 8707755013380910923826) (lf 18143619751945)) (node (lf 138001260109979) (lf 1134992876326453276) (lf 138001260109979) (lf 138001260109979)) (node (lf 6241869909) (lf 122608834625544) (lf 6241869909) (lf 6241869909)) (node (lf 2105535) (lf 6125057704176870785044) (lf 2105535) (lf 2105535))) (node (node (lf 8191210140627507527822) (lf 927820693310210064) (lf 972888576092618812) (lf 8191210140627507527822)) (node (lf 109964384813188) (lf 138546787221548) (lf 109964384813188) (lf 109964384813188)) (node (lf 6778560549) (lf 122606687518758) (lf 6778560549) (lf 6778560549)) (node (lf 3375401) (lf 7969876226739257507860) (lf 3375401) (lf 3375401)))) (node (node (node (lf 2483101701) (lf 3473761) (lf 909817291662245924) (lf 2483101701)) (node (lf 11142328850567594819598) (lf 819754091852234776) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071978770998018190) (lf 8855337975369133785142) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1974385) (lf 122610311299164) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 13086588952) (lf 828755796904312874) (lf 1187857)) (node (lf 101717107957927) (lf 864776894657429532) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 9150666034429723279432) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140754200477912) (lf 101159096745992) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 10537361547) (lf 864793393975787578) (lf 909828284765143096) (lf 10537361547)) (node (lf 68723570860061) (lf 1135002771930857516) (lf 68723570860061) (lf 68723570860061)) (node (lf 51132995575837) (lf 105013293056020) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056889) (lf 7231871355800711905300) (lf 1056889) (lf 1056889))) (node (node (lf 352291) (lf 79170474704912) (lf 129750157590588) (lf 352291)) (node (lf 7896134315035445444742) (lf 1135039055815114796) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1108016365720617126) (lf 122607895019576) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162419) (lf 8707836061681529323540) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4765048839) (lf 3309933) (lf 6789167522324991524902) (lf 4765048839)) (node (lf 1466419) (lf 864793387331960856) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 7600959380553625829434) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 909808493555515400) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161240211) (lf 864780749122306076) (lf 882798993238163498) (lf 14161240211)) (node (lf 31339772813337) (lf 8855247889082935050268) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526426865689) (lf 1135039055815114828) (lf 66526426865689) (lf 66526426865689)) (node (lf 16846250203) (lf 6979813384) (lf 16846250203) (lf 16846250203))) (node (node (lf 10478164998020239958042) (lf 927851487487967304) (lf 7969903268128231079992) (lf 10478164998020239958042)) (node (lf 516155) (lf 963870381587218476) (lf 516155) (lf 516155)) (node (lf 876645) (lf 1004393987374891044) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 8707628896098669903892) (lf 3293443) (lf 3293443))) (node (node (lf 3691372583) (lf 7600923328666862616592) (lf 972885279436898372) (lf 3691372583)) (node (lf 48933166948361) (lf 7084387492795500675124) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960235) (lf 107764957872188) (lf 16040960235) (lf 16040960235)) (node (lf 3277117) (lf 8117315080136474017828) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1171595) (lf 3375481) (lf 8117396146029278461990) (lf 1171595)) (node (lf 33538930286643) (lf 1080973869248479256) (lf 33538930286643) (lf 33538930286643)) (node (lf 51132995624981) (lf 981890277923455040) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676543674628493180980) (lf 990882084149297160) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 85771907383428) (lf 131952334995500) (lf 882803388063383602) (lf 85771907383428)) (node (lf 106115288719541) (lf 7600923335263932383260) (lf 106115288719541) (lf 106115288719541)) (node (lf 12765696388745191309338) (lf 9298276025712291807322) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1153060609606910172) (lf 111057654333448) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 188431) (lf 1117005968225271886) (lf 101162855235640) (lf 188431)) (node (lf 1153027620231119008) (lf 963875879145439276) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925315) (lf 122606553202724) (lf 1925315) (lf 1925315)) (node (lf 3473689) (lf 7969822183543728963604) (lf 3473689) (lf 3473689))) (node (node (lf 3825508361) (lf 927820693713305616) (lf 1062960569982451786) (lf 3825508361)) (node (lf 58829979623499) (lf 9298059832039456702516) (lf 58829979623499) (lf 58829979623499)) (node (lf 68727060930637) (lf 1004421477313478724) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342661) (lf 7969795170742057713700) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 90167738597412) (lf 1138823)) (node (lf 33538124898341) (lf 100059182366744) (lf 33538124898341) (lf 33538124898341)) (node (lf 7315497029) (lf 9298239976024551850036) (lf 7315497029) (lf 7315497029)) (node (lf 7449731119) (lf 1004423677276291154) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723143) (lf 783715955024183312) (lf 972868786762481702) (lf 5301723143)) (node (lf 101716973740181) (lf 981902372551442456) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104419557713788950) (lf 1135017065582264392) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2039929) (lf 972870983906312200) (lf 2039929) (lf 2039929))) (node (node (lf 48932092846089) (lf 1080962877555081268) (lf 945853786067976242) (lf 48932092846089)) (node (lf 1126004372998078618) (lf 1134992876326518812) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 51133398294605) (lf 122610311200776) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056383) (lf 738671706776043540) (lf 2056383) (lf 2056383))) (node (node (lf 270365) (lf 1116971880478343184) (lf 990907372917112892) (lf 270365)) (node (lf 47834058006599) (lf 1135020364117164076) (lf 47834058006599) (lf 47834058006599)) (node (lf 129757741613220) (lf 972882534281707562) (lf 129757741613220) (lf 129757741613220)) (node (lf 3244331) (lf 882786898610257940) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630814725) (lf 3162467) (lf 945846088681275428) (lf 4630814725)) (node (lf 11745419407) (lf 927840484519739416) (lf 11745419407) (lf 11745419407)) (node (lf 5302231057) (lf 927841584434233398) (lf 5302231057) (lf 5302231057)) (node (lf 8657969261) (lf 129757338239080) (lf 8657969261) (lf 8657969261))) (node (node (lf 1204243) (lf 10939367448) (lf 909820588183748650) (lf 1204243)) (node (lf 135802102669479) (lf 85767544471580) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882133) (lf 1080977167783411788) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315055288) (lf 945857082320945160) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14698111123) (lf 102265520816186) (lf 1062950674377441336) (lf 14698111123)) (node (lf 35738221912093) (lf 900818886352863276) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103053766813) (lf 1004413777510744084) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056833) (lf 747678908983590932) (lf 1056833) (lf 1056833))) (node (node (lf 1400995) (lf 783705505637187600) (lf 891820486144081988) (lf 1400995)) (node (lf 1646665) (lf 9297978763947629002798) (lf 1646665) (lf 1646665)) (node (lf 7047274569) (lf 945860937456959544) (lf 7047274569) (lf 7047274569)) (node (lf 3326259) (lf 990873289667346452) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355901063) (lf 3375473) (lf 7453250308979743342630) (lf 13355901063)) (node (lf 92487031319405306755432466) (lf 1135009369000722456) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 133605361377491) (lf 1135009369000869946) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 81370839941128) (lf 16309182643) (lf 16309182643))) (node (node (lf 29139004497941) (lf 1134996726765027356) (lf 945849388021465130) (lf 29139004497941)) (node (lf 3825655833) (lf 7084369465202851627036) (lf 3825655833) (lf 3825655833)) (node (lf 66526426767385) (lf 1135020364117213262) (lf 66526426767385) (lf 66526426767385)) (node (lf 2072701) (lf 909834881834975240) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230805) (lf 981894683016511560) (lf 8117513249515194957880) (lf 121506572230805)) (node (lf 1564859) (lf 864793387331960876) (lf 1564859) (lf 1564859)) (node (lf 942187) (lf 105014366797860) (lf 942187) (lf 942187)) (node (lf 3326217) (lf 7305712375291212873748) (lf 3326217) (lf 3326217))) (node (node (lf 127005875298439) (lf 900799095412162576) (lf 1062957271447568452) (lf 127005875298439)) (node (lf 7047028745) (lf 9297996781644673400884) (lf 7047028745) (lf 7047028745)) (node (lf 16040943819) (lf 122610311200828) (lf 16040943819) (lf 16040943819)) (node (lf 3375425) (lf 6789167521225479897124) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11476787339) (lf 3539321) (lf 882796790993616934) (lf 11476787339)) (node (lf 33538661834773) (lf 5637767192) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133264076869) (lf 927847081992372288) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147479) (lf 765703198936973320) (lf 8121147479) (lf 8121147479))) (node (node (lf 98966516703364) (lf 138546787147820) (lf 972875381952970802) (lf 98966516703364)) (node (lf 105565532897460) (lf 9298023790048298139676) (lf 105565532897460) (lf 105565532897460)) (node (lf 138003542139083) (lf 122606552645640) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105000063196) (lf 990907372917112840) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 1319063) (lf 131948912214051) (lf 945863679390810172) (lf 1319063)) (node (lf 680003) (lf 109956263641132) (lf 680003) (lf 680003)) (node (lf 1597603) (lf 1004400584578973734) (lf 1597603) (lf 1597603)) (node (lf 3440925) (lf 828743703081713684) (lf 3440925) (lf 3440925))) (node (node (lf 1333122668064718884) (lf 963849490866536464) (lf 8707836095766389784658) (lf 1333122668064718884)) (node (lf 99740291233316286277107722) (lf 1080962874132234292) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 110016824881924623630630988) (lf 1062957277017636932) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3293511) (lf 828752495416639524) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p31648 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c067cf91d708e2473a97fcfbf23ba11ec90252f586f200f407592d10721119632f8464986330c497a52fd96d62bf45778327158d426e7a1909b08f6424a97dcd531c5211ec701446581b2119297cca6b14ba0c9c51852ed8e7e154c938922c96d74bb45bd832916d54bde2b8802503cd0c7e1af831e8f471f743d14c3185de0b7c61852f594a60b6453552f38a961392108c273006208440a08320a5e315242a58460a5df16cc2d7872a84bb06e412e52ed86660cfc62852eb870e033c23252e98da20c7a973c74506ed4b961c38464a5c7292c16c8a60a5c3166c0e752df813608da190c35f06414b761af86d106414b6e2f3808704350e361bc838ca3734b6c8e983cd23714b6e1ec83c523c94b661ec8589072142d674a8f47023642d296bc1b700ea083a0e9c1bb03a54b562c783928feb20bc3fa41d18b3a012c0e852d3818a00ec14d847d24b64954075476d905e1db20e9c04303a54b463fb876f8fba1dba967c04b039d3bfe77f8f0f08f23b92966d2cd091e11dc78052cd9dfe11f478752cb8ada15bc36e52c98aca159c36e41798b6a05e2963c4cf0aa54b163a286fc90c3221c444886086db1cc41aa81a906820db2961c73306d54b061bc841f0b1e0e3a95fc58d0dce181a95ed2410f1d4aee3db8768a5734a443a0872aa56f0e0c2a6854b07794ad608f811b1ee14ace08d848901d5083603a820ca563194424480c30cee492c12f47b791021eda957c1bb0546011c0e852ada05a163481752ab81b211a2159c35905651d5601c838f00de1d543f752a9897a131c53f516b86aa45aa953c039071d4a961c1805b01660ef20f2c1bd00c209040f252a3856e05e2950c4bd098e2a7294fc07d08114a7609d813708114a6e2a58619006204d40cb529988a6110c4f652978fbe1eb644787aca52b20cc3bec8890ef94a4e26e80fe82ef1a040bb52918d9a1b2c2c040978bbe18d2049c093002e025a947c1bd03c94a3603e840a82f306f40bc527f8d9e14fc37e527d826213da21ac54d016610d293dc07d081949c63f38839907620e2937c043039d45b61ac82d922d706a41b7417786b2075c30e823702ee0ad28b3c041249a00c28aec35f0db2188c39550f38a920d7c36d872a9eef197c06c826e9857158493f860690a70a1c24880c301d91d7617782df18551d56441875c8e9f1d3c8b44753852e08940e5474f9d821d3c8b34545829213b436f85448e9f3b04938915d22ae0df42c1859d0b36451c8b583d908320e3c3f6874f107e1d4c3aa81f520ea214c87991510b4a3ddc93e50f38ad2158c03083ef07753dde2b585650ac606dc0dc90b521e608e410b826103c5214e8b685690ace193c93d926e8eab15ac0e647538ad61d4c0e6c04303991d4e8b68ec124e245748ab837d0b3a451c1ec85830b3645ac20c838f251a1fcc3aa88710fe21d4c42985cf04ea0a8489c8f770dce12442ff85c30cf14a36760859d228e0f64938915d22ae0df42c1859b22d610641c787ed0e9e20fc8b6856b0ac6370c87992670372194493e85a50b4e45440bc90748d831b4439546bd8d821c4435e5271807200dc9389146a2bb3b048ae91470b3a459a945c16901294a269398790a50f048c942c81b111e1dc2932c1f520e945768b6915d1d820f641c483ef192e107c8b5859b22cf07ec803515d8922122c23c8f7722ce45740679264a5071fe43f652658ad2159c23c9264a503158493fc84f110220fa93ec37d0b9e158293dc64f0ca2457406c90f2a4f3173c301527783660a5c10f81caa4eb1fc4939c87510a549c62ce9006a4df11948ae526d8ad6159410c526b8dce19da934c75510e219da933c69b02220b32932d15d09f2119a931c16901ed49862c9803d09220e4a92fc57b0ace0e6a92ec47d018a03b292dc5950536072a92cc69b022212d292bc19f02f6154c3c3888f106149563c9876b90ba1daa923c779107621f207fc35902061a0415a86af0f82223c43b40f981fe006407c460980f60232302c385248d155e30485570c09494e92680f4a48f179c043840a800f001c0029246a4a301ec11c8218a49f03d4013924d017a0232926c0cb0192065a925c7b7110221b221ac63308693fae2a6863308713f9e1118fea8e033f9c1119014872f0e041cb46ff8dfe1c3c380524980be00c2923c65104b949162a684348fff20bc3ff523b8472094a3ced23b0f39200e4408802a4870e041cd47f98e9e1fe291ec007000a0a0491e524191021e7291fc5d10b9e432a426c5a507411d463a8884ca47b0c24328825e8f771d543dd47fb8ea21fea3d0c1bb054607321ccc38107311d663ac87a0a477220442752398b3a166c8ef48098376073207ec0cd01f91d663ac8808839f06ec0e752378f721e7e43a879ea46b06ec0e95233906e1d9643387648c33042c08780308c2b18642b28614a46304340848030a45f1b3c09d850e82f301840f3417582f205d436383110dde1f2c4478884a45b0d541b6522b853e0334137522789a2133c25e8aa2a1e30cb46264ff1826e04ec2064279891611cc8b2427784ee43c4913901f04f2441a13bcff1051a09dc1448ffca4531c5c3878139063d489e13d82911fe543c68788ff1a44e0a0414b8ff0a44f403c13e90f4a1e33ffc87882852281489689e863d227d488e22989dea44311344f3521f808a0e6a90ec04101f9) (ReplayFast.packedGroup 6 0x11c91a46d98db20c829b2c34326c94dc619b9370a70f1c6c1905385825e1b1c18853838bba085a9c0c81f09414dfe0228396a6fb1e543fb537ba68e049a9bcd231059d4dde36d8512a6eb1a249b9c10709414dc60978533033e4a529b7c56704dd4db6020808e91171bbc3c2c78511154dae09986c9062113de09984f6a5630e9495853698b320e529b3c105024d4d96399922ca6c7166c0e95361827614429afc5b507754d7609885270d8a13da442c4d1148d05d636386ef02ea22143d68234a6b7051436d8510a6b30e942195357833a4d5639e922ca6a718a432353518c3608d29a7c73f24594a5694a8156a69b04bc0ab534b8a5a304a9a4c07d012921ae3f4886a8ee71df43b953478ef21f9a980c83910d14b7e30f8236a5b3154c37792d590e220ca969c7f50f151e8e3d1878ca5634ac460b52c789a2304a961c07f010e4912959c7570f154ac625e8c12a54f05ec42452938c4e10da93bc593265d496e42e8560a4a3189c323524f874a12da8b6c6c524f930c63988a498a66154a108c1c10421225e020924e84870d8c121489583724ac23aac3790ea905de170817691274b8c9804891806a4aca447c737258d03fe17180fe911b0b8c9494889833602e2443c03925b1220e1ad92de91032924618435586aa4b0a43dc1b325a521d61bc92d490cf0de4953420d8baa0832426c37b1099214e01d925a9077165493b482f8e7e45b2414c03d10a51fae0df925086df0d541b7423586b608d2107c1b7041d10061be840087470dec1d142b586b20ad211bc35b046d0ff61be83fc84670d6c11941cb8366072a12fc1b904bd096e0dc825a86d70d541b5436986aa0da21b3c35506cd0e3e1bc838e87170de41c5439386f20e4a22dc37f08b50e861bd83a08f131fac3c447e98fd61fa23e9c7eb0fa51f263f587c88f6b1fac3da479b8fd61e6a0bdc83b02f51e0e41d87828fbb20ec414476790761d9a3bcc83b0ef1004e3ee80128fb71f743ed47958fba1e523afc7dd0ebd1efe3ee87be8eaf20bc3ab4815905e2052432c86710c91ec643387b08f57219c3d5481990f6206240fc87b103d21c64448886904b222441247cd91121f323d3c8890f4d211644788448eb7223c3ad4823911e208a40dc88f10351f2e44787ca8f83223c3e0485d90ba21c23ebc85d0fad20b643a882c901f21d4407480790ea201a310c8830c412036441880c907f220441f474d91021d32408c88110211c3644b870c90b722443864849912a1c32423c8930e192116446870c8c43216c3104561908a1582421c8430ac121064208560907f20fc2b0478d909215823c5c8470ac105ee3c5817a8f131e340bd47878f1205ea3adc78702f5004e3ad80128eaf1d5c009474d8e9a004a3a9c1b30b1a1d4a9a2c04924850c3e1ab830e86230d5c18843ff86fa0ffa22ec37f08b94ca60df932887370e041cd531d83524c72986c35f26194b9e1ae92e6a43f0e0490f52e986be4ba2951c5b5254507360dd81cca6871cfc8b552d78baa4b5a94ec38525394a7e1c2929ea557197c955527b870a49ea930c37924c14a361c2928ca4bf011492f522f8a7e48ba3d0c0470f4109161b182448873153421c4215837e085210cc1bf0431085e0df8216a6830e1490f450b8a92142a1cac3810729103e1c2840e88130e142044407870a101a915c1c1245510ce2a684328863153421844378a9a10da165c36105950b3e1b082ce85a30d841684461870e1182191c35f06450c761af831c86370d7c18d41e7837a079a0f1c1bd03c507a60de81e8843706fc10d426b838209aa137c1c104dd11a61c3846888c70e1c23141e1837a07821ddc383077512e62a584b8896f152c25b44b58a9612d2164c36105910b361b082cc84e70704139426d838209b2138c1c104e108760df821c877b0e0c1de43b987060ee21dac38307690ede1c183b688170e14205440d870a1032233c38708cd12c62a584b08967152c259437786ba0dda289c5490a25143e2a4850e8a1b152428645118a9214427f8c3851fe14c8e1c19322a5ef166c93752f1870e4bc296dc1bf25b515fe2bf92f683a306ec0e852598a9649627bbc1c11eed499e1b09266a577030c12e92bb01d94cfe091933d906a1dd643d877483cb16d40f2533b807a0e4299cc0ed266f4b441c8479990f61e6299ac0691cd54cce3e38821907620823e1c87b0f854cc61a08b4aa65f19d4996c39126571fd4439509b81864bd279ccf3921354ca611d807f04314c9e3b68872873716641cd53258c1618342c042438e56090c0cb532380c216d41de40af83821b443658272815702bc055803087230de41c85321803a15a40e7531f8ae20094947531d8e7e154a94cc44b25314c5e39f84d10a5a03849819295262d4c269848646a5c74b8c2378489090a3e52971d2e308fa11e47cb52e39f5212448e3508fa11e0bbc971531b8d9e14fc37d508f94c20b7c6144465870e119279dd31b211e124479d531b8912121479b4f39a6363ce4248908ca63711f423c8f36a6330cfc29692eca62f06741949315825e0552989c47d23914c46248847d23951e163f58784a5db06a4976530f82661b2422c84f4a61b1b4418e530b837608e4947801f04294c2631286230b014c1e09a8030a60b20d443cc87b10f14c0e0cf852d0aa5292617a82e105e22922967c59d259d)) (q (ReplayFast.packedGroup 6 0x14c70ac42707411ed618487b49c174bdc6ff4d658d3e3592684c0c527e2389a680c0c3018a356c9f88d6c843b3404684821c9a2b1ffc3c547a38baa1e8c96b4d0986c20d8ca0b8d089a2315b430b4d0986c20d8c0f08cfd802a073a10ed401043a33f42c585891ac133f66fd85971ae90876a008d01043a4ff47058dfb1a420f140ca836106c60d740f081e3003e15b4128929308160fa470a84270822325210ecd012802087467e4d058ada183a10ecd01280208740fd8d26843b344401f837903660d7c1b0836303f607840f1941d2836007c2b68d09043a1944682942f0f1e1fe441f85d51a2950be1af8363043a341441d8d0ea85b031c3a6542b8ac615b4309542986be0d84a13c0cd04e55096923812299fb33f46b044e787d2139aa11c6e90ced500e2ed928c9acb0d841ae88810606357267ed3fd1aca35d41b0836319fa07840f1941d002a007c010856d0ade500c6ad542190ba19d2a01c35f06c608746ac81b900a60f0c2d2837928421fb43fc83a10746109424a840b25ca35a46b685d5280550861bc88871af6122c2488d7124c634a2a0fc4f908c1426e248909a9a2307ec688541d86be0d841b181e1004209cc2b781e29a3315b42d0928d084a0e8268ad3fd06c20d8c0f081e3009a007c2b68d151a32102c1e184251099506e9fe85a51a2950661af83630bce021c10e54019a020d841b19401282f158c0f15415882a180aa09c5d1107d50463b680eca81f17541fe540d8032490aa00d4011a01502e0618287281350149938890a80b161c1439404940f281c263899ea80f02840bd54058ca24fdaa01c655107d50061b0836327ff490c00a81e0a7fb0d841b185b500c207a26c8c5db24f5355600f808e9a0336449f58d5503f634029fdc4f924f50ffe03a85d507fd4fe61bd85a5107d4fde35184890ce94fd619b8b5ea7e7107c30353f186be0d849f7c0d90cbe09ca3dac003000a083c91b825e8e1b187411987b50e194fb61af836327b54fae394871706c60d749f4c25125ee191a9f3c35f06c64e0a9f2c2dd05b64f8e07593270ce94f860b4921ca6674ccc9e553df879a169402983a288b71954063845aa7bb033c07d53db80f608529ecc35f06c209b41358567003248d29ebc6510ce94f561b0835d05fd4f2626593c8a7a70d5c363884493c34f4c229844313c14f4e4f3844519494e3632e938ca493065c9dd9248a7a3051436d850ea79f028c0528030861f04bc363830ea79b1a6416853cb8d12041c15a53c9820a19fc24f53c7888628a2445c33711151f263e4883ca78b48c401882630599335e661844319ad459e03d81bf22cd4f0e227844116314efe2218b04a52b4a542a953b585c6040c34082b4a2f345e48ba86a7243545e635186a922f113369da8a9b099a29e253ad3bf14e92b0e5618bb30a3a2b22561c51b0a662b0a9dfc4db277d4f0608884b8996706940934a75a78232cc26e8a74a78313142638a78a77f13642618aa2a77b19fc3554b57820604145ab53bb81ae034c0cb4b218a5e14c428c8b20955717ec55553b9a77214bc2998a12a7732a242988a18a76f136c2688caea76b13642678a72a76714bc2988529163d4ec6515852d141d4eb61af8139032d4e7e0588627273d4e8e09c83208ddf14ac26892ec8d8b1cec2fc86c50a361bba9c0c1070d124e043f14a0b843218ac9d649fb93f6282c2228ce093f7114c22189faa71318cc05984368f0f041c3c3535585424e229a7c04901f54cc6101832d04b2429a364c1a904060c9c3648133269e0c443e687e0a5ab01ec11ac5dd043105c630e8327040608a43d287ab0f5a1f9411a817126a94b1e0d4934ea5631f2c18844f78d9213da610c43b089a111c4f04c1d82724ba260cc18926520c8260bc1730621304e36286ee98171de43e34c018e321a5434d92eb0a1d2f7629581a517b92fd6066826a97cf044425b4bdd89a2154c96a86ec96971f243864175840605d2523c387070a14324e5c13902d51e1e34482b28ee71e1c09341518ee60542492c13f032d248e3c28156911704bc363888b02ad1e1e3ba8786910b01442d392b289e71d443f7449b8936307427993a3139609345f38b4b06820c9c6108bdd0e864e6a279c88509363074492892309e606ac6098c0b0a9a02a431384371802111c5fa83a9074a02240458031026a05ac9268a4709ca4b1c6ee4c1388763002279d3a31395126e442851518024e8c4e58c1d049a2f9c9589331184214fc60c8c13088e10ec0d4873f17ea302c0548627248a10dc1f8839d074a305c22c84bd0aa620d4418881f1046126c38384f2a75f02a431383a5086d4ac660e93a3139609345f38c010a2a10ec60580a90c4e10dc22392ed25622fd29bdd37b06dd4ea6022839aa66309349985397a49a03ea998d33117cd4d2e8d58f890922460256cd2d50aa5221656c934b27522f9c39f8884a2d71dd43f1836e910b304c56c93a917ce06744428553107a1fa49cb916aa75b179c92253ab8b620eea9d4c093049a307660e844b18014e9e1d48432a74b3b6484381ed20394e8e2268c00a74320240e9801724d94e7e1d484368d9b1b3410d539da45a055c3c187e6a7371b4437d529b81164a6a9ccc135026e00c29cbc2ef148d4e560818126a727065c1618244a72304e496e538f8d261caa9c6c6590e554e2e30f8234a713) (ReplayFast.packedGroup 6 0x4f0c71f44f5a89a390c2c983930fe621743f687b70fee2a3467c854b0a92388c1c392ab1b625104328876f0b260de41438829018619dc33a81990262194c12f825d0a4e13d419b8103104e20ac3e187d30f124ed402a9384a8a304140d284c70e62513e99f8552a89b1524663544b8aca086aa1ec49108f250f46a5544989de1b946765269a4d21fca688c5631a21504613a829b282151161438549275251142a085431bfa1b7c0a485930cee4c9c41454478b324d126f1c28d1bc551162a58549092211f46fe8e2307360064231544387264df46a45441a7ee352a6adcd5b0fed50fe2a4854d010e179c207543da7ee388a691c3d71a452a9e2a48540951b2a345538a8f8a922a3c2a0543b953e106470b4a978876110c542409f94fa112c548409d813a027c3a64a8f8e3a1c5437c4a8d8a9215345468a8f08762a0a546d3c31c2e2a5c546854d27ee50ec22c8e22952f352c9e18e170a92153472193a91bfa124454b943b94fe0fcc545542f819a03eaa14c71d0e2a1beaa0ad3270ced2a9e38e87150df638dca0a8e370a922a9c2958a96a82b146c28b8a9ca8234d8c6bb538b81424e2a9fec03f007a35dc3d08d4a953f15242a6929e951b15342a58a8d0a922a7c94f8a8107e6385a9fbc54b0a924f929f9c6b925e54f9606784629c17152c705932ea7b30e1c95553c38a9215349e0c5db080d4efe39886f0a73b1b6c0a283208ca7194c363825ea6bf137429786ab260a154a959c06126bd223e2958667111e4c143554b03a7864efc581528b8e8e1afa360c7430d81281e26e8a06a4c7161c9fb4e41860e086a71ec5750435389e3a386b71c4b1c84323450b8d9e142a710c5dd0c25382e34f84e49c0315bc0f34dfb89ba29fa6f9c56d251d379e2f3840c9ba713ac6d187470e5536fe2a0813b0a8d36e609d85129b4713ac34784e29af7173c31e94149af316941e68053074135c62d283cd27f935b615b81e69ad31b4437c4d65856e09ba6adc76f01d5356638c87110df1354634d93c09a9300fc0e54d37818e09f412f8d370395350601380949a73097c41483370ced34de3db878e9a6b06749ce4209840e08249594d29818e195422e4c4d9a422052424d4071091309e20c85cf0c0d2f4e0a78abe801f003c12f4bbb8bb6185a575c32b167921be3f4887e902b082c6af8d5b102a0a046bd481586be357c1058d5b1ac220549f68d5906120d845e9821d06c6075c5dd48159ab634d4694881510dd2b7642e8854902b35ec56e8593008209d46af871f06be1c5c1848815017e2bac07b81690df63192575c35f06ba1ba46b8816915d60d0c62648158612194412f87bd0f721edc40a879f10da309a56ec04115b9309e33b86df0dce1ba46bc8d7102d2309c96b8d691b2213b427c845d1ad934d606e82aa9a13097c3df878c9a031edc3ea4b2983ae2ca2613c35f06ba309c578834115c5309e1af835d067e0d2c6294c2386862db202ac1b500e601540094bbf80822dae06780f695bb11e42458d6d1ae2033c931485786be0d841ae8c23184e0d0c56e420b9a42082c42b8d7a90df4fb46ac48579a424fc4105943b16d609d46b08857285234a41af836104e6006405f80271ada11e4327886f1aca19d2437c03d08f221cc3b680ed0292025242bd3f11ada11e4327827506f215d4a178d5910ae35e45df8d090cee21b4408845d09da49ec6b485d510dd2efe42b8d7927e2340469485751ada11e4327827506f22efc33b8d098dbe50c25dfc86d008250bc6ac871f031621bc2ea8d6900fa3644945850e90df08740da883f0b4e35d242bc575285e35649f88d6d08f2174443780051abe1b9c11188570fea107c1c9486f8aea50bc6ac85d127e235b423c864f04ea357c37382230cee215c437881524e6117495f84ed177d2dae9f8835f06c209ac5fa826d003202fc0138b6a90af215c9f94bbf883249ec6b44b6b9af635b46b08d2908f600f43248d5f05322efc5b594311af12efe36f867710e602543b6814924b9082e10593d896d7124401e835f06ba0a64373926b17be2fa443983292821082e5b5943f28764fc413a829d1a12082c6dc8d351b7e374c6da420b9a120a7413a8b6b287e50ec9f8821d036a082c6f98d391bae4fb41bf864f24d6367443685d1107e169c6fd420b84ea08740da83790416350469b864f08f24fb43738d2f0cee1744436883f0b4e3522105c3790e2e17a438f86f904ea0d84392803d09223544710864f018a4fb435c8da31bc2088c373926b177e21b45dc820b05ba2d726e9d26b1b9f21cc3fa8bc3883e49825dfc36106c60d745e193e5177d35460f9821c9a130a7413a943f28764fc47008d511c4e374c684847b1c82349c08c943c96d72dac97b8e4496d750fca1d93f106be1c5c392835d1c164bdc6a68e25007a1244062864f2882373c1498de70d722dac71e5441853a4f62a1fc35f06c20a845fa543d87b24bd25b5c6a516d619d499380eca87750ec2c385931bf550ee70085891c8150e600c8027012150de2e88602a86b007c048541d8032009c0474d21a83a08740f68d20a8671744303833725ad49ae23e864f24d5082e10e81b506be0d841ae8b5116be0764105883ea863159c2ba8616a85f0d7c1b182169a1708740f581ed1a1550760f7821ca8371a9433a541787a20e3aa00c02704e54a269448602a7fb))) (q (q (ReplayFast.packedGroup 6 0x33d62a585491b0a380c6fa848908c64bc46fb8cdf803200842b785671a9e48d2551c1930a961c8c2a48aa31b0a37d41c392ab08c64bc416680211c012a8e24884871a7638d2547c91d08f611f47014a7387d2138a48ed21f0ace4bc448e8599151d247648e8e3b08fa387a48ec48f08ee38a2415c1fb1a3d1afe35f85891b3616149d48da08b7f0a642df46bf99ea359c0c2882b0d7e247466f8d9a923b06146c08dcd1b0e1c542a587231a6636046e68db108fa34fc978856f1aa51afe67a8d67259e20ac67a8d67030a345c6cd83d90d7e37341f5811b14e51afe68b83d919ea359c0c280350e2a152c39184e50d3e36c435c86bf04ea0a74997865115451afe35f82991a611afe997891d0d7d20ae6d8882b1a7e33d46b3818508fa0e0c35f882b1a7e15342a593231a2e33d46b381fd1a5a369495b8da98ac649ba6d2c37f1a2e33d46b385550a92153400a801f25c2368493785650b3a103c6cd8d89110e173c3f6883f03722a8c14e88089acf152c2a68d669b43152c2a68e0c9b37152c2a68de29b0312246d84cf583f6345a35fc54b0a92193c3288d3f25562a8a2d0c7b7037220fc12f85cb1c8115562aa85a50b4e36c42d0818519ea0a5c69845a18b4a169c6d886bf0aaa09d42d0829b050e33d45518d81002a20226c0d2b71ada361a551c54b0a9a2a8a2aac5a50b4e345c2aa81fb19e9354e0e8854b0a92118c0108d4f83ce34f617c84e48b7f053c3748a8c8aab34f42d285a70b7e155466fc4911b6115562d285a71b6216942d3855507b2345a2aac5bf007a16942d38cdf1b9a15542ae8e0a9a8700f41c887ed0f6e030c12e93b525e916fe2d285a70aaa15740c2884319ea4fdc01f8d3f1b6211e42df85bd265d337e66f85a50b4e36c435184bb0e461c5435b8d431535337e39184bb0e2a1adc6a18cde9a8f1fc493985fe9a8716942d38db10b4a169c23784891a8634fa35fc5a70b4a34b435f818503f233d26a1d3f710852a8e6d493231afd1afe69d85a50b4e3734696811d0e461c5435f86a90a962a8c25e8a9a9a7f152c2a68d8b2646381269ed2cf1bdd345e2a5854d1a2e4c8c6814d3b8e2a152c3918d338d721392698cdd90a9615349918d829a5b152c2a68dbb26463602695c29f285d33ee0f781fb1a0533de02080fa99eb152c2a68e08991b01ec10c4c078bba1faa521c4c509ba290a421c4f51086353c64683bf19f64da469d43f58a9215341fb83f5180d32366a988431a9e13d40c28d2b191a4ea469d4c8d99ea15246c88d3f06fa162c0d98d3d007e10441c787ed107e172c2ea8d2d1a61210e2a4854d10864a7c69f48439aa633d464684f5030a34ac2c581b31a7a0df4421927319ee33ec69d839b1a8e1b9420d8dfc99ef061469581b309ea162c6468d3d1aa633d41be884324e621043a884150c7a17242ff8cf70dca34ec1cd8d469a5b07bc3f58d2c880f15242a68406991b173c2e88d3f287e34c20c2cc8d030a4bdc6a741858bd22a3c0c24cf790861e2c93987f50bfe199c1c54cf58a96152432786511a864f646994c8d830a05a42a48542988b06dc2c29412830b1c7438a92f70dee4bdc0c28c451c8e38ec3758dec988b311437286e91bd1311671c86e71bbd061667a92f709ea1c5439187a10d72061471c8e3b1b8e1a945dc8c4524de15943f58da10446377a622cdc703261c8c1678d8f188a0ac46d680cd05424dbc9aa41858e2a1c8c3d086b909ea06149fb8cf7191a388c28b8cf2991b15242a684ef191a4a7c6ed4c8d89ea1c9c38a8d9b1c8e386ca1f8c8d1b49366e352847519e533de6db8dc119ee13bc6de4cf79ba213d43938715287e366c646c647044618f45db4185830a1e8438a83770a9233dc64693f71c460bc46ea847519d94f0e091934706d533d66a392f71a9e354c372871d0e2a1bdc6a38d4f09ea1c9c38a8185031a15240b586470c7a33d45925385804e005c07b44f389e60e3a979c047101133d628e8cf49c87031c12f4e3f884e015a691cd230fdd16ee2dd883e9c6f0f644334e2f8b12505a706ce0d26463652711ce290d4a370270bc5dd0435383e02392e09c13169c2d28d679aae4c8c6b34e0783521cfc1b79271263937f631e85fe99f70f6467d4d3d8a9615342d385a51a5a4c8c69e4def8a9615342d385a51bc736149918dee9b9b152c2a68d8d2646381a6d8c54b0a9a365c9918e0e9aef03341384d4b9b1e4c8c7044d498bba1842691c7510b9133e62cb8d48908f21e44234cdf89ba152c2638ce6904f1b7c2a0405780ae16ac1d044f58a96152472184f5104e37f454f85932876385c71f84171c6e50f42a18541029205a436f8d4b007a50445468e23070e4aac9788db10c925112546c64f282a497227ac4f51bfa209e1cd8e37104e390c393871d0e2a15349d48e3f0dee191c3728cdf088633c21cdc04507362a3a415c54b0a92118c97880210ade4ada413ce43104e352c23e8e2324be4bc2413ce4327ee388c23a8e37288e2a3a27ace43287a13d441393fd1b99209e4138e2f0e2a1c8c16993f2904f13d401f8d77007a352c72185930e2a1c8c25d8d230d6e0e2c3f9885d27fa37343538de30cea126c32882a11b611f4e0d2866f8e6e154c98286ae89eb2a3427a869f25e6137471744f59c8613d4327944d0b260e4c3f9885d0cde1f4c36f8aa71c6d1f4e27786e51c2e) (ReplayFast.packedGroup 6 0x19b40728492a8b314a42958b96a8af26d422089b0a82714bc2948ba89aa712dca0984b08f0b01fc10c46ed8206354a0aac6ed0f0a0552a2ad4550876111c538545594de110453e54538876111c6354d8b867a362aa26cbdd088e11045c64bdd970210ec5bf4707834a223c333870717b9512629f9360a88b509435546f18e6e0d1c2fe86690a5e1bc2a21c26124cd4efe08882d095b30664396853309ba2b649df449f820e127a56bd44528862b5aa22c0df01c23042a21c0e3163937b6a218ded1561510e06f80e116855106389872105fa1ae2a1ec453287950fe17d86b8a87b110c4da543b8e6214ac2a94c3f835630faa0dd285024d505e29983431b15504e0858466a8230984974540d8a624d32a03c18705a135f60818d7ca69b067c199934c99c3338421d8cd4a7fb19fc25053f78206048a0a8c19902a2048a983c0790ad615a40459306a4b7496c33b416f82de1dc2810c3d9079a40820acc0df02b14fce2638ce4a7b300fc1c953b7a49a044a9b7c313032d4d9634082e30d5d4d565d4852f171d4cce26884dd174d4cbe06a8196a63b125427452fb883221d2978c145027a119a923c4dd0e6e049c92386aaa57b044416752b787a63c42955cf1123be0f148f440ff89be03fa491c4dd175905be3e082b482db4eec233415b8262248c609415982b205b40ad41298e361c4c37c4125825205bc092528782e60552421c29b0922210a938cedd00c218cc69d526b981211144e44e0588223812917c2f514d146ee02e81e6a37333242fc8ccc9de717e42fd8c9e9c7738ec55484d119dd320663c843b19013bbe53584d119113b76030928e9c8f11046404e0b80ba382a4fcc9f9087627ca1b5c1a306d621bc3574e418cd6038c26b8fb89c7713742678a989c7319a49de4e378d02223a71acef31e260f0c7754d8f80be12a41dd44cd9b1e1332714c72d1c471a0408192a69aab00546aa4e1f898a28b25d6ca31098e2eb270dc41910cd383693a88749c170af40f34e098f864f2a702d28d2071380e5a685f71681380607181229bfb4a1c2504df7819a09ba6fad241041937be1e683d92379362e98e92711b1537b60718abe9bd31a043574de3a5a649826efc4451735376e26d8a229bb304e418f4847908e1aba6eac87910c537466e8833d064a2db26e8cb5f06622df26e6c07b0121371e5cb8b6306562dc26e0c33116c536f6068826e9b770c849d18141012936de01e84910ca249da6d9c7b704bd36c632880c304bd36b6061840e9b4b007c10c4da1810608626cdc5670ac60adc6b6802104e52a3623e8a8c9a6f195469b47a386fa1e8a6cbc5872835354e26d8d528b7f11dc2df4d95853249aa447c72d111d2f763988bdc912b0a1c44a4d3f8b1e34fa657c0d5195d210e2cb884287f716241fd46c186be1b02613c58f184d35ee2c28d7a9b270d6ca034d8f89ba4eda446c737111936162cb8d849b1b0cfc9ab430f866e0c3a443c19d26c9214e1bc8886841b06dc10641b38366214a6c5c73f06d1362605492929b0f152491741938326364a6c2c03f071d360e2c48e369b0301149a44d7f89f210325f3c69b17cd223e267888e9afb1a041594d3f88320e2a4f0cd3f13c1355e09d850e9aa701b416f8cb29a9f46e477683c11dc534fe228844f088227e269dc5ad077134ce39487210a96043c25b8d3180b6065a4f6c44708a211044f64d2d88a2113c22389f29a07340c7b2827d1e49340e14a827f1fed337e0d580a5032d336e66f8d0319b60f1c7734d039a06337e1e98cde9a07336c76e4cf585f2078a66fc3df079246ea66dc3d107823bba66cc29f02d532be0c6818b19474e341384c3f8a9a02a40cb4aa38346048a464c1bd070616d494848c7918e23242c0496f92de2a8c5f280df14cd2a8e07280e1147125be5088acf01c62be2492c62b0b01247604285010819210e01f9442908301ec10d481b8e821ada400c54912491c8e0d68376892f118c2b3940c881f194412e43fb87864cea1fac81b10ed0f2e66e84451405064e0c9884327ee362c1e58d9708f211d45518d8487970f2c6c68193108606146ab83f527ee362c2c586bf1b2e193c1fd8d850786337c70543fb9b2e4fdc6c5871d0e2a152454f839b275236246c78d950dee51221facd97052e360a0c9c1931b160fd435f837b0aaa15346cb85870c9e2a7c6c4842712de340c1fd8d790b9634521fdc0350d7e014c0c98d8b0c9e161c67a83f506f615542a4854d12de35e466d88010ff6004c420807107f6103c6c4419387ea0f2c6c686bf0326152c39185490a9a0e1c22b92ab05a24bc42318d3b0aea009c169840f1b12109c66c8c3f0d12041c999849e87971afc1e58caf123a152c2a6884327ee2a7c6c58d89092e109c6514cf58a96152406280c31b164f646bf4cdf807a00fc0c28d56995f32bc35f839d09760f92657c54f15470e6c6c7491d87ea1afc1e584bb0e2a1c8c35b891d195d2a3e0d98853257a083248ecd970d4636321faca8f123a0fd40fd8d1287eb2a3c01d858b038606cc48e80dd0d7e0dec2aa854b0a92153424883c325f6365c1c392ab08c64bc46d980bf004e00842b786490aea0a0c2078e1b07ea097415781e687eb1ef43dd87f50ac20e3c15583f4951f24745478aa31ac612446be4aa381ba152c2a48aa319ea124424392fb1b2e38d42318cdf25e1)) (q (ReplayFast.packedGroup 6 0x193c3288eaca9f353e472a8e5908f2398aa7cd4f9092211ec78054f99dd611f4770544188f641026a0c6510ced1c9e00c8d4082db02f405d92f702da510411e82470c661c9c2cc83ef09764bdc38d871329261bec156851505a6381c6405441817a02ec38d871328821bea7e7d02b1f9e07d473754f39d4607bc73f54d58c9e19daa62d4c51dae39b40f78e84a98b5314a63d01b03ea3f32a62c1ed03f64212a34cf3903ea414c9888f289e434094790847d205d21be2e1886e98af0c9c62b843b18a91c9e38d87130df615ac2b485670e521c9c9c8808b011205a40b082ab032e03449188272a65f3b0480381ed20e92586745895308962582745c447089e25b20b6c16d0251391e315927b296534ce83a916903ea3b02652c44b0876329263cccad088632820b6c71b0e261bec39086430bae184c05e85631d1605b440d856b0ad2159c9d492f701761ca43939441047a091c3198d3318f205a40b0939101160224155819724624cba63cccdb099a31e269dcc97099e3272699c3b51a76391ca7984fd1a65510632185d70c26159c97b947704a24b9c17b94c5298d3a2e120825103c60bdc973416d8c864bdc05e80bb0e361c4c275944104a208f431986fb0bae4a3430994cf05a6510425d85670ac64ea428a946919b605b45c1ce0718d105b6a6782f91d163bdca63853f02d205b45c14c7998f22dfc6348c9726322c0263cc44b29aa31e2a34c7290e4e363c69d9469032d33562e385c519a93bde77b81f503f63f1a77bcfed03da418a745cef71d1607bc73984111cdd3a2e74584111d0d2e0e5c181f503f63f4c2088fce97072e0c81b841120552e0e0f690851e72087c5c14ef79dce104477b54d9a9b23a641e88ea2a9b30f7ca6c442b88563b5c1e88eca88570f7c1e99184812f10ac04b54f7a05a435410f9186a9eb087c8d454f39a76391c0108466a97f00f424892768cbf197ca5f5097884e425aa78cfd90442418aa77ced9236607ec80e54ed9d2a088473550b1a162088480054e9a9d22bcc5b78333188d31e663c844b089e31a2a75c51d198d53a6a74833f06522d82a74cab9064e2b92a6bccc90a5a2c4a777ceef09ba535aa73cb0d09a2284aa72c329067e2d8a437c73910de0dbaa71c333189153863948727299b4eec2314aeda99a2b141938aeca8df006c01480949c8f1c842d6946f295505b6394872702d931ae7238c6b18d9391e2278e46a9bf1cf41b754dd8886325225bc4b714e9536e06680f6a9b30f4c8694c6b888631aaa6bc4cf14cd1ec615a87b1046531e663c844718d937566ea8640a98b05a49c894c4a9ab2e1c58293191959534e4328640a9a31cf432054cf8e261c8435c4ce799ce131c54d54cd867e0ca45b454cb89ba133c54a5481a61a520497454c9867e0ca451054c78a86524c9ce94c5a65e0aaa8ccd199083a104c8be5199a33210448c154c387060e041f3532fa65e09ca670c273055533066608ce08d6312ec35854c1888a31aa437c86f0d59292639684dd14911f1617684dd28d51ec63d887c48d631ac453a54bf81b2119aa5ecc2113da277aa4cc26129320c7aa5dc44113f9390e3288e429bb3113c6ec532f8e521c9c068932e98ef147463b5417a82e2c5c1958ae6a82f505c1948c5ea97316641f454b789460fa2a5ac5ad077952ce05484329983112c2218cc0a9630294031436b8e720daaa4fc05d293d47968f283df078e3bb28f2cf0507924792a57c1a9033e06945084cab8a3a14b465554ad97ce29d2a55c5ad076918d62b186348d6351b43584c819902110c2258c728c6b159431a549f8e521c6c3938713293d52a603c8077032d529e022808ca94b016c1dc54a38bc20862a50c083032d527e97781e8a93b057404a4a95898a2a52a4dc26125d252660c382cca92f005400f8094a8a7514c639844118d1525621d894aa927010404a802701ed51161719444a9231cb426e852f0aa551ce07085390e621344a39435585e6135c1aa52578a3a04c492b548f820a19fc335c4d705da19aaa12c67f020a509435754458e5a5112a46c5f90bf6300aa22c19909ae038433394449bb3110c538426984d23762a45c52d28e54f2e0eb93caa89f1cc4a27548988a2515aa43d39d0a85362e2958d8aa50f15bc2ba863486ab03840d183430a720d543f187e70eea1e0c943544582061a04a224d019a020d3a55acab515620ca459d4ab586760c9455a5485859a0b2c086928e9b430c746d0831ea9070cac5a7548182820862a35c73101be14cca3941558a720552999d46b266628c2a27c1a509a2038c295944ea8ff4cf42a9547d8bae1842a3dc13904c20c7aa3cc1bd03820b2aa3bc5e1191951d698286aca8e706642a9883510661dd43be9287a50e048a9e1c5d70c25249631789249f5f2b141a18bb6974f3ebc2368f9c89bf0b9c9e144d586922ada269c4d3171228c426a8ba689a7134c26f84d71705134e51284d314554f0e0d193c28cd7038c3359444a787037c19d93c2a8e3010407b546f896a12c408783b8a8db0e1c1c184b0a8d7133c9998a2a916f22d445b858091f723e447d8580a8d3005400f946782c20252a32c2dd1bd1518e14c9048a67f13440d280e1267e4c0aa30d031078a40aaa2fc11b1e2d37b66f68a1d1456039450746b18c3212da356c6b10e0a1ab2a2ec13b08cd516e05a81968927) (ReplayFast.packedGroup 6 0x33c9e74dd78b1e16242c9921a9b4f0bc49174c8f95520bbc6474d9d8bf617f46784d97837e43c26b0cbe71dba4af25a7c69105992ca6594820b1b4e4fb46ce83091bad2ca65a7821d06be0d8c6b08b28969f0d841af8b4f1ac3375c9f58d61044a087c6ff93e71b392e9e3fa83bf072111c62388fb723aa11ec8ff4471974e121c23891cc9ae7137468fc105268d20ae2e886068a9b2c342998ccc880f0e2c9958d96830b347c92a8df9105635cc0c280350a9a13d470981f524de1afc2b28e2f080d495641592cf1ae5384e1df882b1ae64a546fc8d4b809649522a6c54b0a9a01440298d4a880f101c7094e2f8822109c717928310994a561e884f4905720ac27a511f818a11f47b1c64f08b920964128f6d08f23d8a412c49108f6447a40ec825103918c61b186310e55050e0cf9294827f050c09f55a785f61c8aad2c6d30b02100c28855a1828a4ddc23295a0ab470514ad0c6db063d567e1f484eaa49f1c4c388924e827f04fc0185559aab216029bbc14526ed1b5e17e83768da71b4c36b8580ab3b189c922559b815210daaccc3bf09d5565e00d802d01ed565625184f91afe15d4230559384723b72ac8c0430119203e40787fcab1f55c41c7558d8c861caa406c2a1285d20164068804ab17189cac4c7470c8d561e3a395858d1e1adaac1c02101ed560603e8041012155fe03e8090aafb128c230557b82d24db2a5ec07700fa491212ec65504b94b0e31392c304693256373858d0c013086a5e8c21088a32523cdc1d71bd207fc3cd887eaaf30d84348872a9bcf021c6f3557780c255daabac68f0d71518600d802901214086aba902128c155de2da83b8aaeb39e473783c31ce1263e036806b131d55ce9c6826c9f4f3ef47ce84171f4d195e32d86570e55409623a9024a07b11e481e5571901e1fc2916c34124594b7e07880f30155036e18f80db0db61b542304dc581424b7a6e1cdc51b86065a441c61f03ae220aab7c68d0d161602ab6c73f034e45ac091534785de4d1aab5c5dd108155a63a482fd0e45559e33f84cb0d5d5596347924f874a493c0c78436a68f01a465993472685558e082867f0e720dbc3f18775103e21e455193c908fa1aaa9fec10509964ff2ab0d34729bd557e38c84e1103555761d29388aab70bcc9a1555980521032aaac0a90c4e491431387430c8e55546c85557804e1032aaac7432635554e3a18646905b12b402f83ba8a7b123c930882d0a7955462c988290ca25052aa7c3b5295655362d8872aaa9716641cc52558b3a0e62903c4730916481a878c1bd0489016e02d83b681cf49540734b67a1e2552c5a1832516cd552e19c832717b543c65ba90f117c954a6a9491e0aa932fdc59f8b6f067a2e2a5fbd54917c20d045fb554986720d1c63848eb91d623b40184d058ac63412aa3cfed0446406a575cb3b15d62d32437c2f110dd03fe2e380fe81df1c6c387864681d303bc00280e899cf0e0c67355018e761cc46484d958b1a3652a24c5972a012efe0b48bbe9afb0b8c6be42698daa09a2a19c6cf28914af634d92bc9dbb16d476e524987064922684c1b91a114d7e396935ea727088ca19470d86b61c32938c3632725387e319862704a130a61778b70975b2eb417082f1185116be2d79270975b30e416c8c6e95370bbc1788a9a92472eb44918e1e99cf16b42c04c7baa8e339c63d554785e20bd453155458e6e154aaa1c5ff24ea0e2a8a1c41522853f5e0f981f91fad489e83b916f03de4022673c2ef150d2a569138ce709ba2a525d0ca2b098e2e825aacb5503ae2cc2aa0c4bd09a228b2a9fc581116e131c479553d971a110c5c9553b96e2539455d5539889e111c2208cbeaa6f0e945f3553591264b8c243846d1f6154ce0939531a68e0d9aa97c71b0e4212e40c3850e905b20b43f8552d810a14140a3552b98ea0cfc5865529a40e11ec7e15441aa525104796552988f212447915527a36a42240f7901ea65b164c01e8491265a19e2a86c29d05a13a3e747950d03f607b48505265a4ca3b029f9c5af03c521ae43594de95434fcc54c84bd15414fce26893f2985f30bc16f8a68aa4b098498650a59d4607cc73f4e93a14a3c440f98e92a14b07f40f890a4aa473b1c83d81f522e954867828e8d03de39d29bed37d214a41440f68f10a6fb4df473d81ef1d254df60fd937caa3f3adca68d06f03ea44f2435c86b29a118d631a93c2aa3b0f1c751551b9bb229da8f5c3d9078a47aaa6ed4dd1935503e03a940eaa3311c42419204aa2f1224240846f1f5554565768b78957f2dd455f832916cd544e24584731e013a3e7478e7703de3c2aa88c1af25cd543e38d87130df5543682581f51fad3c9e81e8f2708fa413aa85cba508862e62a84ccc9088632eaa34cf3903da51a2a83c38307020fa283cd079060505b60b681289fa740dc0fa8fd2a6fb3f6c0fa90509eeb3dc47bf84791ee905b6321816c99f333e49be8d84aa0b0ab4a6d82a6a9f70ab483cc2b705553f2e7e590791cf239940f98e6aa0f341e40fc81eb1d2141e6a7d8ec49f973f2c0fe81f103ee3f627e5d0791f9607d4805507983f607b483c55038822107c77c55018b1e162482854ff8b1616442cb91dea133104484c54fd8b5e4a3a0b6c12902da4f0aa7dc1ef1d0549de01c927682db05b40945165a9f6124423d9164a9f7453c23e91449d5b)))) (q (q (q (ReplayFast.packedGroup 6 0x98416582c90e3234d2192c4ef064a530c24c857f12b6252c84e81f103da23b4822494b83f607f40fa907512963f524add4c31d1a3c140f781f31cea252c760449992b6126478281f9264239d224cc3831dda530c1c38d5112ba3bf424c83251d820bdc17c88a7117a25940d1873926f5256ea618383070e35444ae8325264240d48a882f705f2229c45e89650346558c4ad5151a98640d41c1838522ae4544997931f2b8240ee2138956a06b07dc0fe9044929715a4957894b12b523b66a2895a89df0e04771838123a607ec9909026864b530ca4a88ed2a6a246419294c305d222f2192d495070e40ec1c290351232574caea83251c0e13bc49c55d5ab864c7c7ea81f52089574ea4a9016aa6b39d4476d4c31232071447654958ad2007491a4e1b8b1e386a77acee31dea1064783494b87020e1c97191d7128f3ee423d9200914f229c0178025005600744a59495128d252e1c183852965229e4a588a6929f12eca9a494b88a611144a795cf12955746276854082eb0cd40ba55cf87060e14add55c3ab86091cae0894b2b86092c221894eab9b0d4c15855cb8bf24df24afc2bf03cd24e61c2838712724ddc4af55c782fa0ddaae1d5c72b8557260d692e6ab8f0924ae0838107060fa44f055c589c251b6347946cab8757044a58445114d0556072866d02a957063198383070a02cc21c55bf830e05fc0b555bd87060e143138438a1d347f48e884792419430e7f391af2186088480c4fe7a1d23f9c82650e9843e08948744a478276291aaddc6270861261626e84c72b762614347897cab7712ec263946d12f93fae0598feaaae30c8418d870f19b21c8aa7fc261169d516e25d8e069fef0a5c7fb4135826a03c40b554498cb61182a11c4e12b0d506e0d6816aa83304143ba881f154611dc24e53f185ea0bc453653e185f2510a78dcf1b052e0ac278dd3e11e5a0a0478d53e184fe0a647fe53bf8dea1bcc395539589b2137451d538faae211529b9cf7b229611ec8b0536f84c20c120a1c12f0a620ccc0a14b1b8a3214c42948b1a8baf175c2ec872aa697137408182e319654cdea54945a8f8b0d243e252ad85864dba50acad7142a03945224ddf9bbe26e291ed23d205a104481c523d883e105481151c382761b727dbc689020a506c9b940d981b2496225ac10b09693ed6a7f9449255938ce22689c89c63411435290489c5b4d2c7168f81090a3e42716c48709124622715c68f0d360c02714c7451ad138767cf84811f3138467088fb7090a3f12708c4870922484a10ac219042a179418f4ddd8b621a3c1de4dc3883e10548e144b58d1e12d26a2cd451b8612142488fb49b873f0c24392109a8b0a8c6a24dab9e5209fc7fd4d9f807a0e3a6b7c0a90146102a6a2d169090a45da060c14b018203b2533d29514cd003e184800f041d34862228a909a3b132c082941b27f92f7e31394b4978702a4ace486190c219025e0d33701d126365e0806b00da26325e0c9b100d2289242bc69b277d20ee27c865e8f3b0e94acd46758bc613fc2064087810e179c10c46078cae119a207c4f908cd0d4e142829705363d6a158c2b105060a5488342b19f2209f47b6425ba36212448c1420b8446181c3ce92d682b7149c0ad41d985b64e5202ac0551a4235ba0c1cbdf17d20c9c5a6405580aa4b3c594405580aa38c497b8182832b02fc23341839c6635bc6ee80551c620d8c96a8d9f2b7636ac3288285007e165c10f883b06121e3c3c98d372482217470e92d71c22176c6c893fb271e508c71540559c6637740c18d6f007e015423c8e1d27e236ac10586510b1e17a41bc821d036a1c7c1af871706c61b9c11287530df21e3c3c887b724e6309c70894191b3e1744184825b107e07645e0418380aa11e470e93f11b5612446a280cf091638ac2f4821d03221c7c0ca87170306062c37c8ddd27da4f840b48d9f05460c246e182b110ad082e1408ddc80ab01549f68d9e80ab01547168e1d083e347202acd450ba2163c1c4821d06a6082c6d58bc3050e030c328803d06f206d43f687f70fe61edc41f876f00aa2174207825f0b5220a407586750cee04bc18681991c5138b60678e2d0832108c7088e2b09f24fec2ba84669c5b4fc46d586510ba2163c1bc821d036a38b42d38c450ac21fb43dd8393247a3772addc389041534763278e2d06f208742d38c450fda360c68e538f88f2122c70e84f91c55152e2a5938ea5634ac43bd55b9a71a09ca307c5670c1d4f8e32780c527c556de11f928eab6b12bc1de55b3835605aa6f9c2391be61faa54bc35902061e2204fca97013d34d60c3831e82631ccc09885271a69099634a82cf05a2099418255b1a59e0fa2ad7c6d1258956b63a481af06ed486e10a8217004e486aad5c3a529651b5e3a486d69b4b078c0f0856d1b4956a60e6901ca9431d2439153eb8e92569a9dbc13b286614fcac0816aa52b4edc94a8998a76f093454c844b14fd4a562268a7ea507085403f94a0a4ab0cb41018fe0982f305c15a425b8ca20c2412d522f89f611828b2cf7d08f645327bad1651ee903fe0eb80fea43715b42ba8271290947fe17482f5093537061a38dc0928f251c4a28030a2d704940d1916a84bb031c12e50f18bb61032717d3b7032d384e2bc856b0c2d317e62f8b9706562d8a62fc341064e317a6ffc65f054d37e6a3684b5032e) (ReplayFast.packedGroup 6 0x226a014c1c1005206fc00d84ef011922ce03488ad06a622cc46748b7837606f40df905903da3f82459c34b066a22cc0e081bf09de22ea456c57d0ad615e42b988b6914b04840df833504063a5a44dc8a509de226a455c1f11fa91de6ab48778913f215c2724779838206ec17e959705491d9e3b388e3122a0cd449347678ece0cc41a388e68ecf23f419689428243048444f824b0ef21d9c456843b115520be267943a8ecf06f40df8121113e18a4122818f013209243bc8445129207040de876710ae0b444b8869112ee35cc4604767929224b4460882f0fce1d9c0d380690171227e0908779113e25a4221896c913f04843bc844b087625ca40ec8e912a20cd449b4779816618cc6cb44d7903a4c3a090c35311c204844838327068224144618912824b01a4092418da36240641429100824307040dd812104ee0a9c480412185a60d4c0c68905038206ec0de81bf118a240415582fd05ee037448888b91206242c26b8121049a243439a85c31bd221f443b87790f8204946be83091ded048645c8103037606fc44f806902421dc43e08d7d276a0c2473381ef1d4504860d08069024123161a9818d120a0cb44704353837606f4a6242b18052006c046418d838206fc27788d3031a0c6c0be831d0e1e0ddc45c81bd030e1c6416889031186244c17e8911288a242a0c6c1c1037e13bc4698901261a0c6c489817d031206341a48353118a07040dd82b1203d23161ae801b24a50d4e46989010692070401681bb003622e407a80df06a63c7a191c1450645230e0e081bf261918b63168244917b0bdc39148af8e321c44ae3831e915303840718ad2914f007404593989147128c95948a1863e0c6c44cc5e51919224e0fa81fb1fa9212e00e874726110fd6ab383f527f91ebe263897c8d1308e4128461f82d201f49b6457b891a11ec8af457788a6271a2b8c7210e261ada2b4c453089626ca278c68d0b6d13669718893129e251a235c1f51e710f967568eb50caa3c021e2c48508de47221d1c48108fe11ac8e74323838206fc36d8322873f144c28686cf0a8d0e1e9279250870b0e1419e833b163d0e1660a834315a90e0e2758be6870309341814325864a3b2c1e69184864b0f141e18ed6803b541c00e410783465584551402fa006109c802402b8b260e4200ec4d9003a231481a4025a8d253e200ed507020e00bc015801d004a13641c1892b1152362412589571212028430f81d7046e1eb43ef882e804b229c012824d1151009645395c3004a15c40f383810706093445188a103ae3a2474883c31d0d041e0838963005e25d44574107803a24cc015916d07ca4b5c4c388cb0d12041c65987710eea1f043f182b503ae243c41795c2805f541c26c8fb88057541c0158025003a15c40f3838309b2258c45e892b0496019448481d7005e42540fd93211fa100be00e892b12c6092c48481d7070636244ab8385064a425c2c4802e864b0e041c28427211500be0eb916d064a1a7c2d285c9109637143fc87af1c120e8a015d495113222f200ec325073e15a400e82f9246a0bec4538383070e35448b683e52a0e23740d1802b130e24844b1810500da049c4c1953080570e041c1802b19b62462015c569003a48d445383810706230c6c4824b0af6336c015857704324c7c0d1916d005e009400e8385070e2574475890912ae3bdc0828339038a080c1b389390fce1f7c6c987ad1b8a07d481f84f1206d15ee0d1916d07ca00bc012802b003a13644ae88eb020a15ea461c8a7034615a400e923522da0f941c0838311861f8c3ba9495024e0494082895d20420a6c71a48c39186229a4c1c3810706408414b8e3491bb541c1c0838319b622f2463c06929f1230e8b693428af70ce4a99439f87060e1c6a8916d07ca455c1cf88cb130e04144c1873f1c0e4cfc28a851711ba291c4c4439fa9220c941cf9151263e5704a83857b118601b444cc06b1131230e8b68381070651b475c457ba07622f21cfc383070e35448b6857b0ad215dc2b8818f2b7a541c81d88c71132230c45e806b073d40ee81d949580da01a4454503ba2da0e041c183851d723aec75e83c120755246990824b263e3f2a4bac383070a25d21cfc39f1d7551b61e08ebaa2af0c948ab88a6a6f753b476344598d1211628b6c4d922d925d6a5989748873026421c516da2da541c45e533daaea4c5627186bca5af571419252d38e821ae28abc7492b86455a957c17f06ed45b68b69321263e48de1698fcaa2db0bbcae1515786ee05fc98f91518d220b3a7d5c7310aa5378e7d58f9908f24bfa24fc711093d1aae33286631bc50b7634082dd0d550c961f2832507060e04acf449f8e321bea22cc459093d41d60d681392ae10fee2c483fb0b4a4b4a81ac8a91f73111422989572b9e258a4bac441089e25d2776d33d2a892616176877510f2048c14c86aa82b30d140ac497d820a2a8a4b2c1a52921256e3a5872292970cdc98a48498c3e2122466c2d5279523161c18385088652cc4ab44d987020e0c66d43e5918a252c25d946d09b20f94a6184dd12c90f961c0838307ca22f226cc4db097651b426c88cc929725f42bd85690aee15c44a548c5897a2614462494b89a2231a1f9c3f322d923b60c6872a85971a44165457f8612097c91b92d689df04e418d4499852e0a547dc432587020e0c6a783248593)) (q (ReplayFast.packedGroup 6 0x33ec3fc88031a2e109c1d0940f009a37cc683497d8e2a344c0fd8d628cdf069433f866e8d7f0f442aa84110e2a360c35f87ed0ff207ec4a28e151acd25a612483028e3b164c4b44715a5ee1c7438a86f912f9261e3278c4493070fbc53a497d8a922a9c0c2497782364bd24bac275039925ce013821a92e3266c262899e92db00549474969850e426a4b1d2610fda1edc06186511b5a164c93089470fe60b8ca10495d844220aa4abc01503cd00b6184802c92a300f45e0494f807a03b4968838c8b2b16541428d40929b19dc2af92be92930a1caa84947a4c200f46ad494583aa33ec0fa8cfe9287111463f4941802e009c07d493f8a56145c5d9493b940214ac504492d98ee2bd22a4c93b125a152449b493da5522a042688cc492771454a14493999a2145c6644937926e14ac28b8cd28a3b147458b851b162124de666851b198d147628e853319a524d649a852d29d524d65888517161924ce2ba85670c2524b654f8413125a10746f8492da75224b2498c5990c251afe02880530d7d24be00a9434925b10842098e189257133c98148b79a1622da457c21d1bc207bc6af42cd85ee22bca4c82cd0e1e4aba494c749255e2d3a493c6452b19249617e951092430934440491f9dba2f9a48dc6510b1a1b9c2e8867710da49043db800e92330a4c08c93e2922b164c24584230dca49a443a4913a73a09ca488cf7726ed243e1dd8cda921b55045d0490b80be34c2484c1450db64f44232831e84b351ec13088d304b1241e09c95b28dfb364420685e30df9241680f82871fe5240e3a2931a920302c401848fd8a62381a0aac6c702a923ee76e84352aed0036946856526810006000800d01d523e668a83a088bb031422e48f79e0e0f4c8ea48f58d9e1be2479c079293923c602493dc91df16b4aa644d789ae116200ec01d2b491b4e00e86d2827f007409f48ed803a4a6a475c01d273123a600e956e91cf007496f48e5803a4de2471c01d1249238600e93ce91bf00749e248dd803a459a46dc01d2649084600e821091af007495c48d5803a4a42469c01d2461186600e8618806300740184581803a1602468c4d11c01233e49181c51197290c24d48c58b1e1d52461c0c30ca23422460cef729e6399a45dc1a32a6522e6ac38302832708740c98196916f08746ba81f31ab922d634784e1251522ce0c588ec8a4713941f643c589020f121f9c52307e522c64f68c20915b1384ab248a585f253fa2d8c5b12b69227632d922e90c301f4a53481d8e7e5402055c01d045a048405547a386b2388a3bcc1a526bd1dce723959a86d70bcc1b54767877e522232ac34928d515e60db87a28ae71224a8c435383322922191c73928c9096638c82d08263163c2ff401b86a651bc0e081bf00364c34a30876702620c9c19195550ef104c612c946128de006c09889452aaa10ec4a44259803a5184a378767003607040df930d024215f40dd856b0af206f42b9824d0e8a184c191927f04060cb4aac825902da149c32a8ef70ee622c23bcc93d087624ea3b9c01b0e8a1d9ca3781c1037e4c340908941065a075c48f88bd12611d9e477946f00365184225843b11ee555447846558896110c4b4452781524912191c941089624ea12cc91f0896246a098c94d0896251207ac1050ee500a628e927c8037096409880f5003614ac49f401b826203d40148259003617f449d401b82620964a37801b038206ec709901d220a46bc0b48f8f05060aac48a42598052006c090820301ea22dc4524131838206fc18d813928dd006e07a8029003607040df83410696207427788d681eb00a400d81c1037e25441a98327067e250c27788de805300a400d88e911fa239c1958352805323f40e081bf063604e4468801b00520d0c474402d8caa1ed469b4029838206fc18d81390646006c47488f50262234200dc121038200b40de81bf00362274293802911fa075c397825909de0c7446886c30ef222b4471834901be03d479a4259913a00a447e872f0242149c0eb81c1037a239c36387790ece238c12c90688ef304840eb861d06b61de447c88b50d022d2c9da40298a4e15ac2bc8029049a184409081bb037a06fc0eb88b90242149c014856b0af2093430881d7037e06ec0de88b126fa088c77b45278242227430e856b0af200a41268611038206ec0de81bf11660c8c27788bb125e235449a88e50a4e0d2c39785f9210e40740f78860916722742b585790052093430888c3126a239445985f91181230e1a981c103761d9c17b82a6918306ec0de93a4913b15ac2bc8029049a1844090898b11ee22740eb89311176250419a8352917707040de81bf063a0c6c38c9406913b07040dd81bd037e22744a084ef11b60d2c45cd0591f9a0884843489d824206f40df8203066a416244dc3350406431a446c1d70b862232430c86118250556097815480530484116825302420d6c0e081bb037a06fc44d802911fa227445687310136069c1a988b911ca075c0818e651d0239fc13e830911c6239c3bc832309de23e447a88d109ba495a45cc01d0afa07042b58579037a15cc42b88f32a7e0ac447d82fb05950ac6082873105ea19fc9238cb30dd251fa014c35311361d2c09080290ece0ac445e88b103ae22ce49a8335125122c60dd81bd037e399410f8e7e913707040df88b3113a22c41a9834b066a) (ReplayFast.packedGroup 6 0x51862f28554a8531d1c35b87252851515e18a9234a8531d1c35b95872851511634d8111059e0a7442b543fa30e3b641ec91b2876b0ed41db8cfd8ac633f2a1ac54311ea151aa14c7191485508642b957717cd4f8e1b093e2a82b41140fe8e74a7c7044467f926698fb3f2c45b88d703c52bc6193834115e1312662f8c49066a31f2470cc4711c20c7a638c33f06960ccc6294c47a7c631c419a8c46a80f1d0c37c53e386820c9c62d48e197ee2bcc13381ab011623844c453d993360aaa9e8c339068a0d1c57f4f0d8c16183446a938c98d31a3c08946c999322f1463486c918a9251e2488946882f3be478684171dd13efe39a86ae91e7120c7df472b808223ca06cc0d924cd16061af85550e56160247bc8f707ba0f3c77453cfa97a02529e2c8e90d6d4e963a193a50aa9384e0448e1311d94efe04488eca777175c36e53ad948e0252924c01f24914eae0c283bca74b23bc1dd869311b5285656b8a15153112be257842d032d30863a48c20a73349bc2b19484a72f06141dd53959a2607829c6c6950aa94de617c86b8a6bf022c7ca5337a66e0fa299dc56f25c94cde1f784e129694c9634882f925a54c863a08a08a63f14cca28530f8c5208b409083630e8e23a42aa5309897652b2977c8d703cd4b8e2aa88d70d2a079a96fc2bf0aa94b5e2468cc6a573331c24892fe8b031b542c052b58a961a5c2c052af89d655d427152ad875616da639c44518e54aae0218dcc940b18a4116812106c61834704493b9276145c28d8a04a4a715b492952a9888627da94dc657252325f49724aab8bfa2aaa941d283091a123c8a75283a29212448b9527d89163de2503c491091e4742241c4870912120c8ee46958d321a542c04971940e25c2938cea3044239e2288c13f0a21495e253932293f34a644fc45e38bc615524fcc44d13f1494e2ba869ca49b159442051db8922123c8ed5249804e044a923c4ab022548d635986b50aa948c6646922f8aca49ba8e4c34b14d945b676592b5230112be02f84ae8c23175c308816d2075459e47788da989f2bec1998c4ea12f425c8b391b50d4e469a8b3c6a50d5246aa6f0cb291a1e0f646f04defa82a03b256fc34b15bd0f0e9558def1dd20f0c778515d8c2e1b2c2c05139a2ba44e476b515da2720f248c851579a0e44fa89cc3c707be3b3270cc8e90d710c961928e1922f5426e922957719b5425e8a0913d0d4644e24e7c9cf066a27727dcce8520fe41a479a8fb9211142562eb8ba10c2d422e1f484a907dd3a86750841d1d3141e67d8871925a5419e3688fb0a0ab01ec10a503f80f2023273fd05b1cfe3cbc833905520c200e481f43fb892219441fd4d498b36352281fc14f19a5257e2d9895ea07738243085035891a253a815ce9d1d42105c74c502183aa08744cd82c50bae160280ad4bd2645400e03c94669a0f341c8d94fd58d36044452388de9f7300e46694fb18e821be27cac1e711d6234c0cb4f7791d656ca779c58f083e4e3c4334ead8882275a744c189030205aa737c7190e1e1ae26f8cdf11cde0f7c8154df187a20f4c73c4af39d1237c45794e8986820cfc5844e8182ce05840cb4e658d8243cc2a0480b90160d0419f8b1e9017322c1a58af88aef15dc608400b88aa202c3fc8803001620fa723d079060938be2138e239af2203e40784549c3346441ec8ecc9c2b450414d8f6e9c1323a444b4e01808a02426fcd015084e404a6f8c34b18e137a6705928f1312525a6f1c293203d374e52380909b5b235c0f44d97819a00c26bec0bd0176065a3b3c76728ad35d69ca849a9ad704fc2874469804211a26b3c0d102251d9e3b384451701358e14d91aa9abf266c1374bed97da11045f6844f1811141e28388b28417174410549d3a982274a6adc45129753506369851097e31b3c0a34bed97e6110c5f64be18442400a0a0c141027a00c25eccb3f17c22fc45de86c917b112be25793aa9a6f02142064d319402525a68dd39d0cbd2416ae689051e3d0b9e26880e305ce1cfc19d948a859b098416645978b2e4f6268bc0ab0489345611c80869a27017402c81969a17062494e8ff10c5610da683c1fd1db133fe189819699f7164c99d4cdf850e36b2669c49110524b440154cc79bc6331c7d8848b1f29331e23984751f3d328e059929298ef020c0cb4c218d2250fa356c5c305ea1ab2609cc13170e2dfc2fb8b8a98273bcc64d85fd1971242e20584090bc6143a08ec11d023e046c78e411d9cd604747244185830a242a477c18511dd249e0c2892697830614ab94bb3830a4cda2ebc1850bad181e0c28606974306149df4b4f830a4ab25a5c1851c5d2c860c29396962306149414aa7830a37e254fc1852b7118c60c2863095030614a664a49830a328a523c1852951195e0c2865694870614aa74a09830a55e2500c18519bd1b060c286c093db06146e9499b830a4e324c5c185249126260c293ac91bb061446e497d830a4eea4a2c18524e1090e0c2824291af06149774897830a235a395c18522b91c560c292528d7f0614926455b830a225a2aac1850e55065e0c281968a93061448583b88a3b2c8428e44f58ab60ff2005c55f0aba0ff400583a08737157c33b4185953e1c540c28d1b1ad607ec27a41858a9206141cd84f50e2a155467f86bf1ac515562aa87150b1625f420883d1007e0e3c3f681fb128a))) (q (q (ReplayFast.packedGroup 6 0x336c0e194770e521c8405b884d03aa4fcca7e93791a2642c485d90c9044e107c77988c51a321ea43d28429215e1f0c3d693510f420a745e48bcb1e92429c38386631a85213605b824b049a00bc32394770e024b3c66d86371b12188c05e880f001638bc94681f520bd002e2d2926f0b064b3c1f48cdb038651dc005822328ee37e2005c0b7251a002ca4a8954901f4b3c1f48cdb28ee203c86c82232321203e0e6816d28ee1ca405b880f29fa344c858884d2189203e05b880f04462136946931d2335203e96780b720c6434c20f8e3f251a4372380c02f0c8e092ca3b884d016e18dc0178647049651dc7e9880f1b12188c0e3928d1c5e07ec380480f849600bc3239477100f49c473395468bab07d42ea47fd9fc6088c80845d583f63f1a200c4010442551a200c1ed1fd901360b68304805f3624126824b0c6e1c4438787170e861d1c01794a7009a10042ea9033259e073491883e9053a203c8c945d59de207ec8f44401809a3bc48f481fd22a90e0e86d821f23250136a5380b7009a0e0c63892cf1cf607ec7f7800d203a40e42ea8427100a01d46bc84130ffa3f9c40395d1080139ee9678d0698e3529c05b83e9169e39ec0e181cd24de1e8413a829d0b0608ae18e8c470456461c8d99105236e3e3c3d484910ca21f0c0fa8c709cf7341c0fd937d1fa235f4858901c9a0f41448768bad843e46ca5a7c3e900a6529c5a781cd24de158c2c185651a0e2eb48ab9398975b2eb40f18e2383ea41ea683d1df22ea51b4208928d23ed2d3e5a7905103fa40325a7c1fb03ee45d21c1c04d1d4a0e0c9678399a93a39ea1c1c04d294e0fa41c183991cf6073414e8ed9101f0c746234399a93a3a921c1cf111d8e2eb40fc8e7b039a4e641308c471a0d013605e80bb037e01ec9ed804d101e48c49ed94a707d24df47e8898915e653ba026cc8d0ada48c49ed8b4f26f900be3a387430e2e1c3c388824d049618dc1cc804d005e388c96781cd07d23f9480987a1053a0c74623917b232a3e0c87c871d02360c0c8c6838309d1404e9378563259e0fa40e690132932311c8bd9135083e31ea809cbad03c6454c0fa90729fcb3a6c1118ecc9c470134426c84d0442089485e484d9fca088c809402f8c6e092c1268d890e221c3c38b87430e8e01341cc80b7005e4b3c426400b86f63a74a4a85cf082a002a426c00d038e399c7118700805f18dc125824d1b121c4438787170e861d1c017804d073202dc1f4884d2062073493780430f420a742b2831d188e45b4717928d07f70dec85f90fb1f0a46741fd917ca10707d4841531d882a20128b6d185218a3e348da9103083e00e4669880502924d248cd50318c6e092c1268d890e1e1d0c3a387110e2e0e64026802f109a0fa47da8e672062551c8589011083e219c3f687f906064c249ef931d202d40c66be83211fa2311ca634fd1857a0c0a733c221044a07ec862484d87d20dec0e381cd0f420a7418e8c471d963a5c7298ed71db60fec75441c7838e399c1118e6c805f01341cc80b7109a3f4401792cf1c4600343804e23882a20142138e231fd91ac635f9470805f0e6402680b7109a3f441f4801b005e1ac46be9031216244de85791412266174420f880528d644dca44913aa06349bc2c181cd00a62eb468c939904c2311c0fe91848d6349bc2b1804300a6061c81886b1003e0224947832129d25342837c1f520dd1ac630c86b109d21d3a818d26f0b06073405b8bad1a324e640888261054251542748c4722d900be1cc83e900a602dc4268fb5005e35f481890b195e604e462350319ffe404468cc41f28d900be05b83e900a640c4858841f1de6219c0178fcb0fda017494787f91a3140c65d6811118f64c24274841f204d3f466fc82231cce4b3c1f494b49bf337e4738d2cf1cd937e605b8e6d1d2e3b2c937841f0aca20149468ece909b08840e381fb03ee42da0e3c22504423a5a026c399017a02ec64693db246215b4a42804d038e40c473881f51bd23f420e3c2251d9a07ec8c8404da7b601ec0df80bd017601340e3804528fe26249d641c7a4624f6c04380b707d20c14181947b15e637e2026d3db00f606fc05e80bb016e01340e3880f808a51fc4c48094838f089404381fb230a51948cd404d844a4f6c043807b037e02dc0e380451dae51fc6be813d1d9e00c420a8427009a203c42641c7844a021c0e38ecf271e3b2aa42cc8d0ada48c49ed8fcb169f078c5a7948487330efc66d8045259e3f4c1cc8c8c9fa73f4ca548221295952a674d83df21b13f4e7e9822129513f4e1e4951c9c5f10547174e739fa639caa5acc4727462bca8abc261188e455a4b6c1d31012158c4b643fb836e17441fd538f884e4e3aa56d03107be39c2a54c3c7079239e21ccc5650731529ea5391e907be3bc2a53c3c707923c4248cc0351231527610f8ed8a71f107c9c792c0a92b3a742138e9aa1cb53d48725099a1324242a48d5031dd120162138455100a503aa45c2f505de2bf26fcce6d202237e4779548980fa1404204547f91a60c0a3e9c4dd0fa538fe71f8427101d16c605e8d7d030a16c2a36c75518df0bd41778c6e9f8f3f1c1118fcca8d7163c24586e52a8542e685c821f227d49de832821f210d31c66a1927695ff075c61a42178bca085a578cc7115e22b8c19a8afea8d3358454a54678d361392a32c4271de5) (ReplayFast.packedGroup 6 0x2c126801b14d6062c38f8191043a4f9c9b488151b6a23840f68d0e9b6b37845a7c21f29b129ae00584f126d2002c688824d06060bfc12581e309e2190c5a792350d6602ec05e801b001629aca498db509c529ae05d80bd00161914321824d0036138c5358db58bb2185c044808b1c26186432c94b0969f002c322824d06060bfcac386b70e3202ec05e800b04964b5468881e309e209345a78d990e5625541908cdb188e53126ccc2ab1abb119426c4b4fa98a202c9d18c49088e311a535c2ab298a2bc4405826721e6181c01247a99b6a366410f8d5c89e3002c27893a9189916de18b80d504e513c62788b4f1c4a1ea41f6800b0496006c6db8a6b0c1a182c32286431c5e1c649ff85b6959b0c9c19f8acc9c5f006c2aa92b509c91ea612587a89c4b13c4704c24b1bf71ea41f44db78c1a182c3228e18969f002c278824b1a2229ae0f18fca8cb3017c698949713122d3a278c00b0c8a190c125824d00360c0c17f8a6b0c16183432c88e9278a508c4938ba11b6e490c1f1801509e136de1f480bd0176255415580af026a1c9a535c24d0606002c1258d111b6e177430b8599284629ac1f44db7849a0bfc181800b1a2250c432286431b6e166430b85d90bb6175c91a8bc30d1e0fb41de80150042029405e8dbb12aa33826dbc24d05fe0c0c0058d110c8a190c1f783e909c248d405e80bb12aa0aac6db8bc3077a00840c2949702722a7a6dbd431280601f433a939f1bf600646db480f8b4e203a702c36111a600c40cb80d505a11966306860b0c8a190c00d8e0911aa236c18185550cb20a9a6fdd0f112260aaa6fcc64505720aec13081970bae249c09f86dc9b6f50c400d85db28460aac6b384651b6e065c1af871f04e6143caab4db7827e34da68cc30304e60a92619c2df1865341e761916f03f64022638c3a71b112f2e39892d897930ec46c444f38b1213cc2e444f183c213c25d6c6bf01ed2d3e09d92c89637075c6e24935963624d257fc4bb07da4c22535d2c3046a007c1de4a39a11613924aac72b124306145a548c595fe2f12407c5891a460e2a312d1ff0c4a0b941758a6a8c4b189424d46978d2e16da402c6972559189617a82f11471051e1af81968017092c126800b1dba1c0405e82cf028e1a7c3a392510c8e1c6c3129477118a4b3c0e6926f101e09d40b686b90f420a7418e880512422bc494e8c49292242640fa9239082247da490c42b1db225540fa9086900b073413a92cf0eaa2d3c0a4929d02c22484111880518912486490895503ea3ee25a7c75504ea2bc4521c92112aa07d483f8f3520d236dc8444955a30a46d48818db71f19248676d8ecb1ca636dc75448c58016092c76e81470e8e191ca3b884da6fa1e940e381f5100d203e0c293370a9120167508e7f03ea370a3aac42b04465362394c7430c8e1c6c37c4717a4a2290a167c7170e52191a0a3c7010496002c76e824d059e0c0c1828147037649bc0218381288a158c02f947f077a17565ef94bc828f092c0058edd028e4df2200d2771fb5051e0a3824b00163b743aa85d508011e967e38221044a4162200c755028e092c0058edd080253c23aac147038d0b3e0a387010496002c76e8755037649bc0218563059e24843d29522859f4af416788e500be01f45e183bc870354341c047a58f4a2014837822303ea415a402d0b7044644f23d2ce9504463ada1ccc39907be0f4c8a5475584961ea40054707a15e3ffc110913e828f02f4380824b00163b7412693ed24621c1c3aa824b191a15b405d807b14164fb40df80bd0e02002c76e824d077a1e94402814706052016125800b24621ea676e8fca8f4b1864022908a8eab092c646870127da15b405d807b141648c405e800b1dba09341dc870780be051c1818fca8e031c44712442987a63bca1fdc015003e49b40e743999d720f4476243839bf6332a115c56d0779051e588802f859e4dbc168400b849a092c01786470e3651dc00594a7028e08ac81992cf039a0fa40b694b5232508aea3b8382828f002ca53802f0c8e092ca3b80bd0c461c6c6c4824d0c6e02dc0a381c3259e073493783e904ea05b42c1839907f610a43d0829d045510a639094cf169d0fee05b8ee9251a540c4028ef8873307340b694770e523a9487681f520ca53f468990b1218d051e00594a7005e191c1259477017a188c3948d890c6e02dc1fd8045251a051c1cc842903f640e44028413209a400c9be8d1329f90fee00594a7005e191c12586231b1218dc05b83e91f6a0fec029870103f616948168e051b061d543f687ef0ff21d449ef85c9092a131c34f84e9208d1c06a3b8d0688532eb482843fba8ee089e1cc81479fde3a940fd90ec801700bc323824b28ee02f431187290e361c846c4824d0c6e1c0496781cd19b60fa40b6880f0016089c2e882231d9a45ec8ca841f1b0651ac0fa87ed231e4204401928d27e653f48c59379003e008468983ff02c2404c276829d063a051a113d4770e523a6c0fa905d29fa344c85890bc801718dc125824d1b1200bc3238623017a1c0440781cd259e0fa466d94770e521c8405b800b044e088c21493f329fa4de4689928d1c5e014c9378583039a4b3c8be8d19226e1e8414e83fa8853088c717928d2105089e31b824b049a362401786470c461c0405e880f0016014c9378583039a05b413a92cf07d2)) (q (ReplayFast.packedGroup 6 0x4ac0a680dd2b662ae238bc2d3059e130c02a8747049a092c005839d1dba1c5c4aa8b6f14462fdc5bb81a51f6e3c147468b5103de0be49b18e748e2f03bc38b4a2b867a0cec564495585a6381c28a80550e8e0d9c00d824d0496389c35b857128521c64346868b0d2202a45e192c318fa0eec2ed8015003e1034970939d12aa505c22394e8927f11045b944c380160b3c25d84c28c47376c5b744c3ab0e290c26184db14590b3ea118e130e8e0b4c126824b001636a41678a2316562ddc5ba81a5020a188c1f18d8916e64ea4077940716fa513ca1d8b3d10620be43d68b1b16a1188e126800b16ee0fa41ce8cf5156e188c928881596e610ec5b8462384960fa476e800b049a4bdc0448b710a5210ec7478b7302d22f0caca8024859f36a4709874705a60d9c005824b1c0e145416783e31b124ea407786470dfe188c0228c8d1b7651646f08c5e859f0b4c9a187e71072384c703851503521cfc6d486b30e8e0d9c005824d07d2205416780ef24a21bfc47783bd1176029402f8a010356262409d8c5f127e14645d1481584963b7416993430fce20e4703851503521cfc3a38367049a002c3218815166222ea40ac2d326861f8c3ba8e070a2a006c05d92f70112022c5158caf06c2087440a8b5703da32ca657c1ab12aa0be470288d3030a262465782d092ab06ac17f895527b204d44e58ce09457289c2948a2a9b530fbc9d48e2699eb04140d2933f01c21c146fe4b318df61b3c49a4ac3820a053c56048bb8a2a2b0c4848abf260650ec56448af96622e645aa8dc48b8328a458d8a1e86d73b4c1ef91a686cf0dac12588af06d62024967824d001610ac5b785c1144a0bbc1b348af8b823b741f492cf10132024425c84b203607dc76b484b83f207f47364809a27a3ffc0fd8eb68b83547c269c4d31dae07c484244d383fa07cc74243818016134a1b5c809049a0c1413a830307020b4c0058367298a4b3c3d09445053a10ac56d8b8510962dbc512867f020a1ce40d1836906d622ecab187e3159e17040fa87c321123cd483486511a850e06404838107d24b3ca6288af17b309347e883e9259e0c0c1828d7d0e5653ea1c0c24b10123b74a62810d84963b741268303060a51145ec8381021a36a41de4381849a0c1414e824b1dba0c0ca228381279a1c041de801525c12f66126830304963b7400d8627273e09940848043297a00c2132cbc3049a0c0c1b0830500360e0413287190e0231f42ed859b0c2d290e51284c71709202634f82d310120d9ca62884b03990d9e126824b0016075476e8d8922722e045128b6f06ce2cb2425d4c514864b3c21548098e8e002c126824b10960bfc1b08cf501de494432386f91012531415e94fd002a2f646be900328261ea2404d2cf1012005499b4cf59096092c9b18e3f2989212e1df869f0036092c5218cf50ac615bc4258e3f9dba4ea41f44a4384ea531496787a1053a290a717c51518ad389634886b69c2712ec005958712190d9e0d18dc5252e0d9a704d00722d207ec7604df99bd2134c1cc8b7f171614bc62b4de99bd22dec1778a309bd30bc417a8a22973b2cd46e28b9c9bc310ec5cc4db583ee07ac7464cab99562ae2687c1d503c6235e10e88d698fb1d0c6c4916724a131be477939698af381c5b74bf780da288a5ecca27172e2dc43778b8e96973444323491f923e215a56dc00b124519bea2c9354815f248c5bb8b7b0cde288a005c0af25ee002a530cc6f14c20bc453c4acf9d9607d483f4a6ba0e207d475c492d8e863c340f148a7827e14323d4d0191daa07ec8d646c9a7a22b3c1a08ada8d2b23ac5a540af80164ea405744139ce6087c77b8e9c875f006c453816a83230ccc56740af815e0d8400586450c86092c126801b0322182c3068f0d0d2a1b044938ba127061b3c4708d91075e1b248cc94e90112022c4698d7d114e077c2098e8e875f064405783610016182c00d860d0d2a249c3678d91017602f43218ba104961b049c186451e1a09341f48edd075e53142788e8f082624b432cc327067e2b9a278c08901163812209c41d0826408c10f90ca832302bc1b0800b04960934688819109e24b5447086591f96002c125824d1dba4a3c6c4805d1a62525ca018161027604e48cc86c889e30644057800b0496093496a88e109e2531432cd0b117ee311c13088a089e302ec05e800b286234441b0864504960afc705928f1bd2249c2eb8d7d2386525a160c261063506460c88e08854b52f41de419184960fa476e83ef015e0934a6282a5060a002c1258edd298a02ec05e94311a2202bc1b086450c86006c16089270bae185c32c819105a2215c15583bd008252f44694191817602f41b0824d0036002c13081911bf10b061b082c105762d3c6be42a5817602f41258edd001634441b086450c86093400d86b3246a13842eb86170cb20ef45e194bd1b223814879819181162bc2057c00b09e24da4535800b032213c4322824b049a4b5405e88e1211e1ea47e58c7d03c24e5436886cf00421cac05782a504ee2f62535c00b09e24da412683030016064417f8645049629ac0ea8cf503c2087446b802100ba34c40578b4f8e560aaa535c00b04960644321860b00361834126830311d21b049c188e1032213c412694c529d2555462b94528323002c1258d1103c606447e548e188562d3c6f8419189e2) (q (ReplayFast.packedGroup 6 0x18a49f942cf9a264a3a158c089011600c2126c4151dbd092e1678a22831704ec0c541df821e4efa0c9c2ef05b2287a086cac706862ee2080c329184503fe1a18ab0815f1b44a0340a18d9e1552005c00b021a09340808b6f1446028400d862301fe2adc0c98b7d02961a646f480af070224fa0c9c1a50496002c126836718620d2419b8441106a2cf45af8b730eea36243768edd05922d4207fc24d001604040868b6f01fe555449f40ff849a002c0808a23034a04343118b6f17ee092c59580a106ce2df4398844116e636242618edd16f603fc1588b51257a2dda080c10d0142093400584c31bd204040ef8193289a0e063a18367003609343138bc924a2236c30686cb0d2616042a594e925fa171c6e541df849a0404a57810d09860e040058de901420d9c12583b509920dbc70387e30fbe21e43d681df0cde13ac6b041df821a002c12680a10496362476e8fcb259e37e2080c10d00160404aaa944c8203064c08684c30702002c1268de901420ed40ef81a306de1f8c3ba944d034606ac1b3824d0496002c0548d8907663b7495e8101024e2a8c03680dd1c5e0eba080c10102062624a418b5c8327043400581930142002c12684c31bd204341c084e922d2092c76e926489930b3c17793430fce20e450784c909e201b45c58c31157113262648a428987028426187472ae9130e08680a12629077e3c48e06821b0284126824b0016130c0868b7b14462cac26e81a503be2adc34c9545015e20c49d785c10f5a37145b946998a622dc2057c24d00162ddc51181a516f613741258b2b2a8a02bc41a8b73103e36241ce93fc83bf002c126810d0142130c0ef8a2c815f288c5bb8105034a2dec26e8de92a8a02bc41a88310eea1eb409381f51b89077e126800b14462dec1258b2b03be4ebc5b985c11b8a1ecc41c896516e117060ea81d7257a2d420efc24d0016288c0d28b7b1bd22ddc33f888e821b002c12684c31bd202841b385c103524d0c703810d0fc61dd40ef882f275e20544578849067614c434c8b40909322bc0a785310246040c5a9482f8142130c2e0810d03be002c1268de926861f8c3e187751c0e06a439f8367049620bc42488150d3222dc19d814f0f5e2d1245bcac715822ac4082867f13091a661b0874306ce002c00d816d0c8e3c3434c949b115e14c4a7248af957a10ec55d481580162052424c1a91092053c2988a2716ae048a424cac1155e4f2c559482f8142130c2e0810d03be1d0c005824d1bd2381c28a801b1b120e9c928860d11aa1bea0efc00b049a37a49a187df0f5a1f9c41c8e0703521cfc1b381df28b20e12337c66f105e2cdc5cf8b1b16b920be1a186e905ba2aca0efc367049a092c00588bb275e077ca218abe83bf19bc41788ae821b002c1268de90142092c7038515021a077c0e68fcb1dba0fa49d4872883bf1d0c04580890356028400d824d049605b409a864727d200c496a88b71f96344c9c8892d0e5615bc0ef8d18902b289c21d8a288f1328cc2978a268b83002c1268de9049612ec4918d61275e4d0c3ef87ad0cde13742e08a1a8cdf2cd45ad81d71739130e05087470496533c32393a907d23b740a6d2f71f95052e6db9078821b002c3378e0681430934005810d0986002c126810d144605345bd8303060a0b4c4768ab701422ddc34d811102962df40b6879d1029052e125800b049a2cac5118b7b06ce0d4c19b883116be1eb401781d51dba37144aa40a1834a1cdc125800b049a2cac1ad83610036041433f80a116fa1d0c0b686471e1a1a6463886c10aaa2dcc5af86c3025e2122050c105034a092c005824d16560d6c1b38353263e20d441e814b103e1e249fe80a1073a25566c48b7291db0934005810d144605344768b7712aa28b65be955510292556126800b16f619fc0d282d3111f223c5ba426594660cac510410d829a04341c0824d06060994182824b09d62f9c48f8edd053a224a086c14d04ca23b412683030d360d8418282d306ce002c086874302da1b042aa92fd12aa1b3c26e89351c0d0436126814d04ca23b4a57830302221a6c1b0830505a60d9c125800b076a0b3c1b787e7107228b40868bd9005e2afe55f92fd105f24ac4178ac8821b0534476824d0606044434d830506ce092c0058edd021a215c0178893053e128c1f18025157d28b625d891f04c2137497e48ed849a0c0c0888361003606ac05d808911da0eb45ec94b0941f2b041a18bae8a4703c40798030876b1ce43998bb884cb053456d82d30016381c291851509d2064c0a68adb04963b7444987a1076a189c13295bf00864f3a291c14d0a46053456d824b1dba0434272889292ab53245074893aa42224c84e81ed208913c69a187e30eea381c39f916b158632ca167ca330686283a0c5c18b116604e49dd414d859e0534126800b09872dbc2238b70829b0b3c005814d03273624a26414d85a6130c0a6868f059e1d1c0058a2d0952128c0c986272899064e7038367049a002c32384f1289a092c76e8bc30766176c0c944f19c0e145439f8955276201b48b592cd17a5064e5e180a90016006c12581ab2aaa3fc40c9945909e22d52516d58702992556a7490f319551c5e5c583431571053616784e309860b3c1698367049a092c00587171b1247945c08c5716de2cb45128b850a2a4d0c0d481050fc61f9c3ba8d930f5e) (ReplayFast.packedGroup 6 0x302435e91ff03a6002c35e806b07de0fb496782d51f9612c4ac988f1216a12cc08e42d592e2233c99a41d38d7a0b54611870903864ccc0e947098d7a0b546118e090d7a4ccc16ac1cd0d7a0b5424d8709148a170c0358a53146e28fc465904503ee3c1251fd537147d294e35e82d509361c2452285c322d2133c52047098d7a0b5424d91ff09ba302216ac6bd05aa1c248ff82eb15511c2616a81c50d7a38ec0e942d580d620dc38481c5282a1af438491ff05d60b54529862515b2091ca344ad9a3fe0bac229899e8e1301ac41b81c50e12170c8054709838a074c38486bd08962a1a0e9c74f03a6401a384c7090b862f2c38485c3038a402a2adc0bb0ab51c260e2806b15b2071497987090d7a03e42688bd5201a17ec6654bd5ab924bcc4998fcb0d124e446bb82768e1313743844bcba5e62f5256cc11d106f4b3c1f74709838a1c240e6811c8e1313440e286bd25e633cc1a38ffe86a717e40d287370a660d4c1a58ad9179620dc352870929a5313e03d8c31847a528a527cfe90446405a455cdb51155263e347890c91c7238c293496d8886293a259c21f101101ae35e806b1aea302424d84b30b8e18946ba8f05131e07dc0f8824712da38c2035c6bd186201ac6044c318d7a13325eacec502363dea525cbd505aa0ba452544b3a3fe29e41758a3a896349640bc84b1096616cc8dd425186ba0942614d41503ee07e47824c098e9e074c704406b984630248ff82eb185229e4035899e98533c2414882931cea4bcc72d4c23a3fe28c41758a1c981347fc0058625038a0bac53c8aa90b8a3c1482281f1048e25b64b6909c915722ac73a4a5594a217e452a4bf9814e1e125eacbd505be28ea5c6ce151ffd288e06882708a0b56b4a50809285cb0b945c6442fa3fe0bac51143858bc6102c282842f032d0d261c2834917c909461b1824f84a2093a23fc47f09052e6696d8434954b0cd45e549d7889a10ec4eb49d9a8823c824a1c94313b127f65cc844308a627f225ec4bd09a22a925fbc68f02da1d04aaf855497d3110c65e4a3f888628fa5f1c0e501c6284a5ecc24f26a60952128c00b04a12ac64ff8999098e2ac25e9cbd3052e09f488a4bd3a05e0a047fa49059e3624125e4c103268d2f0e9508ce897730a0c80d4baf9bce10d2017c2611a6a00ba5d1c43526452e762208b9a932f265c2298d20946f28dc24d4b99941a11146714b5b85ea0b7c5ad4aed807a4ce23d9c43b1735034606887b2911f2bb46279514900b201446a454d8a9a331c247888e946f0bd451b4b7b9712170c5c3414796f6051a207cd7f0aea103a283c5070a952e3659e82ef1439051e51e82ef17c5035606a80d1028e09b25c2c49b0b8e170c5f94a4399aa290a5c0c5e30819288e16a8a5285cb0ba41728a2294d329942218a6896f70ba41728a6281431d1405045e38bbe178a5bbc44f192d2a46a8d8dd908822a425bace0717c9118e27c846293e74a644f98445197d2dc6a9c94dc96bb2fe42218bfe938b49ac2298443138918c621d8c08848718c4705824296af4c8417f4b5594124bba5a6c34b067e2fa259bc7210a4e37724cbc99d0886265a51bc2e1146d2cd64ca845315092cc61b086910bad270e5ff845313852cb640d8614958f2b1c04347178e2e2dba595c7410df52c8e1b0938c9637354c54a4af9ab46379a575c16d1741246e248891a95bb30a45134adb85de28ba41dc4e524ce20ec6a84acd9b4e323a563d3890c09064e0c98b5105be288a561c44f17251ade38c870f0d6d15a62b48b928cc31c8438d866111c52b062399200957f27bc55ac45319912ace3a093c49563381c4ec4aaf8b8a171c59149a7963211144d34aa391c610da549c71b086d290e64e85c3193528ce5898443161528b658985c3162928ae96588d69453332c2e18cc88c1f15d4307428385060a5413e8f688507440c1418f8c8eb31624514420d841a1d641ff4a299a460e424b1c9b7088a2e6248dc28712c5246623e8918892714e424943318502246a0aac33102a923460d288d0930b068c4c24a1ba91a380a507ca0f15690ed69e883b4941f0ce45664a078912281a502c60b1409257601e8cd28e7316444ae42dd8e720b724a4c4911291276e0cf8c3093ab1d149cd492b8e6e24aa494c2fb125116de32e85b6936713e42b2840d004e159c23348d783aa235a203c593080d1e6e170879a89831304a0c4985897e558a06dc13d01b5237ea3c88de92ab10d476e493f98e62752496c9b3088a2e32479c2f513b523b614a82971efd23960868b7a9177107c208915a88ff11fc45d4849997611144f744839092120c70e48db9ea212448734849a3a2475c2478f96901b212440648bb890a23ca3c4d1d5084247423aec75d0f1122de14b82811ff122be56e8600911f11dc96b91ce90931074210914c905f0bc41778a928693322c1a48af8902b51e447244b7897612da406d171083e45223d9c0d5032d1e2653182d914991bb63a386b88d33099c18d4693a32e46a420c91808cdf340c7c49017050643fa311d1a7202e07ec76945c18dfe23d42a14581834a298a2a6d2ff25724c4c66344f1a76613c22a5c97d0c0d13c62a6852b0a5a2c5a26ac60d0e86236c46a854a89934ad42aa40ff969a03fc59e44c39ba22baa132c26514450ed651584d516f9011e023880c8703078c67e81e086cf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x63c1bb8a6d11e11a2e128868a8d73533c323468b801605f43a394cf2aea39bc35c868b012650e44c793a313262a7c02182a90122058c54d498fa556263a5c4cca9088a27aa50cc34114312d6ead18540882f04648158223082d2bfe0be8aefa99e562255ccab9066e2d82113c1c7044d2aa60d38faa93af17444eb4a9ba492291a098c13110e90e363f6838c94e34a0c7b8927d1efd29b69f69461108129ae31394bc94cf13ac00647898f12107420f920a871f49d41c741f1a14a07f40f8906293a302040cb498f931e37320bec14d02f90bae8ff8a3d05d62a1a4e7c9cf068227424eecd6719fd27464ee832713a129966248dc694bf0cd41a08c4a82fb05f43a5824f0e26002c7e5804328724aac68b417d801a05f42724a55a8ee191a0bed2bd00162f64128800b04920ddc391817d019603bc323947706423f2c93781cd2b22159ca0082a8949f0ccc6334a3786960cd4577442f885e28da098d275026129168b29162946300e401f8e6a8e0f291457f8706943f163c6a392c08ce719cc536833514ad0e0e1c184d1099e2a1a4f4d14b1d7207ec80049d78b224a240e5499f9536299c17a8c889323107c76548f393220bbc479499193220bc44cf4999905e29924c9c2a7284e0ab24c7c041055924fe4eb893e917722ec8a1914c854b05e40ee8111054a234a4c1c5c5176925c60b4809291ef034413743c38e9649420f9c1db049d01ae1d68062801b1af40f983c3001a01ac6f48971259e0fbc4c748dba7fa0e741f6406b83e60f0c006897100d64b3c47b898f1306264c782898d048e236a4c9c5c516f5263e7609169228e0f645bd48f783e623da4c1ca2f05ea2ed20f9c6bd03e50f0e35e83c28e9f4dc44ed43c38786002c006874f1bd23b044c688f7906e25c23a7c3c300160034124874f131a3b044b8806b259e236e76e8d4f144a0bd45c4474f906e25c41e1c00d03e6263c94543aba78e28ba170cb9505ea289a0f9c00d266507a65ad8a3105c2287a06cce212786091202ad5c92a22024a006c00d00aa4bdc4b8406b81b234ca02ac055001a0eac937874f0ac601ac06c81e903e60f0a3aac05f0c32359a0f9c1f303fa3a7c1118ed283e7438c11191a681b307cc06c8e8c875700344b843878c6622aa02ac6bd00a9096612c8f0507a23b8a12cc3df07a6474a0f9c1f303e23c1206cc1fd03e2427202ac387259e002c00d800d00aa01ac97b926f0086158c2b3874f04b21c243aa88db049e29844408d4f03b64acc34d925901b23f5446f84670362059c0b1807d286631ec1d5919891b7002c3a582490e4635549474755906e0e1a1d5c3ab0787483c0fe8f06875717f411193f1219e236c6794259870e20dc035800d24de1d3c12c92f7259e0eac3aa88f68757002c530874b24a20eac17a83c284b349bc2b280430016006c03d86090436256c12c888092e330a47044387801a0e1c4aa8e0914c2111c63d495580160b521f5c72301250eae653844513d10e1e1f5800b00362554127862912e219141f785991c020e1c1d5497187d601ac384800d12af255c8728225044243024abca4f208d25561248edd07d922ae059824487d70034455932e801b1af44b8800c8787264c2228a70801b1af40068a948757007c1f68bdf20290e1e1f683ab02f24084933400d84a21af41e1800b003601ac1f580451f9612c43848955177e133406593a9070e05740b18dff001a256c4048d131faa4d6ca1988811dde19cc1a0832726f601a44e848f1848a093a384c23914f2093c16693da8d5329ac8a546a7a71222c233cd569049d19ce1a0832714bd0f0e03583c313320ab21e1c3c30d7a19cc7e592bd259e260a339c6bd00d619e41e1801b0d7a23c40358809054e098433986a7152a2f9c2588d6100c2564c0f2865f047e0104a6d813f035a2512353d2f905de3bba339c6a70d521c221e1c3c313323f2a1f5c6bd0ce50f0e47886bd15522204035817918860ab415492cf07d629d461c84b127de0f0c53c8c5687874b3c0bc895714aa0f0a62bd2e702fa4b72621c6bd00d6310c33cd2cf054219e2621c1790d7a310c1f584cc988723c453c806b054e1af44408049152a5414258872327de1c3c9d14a79847236921e1d179078629e261cc4db09ba0b7c61c4c098aaa23bc34e49579a0a255c9704aad802a560a52ac5f914aa0b845564aa99552137416f8c4295532aa41708a5097ab56b41274bcb849e0954053824480df00e40374aff844608947ef4ad98b12163c8ba4a8b807200f47284a5394ee170c53c43fb950a17e454441e9a6161a2411c82cd07f607a2065d471270a032c0648d7d26d9291685c900c947f06b412a48f191e2266635e8971a59e19ca478c8f112ab0ab403548f18d7a3f2c4788559101208941118fdf0fd608e4ac9856d15fe078a478c06b0d7a3f2c15380cd0c2a09442668a9528e24ea425895c902ba0fac12a84ad1af9233e0688272919701ec04a4709a0a607dc7894679899a2a541f5926702f119ce1f784cc8ab345d476381fb2019074e33c85590ce504764aa932280d71af40358c2318121af4999806b83a61af4035811d181218941f783ed259e224c259c2491db9047608e81d30d7a01ac25983ed099e1c242228a95074a2a2a384c00b133112ce08e81d300161af44cf844d150d047635e91ff02390b564ad8092823b) (ReplayFast.packedGroup 6 0x310e0d5935e8c23002c3084c39837a3e525fec3bf213523e61bd88f88d570de435543af83560eba37ec07d0df9230e14388c2805b09f40164725898e33d22d8c7250b612ebe211946a8297006c0a544af8e4a12ba1e5c3cb08a64aa25c6cd230ace4baa571c3a91aa5269ea1e8dde824b0bd409249a5934e114c4d289a692270d14507832d15c5244619c832d068e314a478d41d243920de1ae81ad02d64d8c0c4813914462412135c0cd04d51a7613c914e851f499c272426b9bee320c13540d981b20a3c06c944707d2244427246598cb254ea255c473191e329c1e2428b8bba52049c140d981b220dc06c828b1c42090e2cc83ee81b30364121942b1266185400d84ab0b364b3c9e188d507d209541ae874505ee23c437d44ab84860aac06c942b1266185414593e704aa1d1417b825306e208f411d8b471a321a742558cfe8517090c15580d904aa0bdc4f9835d285624cc1298371181202cc068891305152d1e4b98554967b2ebc1c345698ad2113422589b891e31bd437988f117412cee30c84e481b3090c15682a90b364b8400c82551c424f0ca15861500360d743a28c5725ce2a7c0c080d904a523de4e8924921e1090e47b824301f12ce65e889d903f653e2560c65f08c2119c42b823f12f923de30a893326c6270c482828913e60c0418282b905761d1447b40d9a042036247bc35d04a60dc431980b319151e162ee93830f0a23dca404191941e2f5c0c88b3c93a330e44e890f091db2ff45604243848622ae020943901f5090ea1c93631266185412a825304a257243a293a906024c6c23388ab120a090c2a688ec848757241808745035a058437988ed09b2139442b869b048523b64e3844d17f5231e50e8b43118e26a2455c7452b9209c415c85d70da2275460c8e8089af2cec5a28b4116862d1c26b8b38851b11e4a6a428ba78243c431988ab003e079a144c8ed05120a2c6f18f1e85170a341458f2c91db2e34476900f05323c72148c71118850a3ea2383ee85130a3c14482911f2135d627892ec97e32fc477f4cfd9d923ae423c8ebe997f0344135449999fa1264a318f2498b7170c65f43db98b653121b5c3db06d53386952932304890f7600c804919c10f6e1ed83dd1dad358e7c59019053646c22ebc3610576175a699d3a3290d33f67c48d63202d27264e48cfd17e534b621a8edd1a6534866968d209acb3ecc906847d23f9348e9f2813b1a4535866b2856f1ad92836225844d1419354e05684369393113c22889c88a270d7c135413f827e144a654cca907a20f4c7894d479f02046c7654d418cfe32fa488c3a513e509b6488826c9a43348422592208d2b03cc34a451f8a3e132269bc8a322f52e8e5d183e8951f2a3c8e04d3588ca32241554ca582be2ab25b8cca516e134ce2198431016253f2691d2eb27ca15bc6a049f989464c8a4f9c9f913e50f3e4a080fb11a603341684259879e0962681c2b90576322e18b88b3032d316e6818c8b0502316c7e481f51ff532a677583df23c1240665c844319510ec61d88be68cd327f433489fa815b02b44804d219a5a346e9118c9a999f10dc05690f097d32fa46674d1981a22a7a4d2c44313491a5e1d886969a0753146458c5e99fb114c4e043cf87ba0f3c1ed8ee699e70d8411f82bd02bf05940af819699ab0bec2754cd39b7e4eaa663cef71d3132fe39a8dd51f7d32f61558b9f09b132be0bc81e5164532ae80890f7050a4622641c65d27450c5e0cb83171445303e46982d08a4b2b545fd8525181d201636794488a3f1c6c40244d78a3e135a515ca2b251d11ce2398c82991709f414b8eb503f644ba239c4731915329e0fd8bf098e33a3c5f883c503f631c2647ceff190607ec63e4c898cae4baa1e2d20719110e8e1d183c4991740948174c89a39611d48f04c83a09e40f48144c7da42e476423c920297e3544c77084751dd5146e60a851b181d2b06607851917f50e8e1d18ac109162fc2560c3a31582475a60dc5170a56306a5fec5290a2e2ff263bd259152911b69ce865f18ed0f1687483c523ba11b49024c77863a0c6c32d92f084b7096c7c54c738276143244fc89f060522de3688bc08a0f3b740f1939527e616cc0c381890a0e12e20c6c8b7031931c6239902518bd319e06b952c98bf39f482981f51fb911ce24584732081316e73e82811cd13126794829920a522de45b904f04fa44aa623cc4718920a047fb4c49a24a09f48244c47a35643fc142901698871c643908725099130e62ed8d3681ab03541374c29a71205e41c34c09870e05e47f54bf188ea471a5cfcd1b27dd270e5cf89c28ae315c46af8904973f112c7194a1785e2285a4cccb9f16e60cac5b2482f905e320c17a8998871f058c6e9421d871e180a0eac1e311ae1b440ea821d03c607849ca88d7003e00845f841f783ee07f48254bdf86660d2c62d4bd1aa524c447d684791f352dbe71a91eb237e0f348f049738bca0c544b98a9e96c30064013944b039d144e369851295ff107c20a917c8cb31964a718af495e74fbc36d865e953700f401c8e528a9306140cb8549015a00c22abce0d0aad28662968e0680ff01fc63b498f931e2864508498f867e4722478c4a718111c5e5e8820318c91a2e6238b6f16c20cac5c542cb95e61c5a0becfcb02fa4d8c57f417d8d1605f416587470d2245440bf8261299e)) (q (ReplayFast.packedGroup 6 0x517a555c7091125290676d918907b246d22f2c73715550ca6194888e8433179410c45ad8b5a29045bf4aaf920a18c2555c73b176922de3a08129116e3ec2309c6130bb6238a52dc44f16251b5621588e1098515d665f80d502721b542ba8320941701ec5054a4f867e3202520c44b170d08ae1d6822a946f1b94658410d821a324c1a58afc8b5b111c56140978b5a025a507c05f022527fe6ce91b88d93009c1338e1681070ae4041819687f7002c555800b07f50cbe7d78b788653110c194832f15d20c9c57b432f86660cfc625422b8c3252c2052c0a5015208ac6b74191941e1b24197819093ab1394a5b84ea8757002c1d549cd894a4a424e3d3f516f911a623483bc930730745ad48ef8a363a3a459c43b19b9103647783ba81b7099c06d4085810a10344594943955e2c1c2e18b04924310846664913973230a2485c52d0a562b222bacc8d20aa15d406a4899913222ca476c0ff120a23b2484c1bd00c200c2476d30d0321231e6c08cf48a1345242bd8f7883ef07dc683440d8a121032194cb73157a0ca45b2489f84824b7a041c083062638f45114837960a112c58043b59bae0ed48f0858d23bd0ed62c2858723c503fe1da80fe9017202c75883d11d55202e1ef83d3222109b68ef83df1dd103fe13680fe900b20145ef8b09066a2b92402cab9171509ee13d89148f672dec2e3898285070a0c6d58bb8865f2d7c1978ab68e3f4acc122838729551b2e2c992688d93244c0c841eb83d6489a086c10d06820cfc593463196ba112c318402da1c24694890920b208647f42e8802c8baf166471045b78bfa08a22a8d53d08961eca0f5d04b03d6428218ac18d083a0c5228fd0f30576568a289ca37149e2c9a286c221217509361268ee889ff3c542118f0e879f108c20c8fa2871f024c0b38dd2862f16241c5431597a632aa136cb4d0d9109ae2898d5e82cb024c020838e81e7242c28640b5816a05943a080f327aa0fbc1f484e10d6609ac9b182550c1a249c32190950da21b3c4649449298a31c45b3426b816a059407982fb04d603e4481894107d205e49b1957b13aa3a3c5fa83db11d909ae05a83ef0d6613841f4816501e64f549b1826b167211944828805246a249c1298633138909ae17d81790d661d049ea936304d6094c2bb83cb0c660e1c4828973246909ae00d860d124e190c46a86d1074e2f04482826c83171384ac2416581e6062c0b280b507de1acc27083e905fe006c1358041079d09aeac0811c831703cc0b280b507de1ad435984e109760fa417f93d526c6095412789270c86062c17f93d504d65314747831518e2195c23292e502120b4218acb6721e633b2135d3d5023a4a8c482826b0956195c281846084d7303452089c71a3e2f920c5c2d30a2a227459c8ab105a62dd448282b7298a2d9c18a84451c0e0e1c63f4165816a0fbc35a80f327aa13841f4936305f605e40b280f9128255ec0c5860f25d648ac63883db0aed062ea6282490c8608d4644826b18e20f6c18b416587d202d417d817907de03cc9ea86b309c24d8c1b88165031509b66028445138d062e7478c7d286220dc27841658c2a0fa40bc8249124e22740b292c326c65314a18854109fe09b41ed818a82cb344466940f3816a0bf412a80b505fa0fa41f784e10d6a059428f92f705f205e41ce84bb05a6006c30685511656543c38f86d111aa32241d394c518e224fc4b180f3064e30945e48a5a8aa302d417c83ef0d66094432189270d821b2c155943904e5147e05a82fd04aa02d417e83ef07d212ec27086b505f205e40b292f70c86094491a824f073a1acc1698e8f0a3e037464494c509561544614843525b6242459e455192c6250c1a080f3153a01a42a8916a8a3f05e4321824f04a20aac69a94c5168e16dc2558c29048a258c0c08cd91015059617e81650de60954305860d261e093a0b2c2f90d6a1acc17e825525ee190c12782510a3e34446df8547254a0594490451f84a20aac5a38c291a22338205ac0d9016a006c2eb86430c161834148874304a2249c1f488c90a3d132612884c88dbb00945a143179686271c60a8335088a2f6c60292c309dd03ce4e689ff27024d0a05ac3e901e60c143a5809304923b7432181ad06ba0c042eb869b074a422c1d688570aaa266c18b80770169175e27283ee831700944638bfb0826104466340f387de0fa400d818b06060d8469885d7053e03cc44f82bd1dba018447388eb02c6065a2ebcbb31a62062c1f783e909ca0e9425183030d3650c41b092f728060aac63982610c8a249c2eb86dc9a632a945d9818b06060fbc69884f109ca51147474d3186c20afca7d859b0c2e17644934bb383160b4c28a83ef09760fa427283a51c0e24fa552d41d28e111aea7c846b17a11b1e3638aa483171d2c1ae83ef07d250c41b886430492024c27283a521160eb4253818b1765331e7e7821f198d348e00a802115c5346623b914499ff18a4a7e4cf587c610ca4fbc43b089a27da676cca7126d31f663e8bfb0a56300a63ec5290a5e305260dce531f1a07ec78f43c5878a31f20fbc1f71e1607e473b451b9836146a653c5190a5e33b2647cd31125d00b610f802c88ff12ec23f4b71aa722dc2645c00b0c250cc61118330930b0bcc4c2491192223742641c0b1274d1a5e317869681430d740504c538e6648b20e0c1c11b2d) (ReplayFast.packedGroup 6 0xd8e23a8e5885ab3c9c16a8f2d08ee410216ac475091e3c8a0c4c52716e1032e710859b0c2a032c96a956b048e003416a830503122f0216ace210b36032c00686152ad61b4496a8247017a166412c824327ce1d045968b5d0d1e06249748c6f053e35749c48c7883130c4c5a740cba5aa091c0c480cb047a08e496d85270652385c00b92e1298909be2218c2c81974b5406586d10472091c11e836325ee09bc16a8d7d062605345a7830485ab4b5411c824705aa4ea451c42d589d20534167c111060509be91a814c8197062496a956b0196183c6a48239048e08f41b18fcb298a09bc07f40cba5aa0d8c0c480ca84df0aac3648261157106fe251846883134b5430a93e7031206fc379823d17424c84a334189831206fe053861527ce06ac0df956b00f6022c36889071312186459585d709d1062630a8e210b3624cc12380a727ce55ac0458e8120064ba46de86c9184a05b455c40b1828e31ec992875c814702c40518d1a8163028c45889530162327c313835d012624bca5e8091035a4edc0208d9113a256749d286f31d1102c605188b10dbe50c468880b125ee024ca1c892f2ad24fac13781e704924b0c5f584ef1b825312058c0a305aa028c45886270dbe09244ef8445031202c421b92451dba176c30b859b059d02c605188b113be111436f8d11031202c4adb92f7059f34ec44941898c4e0dc41248bc5258634445bf80a306ba0b3c05895b7031227442188403273a185c62a859b040623020c4c18f031209249618b7f01460d744a9842d272e129c2518927180a16642cd88c1298a104c6e98165043e503c0198b3918be3f3c40187ed00550b3e6888437248a363c2ed81971fe2024a051c1af00160d745bf8615126650aca8882470f361ec45f582cf046a028c3c242cf859e0d141968b01272231523d8c00b1936091c5e2861d2a220b4c537892505ee32745218c35118a078c34081031fb2421410f87b08f37002c30a8247178a0d74a888745285629bc64d89530386166c9b192e11c1e235449282f7002a36b464e8a43186a231439a879b1d22046c79f42cfa5ee0d74a1586151a3606bca888247298a0b3c0f1872b05ee0adc4828bea91c7166463488e29203113c5ce4441920211042278ce292172aec485853317512cee2cc8bba87970f2c29589fc961315cc6b24aa5883e2c9a4dec091297a27ca38fcfc31cc607ec0fa8f2d1e861c7c7e285851cc64b3c55e8f9f1eb200e42e8841f1f22088c593471f9cc63f0c0fd92f71e5913d631389ec89ab006c26a442790061fe4029842709ea0e8202dd2b3070e016c38f48e7837250b2163caa5039a0a8c163800c8d3b273c4de42c7839a0a8c163869d12b6094a34ec2c7049d19ce2b1928e858f05740e682a300820b1c00d816304a203c40188d1302fa2c24339427984f21a748b9427984f2457c23c914884f309e423a91448ce7006c0e6825102ba058c02082c711ce2cec0cb42658ce60992163c07b003607340b1825102ba239c0cb82a105462df4122926f0ac646ec93382c719120954ab484e499131bb42724b7d80f6006c0e688e701e20a8c020824116f931fe0b486fe98fb4414372910097af4ea405a4b7d92221c8c4ad871316f9244612a824f0c520912261c14f091a0e4e01e80ed25a20e4a19ac0e9264e4f5a0c1c91103061b7c261833506822f5a4dac92d089a10ec4da4c71a39a478c23e8f9c8baf02ec05e88dd0016175c1f4872b03092eb62c986768c27002c309404d809a2f2a0a0c01b01a209c45ad8141270d1a5634a8bac96b7266c5ad4c698bb624c2628c5d1250250da52ec63d2015295e144849a85e30bc417782f518a10bc652e82f114ad2ade566844b18f529a60058a6891af1c6438888d7156d0aee38882bb04d5312e3a085c0984b0ab4153804102d2536a4f1c9e3192e10fc6504c1593c6113464b4c0d999e4f02602c5d922b92fd614e81cc91e3124467d455b84ea24142ad88f0967f44bc59f8ffd03f63ad25f2c69125a52f8617d824e967f2cfc87a912f03fa3ad25efc4a302392cfe97b8b3f03992f4e08d848707ae254259fceb505463db401a9107226249bc89792cf0b0644541ec863d083e4b040fa87f120da49cc55e90ad044650da1eacb3f1e263bac1ea8f08967f2cfc5e4c3d707b2484259fd1e107c2475a4d4cb3f08a226a2303cb81004e181a5e0c30528220c0a50fc41f143d2ee622889ee976742cc5f09154883750e413843cf9f4e0f3c7cc841b1f252e667b084191eb92df668b825296f727340cb41df8036077a5b9cb731692112c5a04b73801626a42268b4096cb3acc75486e71d6907ae9138fd703d51e163c2808305152d7e1ae80410e292d761828e2505fd2d6e68180d4969b2fac22689c0964f18f41e8821c930f0dfc4c34b11941231a22a5c1690d6113ee27d854a961355a412a4ac58ca2030c6f742d782060b5c468436f85de0dba55dcabb1343112c2268ac500162682583ce0718d92bf626e81a51dda048a57bd3dd24b20c0425a80fa913305a406545e1808206bc1ae8b2086332c4418c88990bc23682574c5d1041d16060d4858095cb16e433849d1886210dc0c789d09593199ca3a943a95870a1c6d84abd84721c249d049b18952283a34bcb8708a626c226ac69709a92ae6181945704e52ade15f81e28337066c0a94ab183ea))) (q (q (ReplayFast.packedGroup 6 0x3ef410581f51c163d02063c587018d082e8018d7d071d031e374848b0329015e926926e800b4b3c02b804305461c7c06386e7000a163414e827504160d445cc81b90ca20ff403d92ab24de02540058565029221041838c1d069e23fc5db87d50bd616ea1fec6510dce163413a841f1f263d2c91f8309001e15e4427886d15ca3252105c3fd00ae0a8c38f80c70dce00142c6829d04ea15b410583ff08f212121ffcf451e9a0ffc7a5456d80860a749379003172e1594974884087ff0de432881b90dce16342e78c271856215442e83fe890b0a8c38f80050b1a0a747b08f691eba173c59380391c9d11e6373858d0ba220ac427800fa4821edc007420b9ed23e947aa830904150ffe2de8670801f194400743fd80ae0a8c0638005259e17a437f871f0dce0f3c5cb405780ae0f0603e8043054649bc04880950aca3fc4ad9405780ae48bc9fd41bf80864d2202bc29d043601f433a831d00ae010c151871f018e1b9c00281bf061249bc04a8b6d0aca14fc93d41bfa59e1c7c7a58f4f083e11e45c7405785460a74002871f018e1b9c10d8f45259e3d7403e80430e3e16340dd841f1056213c3fc81bf104a122c2428f671eca4fec27c95950ada177c94f8f5f1aa610949c483c10042015c9478f30837f4b3c7ae841f171d031e00282a30e3e0a740638f851f1a06fc7c0859d26810c5e2c688af0ced086e2f38af9108106fe54d81bf0b96174493d8f492b4621020dfc58d1549031e151871f000a173c2c692cf1f023e3454d8419164d001615180051f1a0a8c00281bf1ca62af40fa8f34800b06fc15192cf157a001479b8f9b03ea3952002c1bf157a0a8c38f829d000a19440634005837e2af4151829d000a031e7988f6903ea393a002c1bf05461c7c373858d053a09d40638039122a00140ca8abd04a24b3c38f81bb2462010c937807b047615942b381f510823cf4ad18f391e764bc423088e70c3235f430441958cee4cac429400585461c7c13a80c7007224540df8abd259e1b9c2c6829d05a649bc79f8fbb0aca159c42083072b4600142d58fa1032a19dc43688730f6e1fd472192fb1f5a4fec7d2419597a255f46a2400590820c1c03d871f0b1a00145e893fb032a173c7d240c7818e0a8c72f400583720de42c6867710da21cc41f85a10fea17cc0028874818f0de40df8abd259e0a8c38f86e70b1a0a7413a926f00f615942b3821b060e568c72585a7018e06542e785f31cae4fec72e83d109161ec49958316832b0de40ca8d08818f1c7ca7c8e590cee031c2d0886c837f0a8c38f858d053a09d4967926f0ec2158c2b285670ec606dc11185d11f023d6c1bc86511ca62a6c48a8f8b037e214c3f687f3107e21742c685bd27ad06fe7c083d906f217440db871f0b1a38b423c8f8727f63e1403a84191c361fb4401883f07fe0ff42d284ed084a06fc7c147b18b1a122c37286768ec70a8c72682a30e3e0a747a2865103723d2437392cf1e9649bc2b18761008609d401c89151ea61d8c1bc858d0bf617b46c187ed0fe620fc42e8ae48ec700e41ec8d2f03ea3cbc70586991d024d247a685cf143d1d867c682231ea918d676582231d3115fe7308eb31e2a2574774450d899a224a201c04301290d763fe82250a19078e0058b7081ab4bdc05d8247035e002ca15835d05ee078c00589332752100c06a435d801606bc1b980bb06ba091c31a8b5b25ee002c2bf86308bc31ec449b41778f5a1f040bb457f8bc22412207cc37059a316211bc08902ba234c6be40198206075c04d806911121d8c3b087c30f5a0ad43858236802f26cc92180170032103a2a8c551001626d2040c081015a102a02ec05d00610d4620a8350887b0a6406186510afd0d466e1937f1b8610848f8889923f216344628fa5116605248cd82990dce01149679037007608940e587930f221f5c9398351069e0d9418388dd23da0f8c21e8a0d0c6e32546e685d121b9239e0b389cd1d0110f600594b3133210f45db48dd913212245d448c582d2151a459c42123e2151c44cc4151b86226445985270016466c9679037044a1542459c5e9025122666e185e902520114aa989bc86ff0dfc473462b84a222621b7c1a306dd059612881648b6f0d2c2db4023804618aa3d8c529194d175e38785d68f37094446e450b8a56142a15dc72105751a6602c95b6827b04f434c40cb8016032a2b8c2750ae10e163908384854b06f41524785837a310a1afc35f13b90f7625d8b1a86c30d84560404b80960f72392c1bd195d08762c7821c86a713741a946c983564efa315c01515c5175e38d89728497263c125454b889a112c4e0800b17e5142e0d284d11f55135e22588b288d3112c21d8b188807002c30a94032866525ca158b7107de0fa41de84a70946142c9bb8c4d15d618c4511855a81ab364406a8251001624cca1580bd0176032c46094c5043e104c7e7841108062dc41f783e9037e002ca84842d93b2152c239440381aa002c0658d91298a104c460821f1f9e104447082511266185405e80bb003610941c38433248a503c127862b2a1e339c40180a31132160c3f683a529c227641c540d5a752002c4998615017a02ec7e582d3019616b42a883ef07d20e1c1d284bb073a093c27282fd05f6035498683db1686287426b8b41168a1c9448189a0878f0f1c8a983c91d890f1e1e383df1d75) (ReplayFast.packedGroup 6 0xa74151809d259e15fa04ec149018d01ce96780731db6163400083bf000a09d41698ecb013a23c2039c275000a0efc06080010ca21b9c1f2807302924b3c18843e5807a12440154311818e3a6431a843d037e3b7a039c0c10dce01cc1df8001000a09d44ae92cf165203d40938e990c6a097e184882a824f010c14e926f2556015c063856520060c7c0b3922917f21c6c27d40f58dce163400092f7000a0a7413a8ee5091e0cc474c821b0be50306039800500020a7424292cf077e3bac2c780c10292031c753841f1b3e1fb43f8924124e64e4c09340eba0064d2418d8efb08322d8a063c04311950306775858f0086349c1df80c304ea2bb424684871e1e3c2420f8d9f0fda1edc12f86490182088c8018ea720aa082c11d817f139903061df8d9f0fee1f6c13a8b63069e568c4134073877e0a7415183e5018e12ec23183111e023494002800101860a7413a82d3090a097c3df87f7102e116c0398ea724de086c2ce8efb1a7e3baa039c0c304be1ee43cf87bd0eda088c2e887b515d203ac07680c100e6066407a448580020c1c18480571d4d0c46151831108c74b3ca7c43118dce163414e83e5077e00040028275066219dc43688730f6e1fd456188f1060e015c9678e98818f000400280c71e123bf423e8d95066221b474f81318f6e1d82063c3bf259e031a093c1bf1df5031e14e83e5000a000406192f7054609d41da94f9018e1b9c775803d07222bb43f683371b65031e15194f9053a0f940028001018609d40638eeb1e0200f41c88aed0fda1fc43db881124e6097c6948309066613b47538c271bce3bea063c2a329f20a741f28001000a09d41988677112a21cc18387f511e2015c74c40bf89f2379a037caed029250d435a84e480030a7459f92f7000a09d416980010dfe01bc05f92cf167e443c87b848f0dd2248205fc58d0262031c89380bf2205031e248803d0b1a0e443f9885d018e31f418840c7892200f42c683910fe621743b140bf8846049a037d12d220a3acc8948587006a0f7c374814f0b7e44749679113083a02fc64f4001853a4bdc000806f259e444a037c001053a2cfc002858d00de4b3c594911121ee18f437380c707d2118c88484150b9e17fc42a804324de217410585671b2a05fc0c784a92522442a231d2cf21ee086c85482230ba2325442a885d1b2a442c069c07d2b29031e14e8b3f00024b3c87b86e7222218f440592f7018e1054884821b00fa010c93790a90aca088c93d80950a7e2e2a063cc9f0e52326a037c001018e01bc1df8d4b04b1031e14e92cf221901be14e800100de4b3c87b406f853a000403792cf1d5501be14e8b3f0dce001400092f7259e2cfc88883ef0c7a1a8c3fe81291ab2554c40d8cb680030a7459f92f7000a09d40698131018e000459f849108c5000609888f10fe621743fb875f0ede124401e912d1d66448c351811b24c600042ae806f08a61d62063c005053a2cfc09880d309224bdc6eb803d04ea031c062864f15da00ac2428149220a0d2c0df911908222dfa242cb3f0c9e03142488dd7007a2bb401581490dce440c20f863d1936002c04940c781a60a7459f800509224bdc242912d1d6644740988853192e1fb420887f92232031c9378567283d12160988463883e325a098c3891015034e14e8b3f000a124497b8dd7007a09d41df88f10fda1fdc3f988110ede217409880d2862318f41cd4131818a53547b1854524b9034e002829d167e0efc47887ed0ff20e241f483ef25ee034c8968eb3223a031c06d811d03ea41aa06dc463004e5652069c005053a2cfc1df838907de0fa424892f70546034c8818ea921fa107c31e84a303ea332483489f92b161392069c8f10fe249cc3f9885d092200f413a86e7265a1a7c20f82750dce2eb4324855f0af204c4111863701a618f488d40d3894628a497290ab01a6036c5b041278dce4cb401e84911b3e1fcc42e8bad0abe04c439a864b0c9a053c4a884dd0c7a18ec6d78846813b1fcc42e87f70ede1fb43f784910ca22eb437093d70e5a1edc66f86810e3a040c4ae8199158604bc242837904623b5ca02809d024e0c443b886cb188908c64ae871d03321edc561812f19be194406181b9092200f41bc8891013a0c442e8883f009e16ec2d187a2809f013c039874c813b1a041ac8103018606e401e83790f9e1f443e687c310f205ec42d8d4326ca02742d186390b9a08c431040c7892a128c9ef9116817f12441df894f017e1ba4063853d09da1924233482b9a022b0a412c1f521451ff61f0811b14f50cd62c384891a8e0cd23d8c223061201d4574478d83ea42223b1c63d0dce0e6e1cd8a1e890b1244242420781865022009c63d03720dec02985a5157a42ec2e88c510f1a342410380128ec32b0c18380568d97168c9e945f3837225245628651001200d433b8ee91dbe3b9c42e83310b9e3a642b085a7157a3a1a2f5c179049e244461494a48bbf3b4c78486e71e0d16ee54b887f26c916ae2c68593230d15ce5848573091e11dc90045a18906281c23f848d241915e6373858d129915b6198843d238912162c980c30ca234e223cd10d23ae470421e90ce866b1a8c19a43fd87fe12241fe91d487ff435c11191e287fb088c867402b8d9600aa002c00505461c7c14e827525ee3dac7c78d4d1f8239843288043259e3e749378563018e)) (q (ReplayFast.packedGroup 6 0x2fc97b804f00e64b3c8f180050002030c03791fb082200f41e98275129e11ec90480431c8a2b9c93785670416063c4734073a5ee02fc009803d000a000406182752432053c03983d3083a40d2037c07d00864bdc05f8e45009e001400080c304ea06ec967926f0782478c1da8ca90aca082c6bf8619241211ec03740bfa59e036c0278013007a001400080c325ee0a7413a8043255649bc1da8ca90ace0944048809300ee052427780eb21ae02fc57690eb08f6239c86f40eb84460c244d680691441036e967803d01b6010c0758b2923c249bc05e856303ea424c7058061275a4c1c6be40eb8086036c97b83b50026001400080c3054609d40dd80bf01d6052404481ab24de158c07a8161017609446be8ca91316382c2358aec81eb06ac0448043007a485c09a8909104903ae06d804f008649bc05e856304a21c9ca4b93ad269212a450783bd05ee387c29340db96de4bdc00583e9182604a4acd81e2817f108c261404f809e02fc96791d6817f013c01e80bf077e0f846a591e0817f4b3c1f7804f000a00f408d80bf00264bdc14e8a2507fe031c9558057183a0fea05fc04f25ee01ce96791e2809f001401e800101864bdc15182750712013c9098e1102360f5c1da92f4809f00f45e482d305460014000803d00260e2413a804f090e35142d0807323de386c3f692410f62439c55e81f5213d01ce1c484d9017e439c236830907120fbc20f8c54809f163c01a80c315da4bd41c8814902361fb49208043018e439c3d8934923dd004e01e80050002030c97b82a304ea004c8db92cf2312163c520804f235638b44bb404fa59e004c97b91b72312107c00991b5259e462401e8d830fda1fe49378565009e46546bc8425251a35c48ce404f802600f48da878d002600f49679189236a49bc2b180431b061fb43db8deb000209d40bc8e0b055e082c12e83c117be468a009d2cf25ee004c6f280010ca2001401e8035018606e413a91870b560de424891b3287e0654429895d0e3a52fc39687ed0292045c08a86a10f6e031c5618653218e04bc445804f0a764a9c2e985a30d55004e9678013029216340008651000a0a8c06d848f092211f4716825b01d645fc2e89185000a00f401a8001018606e42158073023a03d206dc013029216340008651007a001413a8157077e08c48c2804301b64d2407ac0f50ba2010c5948005007a00d400080c3037245f4098907f0b6a382c04980bd2759055e0008005007a09d40ab8231885600aa0abc275000a000401e80130292055c2c68651230a03d402193490ba2001401e80350002030c0dc917d026223ec83f4157864a036a07ac0c72175036e2c68651006a030c0dc802b230a01cc06385d1217500ae2c68651006a00ac47894bf0dc61b843f687f70fde1dbc1184073a2f6010c1bd80530b4a1e2c3ab80710129004e2c680010ca2001401e8035018606e4151827500e6174407a80db1a96461421583352302004c07681570ed24fe48bd40139a9617442c68651006a030c0dc848f08fa096c8bf811d22fa2bfc098907f002634da08ec07d09f25654204917b084a014c2d288f881b701cc2e880f50b1a00043288005007a00d406181b904ea56c408e8a8d158a123c24492cf2302461406d9182823b0014000803d006a01cc2e895b101ea163432880c303721b94967918507de460c0ab847d01b745fc25180db22fa0474098907e82af001401e8035000209d495d82af02f22b3a098c37d00ea221207ac001000a00f41e9895c80e700043288005007a00d413a82d301ea124495d835900e503d6002803d006a0004061827501d603b43b487b715860c1c9678057217503ae00282a3091e122423e92cf04b6460459490bb22fe49bc95580c70aca159c22d40c1898a5512039c58d0ca200d406181b906f212445e989491052257495d83930dc61b843b4876b0eda0f642f787b70ac221cc561868727ae211c35785a910ee1f043e58c16807b001400080c325ee0a7413a80731a9603040758edb0b563b2c248803d0436031c767814908320e4a01ec0731a9603ac76580c11db6001401e82750002194448a849106f24bdc2d58d0d018606e41698e970ba203d4930894707261fb43f981990f6e20fc42e8cdf158619dc081830d06161b8c0ab86870efe1dec3e188450b520ad207ac0c101d601cc6a5899081d703040398d4b000a000407a81311dd6107c1518005000201cc06080f5026209d46a58eeb25ee030c753829d01d60c24111858f072653e42368b6281d704c413a81491d4e0c240618d4b06223bac111804301d504c66a582750ca21b9c09884911b9e2eb2098c6e71d3218d4184843d10563b7c0a481be81eb03040398d4b000a000406192f704ea04c418886e7013a252407a43119dd63c3c27f858f098504c60988d27018201cc6a5829d00ae49bc95580c70ac615940058c1d17f2304c74083d51b1e2dba098c0c100e6352c0008005054609d4328858d0dce04c4436867709121244a7c8ee316520c4402b926f255609a42b2845b97f2239a098c00102620012060c0731a96000497b80051e2a3ba40608ea5013a20a4098876881834bdc78a800500e6352c77480011db20c2456187bd0fea23c41e88f1080e7000497b8005077e01cc78a8ed901823a941848ac30f7a1fd447892cf1dd1030697b8073077e) (ReplayFast.packedGroup 6 0x1a1406282ab2642160c36886cf264a318c6758b6704124daa2d1c00b0b4616a665684471991168e227844b192d161e0058ba508962e3a2b9c1ab0a46022c06980d1006103b60768b0c8adb15b412385728aff0ed41eb4575868a02b22b9c00b190e112c63a457185fa56b22b6c00b179e112c5e6425184a215cca8b871e8ac32c8c1354363a59a1c7c1b18e5c84a315cc6b2871f08ea3ea211bc251046d10b6128842c84170944105455b84a2239a0a0c2510281155612888ce8a93094461f44f584a213d22a2c2510d29135612884d48633094418c407f84a201fa27dc25109f514f6128855a8a0f094430341df84a2077a27fc251116d1036128840c8107094404144f984a22d6a276c2510d61137e128857489b3094444f438f84a20e3a261c25111ed12561288b4689130944652448784a2141a0afc25102bd1216128857088f70944740447984a2374a236c2510a9111ae12885d6870b09441c2446384a2288a22dc2511701034612880d0887b09445fb443384a21b22204c25125210ffe12885e287fb094457543fb84a22d521fcc25127b10f86128939687b309443c243d784a24bba1eac25124690f061289394877b094481d43b584a2344a1c9c25121290e461288c8e871b094461c437d84a218421bdc2511af90616128818486f30944493435d84a22e821acc25116410d3e1288aa6866b094454f433184a22a02193c25114910c5e1288a4686230944400430d84a22802185c25113d90c26128899a85db09444c542b584a225f2155c251112d0a8e1288714853b094435f428184a215520cbc251032d09f648286dc84d3268c12fc4451615096e128929a84630944971420f91921c92103c25116f507660ec8ead13a5076622889d2839f09440ae852302c606120dfca5f18c20c9c64241bb84ae037406940bf891a02fa0dcc251250e195a080caf1020106560d181d882af3b74a7e959a82032aec08089c6829f09fc140871e82632dc400588b0824f06649fb411d81be02b207ac25701a503b60a480ed14fe2f8c51e40ed81be03845fd40eb820a1cfc26384de80070c2413e85910dd617441a787d50fae49043c9820f0006072a06dc3bf121d034e15580010551030e1109436817f122c38f40ad9f1a394c60d81fd00a23dba04ec697089e26e2039c27526c60a22038c00126c501be1768e3880af135ca84405180020732027c04f044a087c7ab404f9e56088c78c403d97c2078201ac74726a5004e1ae94f68023325c53784d11705003e00081d0800b02b421940018002013c3288013000a00f401a827500a2163437392cf018601c4037800f00ae2b1433b814910da031c3db881121a22b0c199863d062e172c91f927b00fa35fc276911f2199003e373858d0ca2088c18485d11586003c3dc884f10da1e7c300867115d216e400888c280af015c9678005009e09d401e80010ca2004c02886e700e201bc01a80c321a201cc0a48b290086400c049926f03ea158c82d8e0b1af901ce02b8005009e11f403992cf04ea00f4000865100260144373807100de2ca401a80c30086027486690d1017e400c049809500ee49bc2b38d7d017a273205fc057259e0014027847d04ea00f4000865100260144373807100de43345948043017e063c10540bf80e64b3c13a8005007a013c000865100260144373807100de2ca402188e70ace073a04ec6e70446097a02bc005009e11f403992cf04ea00f4000865100260144373807100de2ca414e82a3018e4aac02b926f035604e413488a10ac6272c05381f51d02239c705908c80e74b3c13a8005007a013c000865100260144373807100de081c01a80c325ee0a748e88073013a052405f898300ad02fe86783fd04bd027606381bf07fa11e2039c6e70b1a0cc4562809d219d01c605f8275000a000401e80350026013c02880c3259e1b9c2c6807100e622548e940c38dce1634247814f158902fe9678013009e014437380010ca2001413a849107ca25241988149018e5362039d2cf0026013c02880430002001459491d900e22b0c3db886d1b2a472c937820b0ace05fc0c789cc80e34b3c0098001060e0c2402b90d280a34b3c027803d00020014028807115861ef43fa83d311e101c6000804f0ca2004c01e92f7000a09d4183830900ae43b41ec806f066e2572028d2f7076a00040278651007a06e400282a304ea477c10391d501b62b0c3de87bb00e6476c638807100a201f40698d7f237a172c2d2837b0ac10146002803d006a000406181b925ee47141be875700a2014c8488bdf237901c615192f718e2013c00291db0002036c56187bd0ffe09d401e820723aa0044038840302c202fc8de85a51af2230c2e583f927f6471205fd2f7053a034c25191c5113a01d418f80be80e70014027800101b62b0c3db92f7076a004c01e827500e5036e009800125ee0c1c18480bf80ae4352039c0430ca200d4061876910da03b433b81490696031c86a93490ad901be1ec83e4809f010c97b80bf002600f40028001018606e414e806f23f60df403992cf23c610441e9804f0292031c877830900ea036c801831a81b700d452c806501c21d341c6404fa5ee02fc01e92cf23c60f4c03791fb0822004c0028001018609d44a780db00ae013c18490ee81b702fc97b8073259e478c002847b24123914093846c809f)))) (q (q (q (ReplayFast.packedGroup 6 0x268a0d1c00b03461c4c3ce840c8347002c206955d15961e7438d861b01524d641d28107142613740d28b130e6a1a7c51682f504be551428a836f15ea068c43585e90ded0dbe0549359074a1e740d78d810ee601f41f3952f094a0e1212fc0a91426002c5898107106220f40bb87e915c2556c0888d5115ea06bc0cb8773028a319a083d4e714260dbc12f848305a6130457a840d1626113c5808e07092a268c58a8107161e54dc45682ff02da13c2083c25f09822bd4206849513462c4c0838b0c86df12544d1825f1626130457a844f160210341b78b14898312544d1848304be2c4c58a88d905fa0bec0d78ad315c2113c580840d048e02a4565815716be07340eb8abb038a3f3478b829918bd125612f84531625120e2418b1504be2c4c22995ad1345120ea73800d15ea2c54509825f162610342298a5b106e268c1b7c4e1161a2c3c083c1050e760dbc17787e31c0e041c26084f111520e740b6959a84bf284c58a84fd04be143c2418b0b11b21254ac5939f1b6e344437682490d222b2c9478ae105be075c7414495801612544d1450f8016268c0348a1284bf143c00589a30c4e097a287c00b13462c54509850f098e136c5878b01115a097a287c00b1346125400589a309fa2c54509806905f62b8408182d319661dc43e08b1509fa0bec57082fd15a6002c4d18445161609244568acb119a2c3a27ec00b13462c542418b0b09fa143c2418b0b15ea2c5446c958b157636dc58b83411ae9036e3a3939f0dda1c6434880da8a1f2c5425d86bd09062c2c00589a3162a13f61d3849588a22c021d3c00b2b1602d41278ca3086a0e9c5028b3a8907002c22289a28347068c17994df0fce20e426e84f10aa511fe17a8a1288d303840718ad0803b1b4c287845f003910ce3a0931a881b11a45194401a4ea1ce21fdc7a508010f5e25d8c76866b0b142d981e700420cd21dcc0bb0865031617f81dd179500ee062803a813b0274228869687270ed40f3430981760b1a05fc47f0906168405f8fb285773054138c447177109ae73783fa83b30d040ec40db87ae05f201ed3a90016006c4978271016a036c01e823f04d6158c2b785b5154622c2135c271001624bc06d803d0492301c05a809304d64bdc0f38a051c160be40b2890509de1b545a640db84e2002ca1c826b0c86036c17e824f01a601046e68d1681b70aec138800b04d6190c3a38309049e0e4c50280b5125e4bdc17f885701b612521c9c719001650e404985631a220e4c360956b1a2e09140208e88861309c400580b504d64bdc12488ab25aa24140058b4d11c226a215dc271001602d4a1c892f25ee190c3a3837914120f54346868f04b20eec15d82fd16222d340b2848485771a9c1274271801624bc321874704e109ae3218747001624bc13582719cde0fec0be426b801650e449786430e8e0c2497b80b5081a3584135827105760bec28f86c1049e2cf468883b919b61256aa494c4881b190c3a3830900160bf417c824f04e61034360868d1409103618482f904e60bf4127829f016a34446b684950e321a3c359840d01b636649c489e2892b093c24a90f3070e17ac66d89e30cbe0092250c4f9120912762ed8c8b2afd125e27e8206880b034c15682f90aa90f660548432872b24f445a83828327153403241098036002c169808b011204240c988d3102a454438887210e462f2c5668c7b1bd2032c2fd8e9283270424169839525ee134c74981932b5a091c0f481f1a462088c0f841938556064c2fd875c872b042491b436d94362d245ff85fd183d042600d836d080a022404580bb07b223ac15885630b6a0dec2b9839519b60424525440583560ed4030813b0ee604c21b6c0bb06da02241ec85630b6a487c1f4436d8356002c16983b500c204ec39583e90ee64b3c15682890c610c464c4846282af055c9f98d228557002c617800b05de0b645284209892e1182073c71b0cea491201dc03b01ce072a0d4c22d00c903ae31388ac80cf01944df844d1799019603280eb00ce01942d185870ada0d94090824f062206a439e82092aba348c225893d05550c4639e836f06da2a72155d389073a10d4aae80a70fc61f9c40f88390aa613c46768cc503560ac4202937501160c444698c3a841318cc075c00b08965422033c2ab0412019c2b6858700ca002c2258bcd08960d94586952b2a1224f453f8cc526ae4e2407587e3073a2fec40f9375264a30ea155c0670b461384347881a841306ac03387410242168c032800b0112112c5e695090556029c31993891a460e9c12d83d91b0e2cf2033c6df0ada161c2d1806506ca267c9a187e30fca21e443280670412112c155c00b179a5574a8442098b860d944cf81a90e7a532c272886f1f7e0034385867f0cf619f4182864112f225ec13a85f50bda496a033c44b199501960058bcf0ada2a6417785a30b0e04840328cf100ce2a84703852f1991019e00585a300ce2f3a032c00b15320bbc0328c410412019eaae80668413002c9a187e3103e2a846729375073a4e24033406580162a6417793430fc6207c03286910d3633bc67284e511b5019600580650976206c71d406580162a6417793430fbe1f2c3f1881f0eea0194033c4d7199101960058a9905de068c4c0897f06ca18ccaae938919ca0e741d381050f5e4ff49b384a1093a33bc03280670d06) (ReplayFast.packedGroup 6 0x53a209fc73b0aa64c0432041098dea01cc957800c80e700349d483e9001624cc09f81090036524c0398161094e0d8c1fe863082c3002c09f81090e4e525c37986f509ca533c9698b371622176c48e837a827f003437a92af027e006c148816109ca022c044838482c304fc14881ab0a7e1bd4a6792d317ca55d42618527275205842d883e8852304fcae4829104a904fe14889330dea4ea4393813f25ca55d44ea413f81261c9ca389511275212ec148942b1eea1c9ca388073292e006c28a854316ea30942cd8043052e04fa1b1c613074a52e2148c00d0c16183400d86f306f20a446db84e4869308e461443119bda03e406142d584062f6a14fc9b514d615a214bc043093907ce284857b1a3104d656b80d781f202b204ac0cd053e4d3a047c0d728b9018e04792cf03e6025407980632b7e511c9a28c7f0ac60a5a031c063008a04d46e6808f08f206040d6891080c704d40f992cf011e487c03185630d320b540b180d3125e35b216ac311032d04d607981f3008a023c04480bd0176006c9678483243e018c09a803105aa0deca58831193121cac6cd80d285ab487c2b192cf012a03cc9d486ff03e60a5e70582098bc23a3a103cd511a7907ce967808f2752018c1038aef03e5081e00d8045243e159404a927b09064b3c031808f055a03c400289f3011e022405e801b259e018c156815d0a460ed47e5414186822994226869c811f4b3c049809509061dcc05e80bb001603cc206809f040e24d4276805705aa0d8c07081fb1f75018e0798095008a120c90f93a90ac6159493d808f00c6058c1048141285e0d6434c83da828331fc0a04209a6520d620a0c51b2186050400587730c6105064e195bb0aa1018e04a921f0aca49ec9bf80f3011e3a2467a93a90dfe56fc2b58567008a120c0a0829702d623ac03187eb04110a5e37f80bd1b9a082628d90c30aa1050674495bf120a0c4405e8dcd13e603bc9d1841a811f03e407993a9012a081c02288cb243e159c241808f05aa0d8c0a082d5006e4ea437f921f0aca49ec2c1851d2186072c3c787910ff249cc1048349052e02b423e919e869347cc8f38d7124290a5e3738c0304e707ec1a84209a43247d46bd921682831bfc28e8296811f1bfc46582090512241404783490a3a358a047c8cb06e20dcc047800b0ee6015a047cd55011e01dc0a042098a4a430c5a14207a43e159c1048467094a507406b837a81e70254079854282cf09d4250828881e7025490f856524f615ac92f93a9008a4b3c241816902ce15043948129041610c40c789f3011218642728fb10da209cc2318aae812b120c04a92cf243e4ea492f85650ad603cc0b4816702c214fc10380bb03420dec2ad839f0112002c0b381690cea2b1c20593a3086e4e242aa8273293e24141b6937c873f002ca5993770aaa09cc5574207812a0114103818f041509ce15680d301a20ae41394207874e025492f80f30ab64ea49bf8cf51b7203bc4f940f38126011404a9003017a497c05d8207008a4d241cf4095812a04ec0228483243e4ea42b3856b01e60e9c048892f114e4d8403b80ef147e081a079c13b017602f404482071aae2a4c0794095808a51bc0498095292e360405d80bd00f21444453865b040d120e1f1937e852f358c14a82970e3d11fe11089d688ef2d5c182410d821a239220bcb9f01a500b6905920d0b1a00b21d3c0452afd0e1630c820a81870e1406192cf1ee1030e0618f7d25ee0e12061c0c30c7a3dea061c4171e8e0e241d380c31ef50e9e20b8f47180e3ccc1d38f7a882f0e14728841725ee3df41118f6e882f010c20b841f08223df47b9859b0939105e7bd85891b061fc4939943725ee3df2061cf7d01862af479983a783ea3942061cf71083e0f4431e85851e3a07bc6c28f330fe249cc0618f471a2a3dcc1d38d7a879f06b44e543a7844a3dba1c2cf1d1ef607ec72842dd8cda1c7a162c4cf15910aa64808bdc854316d4030838c84d3010414e890884cb16646348c0506f10296022807d00c216d40de8d8101220ee405e80a50719097eac0872b06f507ce96782ad288e03bc9a285670092002c6e693a309ca264c088816483b707cc169895b03b605f416286ed0c49076e0f9826305420b4c4ad810700864b3c937824f25c2159431480ab1082091416282c303b6237c376847b00fa37a463d9199079e105c13241f385a6068e00582c7055207320a5c4e50019041e16981070296042616995c902120952083c2d32b92041c63d844d11e506860b0808b0112234c1bd410785a6002cae48ab6803f005400f81f31029036e2958a7e81730e9c06d40999426041c0d18b0f09960b7400589a300d2097c0d093670eee1d9468e839d04d24a4c04c80b885bb068c587810705ba2c4c12f810703462c3c33f869f145a3efc43e88210e6a284c9e481a50fa6509423b8b0c85bb12fc586425f88fe041a0d1c1a31602114452d800b1345068e08381a31346097c57a8a1305e613742298e07088a2c4c58583a52b760e1416e8ae0870b0e94313869b1aa224d427885030e860a0216ec1a31346097c57a81071426556c3f1887905e61374703810305ba55b42478b0c84bf097c3a581a31346041c509806904d2189c1d2955d2b762b2c0b78ae10d363544140836f8a06141a0b7c2f50d024d2c08181d702dd097e58981a308a6)) (q (ReplayFast.packedGroup 6 0x111c4f540db93ea14ac4f740b581b6002c05a8447089e24e206dc0b5088e11444f8851713dd02d605a8c990a2e325a05ac44d089614644f2800b196902c641a88330eea1df4091817302a500a605483a526b236041f34027804e2a140148a8901d6298c058809927720d0c976844f013e12ec53783ed074a24f2058c029151203ac5318411016208040758a6300522a240138a85258e1f843d38a270bf208a2058c027150a00a454480b1004e2a1414580eb0b02298c0148a89004e2a1406d8a35144e0d040b88c5314b21f8443886c50169036e0598633070e036c0d5808b01120a84acd40eb804e2cd4075809900522a240138a85144e17e430a88bf013e091c0548a35141604a444d8a588253022404580a9035e4e744c484ef0ee6234c3aa40eb80522a240138a85144e17e43978533033e0d2c04f8247015228d430e8175141629640ad80b5a73a2a0a058c5f9144d028e14b8e6c805300a45378027089e2a12014c027150a028c05a8a87144e009c542802914c603ac04c8d8d0fce20e44958a7e8053009c54280290b86171454380b514dd00a6058837102522a1c36b8028825300a40138a850e6a02c4169874505ee293434080db048e289c51a861d02ee075c3cb885f03fe190411085e90e1a1b0c37c40eb917e00a40b680eb0152348c044857281d7009c1ad40b5816a036c0758925005103ae53180db0132009c45f8a27189624cc1ad8613048612ec98c8a7e81b7009c59a40b5820e1d040138a7f005255a4531931b1506145c703893d087a2cd2058c027150a5444051c453132900a606d81cd014600a43a28a3d144e07140588d591c522964536832d1fc2080c51a8247287225c419389048163036c014805506e2073405880a30e8a28f451381c506ba37c47158a6f016a02ec53f825b0859036e05180290e8a009c24f80a10dfa2cd4293809e8163028c0148745147a4ea402a83710dfe01140e8820b031e13e40b381690a7902be3a28e290d9a1be2051c0a3275204a2051c71b147a289c0518345065a026452c8c4f2745028e0578029004e2cd4a8880a307d20794a6240afa6c604a2014ca3d144e07140138a8514c6093c0a38339015e0c1417f86910e82009c0148099013e4c6c3198435297a116a057cfff26c64892014ca27147a298c19c8027150a1cf40a383690fce1f7404f8633086a11dc1f886c30d9e00a4541408794ba4032013c087039a03ac0138087147a02c451381c5049228d406d80af14b2080c9ed8fe081d7009c0438a3d144e071406d800b117e4ea49b1840b016a3ffc6db82ea804f02c4513824901b6021c51e874b117e0cb41a28a5901321b449d180af0c861834305802681b7021c51e80b11512289c1a382490e96002c0e694c5125e53f45a5928e810f29fc0588087150e0bf4282408781d602c43a5800b132a036c04382f7149a11445378bd7030220c43d6824924a228d44418a7c83031cdc0d385530a2a0c62043c0db0e6e03ac058874b001626543918377144e02640c082490a5a4c0c419877d269a111452c8a7d2b3a021c62b40db801626540d380b10e962a241f582d305ee38dc52640b181b60b4c2058a6314fe0e540588a890a564bb4208c341144d02c605880db8816002c4ca844514fa189c06d95532752183430580b50e86093c651820f02f9036e53180eb01b6381a075c383127a102c0058995088a03ac53e40db81b62a22205ca6f001611444ca436d8262566c690435b950a0a2e2218a7c846b094c12a861518d210d41b64027a70608d414586d1004e1582172c481146d08ce07c81ab06b108be01e84ea835306a4127421fa9fa191a10ac691102906e60dc8466840b27dc42441e39a4256ec458402b850e00aa08ac20505d2136c32a8abb03c6045422881a5042a0bec4dd85c7058a26da10ac3bf12b6027208ac3bf0229078e1748215001611442278b590206513c0f1421585d211444d58103289e26da102c45104ea0b9426d844f040a2de400589ae840b362c0f1c9b700162e920e4c09d2aba269a0bdcc1309c611c208ec0510147028c08ac00b0b59028e051824703c602a450540a3848e078c0548115022e047442688c126d2087c4708fcf02f607242098411014507260d7800b1b224e740518615126615540b683db0a9505ee0f180a906e606bc00584370a4e364430a80a10d9e1bec28084ae823b091c0f180a9022a531408bcedd27e610da08ac1e30152091c00582f705f608549b488e1022e04545c2812b12860d1408e8a528257006c0058089034256cc09d861521e2543c293411785ee006c0d78041046e2d7a08ac5e9022a0a0c15b94c50816312208ac00b05a6126c5de8a3b122e2fcc30e87350c82218c434885f0f3221e43d6956717de04441bd812b022a07241198ed7298a02b4862811b056e08141018c5b0d5a440c33e88c2822b0d6c73c8fed1e5207fc08a8117045e05ea119c21f1d4607b4119440b843e0a547aa4215848e213417d82bd057e3b7425b8214863303bc962421599aa255a03fca790472093c40482bd057e0adc1b9837100fe0c6410a43fd9b9a255a1cfc2ad212e1af452b4385934a03844cb434981b2094c1b68745069217742ed8b3118110d261b682530e8a006c70c8c210b360d247e5436d93e6035606a9510852f070c425429187aa13920b0c88f089e) (ReplayFast.packedGroup 6 0x2ed404e8bb7157602c45bc88870fbe1f2c3f38783065e2e9407a93e10269037e04e8bb7157602c45bc8355174902c65d28abb013a2edc29981990a161344070883510661dd440c877d12962da40588b490f8a045416b8493176a2e1c5ac845709c24962058cabb01c20b345ac82df024d027655d80b11692037c0928741028e2de417e89250d76138404e414796922e942688a19262e0b4c16d8b6928862d62092cbb501622d2455d84dd174a03844958835107a1dd43f4955b16f2051c5ac82f72a2204944dc414785c6049a06fc69b16b21a3c55d8bb505c6040c2f2933f174902c61748abb174a0b9c5bc84d104ea03e406f831101620bec5ac8103024e4cfc3b881350e0a1f040a782b281632aec5d2852d09a2037c0cc8bb5016224aa07acabb176e14e45bc8733033a2da44a58155061e037407a8b488217381c5d284d1145d03ee3c387c90181036e5bc81bf1692223c19780db030e28bc17982db176a22945ac40dba8220b645ac408f93fe2ea42fb8b8e80bb002c28a950f126650ac9d4801b049e02f45e5822d00ca036c045808900ba068c047819281b724d49ce85290cb1033e127822d001605b45e594fb082e064a02ec24f02c601040ae8255014e032c044837b053a01745e54081835a04ec001816a805b115c6c3400586060032001c16300820014016956906b21d2405d810b27ba03ec25a830902ba34ac494800302d202049d48c7f0d6e15fc6ab81da81030e8c2bb8c47062a24f2016c10b000a000c0ae8163008200b434782550036051c1a7402d82ba0104695800502161adc18f8163003600b412780a7053a065c11b8a0f12260fb4098402d80060952002c0030082006c0b48163005a033c040808900fa0c5c5c684ad000a27ca040c041005a4f74000810b003605740b18523039e0ed41f6850c805b00b4182802d0036057402080f101020224158947f072102060018255005b00b404080031a4200b4040816302ba0bdc00180410216006c1f681cf030a01dc03e818126b227ca040c10b0036022408e81cf07d900b60b1804106b2020405d810b06020f5c0b1804106b20c244a080031a56006c0b4815d005a127c06d8c0e8103042c18083d702c605740208359061225040018d2b003605a46008c0f188e08fc76e823707da2722016cc470a3627240c68bd7016641540164003821601040408af7021602040b280031171059600d816317ce044418b81ce8007059463f808100160b1c0208d2b0216006c0b4815d02c60524124956905ee41541e0800307da073c03e8317095a31cc1044003899a255c4c68f071cea3c0c7578e9f00063b4a0b2c0f10102002c16380411a56042c00d815d02c600f45eb84cd02ca078c12483c11125078e020816302ba006c0858d2b010203c40058bd702ca00f4181416597ce0444a1083b108d9020600588ab001605740b1810b003603c40b28bd70102073c0c285d5076d0206005801b0082078c2ed940301024a4a0b2c1651c4e2a520b2cc7f00160b1c00d804107fa059414f81ce82cb002c8f283ed171626342ef410b82ca042c272416582ca02ec0b2801b0112018c08580410466073c539418f80c60fa20c6c3cb031a27120b2c10b008222ac048816505f24922085c20b028e042c67b818f045213ac35a956904aa00f49a9422980360104105861900fa12a40c78feb028e0444270896913e5063e02081690416051c695801b0c3201ec27784a500fa31cc031810b19ee043c0c787a1045613845eb8c7f059e0dcc51582532b3a08a42a8847317e207b41fd422b8cf213aa114c963252a089c86180691275082e0ae837b02c907fe01e958883d713149de93050181077e13b851b03d5076e1ed88ee811b002c0e68001011a256c0ed92f70086024403b8dcd125e0b1c93789110dfe034c2b181e705860e3a0edd2f70016010c048807700fa373449781cd00020744046895b04ea0b1c31b80ef2746077c38992cf24de093c488856303ce00345fe81ff02220e3c0ed88bb14ca44cc89f913b22822a2c0db41ff974613a20efc00b039a0234000895b17b107463a3803d0d71007e00f88de834708fc1da838c811b0734000800b1aaa0234124926f0ce605f2046c0430016023403b8d55207e18240e68001034649bc12789110ac618a40f381b1128906fe19d8339157506de5d7855f1229069e388833480d7043c03541538e1e054a0a3c17f028d02161ff808480470084011419fa74604e432e831a830315141ac417b9c4a12120bbc1b718a1017e02f82a482eb002c47141738b122c9a00ac015045505c60fd8ab082b70f2421341538e3613ea0a3c18f03bd03ae0df899881b708fc12940b58aaa034a00ec0db001602d4098854f0a2a051c09d81ab02a603acacd801d02b63a2c4b389590a6a254a0adc1ab030a14549bf85490152002c1ec84e30776102468287890562032412c817b192d00762b785670afa00741f040eb8a2a153c05a80db028e054c09d937f02621524005871b0c5e355c416815b0c1e117c27187891a9e03aa0adc1ab026202a42a481df0811054e09d81310a9206ac0548d87056a054ca87959a82a712b499d882c828f036c00581470a62111c41b414781b6002c04c94d70a5a2dda06dc0b50a2a348406d86cf0e861bea06dc0db08a21134075cc9f0a56325a06dc0db0a5e))) (q (q (ReplayFast.packedGroup 6 0x99405740b98016009408e804b060601c407680b9018a4c240b084eb0c450316065800b2a4a1852025c00b00962cac30a404b801602fc0658025023a2f2c05c82f901da01c4005824f045a009403280c50ade341436880cf0096552a067c0cb2926033a062c70f0e32006c0f3837d155a16640698af30a9902e600580250196047412780bf17960bfc15b822d00e2041c48280c5017231a42938bec818b041c012811d00e2002c06580bf17960bfc15b80ed11da02b4482824f018a0c14116801b07aa17641de85990326228c1928a3b08d20192083c0ed01f103d60c886d101fd03b60d58025023a093c053800b019602fc5e5942b1c16065c09b813b21e2062205fc025023a006c00580bf0c2a543c0b681a105fd02fe0388025023a093c12094c51c3e002c6358b03067e0aa205cc0bf00c902be127938901960e1c030822d0242016c1ec84350c2a4c3412f837b18ce064a04dc6b71f61023e690803d0e51019e0c783ec80ab022404586190249006600c8c9700aa002c138405599922ddc00cc08f00ce2f5c02a8019171e071401389ef00d2026c7368227068e01ec0578ccc813725d400c406780322e3c02a8067011e256c55f408f8016015c00c8055171e019c0e28065048e09d44b580a9039a282c094925518b9019e13a809901da03e42ba401980320156127822d00ca0954013822d00ca27bc63a8205017255746658d73198900665fd8027011e026c005824913de019c00c8c3b05ee015200cc06902de0064085409b99921cec55a89ef124a05b46658a2901e9023e5fd809b1992023c083845313dd042e66595690131041e2b88cc900ca187401381a519960e0c51482f5111a3504221813f1876331465d84f10222049204dc24900ce002c4f7809b004e01a43a58ccd17f6041c665838302de30ec16688bd18ba1d3c04c4107aad20bf404c84f1072a22249198aa881f7557412740f599922afc02b844f2b36325c013839d074a0bd41fa8cc481b710d4127405983c2016408b40d59862191a050ca171421025e00183ce80330b7c00c407396d6081a02ec101058203fa026c21509c900960058615004a544403980cb25ee07dc02e8808804b002c03880db01ea01340d7942b1266006c06a8363015205d4123949707de0fa4947949301421bcc04b852702da150c20495a108c614f413e8025298a2f6c1998ad4812f002c04b82908143036c02680d52a1e127c29380a11b21013606d80fb019603d4083810b264a01c402680f52925042e16983050e82389459584bb01f214546998191015a381c4b7410781ea036c03886f30da21b3c0838191126a1ea2083c0db01f64c9407a80710196524c02640fb801650ac00d80db01960bfc181816d01f623542cc800b07d205e45e540fb81b605b4005893301962cac1ea8d3304860fbc0259242809b002c02640f5800603d406d80710196002c07d804d9c8e013207dc0db01ea093c1168065014e002c49980cb272206ac0388741080a10cc17f8361166224c459c40f58016036c49980cb272206ac038890301aa006c00193a9011204ac6c880bb06c634b464184610aaa15cc482827d004a230416a806481b7002c30a40c18aa2293c20640b1893e04246ac409d819a4d3a035c09d172600b45d28537029201ac5d58a2f020a02c42b480c116920ba446883110ee20bec3e0824716b2233459940c18ad22e4c0168ba50a6e05240588571013b2e4c0168ba50a6e28bc070819900d62eac0828bb5130a2de42f280c1267e523c41982d305c62d243be8b59059a2da4097894b03362edca8889b880df066426389db106a1dd49b38831104621e440f931f0e6219fc3bc86630cca4f249fe956700a60f342d2806f08ba204c3fd843b074101be9ae83f307ee23e2016ca2f00d62eac55d802d176a01bc5bc9569169202745db8107120657245d882fb16b22e94263810511a24a1422c409d957600b45da806f16f255a45a48a2f05d202745178abb005a2ed40378b792ad22d245d280e300d651445d5406f95b603d2016cabb00d62eac33f8a2f020a069439b806f176e036c5ac802d16f21d1445e8b490cd62e92016c06f176e041c5c98a2f00d62eacaad810b0fc6146440f8bb1005a4f2206dc06b175628bc26580db16f2556c3f187750f8621e406f40db80de2edc0838737145e06945c9806b175604144818bb10a322bf40f580fb01ba095c14380d3169101be39b8a2f034a01ac5d584cb172604144b2852f106a21e40378b4901b62d6417180fb03762bf206dca2f1726259441e87e92ab62de40358bab09961cdc41a887900de2d2440f93fd073a20c4411852f034a041416688bd16d21c4c1ab80db176210ec27b813317360fc421c875a81b701ac5d58a2f09961cdc5c98965106a21e40378b49107a1fa4aad8b79117a1c3c17b881f27fa0e749e484570d3e355c6dc883b001902c65bc806b175628bc26392ed01b6042a035c06b145d02762958ba480d701ac0e4825280d702c45da81a5013a04545bc806b023a57245db87b305ea0b145d2406b822a2de404e801b024e091c2a880a907b2055c0354127813a04442a88125ab560e946858548822b02c45da82f301eb042c5c985291749037e191819503ea4ed2058c5ad09c2062c9278550813b2aec04e8bb701622de406f8b5905b614cc08540df81be) (ReplayFast.packedGroup 6 0x1d607480dd00a601848d9811900ea03e61d3919a80eb03a480d80612366164431b8ed724f2213c40494c501f24a8c862919100ea056a08cc3a706a103a696780e925ee46ca074d185083e014c163802ba36a02b493087f70ede12441c480531dae047c015812d227a04640748149012500ae149802b227904b608f83891dae1244015411fa0360374421411580c208d2015c00523664614215802b17ea440a029c0531dae045408491b306a210848d68063002e46848da858d025a02b408f800f227a425c48c411f825a02b408f8053021246cc08a8421235a46d41a880172342406c06e887a825b014c08493450b3a036208fc05300c6469c0848ed70236047c056913d001e036208ac053259e014c08480d9015a014c76b8063004e046c8d34109804a4da206cc0492035014e76b8053000a002c30a810901b246b2029d18507a646cc20f8115203607b4842880901ba014c67c812d02f20bfc1f4811c825b02ec05e82b7057a0a0c1bd804102ba0a8a08ad185083e009c0288115227a46b408c862b0159045601c8421004e014489e8119015a011c8da91030ca209ea06cc51500c2185400e8061000a009424f92d301b1041614d91b481f30adc53c40f7876a37ca06ec809298a00148d98807019308e446b810a80e7100443a4049a98a20240398049236901ce8d9842b230a107c01e805384ea33e4384880680933b5c01b94c5101246cc0248edd2b264a8c11690c5100e440c1428003022a36043c78df52335012602494c51012014c1cb924307da158c70586990912057c0f3807301f1014e4048005236644e43d48053234e0fb437f82e52369014e3d48ed72322014c01b8809000a46cc16994c50092037425d80950dfe46d488186e500062ab45b580f712be4684064847509722c7c2ca8a9d19d221b4082837f025a054209ac0610e5104ce0308700825f018492840db801601845ec403580c200d2050d48b0141018606d806100cd036e117804a80c3036c030804b000a05f42a8800b025e151c4ad893f0a2a495c25d86430c8a39940a092ec825f04bc002804b01b60f8c0be89f9001608145f883c503fa09e2097c00501b655dc0be412b825e04aa06dc00502fa12cc06d80610bb6185c2cd804b000a05f4ac981790966202409982a704c253ec02d8100826700142ed86170b3620240c1939d24f5018600d80050c1a1d0c30581330c4e05f403088c9046104ce002817d0096183492b88c906f104be0ec87668257356c5c44059a7120162094cedd00cd03d607a8fb08247151c091412789a22c1a092c4bd1785048e2788e8e8243125c23341178d123f2a02dc121022e093c053805a822f048405d81168243006c001816902c6057402082c70242061403b81cf03824f74091825504a65724391823f0e1e35ac0ef412392b6093c11f817c8243045c127805b845a04840b1815d00820a740c2819700620ac43cd84a900fa244402d80631745045e0d6800302ba52840cb84a909c9042e03d810a822b16440e5410b989e093c10c8373050103563a580d4820f002c0358b25067e3242071c0e305b903b692593d716ca074a067c5e70c5903160008304809f013c05640bf83e6030a05cc99705ea27ea05ac1790b5e2822057d503049901c617b80b480df0d140354029803200a42268a02805301ac2d48019153201940378cef1c7600a462081d7276a135c3e3882100ce0e741d293fd19c900a60d480290b52009400c8065045a006c0388745117a49fc67585190876337405481a1141607348614071953206940d4801919e227fc29789650d8e20cc6318871059a1bc4608406f835200a43a495a7035200a4ab48c11038a16a4012806f19e227fc1a395a880df31040d480292ad230443a485a9004a01941168d6909fe3ec46318217266100a60148071190d00a6035802905a62c742d480250032544467889ff0a760d2c2a391ae80532c7400c8531005212ec2d4802500ca01ac0378c63015e080402b80a9118e4e742a190c300a22032057c06500322c7401484bb00d601bc6318531015e321c54c80b902b230441668c4100ae08b405480591416075c9ce854320c102e6032801900d601bc63185a9004a08b43bd87810f5a1eac9c585b719ba33c405486d12b5e282c699406f8406050ca06812f06661c0c95840298b5201bc0148aa080df16a4006806f00523392037c0af190e2a6458e819900ca04140378cef05fa0bec6088a151882048c60588cc80df2a6458e8019015e321c2d4802512fe01bc67887450b8102be58e8019015e2a8447e40af963a0064298945b0b5200a60148056810b03e450a80c280e30d940d4404b801a0016002804b17ad00f600180f8800b012c690864500e2012c690813126d2001468882bb010a02bc0388893007a1332057c04b045e3482042c627009634b47058699086e01840bc84b31dba257c26c8085032e0dbc2558b3919e606c2002c04b1a42006c305860d000a12ec55984cc800b012c69081310c4e1d0c306860b00e2001405784d509c6224a057cd2d041e3032002c60d0c161d0c00d86cf06f22c8c18588e9000a224c481837104920752025c04b001602fc057835d0c2902be00580cb004a047405f8bcb01da525c4af404b804a047405f800b01962f2c0258303057e093c0ee80b92aee0af415b801b0a4e)) (q (ReplayFast.packedGroup 6 0x4c74802406f801601ac05b839913d200a42708dfb07d24c8c11c842526f60254214900c803f002c9678399003e00a2023c009001602c4ad6951f008e01ac083834b06822bea023c0091f9602c4ad692cf07321aa4a8f9523083e002c40e8ad9001a041431e863b00fe219a004c06f029a002408280470c7a388a023c06f1f964b3c3548047029a002408280392a3e2b640069175258218fc31d807f8fe621746e484bb0086073413a91770dce0a348b08b6b01864cb41f2864b0c9a211a004c06f1f964b3c3548047029a547c56c809d007201fc8ba92c10fe6073405e80bb24de217413a91770ace1b9c0db839b001245ba04ec06f1f96002c035814d2a3e3b1c11180c71d2901fe7e592cf0d52547c56c803903ea41ec96087f310ba073405e80bb24de09d483e85670dce06dc1cd9077001318ac004406f801a01bc01284ea80df01fc023809d014601bc912863d04462af485b406fa59e002c037801f87d23b74123817903ca010c0e680bd01b2017c069831704c2069c00f40a380fe4b3c023800b227e0734051806f07d205e476e80d9048e034c130888e814701fc0e692cf22ea44fc00685c32b3e05e476e80d9048e034c13092fc813b01fc023800b00d602748ba85c308962e5204ec00b00d6041491292cf0c7a452c55e8039083e4b0485b87f10ba249cc95f9176812b07ec85b822122e901fe5338025037a003403f824f035e0ddc38884e500ea038c38380bb14f24f8c90d407580ea0ab203fca67004a06f4006822d04721c1c55d807f13d20f8c071938900ea0384061407f801a0e2427283e9001601ac012800d0946038c032807500fd011eacc800c807f456431e915a803b0bbc16c896d0555004600e8010807709b41e892b6802f022c0d08f76801300345388f75056a0482003c0071cda4b3c0038e6d00a2005c76c8ecb083e00ec75480071cda3adc00492f3015a246c76d40099d6e005c76c8ecb083e10ac01b803b1d5209d40048edb0ca2101c245862b1da900ee0038e6d008e001c73681cd0013001c73680171db209d476d80011d6e00dc3528009006e18f40568ecb08562a6c20f94bf0aba13ca00bc00725ee39b2004ce71000f001c0048017007e1c0401d81c3298a08e4085403f806e001c00480171db218f403580171db2070c01d80ef298900ee0e18808802f032c08a40098386002401d8ed8801300dc0e181ef1d0a002407781f91d6d0026765803f006e07bc742841f0c7a10ac003821d0b961faa003c03703863a5c0038ecb085600fc0048ed9044e18f42e8841f043900260e1803a800f001c9d48ed8800f00dc2c58e970386071c31e801701461744301884f10a21d4476d8009012a169476687b7101205e495182af1d5203f4003847e812b00dc31e85c9130e0efc1b5913911463b42004c58b0ba2180c42c8795036602b43528eb7012a0274754847f0ca216f400481768147070ca6240178bd200dc0e18421082a3b54767801700c63b4476d8ed308de1a8c0fc8eb7298a3b6c01b858b01460abc15b8ea9050a03b412e40a3806e001476c81c3044e3a5c2e8810301463b2a081c03f083e05ca051c179259e028c75b8a79000a089c76c80370c7a01ac0058367074e10c42a840fd808a3b6c13a828505363aa4056800301f903be06481c6813b09d414d8285015a027475440e580c203ba071cc230621023e14a827f1cd100a60378069001a368c01492d3197100a6034808f14ee038c0728085160a00a43989473267e0cdc081840e81cb01bc3a480690e45038e0478069005229dc006806f024e14ac65c8741255d023e53b808f00de01a43a4933c811f0bbc636406f94ce01a60478cb914ee01bc00282d3005201a417e811a80d329dc014808f19720014169811b09d632dc0148a7709a201bc000811d05ee279c61b8069112605bc4f0817927122f1a047ca7700de0b4c01484d1034a50ec2958835160e1dd408e82fd05ee279c65b8c3700d24d2a037ca7700de31b408c8bf280df01bc582802901ca04740478cb914ee2fcc00180e2811f023c27540e597e629dc0728c6d0233047c08c8cb8823f0014169802902371bfc28a8126823300a419e86ee81cb2fcc53b806f160a0474001802901c6390465c808f196d01be5f9806f00522fcc072814901ad0416763863d1d89038600583ab01c2542a07cc00b05522c0c404834b067e1104a888c6a81d3019c09840dd94d20aac16f826e81b33b7405381e5017a0104134805f062d02c605892d280ff291431e937280eb524c04481cf00cd012e31e880e8093018c024804b203901269bf80370bd2018c80b83ed0c7a01d40248169118a1ca46258e3a80eb018c029d0170a9e4062024d01f006e018c80b8e6d015a0e7c0fa940b1f9a4a8c7f94037806e46cc074803b800a202201bc0e9298a01d405680e920360374015859100923b5c01b80532476431406c81cb0f1e200c03f80f906a210840318861235a469c0a48017023600ec8d040f980a6503c07c40d9815a03a4082901a80eb17a403a407f80a610944f9402b8bd2461420f9185005601d607480d8809303a480d8ed7006e18dc03091b30b2201248c2842b083e219c3f880dd298a49cc10e94370b961fac862404980a601848d98119009203a403f94c4809301d403091b30c6e03a480d8ed7006e431423f80490505) (q (ReplayFast.packedGroup 6 0x4dfc004805100b2002c0358011000a00ec6f88225008d0056010801f004a06ac05d800900a20224045801b000a019c04d82a1002a006200fc021004a06ac05d800900a20224001808b00360014031859f00ca00ac00f83a9048e55a417d88eb075e137c17680e70cc20f52015c0250112022c01081ab01760024031806505421ad427080510006001400580570aa22ce44268c4f04b500860168247003600241b9802109ca00e2010c02b004100e601280bb00120144001802d048e00140058a95093200e43188b731416255a01cc009004a06ac1b980bb00a2000c00d8005117a034c1f6805d01a2255c15883a90aa100b600d80250012002c0018051007e0c0c72380d3003e068400a846500ae13941284017804a002c00b8011005a138c4b0813126fe0f641d98cda805b005c9bf8068803301bc4494017802e006401281ab0012022c001808900a202ec00d802d00c613840338b39066204ec176402d804a06ac00d800901760144044808b00ce0a8400a893d1125007e01281ab0112022c054824f1c3e10d49c4802305420ac41c380d10435005e00c8027004a0524004800500160e0c00b8247003e02a45058051003600ac272895717222e54597802d111a1cd40d28b53291e0bdc5b9402b80aa009200fc00b19821cdc01381a50036005c12383830032002400280510aa20dcc010801f09ca523c4ab8aab0c6100860128089011606ac00583b90c320054010830d075a121c09d81b91aa1005e1c18019004e009400482d30016005c6608c81005626149a1801f0fc6381c3ba87c310f2145c06f8cd1187a04ec088837a802f002401280030606387c00d8023002d00ae2c083830032002c6608c8110de199c004800505a6381c22185150dfe330a012c0bb017a00240158025018a00e418b804d298a012403282691c8d0136015800b018200e41bd802b1c3e149c12780bb00120094062872b1c8e0e1c06788410626086a01cc02b049e002401280c50606002c15e82b9298a00e41c380c0807300ac005821b086a0302012c009000a00ac012803900a2001c01b81fb009a407201cc0f501fd00960048005004a419c01c82f900560144005807f049601b403a8010804b002417c802b049e0144489802500ff5314024817900c900e6005802b000e00e403ac0c100120be412780bb017a244c6148e1f2aba008c1af879b01a500e6003800905f200ac1278051000a002c0b080390192419c0914039801200140058c29044e0aa2015c0390056002408e824700a204a474740398a8e0024002874511ea002400285430dfd00ae03a890b001204742a7807500fe02a41238a0b0072112c04c807500fe02a41238a0b00564e7428e402b8a5a14cc03a807f0152002408e8051048e282c2a7800512ae231c632824706661c5c00480a900a2091c5058005044e3f8486381fb005500e60048051015210941df8005001602dc035822712ae231c7da801300721074ac7845480ff002c20685330a62335a03ac5150012001437f404d8c7a0132037c009000a002c0928aa12b962432034c3ef04b20042024c007006e07ec024406599b60fa4008405d8012091c646925302150046004800b002201a202cc449002101360058a1501ad011e00383df006d00fe1828008805312ec48f8a748023112c004811d05a6004200ac089002a0ee2012c00b0651007e0058be8803b48a43914009801a002400e801f257a022c044804c803f007c05480a71dba03a200fc0090356022c04482a100ce007a00ec01d004a01640744025803a00247e592cf07d2007e0d5800b01d20db438983771c3d007600481ab001a05e47e5805b039a02ec93780d30ace03442aa89b113110026005801d00d6002400f824708962b7200fcbd5003a007c004800d1bd207a461182472a220b3476e8029259e00941f48cdb100900a612384eb1bf6242c07981f6803b002400e8025806e07f4003401d803e002401295ad003a1a4401492d301fd00a69928af1114a061c0bf80f700b900760bc8059003a0372012c01f037a00240148025035e091c1bb8edd0e26566c01f842f070201d407c403f8012007c0148025035e0ddc38982471dba566c005803f23fe027a01fc009003e06f40148025035e0ddc38982471dba566c00582cd0a260bd454883e9259e01d2014c00d2a22189444080a106660a3c13082f0803f0024269801f005254446f4862511020284164833305e100a600f8009001600a4035844b05c100a60048fcb09a6007c012824703e205347494025801637a40868acd0142092c1a993f0803f002426980b12b5a03fc125810105de0b7c1648c3315be2d42004c00b0012007c06580251f9602c42cd95ad28fa2f2a012c01f0212002400f8025001656b401494cf0e8239bc05a836c8053007c1cc92f7004a0b2c404401f8012011c00f8029259e02c4ad69225073203fc165810107d205e43488e6f293100a600f8105010e07ec8ba8029007e0e644f4841f19f209d4188403f803e041404381fb001201bc85b8029001a2f5455d8105010e07ec8ba822d1b0203cc1a8803f03ee0834290806480df002cad681168053041404381fb22ea089401b401f808e0024006801f00de00a41df83c7014a23ea014c00d0012011c00f806f001601ac05b802907c60214384855926f62ecc04a8d811fbe) (ReplayFast.packedGroup 6 0x2c00f800f001a0014003884d001e00340008003047608f4004400d802a10d40094007800e002c00780030002090411f800980520dcc1b88008800f004404980510016003c120823f001a06b41ba949704d64914003400d80a200349378563001e002c0218093259e005c801823f0482065c1c9805b022230842734017804a008403c941a8013059c00480188023004400ac07d00860092008c00500fa0084036809d0b3e0044005837312be003c1ff845b0482006c33a8080802301f401280410051000e001803d0032024c00880cd04ed004667b8003a926000ca5080f1001e057400181ad008202ac0cb800d00c628e4275400180020044a498041035a000ca50801d02d2139400780cd285e41d4055807b00562622008c01124de010c0e68563059a0054a4b80c7080601340f3832100ee1c6c122800e802b00440e680d304ce0144166926f0ace15940218001079e55a4391870f001e3064108847b021e1392008c02900420f3c0078027000200c4036854106e20dcc0114001800204e40104001801a008400081cd003200540018097035a00b4180801708f6020c15e81110cde248c0178010802f08ec0074001802a003c11d8015001e084c04b847b0006034c01882f700da044c0258c4f06e60004002846b0b3e015200ac003012e06b4002830706ca13bc9d186d90e36003c028801505ee04f400b8033048a0ed40a980348067255c13a822d029202cc055928d0066011402c8fb5197a029c3498ef5069a00e45d387d8802f005417b800f273a00b400b403588f609142588d66802f4e8c38d8719033e005c122817907b9005e0598012802b00b49d1870f035a1c6c27784f9004e003c059823f0032014400b8551002a0d1ca93402d8e92003417e802d035a00d435b93a2806b003c01e81cd0032313c11d8166805b003417e803d039a1c9c016402f850653140b881c5011e3922016c2fd00321d240bd402985120ab400c40278da21d1400286f880474e7436d8145189e08ec140851f248e065a008c011089a009a008c0110896009a003c0890046030c00380a28047001c04f401f800e021200cc00700e9005e003806e802b001c0324013800e0172008c007002d003e00380188017001c00f400987f201c2003c023000e1d1c005800901b5002e01a874701ca343c17d80da800f008c028800b001e0fbc030801100260adc06480070e960924097802912ae5132003c0e50046004c0648011056e003c00583ef04b20c7415e8051026a0084127823f0d1611ec003803703f6014a009c02300120c14008800b00a2003c12c80e502660fbc09a802f0d165312004c00b001e0fbc3a5812f00110046011805101ca002c00783ef00c20c0c3a58249025e2954687884d2899003e007806701ca0042007c0e5001e00460168130801f008c010800300a20394005813500c2005401f800f01923b740bc84b32746004c027823f057a015c044848d08f602643d4400f804601440728133001604d4030884d26fa5314627810b0c0a07fc12480a906060c140178a648013008c028813500c25134004807b10990026a268061298a213406a80088017008c9bf80150022003c050806d009601dc0488cff009207fc01180a100f2012c09a8303056e0c6c075800b087e2992008c2490e96008c00780610266042c050806d012a087c426400b8116011c005832b0021008e0e8800d00c62554127817d04720084046814b004600ec6f488e114c100ee030803b0e0e00e2011c015004601a4222882e809701ec050403f802a154201dc03b1d72018c006403b80760014763403b80763b0c211804b012639ac5188007044a1bac02f80730aae3a5431b803f1f9500ee025805f00763af420c80931cd628c476485970fee1e54035403b8076012a035c753000d017e1c4806a80970e2420f804b00be030c75c8ec9092249843f987f110ba49cc00382990af2088c55e8e9480bf39ac02f8225000d017e0618e6b1d72017c764406b9d723b2467e84910916030c5df8ec280bf107c421404b9d063ae4762804b00be07bc735405f8126030c2488ec880973a0c76285a702fa06d475c858f0732107c31e81ef00960e2c73587f30126073442e80c3151601ac13a8ec900be17c4355405f8b260e6a02dc05f1db900b600a84f4800b018403f80610c2a0184002809b003d008e030801502fa0fbc1f4908b13f216d4ac9869900b6023423d8707017e021a00ac015015a003200ac0ad00c20f0c1f683ef2b16189c0118305060601843808627297a011400a802d04c60b440528d2c815b01841e1958b01f61392054d23d04e602ba053d1d7219e409c5478f968013002409540a380120e12050c0091c01027e00480b8813b00241d3409b80120d2204cc00902810256004829e8037006c118409380120b1a048c0091221022e004869c8113002410240878012258a042c0090ad101fe0048d2080eb00244e1406f801219a2036c009125d01a600488f280cb00244fe405d801227ca02cc0091259015e004893e80ab006c264404d801240fa023c009139d00fe004923a8077002430f403980122632018c009287100b600d88d28057006c30c402580120242010c0090125007e00482548033002412940178012267200ac01b0061004600489ae801726b4004c015002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31648 : (runProg 6 (evenMask 217) (s31648,get4 s31648 0) p31648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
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
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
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
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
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
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h48 h68 h70 h76 h84 h86 h88 h94 h102 h104 h106 h112 h116 h122
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s31648 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,Z7228,(R u1 Z3 1)⟩,⟨Z1023,(R Z4884 u106 106),(R Z7836 u122 122),Z1023⟩,⟨Z1897,(R Z5557 u102 102),Z1897,Z1897⟩,⟨Z2775,(R Z6566 u122 122),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z233 65),Z3866,(R Z7344 u94 94),(R u65 Z233 65)⟩,⟨Z1295,(R (R Z5023 u76 76) u102 102),Z1295,Z1295⟩,⟨Z2148,Z5729,Z2148,Z2148⟩,⟨(R u63 Z3025 63),(R Z6766 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z512,Z4314,(R Z7584 u94 94),Z512⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5148 u102 102),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2330,(R Z5966 u68 68),Z2330,Z2330⟩,⟨(R (R Z3229 u94 94) u122 122),(R (R Z6873 u68 68) u122 122),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4663 u106 106),(R Z7692 u94 94),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5374 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2540 113),Z6248,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3455,(R Z7118 u94 94),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3722,Z7248,(R u65 Z25 65)⟩,⟨Z1083,(R (R Z4940 u76 76) u86 86),Z1083,Z1083⟩,⟨(R u40 Z1938 40),Z5586,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2829,(R Z6662 u116 116),Z2829,Z2829⟩⟩,⟨⟨(R u15 Z320 15),Z3992,(R Z7392 u116 116),(R u15 Z320 15)⟩,⟨Z1322,(R Z5044 u76 76),Z1322,Z1322⟩,⟨(R Z2214 u47 47),(R Z5761 u106 106),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3073,(R Z6789 u68 68),Z3073,Z3073⟩⟩,⟨⟨Z586,Z4412,Z7623,Z586⟩,⟨(R Z1497 u94 94),Z5186,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2355,(R (R Z6018 u68 68) u116 116),Z2355,Z2355⟩,⟨(R u127 Z3257 127),Z7043,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4752 u86 86),(R (R Z7720 u94 94) u116 116),(R u15 Z763 15)⟩,⟨Z1788,(R (R Z5397 u86 86) u106 106),Z1788,Z1788⟩,⟨Z2594,Z6336,Z2594,Z2594⟩,⟨Z3524,(R Z7142 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3767,(R Z7282 u122 122),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u88 Z1162 88),(R (R Z4972 u76 76) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z5635 u106 106),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R Z2881 u24 24),(R (R Z6706 u116 116) u122 122),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4090 u76 76),(R Z7439 u94 94),(R u1 Z411 1)⟩,⟨Z1377,(R Z5082 u86 86),Z1377,Z1377⟩,⟨Z2246,(R Z5794 u102 102),Z2246,Z2246⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z6824 u68 68),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z658 79),Z4502,(R (R Z7642 u94 94) u122 122),(R u79 Z658 79)⟩,⟨Z1515,(R (R Z5331 u86 86) u102 102),Z1515,Z1515⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6146,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3291 127),Z7066,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4816,Z7743,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1819 40),Z5453,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u20 Z2662 20),Z6472,(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3572,(R Z7170 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3827,Z7303,(R u65 Z130 65)⟩,⟨Z1262,(R Z5002 u76 76),Z1262,Z1262⟩,⟨(R Z2130 u106 106),Z5686,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2961 u122 122),(R Z6746 u68 68),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z472,(R Z4254 u86 86),Z7479,Z472⟩,⟨(R u20 Z1403 20),(R Z5118 u102 102),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2276,Z5835,Z2276,Z2276⟩,⟨Z3182,(R Z6842 u68 68),Z3182,Z3182⟩⟩,⟨⟨(R u70 Z706 70),Z4578,(R Z7675 u116 116),(R u70 Z706 70)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5353 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2524 49),Z6194,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3392,Z7099,Z3392,Z3392⟩⟩,⟨⟨(R Z964 u84 84),Z4860,(R (R Z7767 u116 116) u122 122),(R Z964 u84 84)⟩,⟨Z1838,Z5532,Z1838,Z1838⟩,⟨(R u113 Z2739 113),(R (R Z6522 u94 94) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3615,(R Z7191 u94 94),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3668,Z7234,(R u1 Z7 1)⟩,⟨Z1032,Z4897,(R Z7842 u122 122),Z1032⟩,⟨(R Z1919 u102 102),Z5563,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2779,Z6588,Z2779,Z2779⟩⟩,⟨⟨(R u70 Z275 70),Z3875,(R (R Z7352 u94 94) u122 122),(R u70 Z275 70)⟩,⟨Z1299,(R (R Z5028 u76 76) u102 102),Z1299,Z1299⟩,⟨Z2152,(R Z5736 u106 106),Z2152,Z2152⟩,⟨(R u63 Z3037 63),(R Z6770 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4332,Z7589,(R u79 Z550 79)⟩,⟨Z1452,Z5156,Z1452,Z1452⟩,⟨Z2341,(R Z5978 u68 68),Z2341,Z2341⟩,⟨(R u63 Z3238 63),(R (R Z6877 u68 68) u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4700,(R (R Z7696 u94 94) u122 122),(R u79 Z748 79)⟩,⟨Z1712,(R Z5380 u86 86),Z1712,Z1712⟩,⟨(R u49 Z2544 49),Z6264,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3463,(R Z7123 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,Z7253,(R u65 Z29 65)⟩,⟨(R (R Z1100 u6 6) u24 24),(R (R Z4944 u76 76) u86 86),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨(R u40 Z1984 40),Z5598,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u127 Z2841 127),(R Z6672 u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4012,Z7413,(R u79 Z335 79)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5054 u76 76),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2224,Z5767,Z2224,Z2224⟩,⟨Z3091,(R (R Z6807 u68 68) u94 94),Z3091,Z3091⟩⟩,⟨⟨Z591,Z4422,Z7628,Z591⟩,⟨Z1503,(R Z5315 u86 86),Z1503,Z1503⟩,⟨(R u48 Z2359 48),Z6102,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 Z3261 127),(R Z7050 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4785 u86 86),(R Z7725 u94 94),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1798,(R (R Z5402 u86 86) u106 106),Z1798,Z1798⟩,⟨(R u49 Z2607 49),Z6416,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3530,Z7158,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,(R Z7286 u122 122),(R u65 Z70 65)⟩,⟨(R u88 Z1217 88),(R Z4980 u76 76),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u40 Z2042 40),(R Z5654 u102 102),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2912,(R Z6731 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z434 65),(R Z4100 u76 76),(R (R Z7443 u94 94) u122 122),(R u65 Z434 65)⟩,⟨Z1388,(R Z5087 u86 86),Z1388,Z1388⟩,⟨Z2251,(R (R Z5799 u102 102) u106 106),Z2251,Z2251⟩,⟨(R u63 Z3140 63),(R (R Z6828 u68 68) u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z671,Z4522,Z7648,Z671⟩,⟨Z1519,(R Z5337 u86 86),Z1519,Z1519⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6158 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3297 127),(R Z7071 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u20 Z877 20),Z4823,Z7755,(R u20 Z877 20)⟩,⟨(R u40 Z1825 40),Z5471,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2668,(R Z6481 u116 116),Z2668,Z2668⟩,⟨Z3579,Z7175,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3831,(R Z7321 u94 94),(R u20 Z158 20)⟩,⟨Z1268,(R Z5009 u76 76),Z1268,Z1268⟩,⟨Z2135,(R Z5708 u102 102),Z2135,Z2135⟩,⟨Z2978,(R Z6751 u68 68),Z2978,Z2978⟩⟩,⟨⟨Z482,(R Z4270 u86 86),Z7484,Z482⟩,⟨(R u20 Z1408 20),Z5130,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5842 u106 106),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3196,(R Z6846 u68 68),Z3196,Z3196⟩⟩,⟨⟨(R u70 Z715 70),(R Z4590 u102 102),(R Z7679 u116 116),(R u70 Z715 70)⟩,⟨(R Z1628 u24 24),(R Z5360 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2528 113),Z6202,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3412,(R Z7104 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z969,Z4866,(R Z7794 u116 116),Z969⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5541,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2753,(R Z6528 u94 94),Z2753,Z2753⟩,⟨Z3619,Z7197,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3697,(R Z7238 u94 94),(R u1 Z14 1)⟩,⟨Z1063,(R Z4910 u76 76),(R (R Z7847 u116 116) u122 122),Z1063⟩,⟨(R u40 Z1925 40),(R Z5569 u106 106),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R Z2801 u86 86),Z6610,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u86 86) u102 102),Z3882,Z7360,(R (R (R u70 Z296 70) u86 86) u102 102)⟩,⟨Z1303,(R Z5033 u76 76),Z1303,Z1303⟩,⟨Z2156,Z5751,Z2156,Z2156⟩,⟨(R u127 Z3051 127),(R (R Z6776 u68 68) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4362,(R Z7594 u116 116),(R u79 Z557 79)⟩,⟨Z1471,(R Z5160 u102 102),Z1471,Z1471⟩,⟨Z2345,(R Z5990 u68 68),Z2345,Z2345⟩,⟨(R u127 Z3249 127),(R (R Z6881 u68 68) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4740 u76 76),(R (R Z7702 u94 94) u116 116),(R u79 Z752 79)⟩,⟨Z1736,(R (R Z5384 u86 86) u102 102),Z1736,Z1736⟩,⟨(R u49 Z2548 49),(R Z6282 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3491,(R (R Z7127 u94 94) u122 122),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R Z7262 u116 116),(R u65 Z34 65)⟩,⟨Z1148,(R (R Z4950 u76 76) u86 86),Z1148,Z1148⟩,⟨(R Z2024 u104 104),Z5606,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2850 127),Z6682,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4046,Z7424,(R u79 Z344 79)⟩,⟨Z1343,(R Z5074 u86 86),Z1343,Z1343⟩,⟨Z2236,(R Z5773 u106 106),Z2236,Z2236⟩,⟨Z3097,(R (R Z6815 u68 68) u116 116),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z622 15),Z4458,(R Z7632 u122 122),(R u15 Z622 15)⟩,⟨Z1507,(R (R Z5320 u86 86) u106 106),Z1507,Z1507⟩,⟨(R u48 Z2363 48),Z6112,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7055,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4789 u86 86),(R (R Z7729 u94 94) u122 122),(R (R Z810 u76 76) u112 112)⟩,⟨Z1808,(R Z5409 u86 86),Z1808,Z1808⟩,⟨(R u113 Z2634 113),(R Z6440 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3540,(R Z7162 u122 122),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3811,(R Z7290 u116 116),(R u1 Z91 1)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z4988 u76 76),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u48 (R u40 Z2048 40) 48),Z5661,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u49 Z2921 49),(R Z6736 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4126 u86 86),Z7449,(R u65 Z446 65)⟩,⟨Z1393,Z5105,Z1393,Z1393⟩,⟨(R u48 Z2255 48),(R Z5808 u102 102),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u127 Z3154 127),(R (R Z6833 u68 68) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z692 u6 6),Z4550,Z7655,(R Z692 u6 6)⟩,⟨Z1526,(R Z5341 u86 86),Z1526,Z1526⟩,⟨(R u48 (R u40 Z2468 40) 48),(R Z6166 u122 122),(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨Z3320,Z7077,Z3320,Z3320⟩⟩,⟨⟨(R Z914 u84 84),Z4848,Z7759,(R Z914 u84 84)⟩,⟨(R u40 Z1830 40),(R Z5493 u106 106),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2707 49),Z6488,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3595,Z7179,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z194,Z3847,Z7333,Z194⟩,⟨Z1286,(R Z5013 u76 76),Z1286,Z1286⟩,⟨Z2140,Z5716,Z2140,Z2140⟩,⟨Z2987,(R Z6755 u68 68),Z2987,Z2987⟩⟩,⟨⟨Z491,(R Z4282 u86 86),(R Z7567 u94 94),Z491⟩,⟨(R u20 Z1412 20),Z5137,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2313,(R Z5851 u106 106),Z2313,Z2313⟩,⟨Z3203,(R Z6854 u68 68),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z728 15),Z4626,Z7683,(R u15 Z728 15)⟩,⟨(R u88 Z1649 88),(R (R Z5364 u86 86) u102 102),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2532 113),Z6218,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3432,Z7108,Z3432,Z3432⟩⟩,⟨⟨(R u20 Z978 20),(R Z4871 u102 102),(R Z7812 u116 116),(R u20 Z978 20)⟩,⟨Z1871,Z5546,Z1871,Z1871⟩,⟨Z2762,Z6540,Z2762,Z2762⟩,⟨Z3635,Z7215,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R Z7244 u94 94),(R u65 Z21 65)⟩,⟨(R Z1072 u86 86),(R Z4920 u76 76),(R Z7851 u122 122),(R Z1072 u86 86)⟩,⟨Z1930,Z5579,Z1930,Z1930⟩,⟨(R (R Z2805 u86 86) u102 102),Z6624,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z300,(R Z3976 u76 76),Z7375,Z300⟩,⟨Z1307,(R (R Z5039 u76 76) u106 106),Z1307,Z1307⟩,⟨Z2204,(R Z5756 u102 102),Z2204,Z2204⟩,⟨(R u127 Z3062 127),(R Z6783 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z579,Z4384,Z7610,Z579⟩,⟨Z1493,Z5169,Z1493,Z1493⟩,⟨(R u48 Z2350 48),(R Z5998 u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3253 127),Z7038,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4744 u76 76) u106 106),(R Z7708 u94 94),(R u15 Z759 15)⟩,⟨(R Z1762 u106 106),(R (R Z5390 u86 86) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2573 113),Z6302,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3510,Z7133,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,Z7270,(R u1 Z39 1)⟩,⟨(R u88 Z1156 88),(R Z4968 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2029,Z5615,Z2029,Z2029⟩,⟨Z2860,Z6696,Z2860,Z2860⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R Z4062 u76 76),Z7432,(R (R Z374 u6 6) u24 24)⟩,⟨Z1370,(R Z5078 u86 86),Z1370,Z1370⟩,⟨Z2241,Z5787,Z2241,Z2241⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6819 u68 68),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z647 79),Z4476,(R Z7638 u94 94),(R u79 Z647 79)⟩,⟨Z1511,(R Z5327 u86 86),Z1511,Z1511⟩,⟨Z2367,Z6130,Z2367,Z2367⟩,⟨(R u63 Z3271 63),Z7062,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4796 u86 86),Z7736,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1814,(R Z5417 u86 86),Z1814,Z1814⟩,⟨Z2652,Z6454,Z2652,Z2652⟩,⟨Z3557,(R Z7166 u122 122),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3817,(R Z7296 u94 94),(R u65 Z126 65)⟩,⟨Z1236,(R (R Z4993 u76 76) u102 102),Z1236,Z1236⟩,⟨Z2084,Z5669,Z2084,Z2084⟩,⟨(R u113 Z2953 113),(R Z6742 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4154 u102 102),(R Z7458 u116 116),(R u65 Z452 65)⟩,⟨(R u20 Z1399 20),Z5113,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u48 Z2259 48),(R Z5817 u106 106),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 Z3165 127),(R (R Z6837 u68 68) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z696 u6 6),(R Z4562 u106 106),(R Z7664 u116 116),(R Z696 u6 6)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5349 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2511 49),Z6174,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3326,(R Z7081 u122 122),Z3326,Z3326⟩⟩,⟨⟨Z935,(R Z4852 u106 106),(R Z7763 u116 116),Z935⟩,⟨Z1834,Z5522,Z1834,Z1834⟩,⟨(R u113 Z2731 113),(R Z6500 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3603,(R Z7185 u116 116),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3860,(R Z7340 u116 116),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1290,(R Z5019 u76 76),Z1290,Z1290⟩,⟨Z2144,(R Z5722 u102 102),Z2144,Z2144⟩,⟨Z2991,(R (R Z6761 u68 68) u116 116),Z2991,Z2991⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4306 u86 86),(R Z7579 u94 94),(R (R Z508 u76 76) u106 106)⟩,⟨Z1424,(R Z5141 u106 106),Z1424,Z1424⟩,⟨Z2326,(R Z5942 u116 116),Z2326,Z2326⟩,⟨(R (R Z3225 u94 94) u122 122),(R Z6861 u68 68),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4649 u106 106),(R Z7687 u122 122),(R u15 Z738 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5370 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2536 113),Z6226,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3437,Z7114,Z3437,Z3437⟩⟩,⟨⟨(R u20 Z985 20),Z4880,(R (R Z7816 u116 116) u122 122),(R u20 Z985 20)⟩,⟨Z1887,(R Z5551 u102 102),Z1887,Z1887⟩,⟨Z2768,Z6556,Z2768,Z2768⟩,⟨Z3642,Z7223,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,Z7229,(R u1 Z4 1)⟩,⟨Z1025,(R Z4886 u106 106),(R Z7837 u116 116),Z1025⟩,⟨Z1911,(R Z5558 u102 102),Z1911,Z1911⟩,⟨Z2776,(R Z6568 u122 122),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z237 65),Z3868,(R Z7345 u94 94),(R u65 Z237 65)⟩,⟨Z1296,(R (R Z5024 u76 76) u102 102),Z1296,Z1296⟩,⟨Z2149,Z5730,Z2149,Z2149⟩,⟨(R u63 Z3030 63),(R Z6767 u68 68),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4318,(R (R Z7585 u94 94) u116 116),(R u15 Z518 15)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5149,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2338,(R Z5968 u68 68),Z2338,Z2338⟩,⟨(R u63 Z3232 63),(R Z6874 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4664 u106 106),(R Z7693 u94 94),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5375 u86 86) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,(R Z6252 u94 94),Z2541,Z2541⟩,⟨Z3456,(R Z7119 u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3733,Z7249,(R u65 Z26 65)⟩,⟨Z1085,(R (R Z4941 u76 76) u86 86),Z1085,Z1085⟩,⟨Z1941,Z5587,Z1941,Z1941⟩,⟨(R u127 Z2834 127),(R Z6664 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4000,(R Z7394 u122 122),(R u79 Z328 79)⟩,⟨Z1328,(R Z5045 u76 76),Z1328,Z1328⟩,⟨Z2217,Z5762,Z2217,Z2217⟩,⟨Z3085,(R (R Z6790 u68 68) u116 116),Z3085,Z3085⟩⟩,⟨⟨Z588,Z4414,Z7625,Z588⟩,⟨Z1499,Z5190,Z1499,Z1499⟩,⟨Z2356,(R (R Z6020 u68 68) u116 116),Z2356,Z2356⟩,⟨(R u127 Z3258 127),Z7047,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4759 u102 102),(R (R Z7722 u94 94) u122 122),(R u15 Z764 15)⟩,⟨Z1789,(R (R Z5398 u86 86) u106 106),Z1789,Z1789⟩,⟨(R u49 Z2595 49),(R Z6338 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3525,Z7148,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3769,Z7283,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1174,(R Z4973 u76 76),Z1174,Z1174⟩,⟨(R u48 (R u40 Z2038 40) 48),Z5650,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u88 Z2889 88),(R (R Z6708 u116 116) u122 122),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4092 u76 76),(R Z7440 u94 94),(R u1 Z414 1)⟩,⟨Z1381,(R Z5083 u86 86),Z1381,Z1381⟩,⟨(R u48 Z2247 48),(R Z5795 u102 102),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3124,(R Z6825 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z659 79),Z4510,Z7644,(R u79 Z659 79)⟩,⟨Z1516,(R (R Z5333 u86 86) u106 106),Z1516,Z1516⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z6148,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3292 127),(R Z7067 u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z864,(R Z4817 u102 102),(R Z7745 u116 116),Z864⟩,⟨Z1821,Z5463,Z1821,Z1821⟩,⟨(R u20 Z2665 20),Z6474,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3575,(R (R Z7171 u116 116) u122 122),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3828,(R Z7304 u116 116),(R Z139 u68 68)⟩,⟨Z1264,(R (R Z5003 u76 76) u102 102),Z1264,Z1264⟩,⟨(R Z2131 u106 106),(R Z5690 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2966,(R (R Z6747 u68 68) u122 122),Z2966,Z2966⟩⟩,⟨⟨Z475,(R Z4258 u86 86),(R Z7480 u116 116),Z475⟩,⟨Z1404,Z5127,Z1404,Z1404⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z5836,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3188,(R Z6843 u68 68),Z3188,Z3188⟩⟩,⟨⟨(R u70 Z708 70),Z4580,Z7676,(R u70 Z708 70)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5354 u86 86) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2525 113),Z6196,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3394,Z7101,Z3394,Z3394⟩⟩,⟨⟨(R Z965 u84 84),(R Z4861 u106 106),(R Z7768 u122 122),(R Z965 u84 84)⟩,⟨Z1846,(R Z5533 u102 102),Z1846,Z1846⟩,⟨(R u113 Z2743 113),(R (R Z6524 u94 94) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3616,Z7192,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3689,(R Z7235 u116 116),(R u1 Z8 1)⟩,⟨Z1038,Z4901,Z7844,Z1038⟩,⟨(R Z1920 u102 102),Z5564,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2781,(R Z6590 u116 116),Z2781,Z2781⟩⟩,⟨⟨(R u70 Z284 70),Z3879,Z7354,(R u70 Z284 70)⟩,⟨Z1300,(R (R Z5029 u76 76) u106 106),Z1300,Z1300⟩,⟨Z2153,(R Z5737 u106 106),Z2153,Z2153⟩,⟨(R u127 Z3045 127),(R Z6771 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4342 u106 106),Z7591,(R u79 Z551 79)⟩,⟨Z1464,(R Z5157 u102 102),Z1464,Z1464⟩,⟨Z2342,(R Z5982 u68 68),Z2342,Z2342⟩,⟨(R u63 Z3241 63),(R (R Z6878 u68 68) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4726,(R Z7697 u94 94),(R u79 Z749 79)⟩,⟨Z1733,(R Z5381 u86 86),Z1733,Z1733⟩,⟨(R u49 Z2545 49),Z6272,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3465,(R Z7124 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,(R Z7254 u116 116),(R u65 Z30 65)⟩,⟨(R (R Z1102 u6 6) u24 24),(R (R (R Z4945 u76 76) u86 86) u106 106),(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨Z2015,(R Z5599 u102 102),Z2015,Z2015⟩,⟨(R u127 Z2846 127),Z6674,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4014 u102 102),(R Z7420 u116 116),(R u79 Z340 79)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5055 u76 76),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2225,(R Z5769 u106 106),Z2225,Z2225⟩,⟨Z3094,(R Z6808 u68 68),Z3094,Z3094⟩⟩,⟨⟨Z618,Z4432,(R Z7629 u122 122),Z618⟩,⟨Z1504,(R Z5316 u86 86),Z1504,Z1504⟩,⟨(R u48 Z2360 48),Z6104,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3263 127),Z7051,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4786 u86 86),(R (R Z7726 u94 94) u122 122),(R u79 Z786 79)⟩,⟨Z1799,(R Z5405 u86 86),Z1799,Z1799⟩,⟨(R u49 Z2610 49),Z6430,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3531,Z7159,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,(R Z7287 u116 116),(R u65 Z71 65)⟩,⟨(R u88 Z1218 88),(R Z4981 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u48 (R u40 Z2044 40) 48),Z5655,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u49 Z2914 49),(R Z6732 u68 68),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4112 u76 76),Z7445,(R u65 Z437 65)⟩,⟨Z1389,(R Z5093 u102 102),Z1389,Z1389⟩,⟨Z2252,(R (R Z5800 u102 102) u106 106),Z2252,Z2252⟩,⟨(R u127 Z3151 127),(R (R Z6829 u68 68) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z677,Z4524,(R Z7649 u116 116),Z677⟩,⟨Z1520,(R Z5338 u86 86),Z1520,Z1520⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6160 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3299 127),Z7072,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z889,Z4824,(R Z7756 u116 116),Z889⟩,⟨Z1826,Z5472,Z1826,Z1826⟩,⟨Z2700,(R Z6482 u116 116),Z2700,Z2700⟩,⟨Z3589,Z7176,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3832,Z7330,(R u20 Z160 20)⟩,⟨Z1282,(R Z5010 u76 76),Z1282,Z1282⟩,⟨Z2137,Z5709,Z2137,Z2137⟩,⟨Z2981,(R Z6752 u68 68),Z2981,Z2981⟩⟩,⟨⟨Z483,(R Z4274 u86 86),(R Z7485 u122 122),Z483⟩,⟨(R u20 Z1409 20),(R Z5131 u106 106),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z5844 u106 106),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3197,(R (R Z6847 u68 68) u122 122),Z3197,Z3197⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4594 u102 102) u106 106),Z7680,(R Z720 u94 94)⟩,⟨Z1629,(R Z5361 u86 86),Z1629,Z1629⟩,⟨(R u113 Z2529 113),Z6204,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3417,Z7105,Z3417,Z3417⟩⟩,⟨⟨(R u20 Z972 20),Z4867,(R (R Z7795 u116 116) u122 122),(R u20 Z972 20)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5542 u102 102),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨Z2756,(R (R Z6530 u94 94) u122 122),Z2756,Z2756⟩,⟨Z3620,Z7198,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3699,(R Z7239 u94 94),(R u1 Z18 1)⟩,⟨Z1064,(R (R Z4912 u76 76) u102 102),(R Z7848 u122 122),Z1064⟩,⟨(R u40 Z1926 40),(R Z5570 u106 106),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6616,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R (R (R u70 Z297 70) u86 86) u102 102),Z3883,(R Z7361 u122 122),(R (R (R u70 Z297 70) u86 86) u102 102)⟩,⟨Z1304,(R Z5034 u76 76),Z1304,Z1304⟩,⟨Z2159,Z5752,Z2159,Z2159⟩,⟨(R u127 Z3056 127),(R Z6777 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4366,Z7595,(R Z562 u76 76)⟩,⟨Z1490,(R Z5162 u102 102),Z1490,Z1490⟩,⟨Z2347,(R Z5992 u68 68),Z2347,Z2347⟩,⟨(R u127 Z3250 127),(R (R (R Z6882 u68 68) u116 116) u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4741 u76 76),(R Z7703 u94 94),(R u79 Z753 79)⟩,⟨Z1737,(R (R Z5387 u86 86) u102 102),Z1737,Z1737⟩,⟨(R u49 Z2549 49),(R Z6284 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3493,Z7129,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z35,Z3759,Z7263,Z35⟩,⟨(R Z1151 u24 24),(R (R Z4951 u76 76) u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2025 u104 104),Z5607,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2852 127),(R Z6686 u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4050 u76 76),Z7425,(R u79 Z346 79)⟩,⟨Z1364,(R Z5075 u86 86),Z1364,Z1364⟩,⟨Z2237,Z5777,Z2237,Z2237⟩,⟨Z3107,(R Z6816 u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z634 15),Z4460,(R Z7633 u94 94),(R u15 Z634 15)⟩,⟨Z1508,(R Z5324 u86 86),Z1508,Z1508⟩,⟨(R u48 Z2364 48),Z6120,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3268 63),Z7056,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4790 u86 86) u102 102),(R (R Z7730 u94 94) u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1809,(R Z5411 u86 86),Z1809,Z1809⟩,⟨(R u113 Z2635 113),(R Z6448 u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3542,Z7163,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R (R Z7291 u116 116) u122 122),(R u1 Z92 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4989 u76 76),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u48 (R u40 Z2050 40) 48),Z5662,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u49 Z2930 49),(R (R Z6737 u68 68) u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4130,(R Z7450 u116 116),(R u65 Z447 65)⟩,⟨Z1394,(R Z5106 u102 102),Z1394,Z1394⟩,⟨Z2256,(R Z5810 u102 102),Z2256,Z2256⟩,⟨(R u127 Z3162 127),(R (R Z6834 u68 68) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z693 u6 6),(R Z4554 u102 102),(R Z7657 u116 116),(R Z693 u6 6)⟩,⟨Z1553,(R (R Z5343 u86 86) u102 102),Z1553,Z1553⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6168 u122 122),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3322,Z7078,Z3322,Z3322⟩⟩,⟨⟨(R Z915 u86 86),Z4849,(R Z7760 u116 116),(R Z915 u86 86)⟩,⟨(R u40 Z1831 40),Z5509,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2713 49),(R Z6490 u122 122),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3596,Z7180,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3848,Z7334,(R u1 Z206 1)⟩,⟨Z1287,(R (R Z5014 u76 76) u106 106),Z1287,Z1287⟩,⟨Z2141,(R Z5717 u102 102),Z2141,Z2141⟩,⟨Z2988,(R Z6756 u68 68),Z2988,Z2988⟩⟩,⟨⟨Z502,(R Z4290 u86 86),Z7573,Z502⟩,⟨Z1413,Z5138,Z1413,Z1413⟩,⟨(R Z2316 u47 47),(R Z5852 u106 106),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3211,(R (R Z6855 u68 68) u122 122),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z731 15),Z4638,(R Z7684 u122 122),(R u15 Z731 15)⟩,⟨(R u88 Z1650 88),(R Z5365 u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2533 113),Z6220,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3433,Z7110,Z3433,Z3433⟩⟩,⟨⟨(R u20 Z979 20),(R Z4873 u102 102),Z7813,(R u20 Z979 20)⟩,⟨Z1873,Z5548,Z1873,Z1873⟩,⟨Z2763,Z6546,Z2763,Z2763⟩,⟨Z3637,(R Z7216 u94 94),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R (R Z7245 u94 94) u116 116),(R u65 Z22 65)⟩,⟨(R Z1074 u86 86),(R (R Z4937 u76 76) u86 86),(R (R Z7852 u116 116) u122 122),(R Z1074 u86 86)⟩,⟨Z1932,Z5580,Z1932,Z1932⟩,⟨Z2806,(R Z6628 u122 122),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z308 15),Z3978,(R Z7387 u122 122),(R u15 Z308 15)⟩,⟨Z1308,(R (R Z5040 u76 76) u106 106),Z1308,Z1308⟩,⟨(R Z2210 u47 47),(R Z5758 u102 102),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 Z3063 127),(R Z6784 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z580,(R Z4386 u102 102),(R Z7620 u116 116),Z580⟩,⟨(R Z1494 u94 94),(R Z5173 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u48 Z2351 48),(R Z6000 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3254 127),Z7040,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4745 u76 76),(R (R Z7709 u94 94) u116 116),(R u15 Z760 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5394 u86 86),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2574 113),Z6304,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3515,(R Z7134 u116 116),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,Z7278,(R u1 Z43 1)⟩,⟨(R u88 Z1158 88),(R Z4969 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R (R Z5618 u102 102) u106 106),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u40 Z2862 40),(R Z6700 u122 122),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R Z4074 u76 76),(R Z7434 u94 94),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1371,(R (R Z5079 u86 86) u102 102),Z1371,Z1371⟩,⟨Z2242,(R (R Z5789 u102 102) u106 106),Z2242,Z2242⟩,⟨(R Z3120 u122 122),(R Z6820 u68 68),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4478 u102 102),(R Z7639 u94 94),(R u79 Z648 79)⟩,⟨Z1512,(R Z5328 u86 86),Z1512,Z1512⟩,⟨Z2368,Z6132,Z2368,Z2368⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7063,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4797 u86 86),(R Z7738 u116 116),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1815,Z5419,Z1815,Z1815⟩,⟨(R u20 Z2654 20),Z6460,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3559,(R Z7167 u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3820,Z7297,(R u65 Z127 65)⟩,⟨Z1257,(R (R Z4995 u76 76) u106 106),Z1257,Z1257⟩,⟨Z2107,Z5671,Z2107,Z2107⟩,⟨(R u113 Z2955 113),(R Z6743 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z455,Z4178,Z7459,Z455⟩,⟨Z1400,Z5114,Z1400,Z1400⟩,⟨(R u48 Z2260 48),(R Z5818 u106 106),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u127 Z3166 127),(R (R (R Z6838 u68 68) u94 94) u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z697 u6 6),(R Z4564 u106 106),Z7665,(R Z697 u6 6)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5350 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2514 49),Z6182,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3327,(R Z7096 u94 94),Z3327,Z3327⟩⟩,⟨⟨Z960,Z4857,Z7764,Z960⟩,⟨(R u40 Z1835 40),(R Z5525 u106 106),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2732 113),(R Z6504 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3604,Z7186,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3861,Z7341,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1292,(R Z5020 u76 76),Z1292,Z1292⟩,⟨Z2145,(R Z5723 u102 102),Z2145,Z2145⟩,⟨(R u63 Z3019 63),(R Z6762 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4308 u86 86),(R Z7580 u94 94),(R (R Z509 u76 76) u106 106)⟩,⟨Z1427,Z5145,Z1427,Z1427⟩,⟨Z2327,(R Z5960 u68 68),Z2327,Z2327⟩,⟨(R (R Z3226 u94 94) u122 122),(R (R Z6862 u68 68) u122 122),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4651 u106 106),(R Z7688 u94 94),(R (R u15 Z741 15) u47 47)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5371 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),(R Z6230 u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3451,(R Z7115 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u20 Z986 20),Z4881,(R Z7817 u122 122),(R u20 Z986 20)⟩,⟨Z1891,(R (R Z5552 u102 102) u106 106),Z1891,Z1891⟩,⟨Z2769,(R Z6558 u116 116),Z2769,Z2769⟩,⟨Z3644,(R Z7224 u116 116),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,Z7230,(R u1 Z5 1)⟩,⟨Z1027,(R Z4888 u106 106),(R Z7839 u122 122),Z1027⟩,⟨Z1912,(R Z5559 u106 106),Z1912,Z1912⟩,⟨Z2777,Z6580,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z238 65),Z3873,(R (R Z7350 u94 94) u116 116),(R u65 Z238 65)⟩,⟨Z1297,(R (R Z5026 u76 76) u102 102),Z1297,Z1297⟩,⟨Z2150,Z5731,Z2150,Z2150⟩,⟨(R u63 Z3035 63),(R (R Z6768 u68 68) u94 94),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4322,(R Z7586 u94 94),(R u15 Z519 15)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5154,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2339,(R Z5970 u68 68),Z2339,Z2339⟩,⟨(R u63 Z3233 63),(R (R Z6875 u68 68) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4668 u106 106),(R (R Z7694 u94 94) u116 116),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5376 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2542 49),Z6256,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3458,(R Z7120 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3735,Z7251,(R u65 Z27 65)⟩,⟨Z1094,(R (R Z4942 u76 76) u86 86),Z1094,Z1094⟩,⟨Z1977,(R Z5591 u106 106),Z1977,Z1977⟩,⟨(R u127 Z2837 127),Z6666,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4002,(R Z7395 u116 116),(R u79 Z331 79)⟩,⟨(R Z1335 u94 94),(R Z5046 u76 76),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2219,Z5765,Z2219,Z2219⟩,⟨Z3086,(R Z6791 u68 68),Z3086,Z3086⟩⟩,⟨⟨Z589,Z4416,(R Z7626 u122 122),Z589⟩,⟨Z1501,Z5191,Z1501,Z1501⟩,⟨Z2357,(R (R Z6025 u68 68) u122 122),Z2357,Z2357⟩,⟨(R u127 Z3259 127),Z7048,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4760,(R Z7723 u94 94),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1796,(R (R Z5400 u86 86) u106 106),Z1796,Z1796⟩,⟨(R u49 Z2597 49),(R Z6348 u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3527,(R Z7149 u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3771,(R Z7284 u116 116),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1181,(R Z4976 u76 76),Z1181,Z1181⟩,⟨(R u48 (R u40 Z2039 40) 48),Z5652,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u88 Z2900 88),(R Z6710 u122 122),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4096 u76 76) u106 106),(R (R Z7441 u94 94) u116 116),(R u1 Z415 1)⟩,⟨Z1382,(R Z5085 u86 86),Z1382,Z1382⟩,⟨(R u48 Z2248 48),(R (R Z5796 u102 102) u106 106),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u63 Z3127 63),(R (R Z6826 u68 68) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4518 u102 102),Z7646,(R u79 Z660 79)⟩,⟨Z1517,(R Z5334 u86 86),Z1517,Z1517⟩,⟨(R (R Z2399 u102 102) u106 106),Z6150,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3294 127),Z7069,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u20 Z875 20),Z4818,Z7746,(R u20 Z875 20)⟩,⟨Z1822,(R Z5464 u102 102),Z1822,Z1822⟩,⟨(R u20 Z2666 20),Z6476,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3577,(R Z7172 u122 122),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3829,Z7305,(R u20 Z149 20)⟩,⟨Z1265,(R Z5004 u76 76),Z1265,Z1265⟩,⟨(R Z2133 u106 106),(R Z5692 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2976,(R Z6748 u68 68),Z2976,Z2976⟩⟩,⟨⟨Z478,(R Z4262 u86 86),Z7481,Z478⟩,⟨(R u20 Z1405 20),Z5128,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5840 u106 106),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3194,(R Z6844 u68 68),Z3194,Z3194⟩⟩,⟨⟨Z710,Z4584,(R Z7677 u122 122),Z710⟩,⟨Z1606,(R Z5355 u86 86),Z1606,Z1606⟩,⟨(R u113 Z2526 113),Z6198,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3395,Z7102,Z3395,Z3395⟩⟩,⟨⟨(R Z966 u84 84),Z4863,(R Z7788 u116 116),(R Z966 u84 84)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5535 u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2744 113),(R Z6525 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3617,Z7193,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3690,Z7236,(R u1 Z9 1)⟩,⟨Z1046,Z4902,(R Z7845 u122 122),Z1046⟩,⟨(R Z1922 u102 102),(R Z5566 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2790,Z6596,Z2790,Z2790⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z3880,Z7356,(R (R u70 Z294 70) u86 86)⟩,⟨Z1301,(R Z5030 u76 76),Z1301,Z1301⟩,⟨Z2154,Z5746,Z2154,Z2154⟩,⟨(R u127 Z3049 127),(R Z6774 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4358,Z7592,(R u79 Z555 79)⟩,⟨Z1465,(R (R Z5158 u102 102) u106 106),Z1465,Z1465⟩,⟨Z2343,(R (R Z5985 u68 68) u94 94),Z2343,Z2343⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6879 u68 68),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4735 u76 76) u86 86),(R Z7700 u94 94),(R u79 Z750 79)⟩,⟨Z1734,(R (R Z5382 u86 86) u102 102),Z1734,Z1734⟩,⟨(R u49 Z2546 49),Z6276,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3467,(R (R Z7125 u94 94) u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3745,Z7255,(R u65 Z31 65)⟩,⟨Z1129,(R (R Z4946 u76 76) u86 86),Z1129,Z1129⟩,⟨Z2016,Z5600,Z2016,Z2016⟩,⟨(R u127 Z2847 127),(R Z6678 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4018,(R Z7422 u122 122),(R u79 Z341 79)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5056 u76 76),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2230,(R Z5771 u106 106),Z2230,Z2230⟩,⟨Z3095,(R Z6812 u68 68),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z620 15),Z4438,(R Z7630 u116 116),(R u15 Z620 15)⟩,⟨Z1505,(R Z5317 u86 86),Z1505,Z1505⟩,⟨(R u48 Z2361 48),Z6108,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3265 63),(R Z7052 u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4787 u86 86),(R (R Z7727 u94 94) u116 116),(R u79 Z787 79)⟩,⟨Z1800,(R Z5406 u86 86),Z1800,Z1800⟩,⟨(R u113 Z2632 113),Z6436,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3536,(R Z7160 u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z88,Z3794,Z7288,Z88⟩,⟨(R u88 Z1228 88),(R (R Z4982 u76 76) u102 102),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z5656 u106 106),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u49 Z2917 49),(R Z6733 u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4116 u76 76),Z7447,(R u65 Z440 65)⟩,⟨Z1390,Z5103,Z1390,Z1390⟩,⟨(R u48 Z2253 48),(R (R Z5801 u102 102) u106 106),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u127 Z3152 127),(R (R Z6830 u68 68) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z681,Z4542,Z7650,Z681⟩,⟨Z1521,(R Z5339 u86 86),Z1521,Z1521⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6162,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,Z7074,Z3317,Z3317⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z4831 u106 106),Z7757,(R (R Z911 u84 84) u86 86)⟩,⟨Z1828,(R (R Z5474 u102 102) u106 106),Z1828,Z1828⟩,⟨(R u49 Z2701 49),(R Z6484 u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3591,(R Z7177 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3842,(R Z7331 u122 122),(R u20 Z161 20)⟩,⟨Z1283,(R Z5011 u76 76),Z1283,Z1283⟩,⟨Z2138,Z5714,Z2138,Z2138⟩,⟨Z2984,(R (R Z6753 u68 68) u94 94),Z2984,Z2984⟩⟩,⟨⟨Z484,(R Z4276 u86 86),(R Z7486 u116 116),Z484⟩,⟨Z1410,Z5135,Z1410,Z1410⟩,⟨Z2295,(R Z5846 u106 106),Z2295,Z2295⟩,⟨Z3200,(R Z6851 u68 68),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z726 15),(R Z4610 u102 102),(R Z7681 u122 122),(R u15 Z726 15)⟩,⟨(R Z1630 u24 24),(R Z5362 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2530 113),Z6210,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3418,(R Z7106 u122 122),Z3418,Z3418⟩⟩,⟨⟨(R u20 Z973 20),(R Z4868 u102 102),(R Z7809 u116 116),(R u20 Z973 20)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z5543,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨Z2757,(R (R Z6532 u94 94) u122 122),Z2757,Z2757⟩,⟨Z3632,(R Z7199 u116 116),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3704,(R Z7240 u94 94),(R u65 Z19 65)⟩,⟨(R Z1070 u86 86),(R Z4918 u76 76),(R Z7849 u116 116),(R Z1070 u86 86)⟩,⟨(R u40 Z1927 40),(R Z5571 u106 106),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6618 u116 116),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R (R (R u70 Z298 70) u86 86) u102 102),Z3885,(R Z7367 u116 116),(R (R (R u70 Z298 70) u86 86) u102 102)⟩,⟨Z1305,(R (R Z5036 u76 76) u106 106),Z1305,Z1305⟩,⟨Z2189,(R Z5753 u102 102),Z2189,Z2189⟩,⟨(R u127 Z3057 127),(R Z6781 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z567,Z4374,(R Z7596 u122 122),Z567⟩,⟨Z1491,(R Z5163 u102 102),Z1491,Z1491⟩,⟨Z2348,(R Z5994 u68 68),Z2348,Z2348⟩,⟨(R u127 Z3251 127),(R (R Z6883 u68 68) u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4742 u76 76) u102 102),(R (R Z7704 u94 94) u122 122),(R u79 Z754 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5388 u86 86) u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2550 49),Z6288,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3496,Z7131,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,Z7267,(R u1 Z37 1)⟩,⟨(R Z1153 u24 24),(R (R Z4957 u76 76) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2027 u104 104),(R Z5608 u102 102),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2855,(R Z6688 u122 122),Z2855,Z2855⟩⟩,⟨⟨Z349,(R (R Z4058 u76 76) u86 86),Z7429,Z349⟩,⟨Z1366,(R Z5076 u86 86),Z1366,Z1366⟩,⟨Z2238,Z5780,Z2238,Z2238⟩,⟨Z3116,(R (R Z6817 u68 68) u122 122),Z3116,Z3116⟩⟩,⟨⟨(R u79 Z645 79),Z4466,(R Z7634 u94 94),(R u79 Z645 79)⟩,⟨Z1509,(R Z5325 u86 86),Z1509,Z1509⟩,⟨Z2365,Z6122,Z2365,Z2365⟩,⟨(R u63 Z3269 63),(R Z7057 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4791 u86 86),(R (R (R Z7731 u94 94) u116 116) u122 122),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1812,(R Z5415 u86 86),Z1812,Z1812⟩,⟨(R u113 Z2636 113),(R Z6450 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3543,(R Z7164 u116 116),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3814,Z7294,(R u1 Z100 1)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z4990 u76 76),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u40 Z2053 40),(R Z5663 u102 102),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u49 Z2932 49),(R Z6738 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4138,Z7451,(R u65 Z449 65)⟩,⟨(R u20 Z1396 20),(R Z5108 u106 106),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2257,(R Z5814 u102 102),Z2257,Z2257⟩,⟨(R u127 Z3163 127),(R (R Z6835 u68 68) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z694,Z4557,Z7658,Z694⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5345 u86 86) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2509 49),Z6170,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,(R Z7079 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z917,(R Z4850 u102 102),Z7761,Z917⟩,⟨Z1832,Z5511,Z1832,Z1832⟩,⟨(R u49 Z2719 49),(R Z6492 u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3598,Z7183,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3854,Z7338,(R u1 Z213 1)⟩,⟨Z1288,(R Z5015 u76 76),Z1288,Z1288⟩,⟨Z2142,(R (R Z5718 u102 102) u106 106),Z2142,Z2142⟩,⟨Z2989,(R Z6759 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R Z506 u76 76),(R Z4294 u86 86),(R Z7577 u122 122),(R Z506 u76 76)⟩,⟨(R u20 Z1414 20),(R Z5139 u102 102),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R Z2318 u47 47),Z5867,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3217,(R Z6858 u68 68),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z732 15),Z4640,(R Z7685 u116 116),(R u15 Z732 15)⟩,⟨(R u88 Z1652 88),(R (R Z5366 u86 86) u106 106),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2534 113),(R Z6222 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3434,Z7112,Z3434,Z3434⟩⟩,⟨⟨(R u20 Z980 20),(R Z4875 u102 102),(R Z7814 u122 122),(R u20 Z980 20)⟩,⟨Z1874,Z5549,Z1874,Z1874⟩,⟨Z2766,Z6548,Z2766,Z2766⟩,⟨Z3639,Z7217,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R Z7246 u94 94),(R u65 Z23 65)⟩,⟨Z1075,(R (R Z4938 u76 76) u86 86),Z1075,Z1075⟩,⟨(R u40 Z1935 40),Z5584,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u63 Z2815 63),Z6654,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z3986 u86 86),(R Z7389 u116 116),(R u15 Z315 15)⟩,⟨Z1316,(R (R Z5041 u76 76) u106 106),Z1316,Z1316⟩,⟨(R Z2211 u47 47),(R Z5759 u102 102),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3068,(R Z6785 u68 68),Z3068,Z3068⟩⟩,⟨⟨Z581,(R Z4396 u106 106),Z7621,Z581⟩,⟨(R Z1495 u94 94),(R Z5175 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u48 Z2352 48),(R Z6010 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3255 127),Z7041,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4748 u76 76),(R (R Z7711 u94 94) u122 122),(R u15 Z761 15)⟩,⟨Z1765,(R Z5395 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2577 113),Z6310,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3517,Z7135,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,Z7279,(R u1 Z44 1)⟩,⟨(R u88 Z1159 88),(R (R Z4970 u76 76) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z2033 40),(R Z5622 u102 102),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u40 Z2871 40),(R Z6702 u116 116),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R Z4084 u76 76),(R Z7435 u94 94),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1375,(R Z5080 u86 86),Z1375,Z1375⟩,⟨(R u48 Z2243 48),(R Z5790 u102 102),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z6821 u68 68),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z656 79),Z4482,(R (R Z7640 u94 94) u116 116),(R u79 Z656 79)⟩,⟨Z1513,(R Z5329 u86 86),Z1513,Z1513⟩,⟨Z2373,Z6136,Z2373,Z2373⟩,⟨(R u63 Z3273 63),Z7064,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4798 u86 86),Z7739,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1817,Z5421,Z1817,Z1817⟩,⟨(R u20 Z2656 20),Z6464,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3560,Z7168,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,Z7298,(R u65 Z128 65)⟩,⟨Z1259,(R Z5000 u76 76),Z1259,Z1259⟩,⟨Z2108,(R (R Z5673 u102 102) u106 106),Z2108,Z2108⟩,⟨(R u113 Z2956 113),(R Z6744 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z459,Z4180,(R Z7465 u116 116),Z459⟩,⟨Z1401,Z5115,Z1401,Z1401⟩,⟨(R u48 Z2261 48),(R Z5820 u106 106),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3175,(R Z6839 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u70 Z702 70),Z4568,Z7673,(R u70 Z702 70)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5351 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2515 49),Z6186,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3352,Z7097,Z3352,Z3352⟩⟩,⟨⟨Z961,Z4858,(R Z7765 u122 122),Z961⟩,⟨(R u40 Z1836 40),Z5530,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2733 113),(R Z6514 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3613,(R Z7187 u122 122),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3863,(R Z7342 u122 122),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1293,(R (R Z5021 u76 76) u102 102),Z1293,Z1293⟩,⟨Z2146,(R Z5724 u102 102),Z2146,Z2146⟩,⟨(R u63 Z3023 63),(R (R Z6763 u68 68) u122 122),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4310 u86 86),(R Z7582 u94 94),(R Z510 u106 106)⟩,⟨Z1433,Z5146,Z1433,Z1433⟩,⟨Z2328,(R Z5962 u68 68),Z2328,Z2328⟩,⟨(R Z3227 u94 94),(R Z6869 u68 68),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4652 u106 106),(R Z7689 u94 94),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5372 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2538 113),(R Z6232 u122 122),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,Z7116,Z3452,Z3452⟩⟩,⟨⟨(R u20 Z990 20),Z4882,Z7833,(R u20 Z990 20)⟩,⟨Z1894,(R Z5554 u102 102),Z1894,Z1894⟩,⟨Z2773,(R Z6560 u116 116),Z2773,Z2773⟩,⟨Z3645,(R Z7226 u122 122),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,Z7233,(R u1 Z6 1)⟩,⟨Z1031,Z4892,(R (R Z7841 u116 116) u122 122),Z1031⟩,⟨(R Z1918 u102 102),Z5561,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2778,Z6584,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z239 65),Z3874,(R Z7351 u94 94),(R u65 Z239 65)⟩,⟨Z1298,(R (R Z5027 u76 76) u102 102),Z1298,Z1298⟩,⟨Z2151,(R Z5735 u106 106),Z2151,Z2151⟩,⟨(R u63 Z3036 63),(R Z6769 u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4326,(R (R Z7587 u94 94) u122 122),(R u15 Z531 15)⟩,⟨Z1447,Z5155,Z1447,Z1447⟩,⟨Z2340,(R Z5972 u68 68),Z2340,Z2340⟩,⟨(R u63 Z3237 63),(R Z6876 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4684,(R Z7695 u94 94),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5379 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2543 49),Z6260,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3460,(R Z7122 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3737,Z7252,(R u65 Z28 65)⟩,⟨(R (R Z1097 u6 6) u24 24),(R (R (R Z4943 u76 76) u86 86) u102 102),(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,⟨(R u40 Z1978 40),Z5597,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2840 127),(R Z6670 u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4008,(R Z7412 u94 94),(R u79 Z334 79)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5050 u76 76),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2223,Z5766,Z2223,Z2223⟩,⟨Z3087,(R (R Z6792 u68 68) u122 122),Z3087,Z3087⟩⟩,⟨⟨Z590,Z4418,(R Z7627 u116 116),Z590⟩,⟨Z1502,Z5192,Z1502,Z1502⟩,⟨Z2358,(R (R Z6026 u68 68) u122 122),Z2358,Z2358⟩,⟨(R u127 Z3260 127),Z7049,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4765,(R (R Z7724 u94 94) u116 116),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1797,(R (R Z5401 u86 86) u106 106),Z1797,Z1797⟩,⟨(R u49 Z2598 49),Z6410,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3528,Z7150,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,Z7285,(R u65 Z69 65)⟩,⟨(R u88 Z1216 88),(R Z4977 u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u48 (R u40 Z2041 40) 48),Z5653,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6712 u122 122),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4098 u76 76),(R Z7442 u94 94),(R u1 Z426 1)⟩,⟨Z1387,(R Z5086 u86 86),Z1387,Z1387⟩,⟨(R u48 Z2249 48),(R (R Z5797 u102 102) u106 106),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u63 Z3128 63),(R Z6827 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z669,(R Z4520 u102 102),Z7647,Z669⟩,⟨Z1518,(R Z5335 u86 86),Z1518,Z1518⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6156,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3295 127),Z7070,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u20 Z876 20),(R Z4819 u106 106),Z7754,(R u20 Z876 20)⟩,⟨(R u40 Z1824 40),Z5470,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u20 Z2667 20),Z6480,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3578,Z7173,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3830,(R Z7306 u122 122),(R u20 Z155 20)⟩,⟨Z1267,(R (R Z5005 u76 76) u106 106),Z1267,Z1267⟩,⟨(R Z2134 u106 106),Z5707,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2977,(R Z6749 u68 68),Z2977,Z2977⟩⟩,⟨⟨Z480,(R Z4266 u86 86),(R Z7482 u122 122),Z480⟩,⟨Z1406,(R Z5129 u102 102),Z1406,Z1406⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5841 u106 106),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3195,(R (R Z6845 u68 68) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u70 Z712 70),Z4586,Z7678,(R u70 Z712 70)⟩,⟨(R Z1627 u24 24),(R (R Z5356 u86 86) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2527 113),Z6200,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3397,Z7103,Z3397,Z3397⟩⟩,⟨⟨(R Z967 u84 84),Z4865,Z7792,(R Z967 u84 84)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5540,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2745 113),(R Z6526 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3618,Z7194,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R Z7237 u122 122),(R u1 Z12 1)⟩,⟨Z1048,(R (R Z4905 u76 76) u86 86),(R Z7846 u116 116),Z1048⟩,⟨Z1923,(R Z5567 u106 106),Z1923,Z1923⟩,⟨(R Z2800 u102 102),(R Z6600 u122 122),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),Z3881,Z7357,(R (R u70 Z295 70) u102 102)⟩,⟨Z1302,(R Z5031 u76 76),Z1302,Z1302⟩,⟨Z2155,Z5750,Z2155,Z2155⟩,⟨(R u127 Z3050 127),(R Z6775 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4360,Z7593,(R u79 Z556 79)⟩,⟨Z1470,(R Z5159 u102 102),Z1470,Z1470⟩,⟨Z2344,(R (R Z5986 u68 68) u94 94),Z2344,Z2344⟩,⟨(R u127 Z3248 127),(R (R Z6880 u68 68) u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4737 u76 76),(R Z7701 u94 94),(R u79 Z751 79)⟩,⟨Z1735,(R (R (R Z5383 u86 86) u102 102) u106 106),Z1735,Z1735⟩,⟨(R u49 Z2547 49),Z6280,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3488,(R Z7126 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R Z7256 u122 122),(R u65 Z32 65)⟩,⟨Z1141,(R (R Z4949 u76 76) u86 86),Z1141,Z1141⟩,⟨Z2019,Z5605,Z2019,Z2019⟩,⟨(R u127 Z2849 127),(R Z6680 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4040,(R Z7423 u94 94),(R u79 Z343 79)⟩,⟨Z1341,(R Z5073 u86 86),Z1341,Z1341⟩,⟨Z2235,(R Z5772 u106 106),Z2235,Z2235⟩,⟨Z3096,(R Z6813 u68 68),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z621 15),Z4450,(R (R Z7631 u116 116) u122 122),(R u15 Z621 15)⟩,⟨Z1506,(R (R Z5318 u86 86) u102 102),Z1506,Z1506⟩,⟨(R u48 Z2362 48),Z6110,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 Z3266 63),Z7053,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4788 u86 86),(R Z7728 u94 94),(R u79 Z792 79)⟩,⟨Z1801,(R Z5407 u86 86),Z1801,Z1801⟩,⟨(R u113 Z2633 113),(R Z6437 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3539,Z7161,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3810,(R Z7289 u122 122),(R u1 Z89 1)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z4983 u76 76),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u48 (R u40 Z2047 40) 48),Z5660,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u49 Z2920 49),(R Z6735 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4118 u76 76),Z7448,(R u65 Z441 65)⟩,⟨Z1392,Z5104,Z1392,Z1392⟩,⟨(R u48 Z2254 48),(R Z5804 u102 102),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3153 127),(R (R Z6831 u68 68) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z690,Z4544,(R Z7651 u122 122),Z690⟩,⟨Z1525,(R Z5340 u86 86),Z1525,Z1525⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6164,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3318,Z7076,Z3318,Z3318⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z4838,(R Z7758 u122 122),(R (R Z913 u84 84) u86 86)⟩,⟨(R u40 Z1829 40),(R Z5491 u106 106),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2706 49),Z6486,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3593,Z7178,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z163,Z3845,(R Z7332 u94 94),Z163⟩,⟨Z1285,(R (R Z5012 u76 76) u102 102),Z1285,Z1285⟩,⟨Z2139,Z5715,Z2139,Z2139⟩,⟨Z2986,(R Z6754 u68 68),Z2986,Z2986⟩⟩,⟨⟨Z485,(R (R Z4278 u86 86) u102 102),(R Z7488 u122 122),Z485⟩,⟨(R u20 Z1411 20),Z5136,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2300,(R Z5850 u106 106),Z2300,Z2300⟩,⟨Z3201,(R (R Z6853 u68 68) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z727 15),(R Z4621 u106 106),(R Z7682 u116 116),(R u15 Z727 15)⟩,⟨(R Z1631 u24 24),(R Z5363 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2531 113),Z6214,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3420,(R Z7107 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u20 Z974 20),(R (R Z4869 u102 102) u106 106),(R Z7811 u122 122),(R u20 Z974 20)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z5545,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨Z2761,Z6536,Z2761,Z2761⟩,⟨Z3633,Z7200,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3706,(R Z7243 u94 94),(R u65 Z20 65)⟩,⟨(R Z1071 u86 86),(R Z4919 u76 76),(R (R Z7850 u116 116) u122 122),(R Z1071 u86 86)⟩,⟨Z1929,Z5575,Z1929,Z1929⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6620 u116 116),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R (R (R u70 Z299 70) u86 86) u102 102),Z3886,(R Z7374 u116 116),(R (R (R u70 Z299 70) u86 86) u102 102)⟩,⟨Z1306,(R (R Z5037 u76 76) u106 106),Z1306,Z1306⟩,⟨Z2191,(R (R Z5754 u102 102) u106 106),Z2191,Z2191⟩,⟨(R u127 Z3061 127),(R (R Z6782 u68 68) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z576,Z4383,Z7603,Z576⟩,⟨Z1492,(R Z5164 u102 102),Z1492,Z1492⟩,⟨(R u48 Z2349 48),(R Z5996 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3252 127),Z7037,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4743 u76 76),(R Z7707 u94 94),(R u79 Z757 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5389 u86 86) u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2551 49),(R Z6292 u122 122),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3508,Z7132,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3761,(R Z7269 u116 116),(R u1 Z38 1)⟩,⟨(R Z1154 u24 24),(R Z4966 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2028 u104 104),Z5614,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2859,(R Z6692 u116 116),Z2859,Z2859⟩⟩,⟨⟨Z353,(R (R Z4060 u76 76) u86 86),(R Z7431 u116 116),Z353⟩,⟨Z1369,(R Z5077 u86 86),Z1369,Z1369⟩,⟨Z2240,Z5786,Z2240,Z2240⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R Z6818 u68 68) u94 94),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z646 79),Z4470,(R Z7635 u94 94),(R u79 Z646 79)⟩,⟨Z1510,(R Z5326 u86 86),Z1510,Z1510⟩,⟨Z2366,(R Z6126 u94 94),Z2366,Z2366⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7058,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4792 u86 86) u106 106),(R (R Z7732 u94 94) u122 122),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1813,(R Z5416 u86 86),Z1813,Z1813⟩,⟨(R Z2645 u116 116),(R Z6452 u94 94),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3553,Z7165,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3816,Z7295,(R u1 Z104 1)⟩,⟨Z1235,(R Z4991 u76 76),Z1235,Z1235⟩,⟨Z2083,Z5664,Z2083,Z2083⟩,⟨(R u113 Z2952 113),(R Z6740 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4146,(R Z7452 u122 122),(R u65 Z450 65)⟩,⟨Z1397,Z5112,Z1397,Z1397⟩,⟨Z2258,(R Z5815 u102 102),Z2258,Z2258⟩,⟨(R u127 Z3164 127),(R (R (R Z6836 u68 68) u94 94) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z695 u6 6),Z4560,Z7662,(R Z695 u6 6)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5346 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2510 49),Z6172,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3325,Z7080,Z3325,Z3325⟩⟩,⟨⟨(R u20 Z922 20),Z4851,(R Z7762 u122 122),(R u20 Z922 20)⟩,⟨Z1833,Z5521,Z1833,Z1833⟩,⟨(R u113 Z2727 113),(R Z6494 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3602,Z7184,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3858,Z7339,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1289,(R Z5018 u76 76),Z1289,Z1289⟩,⟨Z2143,(R Z5720 u102 102),Z2143,Z2143⟩,⟨Z2990,(R Z6760 u68 68),Z2990,Z2990⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4302 u86 86),(R Z7578 u94 94),(R (R Z507 u76 76) u106 106)⟩,⟨Z1421,Z5140,Z1421,Z1421⟩,⟨(R Z2319 u47 47),Z5868,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3224 u122 122),(R (R Z6860 u68 68) u116 116),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u15 Z735 15),Z4642,(R (R Z7686 u116 116) u122 122),(R u15 Z735 15)⟩,⟨(R Z1655 u94 94),(R Z5367 u86 86),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2535 113),(R Z6224 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3436,Z7113,Z3436,Z3436⟩⟩,⟨⟨(R u20 Z984 20),(R Z4876 u106 106),(R Z7815 u116 116),(R u20 Z984 20)⟩,⟨Z1879,Z5550,Z1879,Z1879⟩,⟨Z2767,Z6552,Z2767,Z2767⟩,⟨Z3641,Z7222,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R (R Z7247 u94 94) u122 122),(R u65 Z24 65)⟩,⟨Z1081,(R (R Z4939 u76 76) u86 86),Z1081,Z1081⟩,⟨(R u40 Z1936 40),Z5585,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u63 Z2826 63),Z6660,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3990,(R Z7391 u122 122),(R u15 Z318 15)⟩,⟨Z1317,(R Z5042 u76 76),Z1317,Z1317⟩,⟨(R Z2212 u47 47),(R Z5760 u102 102),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3071,(R Z6788 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z585,Z4410,(R Z7622 u122 122),Z585⟩,⟨(R Z1496 u94 94),(R Z5177 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2353,(R Z6016 u68 68),Z2353,Z2353⟩,⟨(R u127 Z3256 127),(R Z7042 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4749 u76 76),(R Z7719 u94 94),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1770,(R Z5396 u86 86),Z1770,Z1770⟩,⟨(R (R Z2593 u116 116) u122 122),Z6330,(R (R Z2593 u116 116) u122 122),(R (R Z2593 u116 116) u122 122)⟩,⟨Z3521,(R Z7136 u122 122),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R Z7280 u116 116),(R u1 Z45 1)⟩,⟨(R u88 Z1161 88),(R Z4971 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 Z2034 40),(R Z5625 u106 106),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u40 Z2873 40),(R Z6704 u116 116),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨Z406,(R (R Z4086 u76 76) u102 102),(R Z7436 u94 94),Z406⟩,⟨Z1376,(R (R Z5081 u86 86) u106 106),Z1376,Z1376⟩,⟨Z2245,(R Z5793 u102 102),Z2245,Z2245⟩,⟨(R Z3122 u116 116),(R Z6823 u68 68),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4486 u106 106),(R Z7641 u94 94),(R u79 Z657 79)⟩,⟨Z1514,(R Z5330 u86 86),Z1514,Z1514⟩,⟨Z2384,Z6140,Z2384,Z2384⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7065 u116 116),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4806 u106 106),(R Z7740 u122 122),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1818,Z5442,Z1818,Z1818⟩,⟨(R u20 Z2657 20),Z6470,(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3561,(R Z7169 u122 122),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3826,Z7299,(R u65 Z129 65)⟩,⟨Z1260,(R Z5001 u76 76),Z1260,Z1260⟩,⟨Z2121,(R Z5679 u102 102),Z2121,Z2121⟩,⟨(R u113 Z2958 113),(R (R Z6745 u68 68) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z471,Z4186,(R Z7478 u122 122),Z471⟩,⟨(R u20 Z1402 20),Z5116,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2262,(R Z5822 u106 106),Z2262,Z2262⟩,⟨Z3177,(R Z6840 u68 68),Z3177,Z3177⟩⟩,⟨⟨Z704,Z4572,Z7674,Z704⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5352 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2518 49),(R Z6190 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3359,Z7098,Z3359,Z3359⟩⟩,⟨⟨Z963,(R Z4859 u102 102),(R Z7766 u116 116),Z963⟩,⟨(R u40 Z1837 40),Z5531,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2738 113),(R Z6520 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3614,Z7190,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3864,(R Z7343 u94 94),(R u65 Z232 65)⟩,⟨Z1294,(R (R (R Z5022 u76 76) u102 102) u106 106),Z1294,Z1294⟩,⟨Z2147,(R Z5725 u106 106),Z2147,Z2147⟩,⟨(R u63 Z3024 63),(R Z6764 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4311 u86 86),(R Z7583 u94 94),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5147,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2329,(R Z5964 u68 68),Z2329,Z2329⟩,⟨(R (R Z3228 u94 94) u122 122),(R Z6870 u68 68),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4661 u106 106),(R Z7691 u94 94),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5373 u86 86) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2539 113),Z6244,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3454,(R Z7117 u122 122),Z3454,Z3454⟩⟩,⟨⟨(R (R u20 Z992 20) u24 24),(R Z4883 u106 106),Z7835,(R (R u20 Z992 20) u24 24)⟩,⟨Z1896,(R Z5556 u102 102),Z1896,Z1896⟩,⟨Z2774,Z6562,Z2774,Z2774⟩,⟨Z3649,(R Z7227 u94 94),Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31648 ok31648)
