import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s34360 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89620398407696) (lf 8707836071577133973542) (lf 57349)) (node (lf 1315106070263537698) (lf 112163608428596) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 59929625468941) (lf 891817740720455718) (lf 59929625468941) (lf 59929625468941)) (node (lf 8121147479) (lf 945863679390810120) (lf 8121147479) (lf 8121147479))) (node (node (lf 5033517067) (lf 12483584058) (lf 1098981675519934520) (lf 5033517067)) (node (lf 1089973376418857106) (lf 16912449600) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 119311441748119) (lf 122607895281720) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020102025499227422780) (lf 7231970430594467725324) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 85772108734610) (lf 524304) (lf 972885277826285636) (lf 85772108734610)) (node (lf 103916399648923) (lf 105015977410568) (lf 103916399648923) (lf 103916399648923)) (node (lf 106994141370981130044981282) (lf 1004418179181199434) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 7305739396888977145876) (lf 3178765) (lf 3178765))) (node (node (lf 51131384569883) (lf 1116976278525575192) (lf 51131384569883) (lf 51131384569883)) (node (lf 12027736550504384708614) (lf 828743701672427540) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040960235) (lf 972854491231649800) (lf 16040960235) (lf 16040960235)) (node (lf 3342663) (lf 134152364376100) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1204363) (lf 918823944382414872) (lf 8560136020396645777450) (lf 1204363)) (node (lf 1908921) (lf 16912449588) (lf 1908921) (lf 1908921)) (node (lf 1071978770998051014) (lf 134155385225254) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 66528440295513) (lf 16375316488) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 9887797112474236461066) (lf 1117004868713644108) (lf 7969939296925250109496) (lf 9887797112474236461066)) (node (lf 1499191) (lf 16913072252) (lf 1499191) (lf 1499191)) (node (lf 136903762043081) (lf 103360469106748) (lf 136903762043081) (lf 136903762043081)) (node (lf 1056887) (lf 8707754992490189996044) (lf 1056887) (lf 1056887))) (node (node (lf 12282159239) (lf 14362001424) (lf 1062960569982353482) (lf 12282159239)) (node (lf 35738221977629) (lf 129755190755336) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047258149) (lf 1004421478253002834) (lf 7047258149) (lf 7047258149)) (node (lf 3195173) (lf 7453367392674450538516) (lf 3195173) (lf 3195173))) (node (node (lf 6936696433977169445004) (lf 1135017067730141212) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 128107668906181) (lf 1044940126843371540) (lf 128107668906181) (lf 128107668906181)) (node (lf 13429734148749317144652) (lf 134150350864392) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3277145) (lf 1044938474622779428) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221601413) (lf 89620667564060) (lf 8707691962986127622194) (lf 13221601413)) (node (lf 15906201741) (lf 12214730806) (lf 15906201741) (lf 15906201741)) (node (lf 6107586579) (lf 1004406082942500914) (lf 6107586579) (lf 6107586579)) (node (lf 136905641238713) (lf 747674506507878412) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 113259295359110) (lf 136350381572208) (lf 882808887232200764) (lf 113259295359110)) (node (lf 9076653869361651925158) (lf 9298140911126400680014) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 972885284470063172) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056383) (lf 1099008060846604300) (lf 2056383) (lf 2056383))) (node (node (lf 119307280507029) (lf 10200973336) (lf 119307280507029) (lf 119307280507029)) (node (lf 516143) (lf 1004403881369075724) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 1044957723592818776) (lf 6912794663) (lf 6912794663)) (node (lf 3162419) (lf 8560262109091584475156) (lf 3162419) (lf 3162419))) (node (node (lf 1319063) (lf 12214255662) (lf 1319063) (lf 1319063)) (node (lf 129206509478091) (lf 103360468844580) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911055) (lf 828755793682972680) (lf 16040911055) (lf 16040911055)) (node (lf 3309929) (lf 1062964968028782628) (lf 3309929) (lf 3309929)))) (node (node (node (lf 891803995751956615) (lf 548916) (lf 1098993769745367090) (lf 891803995751956615)) (node (lf 32439150206995) (lf 138550948364346) (lf 32439150206995) (lf 32439150206995)) (node (lf 6241853509) (lf 1062972119552196658) (lf 6241853509) (lf 6241853509)) (node (lf 8255135803) (lf 8560036924712169029644) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013723795) (lf 1134992876326060048) (lf 972880879779774524) (lf 12013723795)) (node (lf 11511308765289750364184) (lf 107764958093380) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 12839492372788972978204) (lf 1004413780866187334) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3162371) (lf 6936723450620822208532) (lf 3162371) (lf 3162371))) (node (node (lf 6107144219) (lf 1116976278525181976) (lf 6107144219) (lf 6107144219)) (node (lf 1613893) (lf 1044940126306500620) (lf 1613893) (lf 1613893)) (node (lf 1621361843598311524) (lf 1062977062656868447) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3408193) (lf 1062940778772611108) (lf 3408193) (lf 3408193))) (node (node (lf 2214830097) (lf 918834384642424884) (lf 2214830097) (lf 2214830097)) (node (lf 5167996941) (lf 127558314950692) (lf 5167996941) (lf 5167996941)) (node (lf 16577880243) (lf 909828284765110280) (lf 16577880243) (lf 16577880243)) (node (lf 3187075) (lf 1098976176753754150) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155655) (lf 102265520603152) (lf 1099005863568146470) (lf 155655)) (node (lf 1368103) (lf 138551887888436) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 945860936248999974) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986667575) (lf 1062957271447273480) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624254603) (lf 13423108160) (lf 7969876246530466807864) (lf 13624254603)) (node (lf 31339638579221) (lf 112163608723532) (lf 31339638579221) (lf 31339638579221)) (node (lf 118211661586583) (lf 1062972119954849848) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067245805) (lf 8560136003903971360780) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1237015) (lf 1638416) (lf 1044942872669552708) (lf 1237015)) (node (lf 7010609527555859234970) (lf 108864469516296) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876131) (lf 111057050501194) (lf 1876131) (lf 1876131)) (node (lf 3326221) (lf 828743701471100948) (lf 3326221) (lf 3326221))) (node (node (lf 51131384569877) (lf 109961632186396) (lf 51131384569877) (lf 51131384569877)) (node (lf 127008023060679) (lf 882810540257738772) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943819) (lf 134149813927944) (lf 16040943819) (lf 16040943819)) (node (lf 3293515) (lf 945857082320945188) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1089541) (lf 10939990040) (lf 882798991627550762) (lf 1089541)) (node (lf 58827831894059) (lf 12214337590) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092016033906830) (lf 891817740988891178) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872528070710259286072) (lf 666609713080860684) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 112710479093899) (lf 14362894422) (lf 972878680756518968) (lf 112710479093899)) (node (lf 30239992635415) (lf 113263388508236) (lf 30239992635415) (lf 30239992635415)) (node (lf 136354006221000) (lf 1044957721713770556) (lf 136354006221000) (lf 136354006221000)) (node (lf 974959) (lf 1098989369148653580) (lf 974959) (lf 974959))) (node (node (lf 1253401) (lf 16912449552) (lf 134154512203858) (lf 1253401)) (node (lf 11658630518499585720348) (lf 16376389640) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 15906709733) (lf 1044950575089516626) (lf 15906709733) (lf 15906709733)) (node (lf 3326245) (lf 8560172037099036901396) (lf 3326245) (lf 3326245))) (node (node (lf 846763051944411276) (lf 927827292662120476) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1044953874296258756) (lf 1062930883168428052) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 139104127639757) (lf 103358119837704) (lf 139104127639757) (lf 139104127639757)) (node (lf 3490139) (lf 972885277557686308) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1006706695) (lf 1335342) (lf 7969840214434912895026) (lf 1006706695)) (node (lf 15906349197) (lf 109963645550650) (lf 15906349197) (lf 15906349197)) (node (lf 133605092909203) (lf 1004411580500721714) (lf 133605092909203) (lf 133605092909203)) (node (lf 136904835801273) (lf 882782497342259212) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10035172900632860393480) (lf 83566373568528) (lf 891816086486958140) (lf 10035172900632860393480)) (node (lf 1515577) (lf 119861129461846) (lf 1515577) (lf 1515577)) (node (lf 1126021967331803290) (lf 107758515617860) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1958111) (lf 828743699055018004) (lf 1958111) (lf 1958111))) (node (node (lf 119309428007061) (lf 900819991233216536) (lf 119309428007061) (lf 119309428007061)) (node (lf 11806492703664705601592) (lf 891817738975625228) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638257831) (lf 134154915668056) (lf 15638257831) (lf 15638257831)) (node (lf 3424565) (lf 1062930883168403476) (lf 3424565) (lf 3424565))) (node (node (lf 1269911) (lf 1638446) (lf 1269911) (lf 1269911)) (node (lf 129206375243915) (lf 122608834625572) (lf 129206375243915) (lf 129206375243915)) (node (lf 7584194665) (lf 828760191729549320) (lf 7584194665) (lf 7584194665)) (node (lf 3244397) (lf 1062968266563715108) (lf 3244397) (lf 3244397)))) (node (node (node (lf 9739988966106397196292) (lf 837769597188259894) (lf 134152364720178) (lf 9739988966106397196292)) (node (lf 63225878470707) (lf 138551887888448) (lf 63225878470707) (lf 63225878470707)) (node (lf 1531274456747098132) (lf 846777891391242296) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 16980598971) (lf 801717705660317708) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161436819) (lf 4295393296) (lf 1044938474623041596) (lf 14161436819)) (node (lf 136901614297241) (lf 105012755791880) (lf 136901614297241) (lf 136901614297241)) (node (lf 778319) (lf 1004421477447696454) (lf 778319) (lf 778319)) (node (lf 3227907) (lf 1098969578475929620) (lf 3227907) (lf 3227907))) (node (node (lf 10537361555) (lf 1117002668952191000) (lf 10537361555) (lf 10537361555)) (node (lf 112713432342661) (lf 1062972117002059788) (lf 112713432342661) (lf 112713432342661)) (node (lf 16712016103) (lf 134155988697183) (lf 16712016103) (lf 16712016103)) (node (lf 3547567) (lf 891806189405683748) (lf 3547567) (lf 3547567))) (node (node (lf 4362346513) (lf 1135007169977434164) (lf 4362346513) (lf 4362346513)) (node (lf 59929625469003) (lf 16376127524) (lf 59929625469003) (lf 59929625469003)) (node (lf 9224480056519836713138) (lf 1044936275599491080) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3416479) (lf 7231970444888118886438) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 119857706909712) (lf 6936804527508742930474) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 1135019264605519924) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129756131049612) (lf 105014501277734) (lf 129756131049612) (lf 129756131049612)) (node (lf 16712130743) (lf 134153975185416) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624369291) (lf 136350381572160) (lf 1098986073566511160) (lf 13624369291)) (node (lf 33538930286629) (lf 13826064462) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061472918) (lf 882810542942093372) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664527037) (lf 7748515293456293724172) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3691175943) (lf 927853678659469328) (lf 1099005865581412420) (lf 3691175943)) (node (lf 9224227823600260169882) (lf 115461539381256) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 1044957722653294666) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 7231970434992514236436) (lf 3424537) (lf 3424537))) (node (node (lf 85837127663781805736280076) (lf 900822190524940316) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486466157489772093634) (lf 909832138022010900) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15772246187) (lf 828743699054886920) (lf 15772246187) (lf 15772246187)) (node (lf 3244369) (lf 1062950674377408548) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630585349) (lf 89620667072540) (lf 1098997067743428650) (lf 4630585349)) (node (lf 15772115115) (lf 1117002670965456950) (lf 15772115115) (lf 15772115115)) (node (lf 7583932433) (lf 122606955757610) (lf 7583932433) (lf 7583932433)) (node (lf 136905775554777) (lf 6936642381429482881036) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 13758472325) (lf 14631067738) (lf 1044936275599786040) (lf 13758472325)) (node (lf 93696104730989123407855638) (lf 13691125836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136354006106264) (lf 134153035833404) (lf 136354006106264) (lf 136354006106264)) (node (lf 2105595) (lf 8560262104693537964044) (lf 2105595) (lf 2105595))) (node (node (lf 48932092846101) (lf 702645112269930520) (lf 134154914857048) (lf 48932092846101)) (node (lf 16980091067) (lf 105012755988492) (lf 16980091067) (lf 16980091067)) (node (lf 15906676933) (lf 1062972121699680338) (lf 15906676933) (lf 15906676933)) (node (lf 3326247) (lf 1098987170662236180) (lf 3326247) (lf 3326247))) (node (node (lf 778273) (lf 136349911810076) (lf 778273) (lf 778273)) (node (lf 58829174317131) (lf 134155385077780) (lf 58829174317131) (lf 58829174317131)) (node (lf 16980484325) (lf 115454224138248) (lf 16980484325) (lf 16980484325)) (node (lf 3514795) (lf 134153572483108) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617368583) (lf 102265520603188) (lf 1098981675117281330) (lf 2617368583)) (node (lf 11142112669538808283150) (lf 7896125300132025040954) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1089990970752647314) (lf 972882534818578482) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9187586568371679461560) (lf 972854491231846412) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 3422740499) (lf 1116976278524854288) (lf 7969903270327254335548) (lf 3422740499)) (node (lf 35737953558553) (lf 138552827412566) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241869853) (lf 1044957722250641476) (lf 6241869853) (lf 6241869853)) (node (lf 8658067577) (lf 945837291111481364) (lf 8658067577) (lf 8658067577))) (node (node (lf 7969822190145161576596) (lf 9150404799263056248856) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 565315) (lf 945860934504169484) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 127558314950748) (lf 16577781927) (lf 16577781927)) (node (lf 3277113) (lf 1099008061383475220) (lf 3277113) (lf 3277113))) (node (node (lf 1237135) (lf 14362001454) (lf 1237135) (lf 1237135)) (node (lf 8043708269824413548682) (lf 115461539381284) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986896947) (lf 972875381952888840) (lf 7986896947) (lf 7986896947)) (node (lf 3482023) (lf 16375316516) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1188963496839159812) (lf 981884785264377910) (lf 7231970454783723536440) (lf 1188963496839159812)) (node (lf 92487031319406406267060242) (lf 1135019264605519936) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 65426781003847) (lf 891817741928415288) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846250171) (lf 7231952416195958210572) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946361877) (lf 138546787024912) (lf 1099005865044541500) (lf 1946361877)) (node (lf 33539064487979) (lf 12818087944) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 1044957722384859206) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 7231925398996240449556) (lf 3318163) (lf 3318163))) (node (node (lf 12550627475) (lf 113259898847256) (lf 12550627475) (lf 12550627475)) (node (lf 918844288368394372) (lf 105013292859412) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638241481) (lf 666609712007053320) (lf 15638241481) (lf 15638241481)) (node (lf 3260741) (lf 134151827439652) (lf 3260741) (lf 3260741))) (node (node (lf 303139) (lf 102262098051124) (lf 303139) (lf 303139)) (node (lf 7315497029) (lf 860285396503117862) (lf 7315497029) (lf 7315497029)) (node (lf 1135043461982863588) (lf 891816085010481160) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3408255) (lf 7969876236634862157862) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335429) (lf 136350381572112) (lf 1098979475557122090) (lf 1335429)) (node (lf 1035927981061849222) (lf 14362001460) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405532717255) (lf 1062954526560845862) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577781943) (lf 134154512121864) (lf 16577781943) (lf 16577781943))) (node (node (lf 42333143965709) (lf 1638563) (lf 7969903268128231079992) (lf 42333143965709)) (node (lf 11363464596172608782356) (lf 14631370842) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 5973401625) (lf 945860937725395004) (lf 5973401625) (lf 5973401625)) (node (lf 1153060609606910140) (lf 8707745985290935238668) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12282175639) (lf 112157702848528) (lf 134153706897478) (lf 12282175639)) (node (lf 68723839311931) (lf 12818546696) (lf 68723839311931) (lf 68723839311931)) (node (lf 8929278100447367282850) (lf 134153976143946) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440927) (lf 846758099980615700) (lf 3440927) (lf 3440927))) (node (node (lf 103914386186389) (lf 918820090991345692) (lf 103914386186389) (lf 103914386186389)) (node (lf 8486466157489704943750) (lf 1004421474092253204) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930661) (lf 972858889278226440) (lf 68727060930661) (lf 68727060930661)) (node (lf 3424597) (lf 909830483788398628) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483200005) (lf 109962102800412) (lf 7231952437086679138354) (lf 2483200005)) (node (lf 1400973) (lf 113261912113206) (lf 1400973) (lf 1400973)) (node (lf 1728595) (lf 1062972119015325738) (lf 1728595) (lf 1728595)) (node (lf 141303956283625) (lf 666609716838957068) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3154255887) (lf 1335408) (lf 1099005864776106040) (lf 3154255887)) (node (lf 135802102669491) (lf 117661569302606) (lf 135802102669491) (lf 135802102669491)) (node (lf 104575551798932480008470554) (lf 909834883244310596) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105535) (lf 1062926485121892364) (lf 2105535) (lf 2105535))) (node (node (lf 84628054252200188107210772) (lf 837753097467363352) (lf 1062977062656868444) (lf 84628054252200188107210772)) (node (lf 1564735) (lf 860280996711710732) (lf 1564735) (lf 1564735)) (node (lf 7986815079) (lf 118760074346584) (lf 7986815079) (lf 7986815079)) (node (lf 3440943) (lf 945837291782946836) (lf 3440943) (lf 3440943))) (node (node (lf 188431) (lf 4295393326) (lf 188431) (lf 188431)) (node (lf 99739700883462732043010058) (lf 122606955348004) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 129749620129800) (lf 1957999) (lf 1957999)) (node (lf 3342691) (lf 111056849027108) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13355835527) (lf 117658683621428) (lf 1098986073163857970) (lf 13355835527)) (node (lf 1466419) (lf 927843785336537146) (lf 1466419) (lf 1466419)) (node (lf 5973368853) (lf 1044940128856637490) (lf 5973368853) (lf 5973368853)) (node (lf 8389615731) (lf 134149814124556) (lf 8389615731) (lf 8389615731))) (node (node (lf 10134659219) (lf 918820090991050768) (lf 945859282015502396) (lf 10134659219)) (node (lf 66524816023605) (lf 16643981424) (lf 66524816023605) (lf 66524816023605)) (node (lf 8389369933) (lf 134153573490756) (lf 8389369933) (lf 8389369933)) (node (lf 8658034753) (lf 1062930883167944724) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269787) (lf 918817891968090136) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 1004421473555382284) (lf 1614019) (lf 1614019)) (node (lf 66528037642343) (lf 16376127580) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244349) (lf 891803990382395428) (lf 3244349) (lf 3244349))) (node (node (lf 1826959) (lf 16912449582) (lf 1826959) (lf 1826959)) (node (lf 1679437) (lf 12818546724) (lf 1679437) (lf 1679437)) (node (lf 16846332147) (lf 134152364376072) (lf 16846332147) (lf 16846332147)) (node (lf 3424633) (lf 1098971778707177510) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2885787659) (lf 1135007172595253302) (lf 7969840217733447778360) (lf 2885787659)) (node (lf 133603213598867) (lf 14362001472) (lf 133603213598867) (lf 133603213598867)) (node (lf 103367511432038939215151126) (lf 1004418177973239864) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926889492541) (lf 828739303424589836) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 86321931657363) (lf 1116992771199516688) (lf 7969939303522319876164) (lf 86321931657363)) (node (lf 67623924949035) (lf 105014769303560) (lf 67623924949035) (lf 67623924949035)) (node (lf 942183) (lf 134153707708486) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 8707664924895688933396) (lf 3211529) (lf 3211529))) (node (node (lf 14698373275) (lf 119856968712216) (lf 14698373275) (lf 14698373275)) (node (lf 1630279) (lf 860280997248581652) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 846753699786227720) (lf 7315742795) (lf 7315742795)) (node (lf 3211591) (lf 972875381952888868) (lf 3211591) (lf 3211591))) (node (node (lf 1368227) (lf 119852807749684) (lf 1368227) (lf 1368227)) (node (lf 7315496973) (lf 860290894061338662) (lf 7315496973) (lf 7315496973)) (node (lf 138555110105316) (lf 103360267517960) (lf 138555110105316) (lf 138555110105316)) (node (lf 100066497421366) (lf 7969885243834116915238) (lf 100066497421366) (lf 100066497421366)))))) (node (node (node (node (node (lf 90117) (lf 89620666875920) (lf 1098997067474993190) (lf 90117)) (node (lf 1315106069256880132) (lf 113263120072756) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 130305886871749) (lf 1004411579695415334) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121147447) (lf 972885277557686280) (lf 8121147447) (lf 8121147447))) (node (node (lf 9597722763) (lf 102265521045562) (lf 7305793459875714990136) (lf 9597722763)) (node (lf 8929061901273685835922) (lf 136347495825472) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804250415303) (lf 1044940129259290680) (lf 135804250415303) (lf 135804250415303)) (node (lf 114852675792889672121417788) (lf 7748479264659274694668) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 83572884127876) (lf 136347495432208) (lf 8560262135479863541828) (lf 83572884127876)) (node (lf 138001394393267) (lf 103360468844552) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892581) (lf 972888583004946506) (lf 1892581) (lf 1892581)) (node (lf 3195149) (lf 7453313349478921994260) (lf 3195149) (lf 3195149))) (node (node (lf 33537319477269) (lf 10469359644) (lf 33537319477269) (lf 33537319477269)) (node (lf 118211393167559) (lf 860290892853379092) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846266603) (lf 76971988058120) (lf 16846266603) (lf 16846266603)) (node (lf 3162443) (lf 846777889042399268) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335435) (lf 918841536568459288) (lf 1098981674580410410) (lf 1335435)) (node (lf 15570763942) (lf 109963377115190) (lf 15570763942) (lf 15570763942)) (node (lf 999912930287337614) (lf 860285396771553322) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66527500640313) (lf 1062977062656868360) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9887797112474035109892) (lf 13825761358) (lf 945857082992246840) (lf 9887797112474035109892)) (node (lf 31339772796967) (lf 136352864600176) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441666201) (lf 122608163717180) (lf 119311441666201) (lf 119311441666201)) (node (lf 1056863) (lf 1098987170125365260) (lf 1056863) (lf 1056863))) (node (node (lf 14429642887) (lf 14630469648) (lf 134153975332938) (lf 14429642887)) (node (lf 68723839311925) (lf 129757338238984) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315693637) (lf 115461539463250) (lf 7315693637) (lf 7315693637)) (node (lf 3227941) (lf 7748515297854340235284) (lf 3227941) (lf 3227941))) (node (node (lf 720662262378037388) (lf 112160655638556) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1044953874296258756) (lf 1044916484390510612) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13429788193594314408012) (lf 91262015537160) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3391835) (lf 1062952873400696868) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221666949) (lf 1116982328255512604) (lf 1098979476093993010) (lf 13221666949)) (node (lf 1548429) (lf 136351656640566) (lf 1548429) (lf 1548429)) (node (lf 102158438020456222074355730) (lf 882810542271004722) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905641107641) (lf 765688905285795852) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1140973577) (lf 138549404860528) (lf 8560172059089269456956) (lf 1140973577)) (node (lf 9076653869361651925142) (lf 13825343566) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331868874) (lf 972885278027612228) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2023663) (lf 747678904554389524) (lf 2023663) (lf 2023663))) (node (node (lf 119309428007063) (lf 83570400329752) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564859) (lf 846753702135431180) (lf 1564859) (lf 1564859)) (node (lf 16040927463) (lf 1062968272133914712) (lf 16040927463) (lf 16040927463)) (node (lf 3195187) (lf 8707836061681529323540) (lf 3195187) (lf 3195187))) (node (node (lf 1319055) (lf 12482723886) (lf 1319055) (lf 1319055)) (node (lf 113813212455051) (lf 107764957872164) (lf 113813212455051) (lf 113813212455051)) (node (lf 131407344877774) (lf 846770192460890120) (lf 131407344877774) (lf 131407344877774)) (node (lf 3342697) (lf 134154512121892) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13745036271623) (lf 10939662388) (lf 1098997068280299570) (lf 13745036271623)) (node (lf 63225878454323) (lf 112163608428608) (lf 63225878454323) (lf 63225878454323)) (node (lf 6241853461) (lf 134153237839922) (lf 6241853461) (lf 6241853461)) (node (lf 16980599027) (lf 1098969577939058700) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161207443) (lf 376848) (lf 8560262131081817030716) (lf 14161207443)) (node (lf 11511308769138242404376) (lf 14966030399) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1826911) (lf 945864786217418822) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 7231871355800711905300) (lf 3187075) (lf 3187075))) (node (node (lf 3959644179) (lf 1134990677303099416) (lf 3959644179) (lf 3959644179)) (node (lf 5167947781) (lf 1044957718492545036) (lf 5167947781) (lf 5167947781)) (node (lf 1621361844068098150) (lf 1062977070374420584) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3440961) (lf 134151558971428) (lf 3440961) (lf 3440961))) (node (node (lf 4362346525) (lf 12214255668) (lf 4362346525) (lf 4362346525)) (node (lf 51132458688581) (lf 129755190755364) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846315731) (lf 945857082320945160) (lf 16846315731) (lf 16846315731)) (node (lf 3219847) (lf 6936804525309719674918) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286727) (lf 10939269136) (lf 1099008062591434790) (lf 286727)) (node (lf 30239724199943) (lf 963882476215304244) (lf 30239724199943) (lf 30239724199943)) (node (lf 129756131049668) (lf 1004418176765280294) (lf 129756131049668) (lf 129756131049668)) (node (lf 16712130803) (lf 134153572483080) (lf 16712130803) (lf 16712130803))) (node (node (lf 11476787339) (lf 119857706909760) (lf 882806688208945208) (lf 11476787339)) (node (lf 33538661834789) (lf 1117004871196672076) (lf 33538661834789) (lf 33538661834789)) (node (lf 9076798002144061571270) (lf 134153237889080) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067245757) (lf 8707709956493916209164) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3691192343) (lf 13422690320) (lf 1062957271447470148) (lf 3691192343)) (node (lf 9224227824150620029098) (lf 122608834625544) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925351) (lf 122609103241290) (lf 1925351) (lf 1925351)) (node (lf 3490065) (lf 8560117993903508357140) (lf 3490065) (lf 3490065))) (node (node (lf 51131384569869) (lf 918820090991247388) (lf 51131384569869) (lf 51131384569869)) (node (lf 118210990497927) (lf 1004410478975811604) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943787) (lf 81366276538376) (lf 16040943787) (lf 16040943787)) (node (lf 3342667) (lf 972878680487821348) (lf 3342667) (lf 3342667)))) (node (node (node (lf 872488965) (lf 89620399128600) (lf 8560172049193664806954) (lf 872488965)) (node (lf 10994736874783047434250) (lf 100063074844726) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7583948877) (lf 909832139498405930) (lf 7583948877) (lf 7583948877)) (node (lf 13872496543862660726840) (lf 6124985642184786214924) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 13758472331) (lf 117658683834454) (lf 8560262128882793775160) (lf 13758472331)) (node (lf 65424633258023) (lf 9298086866831360507980) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311374549144) (lf 1062952873400983612) (lf 119311374549144) (lf 119311374549144)) (node (lf 974943) (lf 8560235083095773691916) (lf 974943) (lf 974943))) (node (node (lf 13745439023113) (lf 702645109048705048) (lf 1099005866520936530) (lf 13745439023113)) (node (lf 11658900736126696767516) (lf 860268902083624972) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 16443580645) (lf 1044957723190165586) (lf 16443580645) (lf 16443580645)) (node (lf 3162407) (lf 8707745989688981749780) (lf 3162407) (lf 3162407))) (node (node (lf 846764701413179532) (lf 117658213859356) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 127557845983430) (lf 1062972117538930708) (lf 127557845983430) (lf 127557845983430)) (node (lf 16980484331) (lf 107756703219720) (lf 16980484331) (lf 16980484331)) (node (lf 3539291) (lf 107758314094628) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1543577607) (lf 548910) (lf 846774592655032370) (lf 1543577607)) (node (lf 129754989936780) (lf 12482773050) (lf 129754989936780) (lf 129754989936780)) (node (lf 1089990970954113218) (lf 909832140035276850) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9445854497302812360920) (lf 891789696731217932) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1204243) (lf 819738698689216528) (lf 8560181066288524214332) (lf 1204243)) (node (lf 35737953558581) (lf 9150566962934502342742) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956382669815962) (lf 122608700588100) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958079) (lf 846758097832935444) (lf 1958079) (lf 1958079))) (node (node (lf 119309428072601) (lf 7600878297068635340824) (lf 119309428072601) (lf 119309428072601)) (node (lf 96718788228421268288241696) (lf 1004411577950584844) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 134154914881624) (lf 16040911047) (lf 16040911047)) (node (lf 3359031) (lf 134150351454228) (lf 3359031) (lf 3359031))) (node (node (lf 1269903) (lf 13690830894) (lf 1269903) (lf 1269903)) (node (lf 129207314800843) (lf 111063492804644) (lf 129207314800843) (lf 129207314800843)) (node (lf 8657969261) (lf 846774590507466760) (lf 8657969261) (lf 8657969261)) (node (lf 3309933) (lf 134154914824228) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1188959098322862084) (lf 100066497396790) (lf 8707908135768241799218) (lf 1188959098322862084)) (node (lf 63225878437907) (lf 13690830912) (lf 63225878437907) (lf 63225878437907)) (node (lf 1761367) (lf 1004406083345154104) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 8560090967907697573900) (lf 16846315739) (lf 16846315739))) (node (node (lf 7748434236364146507923) (lf 13422198800) (lf 1062952873400959036) (lf 7748434236364146507923)) (node (lf 16711622809) (lf 122604941836296) (lf 16711622809) (lf 16711622809)) (node (lf 1827035) (lf 108864469696582) (lf 1827035) (lf 1827035)) (node (lf 3252619) (lf 6789167512429386874900) (lf 3252619) (lf 3252619))) (node (node (lf 10537361547) (lf 7896125281440327368728) (lf 10537361547) (lf 10537361547)) (node (lf 125907571875973) (lf 134153237528588) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257865) (lf 134155989672040) (lf 15638257865) (lf 15638257865)) (node (lf 3178821) (lf 93464662720548) (lf 3178821) (lf 3178821))) (node (node (lf 10805813401) (lf 102258876825652) (lf 10805813401) (lf 10805813401)) (node (lf 51132458688525) (lf 16375341092) (lf 51132458688525) (lf 51132458688525)) (node (lf 139104933028083) (lf 1062950674377408520) (lf 139104933028083) (lf 139104933028083)) (node (lf 3539325) (lf 846767995585265702) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1106053) (lf 1335312) (lf 7231952432688632627242) (lf 1106053)) (node (lf 10847144912192639614982) (lf 981897974504865844) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129756131000460) (lf 122606687322150) (lf 129756131000460) (lf 129756131000460)) (node (lf 16577880279) (lf 972892974139195400) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624500363) (lf 138549404860480) (lf 7969885253729721565240) (lf 13624500363)) (node (lf 33538930286613) (lf 1117005970708299854) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798001593970114710) (lf 1004410481660166204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606975724) (lf 7969876222341210996748) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5838921751) (lf 963882476215304208) (lf 1099008064604700740) (lf 5838921751)) (node (lf 1548349) (lf 122609640030216) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 1062960575552520266) (lf 1925283) (lf 1925283)) (node (lf 3490073) (lf 7305757411287486660628) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663780156267462668) (lf 102265050841116) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7896134315035445444742) (lf 1004413777510744084) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9224444023324234301610) (lf 846758097832804360) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293521) (lf 134152767078436) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1409392645) (lf 819744752848519196) (lf 134151827849258) (lf 1409392645)) (node (lf 15771984011) (lf 7896125297933001785398) (lf 15771984011) (lf 15771984011)) (node (lf 184725470298188) (lf 1044940128319766570) (lf 184725470298188) (lf 184725470298188)) (node (lf 136905775554745) (lf 7231790286609372577804) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13758603405) (lf 119857707090010) (lf 1062950674377703480) (lf 13758603405)) (node (lf 93696104730989123407757334) (lf 136353133035596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 891820491177246788) (lf 1794139) (lf 1794139)) (node (lf 2105591) (lf 8707836057283482812428) (lf 2105591) (lf 2105591))) (node (node (lf 48932092846089) (lf 9297861658262689251352) (lf 8707908156658962727000) (lf 48932092846089)) (node (lf 139100906021021) (lf 122604942032908) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443547845) (lf 134154513014866) (lf 16443547845) (lf 16443547845)) (node (lf 3162411) (lf 8707773011286746021908) (lf 3162411) (lf 3162411))) (node (node (lf 221207) (lf 138548935098396) (lf 221207) (lf 221207)) (node (lf 58829979623499) (lf 105014500835364) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676941) (lf 118753161674760) (lf 15906676941) (lf 15906676941)) (node (lf 3162467) (lf 108857825738788) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2617434119) (lf 102259078152244) (lf 7305793456577180106802) (lf 2617434119)) (node (lf 11142328850567594852390) (lf 112162668904506) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8929206034056095482002) (lf 1004421476105519154) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9445854497302006923448) (lf 76971988254732) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 3422773267) (lf 85765396856848) (lf 909830484996472892) (lf 3422773267)) (node (lf 66524816023607) (lf 14630649946) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605901) (lf 1062957277017636932) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658067569) (lf 972858889278357524) (lf 8658067569) (lf 8658067569))) (node (node (lf 972878684850667668) (lf 837753097870065688) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 581699) (lf 1004418175020449804) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 129755190755420) (lf 15503777959) (lf 15503777959)) (node (lf 3359035) (lf 828753594659684388) (lf 3359035) (lf 3359035))) (node (node (lf 1564823) (lf 14630469678) (lf 1564823) (lf 1564823)) (node (lf 8634004080183119200394) (lf 122609640030244) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255332403) (lf 97862709297160) (lf 8255332403) (lf 8255332403)) (node (lf 3539313) (lf 1062977062656868388) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1138699) (lf 12215148598) (lf 7305757431078695960632) (lf 1138699)) (node (lf 102816619585683) (lf 13825065024) (lf 102816619585683) (lf 102816619585683)) (node (lf 47834326425623) (lf 1004411580903374904) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846119099) (lf 7453313345080875483148) (lf 16846119099) (lf 16846119099))) (node (node (lf 3556974613) (lf 100059853537296) (lf 1098987173883461700) (lf 3556974613)) (node (lf 67624059232307) (lf 14965571592) (lf 67624059232307) (lf 67624059232307)) (node (lf 876645) (lf 1062958376529264710) (lf 876645) (lf 876645)) (node (lf 3326211) (lf 7969795161945964691476) (lf 3326211) (lf 3326211))) (node (node (lf 14698111123) (lf 9150512885654113337368) (lf 14698111123) (lf 14698111123)) (node (lf 8412634141899923931268) (lf 122605478903828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712016073) (lf 76968229961736) (lf 16712016073) (lf 16712016073)) (node (lf 3293509) (lf 828760191729549348) (lf 3293509) (lf 3293509))) (node (node (lf 319523) (lf 13422297140) (lf 319523) (lf 319523)) (node (lf 5167947789) (lf 1004400584578973734) (lf 5167947789) (lf 5167947789)) (node (lf 138555110105330) (lf 909830483788398600) (lf 138555110105330) (lf 138555110105330)) (node (lf 3473791) (lf 882796792604295206) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1138823) (lf 138549404860432) (lf 7453331375972059414570) (lf 1138823)) (node (lf 1515687) (lf 14630469684) (lf 1515687) (lf 1515687)) (node (lf 113813078204559) (lf 1062972118746890278) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577650871) (lf 134154914824200) (lf 16577650871) (lf 16577650871))) (node (node (lf 9887580933094851559428) (lf 136352864952440) (lf 909828285973217336) (lf 9887580933094851559428)) (node (lf 11363446580124630417428) (lf 119860190117978) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 66526426882073) (lf 1004418178241675324) (lf 66526426882073) (lf 66526426882073)) (node (lf 1139548161054703804) (lf 1098986070613721100) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14429659287) (lf 963883575726948368) (lf 8707908146763358076998) (lf 14429659287)) (node (lf 33539064504349) (lf 14966030344) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876069) (lf 134153975357514) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 8560136008302017871892) (lf 3490079) (lf 3490079))) (node (node (lf 88521223348365) (lf 10469507100) (lf 88521223348365) (lf 88521223348365)) (node (lf 119310502125765) (lf 105013293318164) (lf 119310502125765) (lf 119310502125765)) (node (lf 68727060930637) (lf 81370034634760) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408215) (lf 945859281344233508) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630683653) (lf 963859940924637212) (lf 7305739413381651562546) (lf 4630683653)) (node (lf 1941675) (lf 9150512902146787754038) (lf 1941675) (lf 1941675)) (node (lf 6107619411) (lf 134153237774378) (lf 6107619411) (lf 6107619411)) (node (lf 141303956283609) (lf 8559955859918876213260) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5301985295) (lf 1597552) (lf 1099008063799394360) (lf 5301985295)) (node (lf 100617327796375) (lf 963883577471844430) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961242) (lf 1004413780731969604) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056439) (lf 134149814583308) (lf 2056439) (lf 2056439))) (node (node (lf 84628054252196339615170568) (lf 83567179104280) (lf 134155988697180) (lf 84628054252196339615170568)) (node (lf 532543) (lf 860285394758287372) (lf 532543) (lf 532543)) (node (lf 7047274567) (lf 118753631895640) (lf 7047274567) (lf 7047274567)) (node (lf 3457327) (lf 8707809040083765051412) (lf 3457327) (lf 3457327))) (node (node (lf 778263) (lf 13422198830) (lf 778263) (lf 778263)) (node (lf 99740291179273090748661770) (lf 105015306240036) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584210991) (lf 16374857736) (lf 7584210991) (lf 7584210991)) (node (lf 3178857) (lf 972892974139195428) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11208417415) (lf 119852807651363) (lf 8707755013380910923826) (lf 11208417415)) (node (lf 32439284441139) (lf 117660227125306) (lf 32439284441139) (lf 32439284441139)) (node (lf 6241804357) (lf 1044932977064927282) (lf 6241804357) (lf 6241804357)) (node (lf 8389615707) (lf 6567788564747913576460) (lf 8389615707) (lf 8389615707))) (node (node (lf 10403094675) (lf 963856087935844368) (lf 8560235109484052758588) (lf 10403094675)) (node (lf 66524279119897) (lf 16912449648) (lf 66524279119897) (lf 66524279119897)) (node (lf 6241755165) (lf 134153572704324) (lf 6241755165) (lf 6241755165)) (node (lf 8657969217) (lf 134150350995476) (lf 8657969217) (lf 8657969217))) (node (node (lf 1946378259) (lf 927825091357048856) (lf 1946378259) (lf 1946378259)) (node (lf 1630403) (lf 105012756447244) (lf 1630403) (lf 1630403)) (node (lf 66528037642341) (lf 16375341148) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277117) (lf 972868784883023908) (lf 3277117) (lf 3277117))) (node (node (lf 8191210140627507527822) (lf 837769590141796404) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5167996997) (lf 14966030372) (lf 5167996997) (lf 5167996997)) (node (lf 16443662547) (lf 846777889042399240) (lf 16443662547) (lf 16443662547)) (node (lf 3449251) (lf 6936777503711955402790) (lf 3449251) (lf 3449251)))) (node (node (node (lf 5033271307) (lf 102265520652346) (lf 846777891189915704) (lf 5033271307)) (node (lf 837769598262853778) (lf 14630469696) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038939215052822) (lf 972882535221231672) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68726792364093) (lf 8560117989505461846028) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 86321931657349) (lf 12482723856) (lf 945863680062013508) (lf 86321931657349)) (node (lf 67623924883483) (lf 105015306240008) (lf 67623924883483) (lf 67623924883483)) (node (lf 843843) (lf 134153706922054) (lf 843843) (lf 843843)) (node (lf 3227913) (lf 1098976175545794580) (lf 3227913) (lf 3227913))) (node (node (lf 1286173) (lf 10201464856) (lf 1286173) (lf 1286173)) (node (lf 12027736550504854511682) (lf 1004396185324437524) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742763) (lf 882782497342062600) (lf 7315742763) (lf 7315742763)) (node (lf 3227975) (lf 97862709297188) (lf 3227975) (lf 3227975))) (node (node (lf 1400995) (lf 524340) (lf 1400995) (lf 1400995)) (node (lf 59929625468997) (lf 846767995786592294) (lf 59929625468997) (lf 59929625468997)) (node (lf 2023543) (lf 1044938474622779400) (lf 2023543) (lf 2023543)) (node (lf 10939293760) (lf 891803991859052582) (lf 10939293760) (lf 10939293760)))))) (node (node (node (node (node (lf 548869) (lf 10939170832) (lf 1062940778773053478) (lf 548869)) (node (lf 10773348927598900822020) (lf 117661166649396) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 112713566560397) (lf 909832139229970470) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986896983) (lf 107758314094600) (lf 7986896983) (lf 7986896983))) (node (node (lf 10403029131) (lf 1116994973108994106) (lf 7453367412465659838520) (lf 10403029131)) (node (lf 33538930286643) (lf 963882483865796684) (lf 33538930286643) (lf 33538930286643)) (node (lf 119311441649815) (lf 1044957721445335096) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088513050138345532) (lf 7969840193544191967244) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 85771907383428) (lf 138546787123216) (lf 8707836088069808390212) (lf 85771907383428)) (node (lf 138001394393243) (lf 107764957872136) (lf 138001394393243) (lf 138001394393243)) (node (lf 1925349) (lf 1004421477716131914) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 7748461254658811691028) (lf 3244301) (lf 3244301))) (node (node (lf 33537050976269) (lf 819740897712701468) (lf 33537050976269) (lf 33537050976269)) (node (lf 127007486189767) (lf 846758100181942292) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906726091) (lf 1044912086343319560) (lf 15906726091) (lf 15906726091)) (node (lf 3195211) (lf 882806686598234148) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335443) (lf 963859940656201752) (lf 7305793452179133595690) (lf 1335443)) (node (lf 1400875) (lf 918834384642506806) (lf 1400875) (lf 1400875)) (node (lf 1071978770998050958) (lf 860288695306485802) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13872528070710259417176) (lf 134155988697096) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 9887797112474236461060) (lf 13826023502) (lf 8560235107285029503032) (lf 9887797112474236461060)) (node (lf 31339772698647) (lf 138551887888496) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903762043033) (lf 1044940129527726140) (lf 136903762043033) (lf 136903762043033)) (node (lf 1007735) (lf 909804096717406220) (lf 1007735) (lf 1007735))) (node (node (lf 14429905047) (lf 917520) (lf 8707836095766389784658) (lf 14429905047)) (node (lf 68723839311901) (lf 16376127496) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693605) (lf 115455097012306) (lf 7315693605) (lf 7315693605)) (node (lf 3260709) (lf 7969876226739257507860) (lf 3260709) (lf 3260709))) (node (node (lf 846764701413228692) (lf 9298077833243826683932) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 118760746303684) (lf 1044957719029415956) (lf 118760746303684) (lf 118760746303684)) (node (lf 13429788191944845590604) (lf 93461307228168) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3440987) (lf 134153035546660) (lf 3440987) (lf 3440987)))) (node (node (node (lf 107762072780933) (lf 1134996726765027356) (lf 7231970451485188653106) (lf 107762072780933)) (node (lf 1941693) (lf 138550679928886) (lf 1941693) (lf 1941693)) (node (lf 133605361377491) (lf 1004410480989077554) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303956185305) (lf 828739301008506892) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1140957193) (lf 1135043456478969976) (lf 8707746011679214305340) (lf 1140957193)) (node (lf 9076653869361651826838) (lf 136353267253326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999919527894007962) (lf 1004421477313478724) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2023647) (lf 765693303332306964) (lf 2023647) (lf 2023647))) (node (node (lf 101715631349909) (lf 1116976278525083672) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564855) (lf 882810539720867852) (lf 1564855) (lf 1564855)) (node (lf 16577798375) (lf 1062968266563772504) (lf 16577798375) (lf 16577798375)) (node (lf 3277107) (lf 1098997066267033620) (lf 3277107) (lf 3277107))) (node (node (lf 1564833) (lf 112155286831150) (lf 1564833) (lf 1564833)) (node (lf 129207314784459) (lf 122608700391460) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211053) (lf 882798990016725000) (lf 7584211053) (lf 7584211053)) (node (lf 3178861) (lf 118753430536228) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13745036271621) (lf 7516741684) (lf 1044932977064902706) (lf 13745036271621)) (node (lf 63225475784723) (lf 1638464) (lf 63225475784723) (lf 63225475784723)) (node (lf 5973254165) (lf 134155385323570) (lf 5973254165) (lf 5973254165)) (node (lf 16980599019) (lf 6936777489418304241676) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013756563) (lf 100059182432272) (lf 8707836083671761879100) (lf 12013756563)) (node (lf 12416639129) (lf 127558314950719) (lf 12416639129) (lf 12416639129)) (node (lf 778331) (lf 1004418178912763974) (lf 778331) (lf 778331)) (node (lf 3195139) (lf 7969741118750436147220) (lf 3195139) (lf 3195139))) (node (node (lf 3959644171) (lf 918844285347528728) (lf 3959644171) (lf 3959644171)) (node (lf 11953940561512599404548) (lf 1062954524816015372) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1621361844068098148) (lf 134155988697151) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3506497) (lf 828755793682972708) (lf 3506497) (lf 3506497))) (node (node (lf 2214797329) (lf 100063074762804) (lf 2214797329) (lf 2214797329)) (node (lf 59928551710789) (lf 129749620613156) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846315699) (lf 972878680487821320) (lf 16846315699) (lf 16846315699)) (node (lf 3375485) (lf 7969822193439333613606) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548871) (lf 13423108112) (lf 6936777505910978658346) (lf 548871)) (node (lf 56628540203047) (lf 13690830900) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713499443340) (lf 972882534013272102) (lf 112713499443340) (lf 112713499443340)) (node (lf 16712130791) (lf 134153706717192) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624270987) (lf 1335360) (lf 8560172056890246201400) (lf 13624270987)) (node (lf 33538661834773) (lf 1135019269706186828) (lf 33538661834773) (lf 33538661834773)) (node (lf 8191327264458147414166) (lf 134152767397944) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304224719085) (lf 1098981672567144460) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5838675991) (lf 136352864600080) (lf 134153572679748) (lf 5838675991)) (node (lf 9224227824150620029082) (lf 111063492804616) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990887) (lf 1044946177043005514) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 8707691946493453205524) (lf 3277077) (lf 3277077))) (node (node (lf 85835946946058649289785356) (lf 10469408796) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 127008023109831) (lf 891817739512496148) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 747678904554258440) (lf 16846250187) (lf 16846250187)) (node (lf 3178833) (lf 101161244229668) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409359877) (lf 1116982327987077144) (lf 909820589391822890) (lf 1409359877)) (node (lf 10994736881380117200906) (lf 1116992771199598646) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5302231057) (lf 972882534281707562) (lf 5302231057) (lf 5302231057)) (node (lf 13872528070709319761976) (lf 6567707499954620760076) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 10537246853) (lf 1117010366271782998) (lf 8707836081472738623544) (lf 10537246853)) (node (lf 65424633159703) (lf 117661435084876) (lf 65424633159703) (lf 65424633159703)) (node (lf 136354006220952) (lf 1062972120223285308) (lf 136354006220952) (lf 136354006220952)) (node (lf 909407) (lf 1098993767195230220) (lf 909407) (lf 909407))) (node (node (lf 31337759285257) (lf 900805697581842456) (lf 1099008065544224850) (lf 31337759285257)) (node (lf 11658900734477227950108) (lf 666609717040283660) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 15638241477) (lf 1062964973599031378) (lf 15638241477) (lf 15638241477)) (node (lf 3211559) (lf 1098986071150592020) (lf 3211559) (lf 3211559))) (node (node (lf 270363) (lf 119857237147676) (lf 270363) (lf 270363)) (node (lf 127557845983428) (lf 134153237594132) (lf 127557845983428) (lf 127557845983428)) (node (lf 15906726093) (lf 108856349065224) (lf 15906726093) (lf 15906726093)) (node (lf 3277149) (lf 1044942872669356068) (lf 3277149) (lf 3277149)))) (node (node (node (lf 2617319431) (lf 100066497314868) (lf 8560136024794692288562) (lf 2617319431)) (node (lf 25841409253391) (lf 102262098100282) (lf 25841409253391) (lf 25841409253391)) (node (lf 981902380672499858) (lf 945860937054306354) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9445854497302812360888) (lf 909804095509135372) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3422724115) (lf 83567178874896) (lf 8707755018878469062716) (lf 3422724115)) (node (lf 31339772813337) (lf 14362214486) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241869901) (lf 1044942878508122180) (lf 6241869901) (lf 6241869901)) (node (lf 9445859000902036996286) (lf 882786895388770324) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 828750302635278484) (lf 100065759117336) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11806492703664705601568) (lf 909832137485139980) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911015) (lf 134155385634904) (lf 16040911015) (lf 16040911015)) (node (lf 3424567) (lf 8707908119275567382548) (lf 3424567) (lf 3424567))) (node (node (lf 1564827) (lf 1117004865827602478) (lf 1564827) (lf 1564827)) (node (lf 129206509461643) (lf 111057050353700) (lf 129206509461643) (lf 129206509461643)) (node (lf 13577380161132323242088) (lf 882803388063301640) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342701) (lf 127550328897572) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1188963496369373188) (lf 109963377926198) (lf 1099005864373452850) (lf 1188963496369373188)) (node (lf 92487031301390908245950482) (lf 112157702848576) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48934106587207) (lf 882810542673657912) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315707) (lf 8707664920497642422284) (lf 16846315707) (lf 16846315707))) (node (node (lf 1220629) (lf 112155286732816) (lf 134153035808828) (lf 1220629)) (node (lf 136351858475160) (lf 105013292728328) (lf 136351858475160) (lf 136351858475160)) (node (lf 1827031) (lf 122608834805830) (lf 1827031) (lf 1827031)) (node (lf 3285391) (lf 6936741465019331723284) (lf 3285391) (lf 3285391))) (node (node (lf 12550643867) (lf 112160387203096) (lf 12550643867) (lf 12550643867)) (node (lf 125907840311429) (lf 134149814607884) (lf 125907840311429) (lf 125907840311429)) (node (lf 136904835899593) (lf 134156257845356) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195205) (lf 1044928579017981988) (lf 3195205) (lf 3195205))) (node (node (lf 10805805208) (lf 109963645501492) (lf 10805805208) (lf 10805805208)) (node (lf 59928551710733) (lf 16376389668) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104933028069) (lf 134152767078408) (lf 139104933028069) (lf 139104933028069)) (node (lf 3359103) (lf 8560136018197622521894) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138821) (lf 1597456) (lf 7969822195638356869162) (lf 1138821)) (node (lf 12282290311) (lf 13825065012) (lf 12282290311) (lf 12282290311)) (node (lf 1695823) (lf 1044940128051331110) (lf 1695823) (lf 1695823)) (node (lf 16577880247) (lf 1044950569250865160) (lf 16577880247) (lf 16577880247))) (node (node (lf 7453250302387237781643) (lf 112163608428579) (lf 1098987173078155320) (lf 7453250302387237781643)) (node (lf 31339638464533) (lf 14362935382) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 891817742196850748) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345131196) (lf 882782498953134092) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10268893331) (lf 981896874993221648) (lf 1098997069622476870) (lf 10268893331)) (node (lf 35738222026805) (lf 118760074313736) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990851) (lf 1062960569982378058) (lf 1990851) (lf 1990851)) (node (lf 3490077) (lf 7453331363877431509012) (lf 3490077) (lf 3490077))) (node (node (lf 85837127663781805736230924) (lf 837755300114546716) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8486430125394151096454) (lf 1004418175557320724) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941613) (lf 882786895388639240) (lf 1941613) (lf 1941613)) (node (lf 3342673) (lf 882808885621522468) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483134469) (lf 837759151358033948) (lf 1099005863836581930) (lf 2483134469)) (node (lf 1053944578863022218) (lf 112162400469046) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 184723188580368) (lf 1044957720505810986) (lf 184723188580368) (lf 184723188580368)) (node (lf 136905775456473) (lf 7305577262904345001996) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 918820095354028164) (lf 1117012565295038554) (lf 134152767373368) (lf 918820095354028164)) (node (lf 101717107957927) (lf 138552156323916) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278219) (lf 1004411581708681284) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105583) (lf 1098997065730162700) (lf 2105583) (lf 2105583))) (node (node (lf 84626873552489231146975240) (lf 10200924184) (lf 1099005866923589720) (lf 84626873552489231146975240)) (node (lf 16980091037) (lf 860278797688422412) (lf 16980091037) (lf 16980091037)) (node (lf 1099008067021611204) (lf 134154512228434) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3309867) (lf 1098989369685524500) (lf 3309867) (lf 3309867))) (node (node (lf 221199) (lf 100059182432302) (lf 221199) (lf 221199)) (node (lf 58829174300683) (lf 122606686879780) (lf 58829174300683) (lf 58829174300683)) (node (lf 16980484301) (lf 6174310408) (lf 16980484301) (lf 16980484301)) (node (lf 3195235) (lf 1062958370958917668) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4765048839) (lf 10939269172) (lf 7969876243231931924530) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 918836586081779770) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6241853523) (lf 105015306584114) (lf 6241853523) (lf 6241853523)) (node (lf 9445854496202495295672) (lf 1044912086343516172) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 5570256915) (lf 85766202163216) (lf 8560199080687033729084) (lf 5570256915)) (node (lf 66524279136281) (lf 136354072559706) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398229021) (lf 1062957271447494724) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658067521) (lf 81370034765844) (lf 8658067521) (lf 8658067521))) (node (node (lf 972878685320454294) (lf 9297996766251510611992) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 614467) (lf 972882532268441612) (lf 614467) (lf 614467)) (node (lf 9076870068535266164902) (lf 129749620613212) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391803) (lf 846767993437601828) (lf 3391803) (lf 3391803))) (node (node (lf 1826967) (lf 917550) (lf 1826967) (lf 1826967)) (node (lf 8634058123378647646346) (lf 118760074313764) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7718199347) (lf 1044932977064558600) (lf 7718199347) (lf 7718199347)) (node (lf 3252619) (lf 134155988697124) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1006739467) (lf 100066497790006) (lf 7453331383668640809016) (lf 1006739467)) (node (lf 133603213631667) (lf 113257214492736) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038939215151174) (lf 909832140437930040) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2072701) (lf 7748461250260765179916) (lf 2072701) (lf 2072701))) (node (node (lf 3557007381) (lf 109963377033232) (lf 909834883042984004) (lf 3557007381)) (node (lf 33539064422427) (lf 105014500835336) (lf 33539064422427) (lf 33539064422427)) (node (lf 827459) (lf 1062958370959122502) (lf 827459) (lf 827459)) (node (lf 3350935) (lf 801722103706828820) (lf 3350935) (lf 3350935))) (node (node (lf 12550627467) (lf 117657945423896) (lf 12550627467) (lf 12550627467)) (node (lf 1026930679425286276) (lf 860278798225293332) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1117020816129425608) (lf 801717702841434120) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3342661) (lf 846774590507466788) (lf 3342661) (lf 3342661))) (node (node (lf 352291) (lf 112155286831156) (lf 352291) (lf 352291)) (node (lf 7315628109) (lf 860288695038050342) (lf 7315628109) (lf 7315628109)) (node (lf 136355885498596) (lf 945859281344233480) (lf 136355885498596) (lf 136355885498596)) (node (lf 3539327) (lf 8707745999584586399782) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204359) (lf 819744752580083736) (lf 7969840210036866383914) (lf 1204359)) (node (lf 1908903) (lf 917556) (lf 1908903) (lf 1908903)) (node (lf 131405532717199) (lf 134153237741606) (lf 131405532717199) (lf 131405532717199)) (node (lf 9150697582724241866934) (lf 127550328897544) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 81000833945388945089052676) (lf 13691543628) (lf 8560199078488010473528) (lf 81000833945388945089052676)) (node (lf 11363464594523139899412) (lf 1638512) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 8120901657) (lf 972882535489667132) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609204256956) (lf 891789698207891468) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 12282159251) (lf 981897974504865808) (lf 1099005865715630150) (lf 12282159251)) (node (lf 68723570860085) (lf 127556167467016) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315726437) (lf 134155385520202) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 8707709960891962720276) (lf 3522847) (lf 3522847))) (node (node (lf 103914654638229) (lf 85769423683612) (lf 103914654638229) (lf 103914654638229)) (node (lf 128106595147973) (lf 81370236551188) (lf 128106595147973) (lf 128106595147973)) (node (lf 110016824881924623630630988) (lf 1044916484389896200) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3424599) (lf 972880879511109668) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630814725) (lf 981874339434151964) (lf 7748461271151486107698) (lf 4630814725)) (node (lf 12684976269) (lf 117659958689846) (lf 12684976269) (lf 12684976269)) (node (lf 7718232147) (lf 1004403883919212594) (lf 7718232147) (lf 7718232147)) (node (lf 141303956283577) (lf 8707529812508821061644) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13892706443) (lf 16644333688) (lf 7748515319844572790844) (lf 13892706443)) (node (lf 135801968418983) (lf 119860592590926) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357895706) (lf 945863686705791044) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056431) (lf 8707908114877520871436) (lf 2056431) (lf 2056431))) (node (node (lf 84628054252200188107194376) (lf 109961363750936) (lf 134156257165404) (lf 84628054252200188107194376)) (node (lf 516155) (lf 1004400582834143244) (lf 516155) (lf 516155)) (node (lf 7047274535) (lf 122610042765400) (lf 7047274535) (lf 7047274535)) (node (lf 3506479) (lf 1098993767732101140) (lf 3506479) (lf 3506479))) (node (node (lf 86441664369572614215221262) (lf 112155286732846) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291233316286277107722) (lf 105015708942372) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449731119) (lf 801731996492808200) (lf 7449731119) (lf 7449731119)) (node (lf 3211625) (lf 115454895603748) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13355901063) (lf 426019) (lf 1098987172675502130) (lf 13355901063)) (node (lf 30240126951443) (lf 119859250413626) (lf 30240126951443) (lf 30240126951443)) (node (lf 6241804309) (lf 1044957721042681906) (lf 6241804309) (lf 6241804309)) (node (lf 8389615675) (lf 7231871351402665394188) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013707411) (lf 981870486713761808) (lf 8707809062073997606972) (lf 12013707411)) (node (lf 66524816023577) (lf 138555109113976) (lf 66524816023577) (lf 66524816023577)) (node (lf 8389369885) (lf 134155385471044) (lf 8389369885) (lf 8389369885)) (node (lf 17249050873) (lf 6567788569145960087572) (lf 17249050873) (lf 17249050873))) (node (node (lf 1946378251) (lf 10201071640) (lf 1946378251) (lf 1946378251)) (node (lf 1663171) (lf 76972190040076) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860044900) (lf 16376389724) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3350935) (lf 91265639432228) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 100059853537332) (lf 1318945) (lf 1318945)) (node (lf 6241755211) (lf 127556167467044) (lf 6241755211) (lf 6241755211)) (node (lf 16443662515) (lf 882806686598234120) (lf 16443662515) (lf 16443662515)) (node (lf 3506553) (lf 7231925408891845099558) (lf 3506553) (lf 3506553)))) (node (node (node (lf 2885902347) (lf 963872585778118714) (lf 8560136028093227171896) (lf 2885902347)) (node (lf 1089973376620322978) (lf 917568) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 119311441748167) (lf 1004421476508172344) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020102025499227553884) (lf 8707691942095406694412) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 702645114753925252) (lf 13422297104) (lf 8707809066472044118084) (lf 702645114753925252)) (node (lf 94905178124558541550665754) (lf 105015708942344) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843811) (lf 134155385487430) (lf 843811) (lf 843811)) (node (lf 3293449) (lf 6936804515414115024916) (lf 3293449) (lf 3293449))) (node (node (lf 15944730714125) (lf 136349643374616) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027664488512300269574) (lf 860285395295158292) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8255266859) (lf 891789696731021320) (lf 8255266859) (lf 8255266859)) (node (lf 3260743) (lf 1044932977064558628) (lf 3260743) (lf 3260743))) (node (node (lf 1466531) (lf 7516717108) (lf 1466531) (lf 1466531)) (node (lf 51132458639373) (lf 882810541465698342) (lf 51132458639373) (lf 51132458639373)) (node (lf 8121147507) (lf 1062952873400696840) (lf 8121147507) (lf 8121147507)) (node (lf 1335363) (lf 8707755006783841157158) (lf 1335363) (lf 1335363)))))) (node (node (node (node (node (lf 90119) (lf 100066497314832) (lf 134151559413798) (lf 90119)) (node (lf 10773348927598900822020) (lf 1638452) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130305886871693) (lf 1004413778718703654) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986798679) (lf 1044942872669356040) (lf 7986798679) (lf 7986798679))) (node (node (lf 11476770955) (lf 1135009371618508858) (lf 7748515317645549535288) (lf 11476770955)) (node (lf 31339638579237) (lf 13691846732) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164807) (lf 1062954527768805432) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025498287898684) (lf 846753701934104588) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 85772108734596) (lf 112163608428560) (lf 1098997069488259140) (lf 85772108734596)) (node (lf 102816351084699) (lf 122608700391432) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 111063492952138) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 7969822183543728963604) (lf 3293453) (lf 3293453))) (node (node (lf 51129237020685) (lf 837755296490618908) (lf 51129237020685) (lf 51129237020685)) (node (lf 113812943986823) (lf 1004406080929234964) (lf 113812943986823) (lf 113812943986823)) (node (lf 15906726059) (lf 1062926485121237000) (lf 15906726059) (lf 15906726059)) (node (lf 3244363) (lf 891813885987192868) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7158066364012550996100) (lf 981874339165716504) (lf 7748515309948968140842) (lf 7158066364012550996100)) (node (lf 32438747488267) (lf 927841584031465526) (lf 32438747488267) (lf 32438747488267)) (node (lf 1071978770998018190) (lf 882810541734133802) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13872528070710259417144) (lf 134156257165320) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10537246859) (lf 14362632278) (lf 1098993770148020280) (lf 10537246859)) (node (lf 65424767508519) (lf 1135043458961997944) (lf 65424767508519) (lf 65424767508519)) (node (lf 136903761928345) (lf 1044938474623066172) (lf 136903761928345) (lf 136903761928345)) (node (lf 1007711) (lf 8707773006888699510796) (lf 1007711) (lf 1007711))) (node (node (lf 7896026202252887867526) (lf 16643981328) (lf 1098997070427783250) (lf 7896026202252887867526)) (node (lf 68723570810909) (lf 16375341064) (lf 68723570810909) (lf 68723570810909)) (node (lf 6778560549) (lf 122609640112210) (lf 6778560549) (lf 6778560549)) (node (lf 3309861) (lf 882786896999645204) (lf 3309861) (lf 3309861))) (node (node (lf 846764701413228684) (lf 113260167282716) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 127556839325892) (lf 1062954525352886292) (lf 127556839325892) (lf 127556839325892)) (node (lf 13429788193594314358860) (lf 101158828146696) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3473755) (lf 945863679390810148) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1105927) (lf 376867) (lf 7305757427780161077298) (lf 1105927)) (node (lf 1941645) (lf 1116992771199991862) (lf 1941645) (lf 1941645)) (node (lf 120410953375891) (lf 891817741525762098) (lf 120410953375891) (lf 120410953375891)) (node (lf 141303956054201) (lf 846753699786424332) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2214731785) (lf 702645106632753168) (lf 1098986073834946620) (lf 2214731785)) (node (lf 9076653868811560468630) (lf 138552290541646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331868826) (lf 107764958068804) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2023615) (lf 801722100888141844) (lf 2023615) (lf 2023615))) (node (node (lf 119307817394325) (lf 819738699360550936) (lf 119307817394325) (lf 119307817394325)) (node (lf 11806208975238779568160) (lf 1004410478438940684) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638257863) (lf 1062972122102333528) (lf 15638257863) (lf 15638257863)) (node (lf 3375413) (lf 1044916484390486036) (lf 3375413) (lf 3375413))) (node (node (lf 1826977) (lf 524334) (lf 1826977) (lf 1826977)) (node (lf 120410282221707) (lf 108864469516324) (lf 120410282221707) (lf 120410282221707)) (node (lf 70926084186217) (lf 134151827439624) (lf 70926084186217) (lf 70926084186217)) (node (lf 3195245) (lf 1044953867785797668) (lf 3195245) (lf 3195245)))) (node (node (node (lf 9739988966106397196292) (lf 138549404860468) (lf 1062947375842820146) (lf 9739988966106397196292)) (node (lf 32439284424723) (lf 136352864600128) (lf 32439284424723) (lf 32439284424723)) (node (lf 6241689621) (lf 860290895269298232) (lf 6241689621) (lf 6241689621)) (node (lf 16980599003) (lf 7748434228663000907788) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161240211) (lf 102258474123280) (lf 1098997068951388220) (lf 14161240211)) (node (lf 16711622839) (lf 127556167467103) (lf 16711622839) (lf 16711622839)) (node (lf 778327) (lf 972886383981690950) (lf 778327) (lf 778327)) (node (lf 3219847) (lf 8707610881700160389140) (lf 3219847) (lf 3219847))) (node (node (lf 6107389979) (lf 13423018008) (lf 6107389979) (lf 6107389979)) (node (lf 125907840344261) (lf 1062926485121916940) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835915977) (lf 134155989409896) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522881) (lf 846770192460890148) (lf 3522881) (lf 3522881))) (node (node (lf 4362346521) (lf 1116992771199516724) (lf 4362346521) (lf 4362346521)) (node (lf 42336231399437) (lf 129757338239012) (lf 42336231399437) (lf 42336231399437)) (node (lf 16309182643) (lf 101161244229640) (lf 16309182643) (lf 16309182643)) (node (lf 3391869) (lf 1098979475288686630) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548883) (lf 117658683621392) (lf 1098976177022189610) (lf 548883)) (node (lf 56628003266567) (lf 112157702848564) (lf 56628003266567) (lf 56628003266567)) (node (lf 1062962225558880396) (lf 1004421475300212774) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16712130775) (lf 1062960569982205960) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476885643) (lf 10939662400) (lf 8707746009480191049784) (lf 11476885643)) (node (lf 29140480991253) (lf 963883583377424462) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571222) (lf 134155385372728) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224719037) (lf 7453367388276404027404) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3691175955) (lf 138551887888400) (lf 8707908145663846449220) (lf 3691175955)) (node (lf 9224227824150619963546) (lf 122609103093768) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892515) (lf 1044946171204460618) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 1098979474080727060) (lf 3293461) (lf 3293461))) (node (node (lf 85837127663781805736280084) (lf 85769423585308) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118211393151111) (lf 1004411578487455764) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250155) (lf 801722100888010760) (lf 16846250155) (lf 16846250155)) (node (lf 3211601) (lf 1044936275599491108) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483101701) (lf 1134996726496591896) (lf 1098989371161919530) (lf 2483101701)) (node (lf 12550758539) (lf 13423263798) (lf 12550758539) (lf 12550758539)) (node (lf 7583948817) (lf 105014769713194) (lf 7583948817) (lf 7583948817)) (node (lf 136905775554793) (lf 6789068428839538032652) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 112710479093893) (lf 1135024764781297750) (lf 1098997068682952760) (lf 112710479093893)) (node (lf 93696104730989123407855654) (lf 119860458373196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1117012018962432152) (lf 134153237921852) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 115457138689183988937637950) (lf 972854491500707852) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 48929945329673) (lf 85772107743256) (lf 1062968266563747928) (lf 48929945329673)) (node (lf 12685107357) (lf 1004384090159480844) (lf 12685107357) (lf 12685107357)) (node (lf 16443613413) (lf 1062964968028889170) (lf 16443613413) (lf 16443613413)) (node (lf 3309863) (lf 8707754996888236507156) (lf 3309863) (lf 3309863))) (node (node (lf 270359) (lf 10469900316) (lf 270359) (lf 270359)) (node (lf 1663051) (lf 134150351478804) (lf 1663051) (lf 1663051)) (node (lf 139104127590605) (lf 111055640756232) (lf 139104127590605) (lf 139104127590605)) (node (lf 3318163) (lf 1062957271447273508) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 100060054863924) (lf 8707709977384637136946) (lf 4764803079)) (node (lf 61026049810471) (lf 1135017069743407162) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089988771729391762) (lf 1004418177570586674) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9445854497302812229816) (lf 945832893064970252) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5570207763) (lf 10200743952) (lf 7748542341442337062972) (lf 5570207763)) (node (lf 66524279136309) (lf 136353804124246) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389369947) (lf 1044942872669577284) (lf 8389369947) (lf 8389369947)) (node (lf 2105473) (lf 891794094777729044) (lf 2105473) (lf 2105473))) (node (node (lf 972865490711134356) (lf 819738702581776408) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11806492703664705568800) (lf 1004413776973873164) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781959) (lf 127556167467100) (lf 16577781959) (lf 16577781959)) (node (lf 3506487) (lf 1099005862360186900) (lf 3506487) (lf 3506487))) (node (node (lf 1826971) (lf 13825065006) (lf 1826971) (lf 1826971)) (node (lf 8634058124478226456770) (lf 122609103093796) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1990771) (lf 945853783786012680) (lf 1990771) (lf 1990771)) (node (lf 3285391) (lf 129749620588580) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1188963496839159814) (lf 918834390481076278) (lf 1099008063396741170) (lf 1188963496839159814)) (node (lf 92487031319405306755432466) (lf 1117004865827602496) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 65426915254343) (lf 1004410481391730744) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846250203) (lf 1098976175008923660) (lf 16846250203) (lf 16846250203))) (node (node (lf 29139004497941) (lf 426000) (lf 8707908141265799938108) (lf 29139004497941)) (node (lf 1531963) (lf 81370235961352) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 1044943978019749958) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 1098971777499217940) (lf 3293443) (lf 3293443))) (node (node (lf 14698127515) (lf 9150503878454858579992) (lf 14698127515) (lf 14698127515)) (node (lf 1026932878649893058) (lf 134155385012236) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16712016101) (lf 134156257165407) (lf 16712016101) (lf 16712016101)) (node (lf 3227973) (lf 1062942977795899428) (lf 3227973) (lf 3227973))) (node (node (lf 1335331) (lf 12482723892) (lf 1335331) (lf 1335331)) (node (lf 6241755205) (lf 860280998456541222) (lf 6241755205) (lf 6241755205)) (node (lf 1135043461982863588) (lf 882808885621522440) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3383707) (lf 1098981674311974950) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 10939662352) (lf 8560118005998136262698) (lf 1204357)) (node (lf 15503646887) (lf 981902372551442484) (lf 15503646887) (lf 15503646887)) (node (lf 5302214727) (lf 1044957720237375526) (lf 5302214727) (lf 5302214727)) (node (lf 16577781975) (lf 1062964968028782600) (lf 16577781975) (lf 16577781975))) (node (node (lf 1155085) (lf 119860190535770) (lf 7748542339243313807416) (lf 1155085)) (node (lf 33538661720085) (lf 117661166862422) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120901719) (lf 1004411581171810364) (lf 8120901719) (lf 8120901719)) (node (lf 1153060609606975676) (lf 8560172032700990390284) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10268893319) (lf 13690830864) (lf 1062958370959097926) (lf 10268893319)) (node (lf 35738222026781) (lf 122610042732552) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990819) (lf 1062972121162809418) (lf 1990819) (lf 1990819)) (node (lf 3522845) (lf 7969840197942238478356) (lf 3522845) (lf 3522845))) (node (node (lf 86322065875085) (lf 109961632284700) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466154191170060422) (lf 972882532805312532) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727060930667) (lf 945837291111350280) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162451) (lf 891816085010481188) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4630618117) (lf 89620667170844) (lf 6936804531906789441586) (lf 4630618117)) (node (lf 1548459) (lf 9150503894947532996662) (lf 1548459) (lf 1548459)) (node (lf 1513271052682756112) (lf 1062954526829281322) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 136905775325369) (lf 7453151215494289850380) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1171471) (lf 1135026963804553306) (lf 8707908139066776682552) (lf 1171471)) (node (lf 101717107957911) (lf 1135019264605814860) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961290) (lf 909834889686761540) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105567) (lf 1044912086343974924) (lf 2105567) (lf 2105567))) (node (node (lf 84628054144109948558278664) (lf 819738698689445912) (lf 1099008065946878040) (lf 84628054144109948558278664)) (node (lf 138551150198940) (lf 1004393985764278284) (lf 138551150198940) (lf 138551150198940)) (node (lf 1892455) (lf 134155385585746) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 7969939277134040809492) (lf 3359023) (lf 3359023))) (node (node (lf 778267) (lf 102258474123310) (lf 778267) (lf 778267)) (node (lf 99740291233317385855918146) (lf 105014769303588) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1135037413930598604) (lf 127550328438792) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3309923) (lf 134153706717220) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11208351879) (lf 4496818228) (lf 8560172053591711318066) (lf 11208351879)) (node (lf 11142328850567594819598) (lf 113262180548666) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5973368901) (lf 122607492628530) (lf 5973368901) (lf 5973368901)) (node (lf 2056315) (lf 1062926485121433612) (lf 2056315) (lf 2056315))) (node (node (lf 5570453523) (lf 109961631989776) (lf 7969939299124273365052) (lf 5570453523)) (node (lf 35737953542169) (lf 138553095848026) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718605853) (lf 1062972120760156228) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034801) (lf 1044916484390027284) (lf 8658034801) (lf 8658034801))) (node (node (lf 972878685320454292) (lf 109961363849240) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 680003) (lf 972854491702034444) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 129757338239068) (lf 1908841) (lf 1908841)) (node (lf 3440955) (lf 882796790993436708) (lf 3440955) (lf 3440955))) (node (node (lf 1564815) (lf 16643981358) (lf 1564815) (lf 1564815)) (node (lf 8634058124478159274122) (lf 122610042732580) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577896691) (lf 1062947375842476040) (lf 16577896691) (lf 16577896691)) (node (lf 3375481) (lf 134156257165348) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1812045835) (lf 1116992774085738550) (lf 7748479288848530505784) (lf 1812045835)) (node (lf 133602945163411) (lf 1117005965339246656) (lf 133602945163411) (lf 133602945163411)) (node (lf 103366625961301253300994070) (lf 945860937456959544) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727732019261) (lf 7969822179145682452492) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 83417800140907063963435012) (lf 12214255632) (lf 8707773037675025088580) (lf 83417800140907063963435012)) (node (lf 32439015923739) (lf 122606686879752) (lf 32439015923739) (lf 32439015923739)) (node (lf 876647) (lf 1062972120894373958) (lf 876647) (lf 876647)) (node (lf 3178761) (lf 8560090972305744085012) (lf 3178761) (lf 3178761))) (node (node (lf 14698111115) (lf 963853890657894424) (lf 14698111115) (lf 14698111115)) (node (lf 1026932878448541828) (lf 1004393986301149204) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925227) (lf 828739301008310280) (lf 1925227) (lf 1925227)) (node (lf 3162439) (lf 882803388063301668) (lf 3162439) (lf 3162439))) (node (node (lf 417827) (lf 117653516058676) (lf 417827) (lf 417827)) (node (lf 6241755149) (lf 1004403883113906214) (lf 6241755149) (lf 6241755149)) (node (lf 138554908754148) (lf 972880879511109640) (lf 138554908754148) (lf 138554908754148)) (node (lf 10939293712) (lf 1098986072358551590) (lf 10939293712) (lf 10939293712))))) (node (node (node (node (lf 1335431) (lf 89620398735384) (lf 846770194608521258) (lf 1335431)) (node (lf 15637880999) (lf 16643981364) (lf 15637880999) (lf 15637880999)) (node (lf 131405532684431) (lf 134151559438374) (lf 131405532684431) (lf 131405532684431)) (node (lf 2039929) (lf 129749620588552) (lf 2039929) (lf 2039929))) (node (node (lf 9887797105876965343236) (lf 13691805772) (lf 8707773031077955321912) (lf 9887797105876965343236)) (node (lf 11363464596172608667668) (lf 16644636792) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1549304248486510616) (lf 105015977672764) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1056891) (lf 8560181039900245147660) (lf 1056891) (lf 1056891))) (node (node (lf 14429642899) (lf 13825064976) (lf 1044946171204436042) (lf 14429642899)) (node (lf 68723570860061) (lf 127558314950664) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258181) (lf 972892981051457618) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 1098981673104015380) (lf 3178789) (lf 3178789))) (node (node (lf 103914386137229) (lf 13423050780) (lf 103914386137229) (lf 103914386137229)) (node (lf 128107668906183) (lf 122605479362580) (lf 128107668906183) (lf 128107668906183)) (node (lf 13429788193594314408036) (lf 1062930883167813640) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490135) (lf 103360267517988) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10000375941) (lf 10940022812) (lf 8560118010396182773810) (lf 10000375941)) (node (lf 15906349227) (lf 119858981978166) (lf 15906349227) (lf 15906349227)) (node (lf 7718264915) (lf 846774592856358962) (lf 7718264915) (lf 7718264915)) (node (lf 136905641238745) (lf 1098959682334261260) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 13892706439) (lf 16912769148) (lf 7969876248729490063420) (lf 13892706439)) (node (lf 7010591510958326464662) (lf 981897975981359182) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407855819) (lf 1004418178778546244) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056415) (lf 1099005861823315980) (lf 2056415) (lf 2056415))) (node (node (lf 101715094462613) (lf 918817891967991832) (lf 1099008067020619880) (lf 101715094462613)) (node (lf 516151) (lf 860288693293219852) (lf 516151) (lf 516151)) (node (lf 7986798631) (lf 1044953873624399960) (lf 7986798631) (lf 7986798631)) (node (lf 3522863) (lf 972858889547218964) (lf 3522863) (lf 3522863))) (node (node (lf 1319067) (lf 426030) (lf 1319067) (lf 1319067)) (node (lf 120410416455883) (lf 105015977410596) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943823) (lf 828753594659684360) (lf 16040943823) (lf 16040943823)) (node (lf 3228009) (lf 1044950569250865188) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13356032135) (lf 1335348) (lf 1098989371698790450) (lf 13356032135)) (node (lf 63225610018867) (lf 12483166266) (lf 63225610018867) (lf 63225610018867)) (node (lf 5570600981) (lf 1062947375842844722) (lf 5570600981) (lf 5570600981)) (node (lf 8255332411) (lf 747674510131773452) (lf 8255332411) (lf 8255332411))) (node (node (lf 14161191059) (lf 10469212176) (lf 1098993770416455740) (lf 14161191059)) (node (lf 11511056563710617616408) (lf 105013293342740) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 68725718491165) (lf 909835989198389318) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249042680) (lf 6789149498030877360148) (lf 17249042680) (lf 17249042680))) (node (node (lf 3959660571) (lf 83570400428056) (lf 3959660571) (lf 3959660571)) (node (lf 1728707) (lf 122604942491660) (lf 1728707) (lf 1728707)) (node (lf 1621357445551800420) (lf 1062977068226936936) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3375425) (lf 1044926379994693668) (lf 3375425) (lf 3375425))) (node (node (lf 2214830105) (lf 109963377033268) (lf 2214830105) (lf 2214830105)) (node (lf 7315497035) (lf 127550328922148) (lf 7315497035) (lf 7315497035)) (node (lf 16577880275) (lf 891813885987192840) (lf 16577880275) (lf 16577880275)) (node (lf 3539321) (lf 8707664934791293583398) (lf 3539321) (lf 3539321)))) (node (node (node (lf 5033385995) (lf 981886984287633466) (lf 8707709980683172020280) (lf 5033385995)) (node (lf 1089971177395601554) (lf 16643981376) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 135804250415315) (lf 105015709237304) (lf 135804250415315) (lf 135804250415315)) (node (lf 14020102025499227553852) (lf 1098979473543856140) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 702645114753925252) (lf 112155286831120) (lf 1098993770953326660) (lf 702645114753925252)) (node (lf 103916399648939) (lf 122607894986760) (lf 103916399648939) (lf 103916399648939)) (node (lf 942187) (lf 945866985240674378) (lf 942187) (lf 942187)) (node (lf 3326217) (lf 7231952420594004721684) (lf 3326217) (lf 3326217))) (node (node (lf 33537051025421) (lf 138548666662936) (lf 33537051025421) (lf 33537051025421)) (node (lf 12027736546106338197510) (lf 860288693830090772) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7181262891) (lf 945832893064773640) (lf 7181262891) (lf 7181262891)) (node (lf 3293511) (lf 1062947375842476068) (lf 3293511) (lf 3293511))) (node (node (lf 1315079680977813508) (lf 136347495432244) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 59928551661581) (lf 1004410480183771174) (lf 59928551661581) (lf 59928551661581)) (node (lf 8121147495) (lf 134153035546632) (lf 8121147495) (lf 8121147495)) (node (lf 10939662403) (lf 1098987171870195750) (lf 10939662403) (lf 10939662403)))))))
set_option maxRecDepth 524288 in
private def p34360 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45861ae9160a4a30d6c928524f85d2493a2a8c35f0aa1464e2769192a38307f48e04783868a1e0a92dc04322e5496629585f08e231f6c388479f8332076a3a7c74f0f621e7a3a6c7db0e99495e0b681a0a4ab05dc083525380be0ea2928c05f0aa60e62927c3450c220464161524d8cce1a5a227c35f089d1c5e3b48716a497059c330843b09754926334830aa43b48747d38ecd08ba3eaa923c4ed0951491624e849712e9490e1a28119057d1f663ed87d8a48337ec6c281851b39366e9208d9b0312062c6b84d9b9b3606146c152419b2635e40c38df8a47f3cb4883845921fd48f67a5910d08be44a291dc6b30d761a4a227c5e7089d48e60b580a7034148de27686170712124291acbb11a6e117c66e52339e3e437c22f90c6889f03a4227523182c210ec25c430d86860c32917c1bf03920532916c1c703aa0532915c0df08a148a6914845b08aa3ea2914cfbb08c23e9a913c4ed0959154627584ed089515362a8854d0d9909b60fb826ca44b116422f8e02a44707ac0a6522186be037c22750d988be436290fc6690619487690e8ed108b63b5290ec46708be3ef290dc35f089d486629d804f0ac2485e03692158f821bf63d786fca42702e412b52118a7e1744155850104261bd43dc430f86860c3a907c3430cd20c3a906c16d034d3a9e28f856093ff07d403c822c93cf126c54f43e993ce0fa474a83e51d710fa64f383e907c63a621f4c3e913cf3a9c75283fb1d1d25161fb83f307c243d249dc57b03ea01e48f6822d230e1c0249bc947126e24ec4ee82dd13cd24ee16882d513fd24de4a38945126e0b4c49d520b8d761ac432952098da61a02903c11b091d48161a185d90bba0c423c4c3550afe1e248fe520387d60f9c8855201837e07240a751ff868617642ee830aa3fb07d4040822c8ee71ebc3b951fb837e07240aa470f8f5e1c3a8fcc3fb07fa361a8fbce2108ba38628fac0f5031d47ce2dd8341017209528f8c6d506951a7605980a70d3a015c01351ef86a20fc42918364a3db01e48d851eb8a4a15ec0fa8079235608ac8f4d1870e3d479e8e886dd0d9947961ad84ef09da0e628f1c133025e3bfa3a0c7e10e8147867d885252225055e28c85eb0b6d054e0a981c102ad477e074845285630cfc15851dd8df21db28edc03106c909de0138a2d04ee0b0a8ecc08907a1475e0b7816b07a147563af87378fde1cda8e9c11b02a9474633286630a31473e2c485c2a39b02241e951cb81120f528e4c3350d35471e330816705f9471627583430ce61b328e1c04306e547062f380e904fd06ae2eb85190c1a17d20d4c1a9037e06aa102c521040946fe2a08055070146f610191bb80d646e639086f98fc61be2373c0dd007e067c0824655809e04a403646518caa1acc3284437882a080c39086e70f1e0fe421b51b78406168c8dac7c90e4516768bd859ca33b46748574437818a172421b51b384061bae39186eb0e0a46c601583f9235f031404f51ad848e39da100c1f1040146ae0f88035040d46a62bc85a0a34f15ec2d051a586ca16948d1c76f0f931f543e4519f8b92157a8cec52f215a467c7c58533211200f48ce46f18ee61bc48d0c7270405467e39386f10ee63e2c2999089007a0d4428d83f106c9467628d82028f07186c09282c28dc71e0c371871f0405466e3b786eb0f9246662e485a0a32f1e0c3f0871ea32b17943398280a327186c092848e8e1b1c943e7870ca3231e0c3f08700a31f18bc31c86cca31701041b946458e261ec43ee41078cce131a080c107002e0402002c3df000918d631a86450d99169e1ae918a8b47169c27985a2a31b15e41f485a4a317164404983d286eb0d641d08374a30719c4185517b89ee157a8b4c0db01b2076a8a7c53b230645f21b8c35906e11a760cb819b014e076c06c914e8d371a6c358869ca29f07e405a8027032e066c8a7473183fa45a2002c005000645ea212c4ef08491bd637a8730a2ef1cbc3bfc7af0efd1cce8bb8732a3131f843c1437786b20dda3bbc6e30eed45ce1ac9172a30f1f843995185804204128c1c77f0ac21bc43e051818ef21e128bfc11b03b545f600280010f7b14ec1bf47458dce1ef2376c6ed0e891de63738778a2f715e41dd517986b20dd2396c72d0fc61d0a3c4c3bb0f121cd28bbc7e10f8945d63f1872ca2e714cc1bb517181ba04123c4c6f10f111cae3f0872aa2df037c082516d823e048c0134a2d824204740134961822e045401349518cce05bc263434d86760d322fcc0dd04fd17ce2fc85070be5251e4a8896105b60b3c4a3496192a228b4166896092a30b6416582d712a145ae8b5845508c2421a8b5d08908b642828b4c0dd0bba09fa8b3c1c10392069a8b2d16521160f9c84d516587d60ff4842516383d604640aa516182d605bc1ea515fa2be427c1ff9084a2bf0fb41f3908ea2bb070c0e581a6a2b7116c8535159a2b23a2c1fe90eaa2b30ffc1fd8e86840707c4101515583f2143413a8218a2a7454c8aa8fa5050e41428a9d153050a0a447c051578d721ac40b6830ca2ab42048a9cf930516410a8a8c057229f016c0ed514d85ca04640a9514b95aa125c5645141808245028a4c03f0209451e22b84611e7145168a29147005600bc7145147a28a362c01a8d70a28b00b401980391ae5450e8a18eb307fa44ba8a1c3ff07f63aba8a0c40506ed) (ReplayFast.packedGroup 6 0x1d563aa87b6a6570b5408586030565279e4b389e715294ca60928492a243180431450f587d21ef487a83ff2241038e07380e303b5450e8a19100a64f042c0868a32a64b196c2679208a647079c19186d505ae0d2a990c927085a2b1298fc34302da076a551c16d061d2a4e4868aa3085e2a4a98ec16f078a132298dcad9124e10bc562531982d6499605e9264a5cf044c9735317833a45a298ad2ed22a54c4e0218102a5974b2c1b252ab86664aaa8abd30f0166455a987d30f124d4c460b6921ea2af249c8ab930f95b210c4559530d859623e28abc3350b6a092c34d8413082214cc04985910bea08d433685dd22ae1a62985c5dd25514c262ee85f4a60f0524111530583d247cc36d87370ebe0d3a8fac16109a247d297cd2f902e609ea981c241061d4c0629785f0a5ff013410952fd83a20b1a97cd1c125f209f297dc0ef03be063a97cc5e5098d4bde35d919505854bd6059832f24194bce15f861505014bc612d91c6a5df096c17e52ed81ba09ea975c12509214ba608d8490a5cf182415852e5878e05dc26452e3877e4b7a970c0f51e954b7e35886b509924b760e5842483231c5c0c852db8292040296cc7170d014b5e08d87eca5ab096416152d383961322968c7450a014b3e04f92cd8e121dd2965c56125931d143b652c78d821a62962c67104620c3a961c14909594b063888763069d49ae333926aa57f0e1c21152bd8a0a14442fa52b1845e4ac295dc52b0be94ae60f581a6a56f0d340c892b58e2a1d92959c78909794ac61398026a55f05a40b58026a55b176c91052ab82da483a954c5330be94a9e35986bb0d314a9638487cca54708d412552a18c261b3294fc5e10d994a762b0929b8e8a1c8294cc03701454a5e2c78234a52b19c418752938dc21c7c103529182be0c5c0c85273864a49ca947c53322f145fe276917e8d071b541a68683251b1f3c3b0528b81f603e4013528982de49aa3e3c7450f8d4a1e0208370a50b1ca43ba528383a20532940ca2d058949fe08c82c2a4fb00fc05a527b8cda05c413c83108e2f1c5c3f55279838607440a7527782320b1293ac53106dd49ce36a834ca4e305bc264526f8aa60e5a936c16109ae196c25e526b877e1322934d25d24cf46d42d2526587860252931c3bf249705e433984c8a4630e0c211521381e2063a908c383084e480e3618490a3e3078c8edc6db0699469612287f58486104a3e9c7670fa51c4e38987648977058432d843b09751fce0e881548fe3043409c471b8dde1c6a3f7c39d09211fb61c184908fd303a42f382808fcf004c00e81048d3b00fc34e4277868a09da0abc52f02ad1f8e1a891a48fc307cc90847db805e46f23eac4e524611f46272924a8f7b0fb4901478981021e223d8c34124251ebe19d91f08f530d448ed476986a61ef2102c1f1040907fe0f881fe869f0cec1a7425586820952116c1f5045908ae0fa822a86f70d4c1bd438186a60e02159c33f0565084e0f98212842307cc10842578682095a128c34104a10eee1aa83ba855f0cfc15742538682094a103c1f1040d09c60fb827084df07dc137434b86760d2a1a4c33b06910d1e19d834686cb0d441b2437d86a60df21bfc35306fd110e1ab84428973139425c44bd89ca12f225bc4e5096d1c663b487188ecf1da43b3473f8ed21cfa0dec7b103791c563d887148ebb1ec43d4470b8f621c2a389c7b10e2500463ae80108e531d7439447098eba1c2237fc75d0dfd1bbe3d786ee8f271ebc3c947078f5e1c1a39dc7d10e751e663ed87988e931f6c3a4479d8fb61e723e7c7e90fcd1e8e3f487a28eab1fa43aa47b58fde1ed23a9c7ef0ea51d2e3f7874a8f5b1f3c3d647a18f9e1e823adc7cf0eb51d463e787508f231f543c847878faa1e1a3acc7d50eb11c163ea87048f1f1f8c3c747b38fc21eca370c7e10dc11e5e3f087968d5f1fcc35747b98fea1aba3dbc7f10d5d1ed63f686ae8a031ed428047b38f66140238ec7b90a011c6e3db8500837b1c6c0de47198e3a06f2379c7190379004637980108ddf1bbc00846e98dd20042372c6e500211b863708010a4c3104c1ea525f80860dda17ec33d05f912ee27284ba88eb139c23a447989ce11e223bc4e708ed11ee273847a87730d541dc43bd86aa0ef21dbc355076d451e2329146a4ab13ac92a524986864922083c4eb020d481e2769206a43f0d0c90f522b86be48aa8fec57f23f9475e1ae91d6a3b30d748ec51df8bce477a8e5c35d2395497629291aaa32b07f48ca51c7867a471a8e6c35d239946fe1a991bea3870d648e1518b86b2462a1bac52d06e9460e1a19182885313bc214514186ba45021b9c35906e5130e27584c286df0d641b743d786ba0f5a1e8c35d07a10f3e1ae83ce8bf307f42fc442389de108a210c4ef0841109e277842685830d1416042c5868a0b12163c345058d112e1af844a86230d0c188430b86860c2a184c343061108660fc821884f707f413d427f83fa09fa229c35f08a511361af844c872f0d6c1cb449389da124a248c4ed0921123e276848e857f0d1415f42c3868a0b0a141c1fd050509f60fe827c850307f4140423583f608d21ccc35b07310e561ad839487230d6c1c8439386b60e4a1e9c35d07a50f561ae83d488a30d7c228448b89da122a246c4ed0919132e27584ca898f13ac26344c589d61312264c4eb0991)) (q (ReplayFast.packedGroup 6 0x47ba9c1c53b009e00bc9c0c2030e3e1c9c39087770dfa1d149bfc76900d610bc2af4ce78e52080a671c02f0a76013c1a286f70e3e1eec03682050ac204a416d861f05da321a615c34316231644049823494170d143ba876d0dfe1ca43a2806d040a158409482db0c3e0bb464545498e9e4dec1a183450a92140c28d85050a0e14b429985310432011c00d801d046a0a0c5928cf91ace318c5f48d6d18760d4c29d81f7005e15ec101871f0eee1ecc1c085d508d6486c699491187be16822a4c74f12221524363937b03a61254248834506ee004c00b804304322bb4286921b08b22c424b5ca0b1559245610e874e8a9324443a78345162a24542a483a10432004c1b949158e9e074c0e2896b12221d3c9c0821b26f61ae43638b09163a2bf429d89150c3e19341bb925b15e200a45768521052a4e3248ad37b1612075c365842706860d144a3837715e2004c00a8029008208641028ae90a161c7c1e9823523122c3457c841700f6244e2bf83ba92234e043a78913122a2442528c02f005a2dc2519c01706ed24469bd81d306861b2c0eb86b9038a0d1436384271466470c8c58373029e004c00a801700520864285850d0a9208d41e98283270630ac10d8653141624446734a33a6f64e2a505cab3093625b248ac74f26f61b2c0eb8345084e24541bb8013002a086428583d2922b1d3c9bd81d70d960dbc21383a1122611ac9c086c1068607341a283770026005400b80290086010410c850b0a1a08d4141921b26fe132c615891119c6031421d891492271d3c48981d3038a25ae1bb804304360532489c96b27021d3c9bd83430d96075c1a2837706de004c00a80170052010c02083a10432109c285850d07a608d4141937f1856244c250821b126e075c365842718e2244606284171221244e062891292d71d3c1a2896b0a920864009837692d74e04363874f26f6074c2488a3312d6282c69f8ce70a76013c1c087810e520ddc5ea8029008608140798b9694171d3c5198343068a282c1bb8013002e086428682829467074c0e2925f029d282e1a293810d8e1d3c9bd81d3092228cc1a18a5112d604bc1bb804316fa096c5055381a7021d3a9c7c521271b4a74102538b843a0eaa9c4c49b12414e1e8dc8202a70b1de437248cb91960b4c4665383868608d45b08b2b16922cec5748b3126fe0a3c02783d3040a105438f87770ed14e069bd83430d96075c1a2842706ee0dbc0098015002e00a402180410432142c286856b046a0f4c141937f07c230ae5c88cdf18562c345e58c4b06a607d403c804f051e03349be933aa6ff2d845958b4916762d345748b3116720d4c0fb828f019a013c040820526fb1bbc393537b868a4de62a9805f04314dde2c291caa31b149410391b523194dd695a818ea6e704cc036537180f64dbe393936b8e0e028a1bdc53b06f54d9e062806aa6a310241bb4c1d87e2169260cc5db0bdd30561d08c118a5a0dba606c343068a03a42f38282980b16142db4c018a5a0e848c54bfd80820dda1bac04306e9167e3e4859e97f307fc5f7809e97eb10241b94bf18b76094c39fc73f0f712ece2ee827c96eb01e40514b358cea17da57ac2f1130f15ec4ff474f97664d445f8874f051e0a1c1458b7517ea2fe460e898705d6190460a85210202067c59a803504062bd45f7c7050e452bd61a1817b033e304459a8af5014601cc03c807b17de30142c8823495eb0f641fe925b17f9261e9a88bf10e9e30741458bf915ea00bc6008727040614944c38c1898034d445f8874f051e2dd41438bf5183a4a4460686fd18024dac5fe4c01a6a22fc43a7828f16ea0a1c5fa834505da2bd40178129183a4a440e986cb03ae1b1c29985f526ce14342ed806d166a123c023804f228230042128398a5230d140a48c098c860bb23a7cc0904421d3a4c3c6910be51f762ed92ba8e9f30249a88bf1182a14844c38bfd007a081439387210e1e1bf43b987450e9e0d0c1a2836513e6277c4f68267183a4dac60682c9068a190c50f82ed0db2180c09481490c522bd45ba87dd00e203dc233871503d20264948474f97fa0b241a2836526de0bb40948af500da01c4025804f182a0d141d68431092a128c2af89e3143214e43a7536f86ca305430f856526db10c4477536b88c230424c3c987183230542e48a1ca6d317242b25367818a01c24c3d367008601044c3536795ea14c41bb8409166a03144774987930e09145fc498796ea2cd49a88bf1068607140e68313030a06844c382f104762fba9b2c61f05d94d5e29d804f070130269ab8c0917fa4d8e111934d83a607149a683a102a94d3629681d3038a4d32604d35703a60714604814ca6c314ec7534c09a6ae4d6c9838c1d0c7e14ac2fa85db1812116c608535f88fa48829aec547072d4d6e0e981c502a94d5e5fa935704454d6606f8102a6af0d1449b857326ab0d149a9c9df127a0b444f9535186860d1413e85dd18394d3e0bd83368e9f4cb43a7847aa69b45e4021814ca697176c91553498c86053a9a3c3230f5d0cf619e865d0f694d169a289f3063227b29a2c31d064629229a1c74b0ebd4d063b387b8a67f2a74548842f12114cf62248492a53f179494f42af8c06096c16782aea67700e40ff53398392132a99bc11b029d4cd60369333a372081a998c1790ce6131a997c331241d4cb630481130565) (ReplayFast.packedGroup 6 0xf411f83630e9e4dec5828ae916122c842028005161908fe48a874f047a0d8c58e802f0dd646043718d5f081208fa371c915163a1bac8c086e3199a29d43ba8729179608f2371c91513521bac8c0874f26f633bc58e823d005e0d8c1ec84051a1a105c9d08c3301021b8c1dd53a184721baa371c6e30479460611e891506c634a429284091abd1bae48a8b1d16c21bac6af918109e64e828c0c9150dd6357c11e8b1d005e0d8c3a79181047630cc2bf8d0d080608fe11f8ccd040e4a1453a53a1922a1d3c9bd8cef009e0d8c1ec84f11a52100c686841700f64ea41bf5181922a1bac6af8b61047a2c740178203122a1d3c9bd8cef06c60f6438f872723121dcc53a8ccd0806343420b807b077529d611e802f06c60f641b246eb922a2d8458e8a751a1a01ec375823d0a4a2f2e017820294eb245411e8b610a4a2c740178c2b1866080c03c86ea94b31c1c8d849a98af615e46198c2b1a1908f611e93ac800b105c002918122f908f69da93a1000224541b1874f26f60d0c36581d717ba2f1c5c68bc3275610145db8427179608f42e4841701662efc52c8a75062e26a29dad3a106c64eb45c693baa75b4e84598802b15e14e861b193a1275a4ed49ddcbc308122f8a9dad3ad274224541b183d90e9e4dec5ee8bc7178610149da53b78a76157a9d6d3ad17c60d8c1ec891517ba1d3c9bd8bc7276e2edc9dcc57b27654ede48a8bdd0e9e4dec5e3836307b230ac9dacbcb0af24ece28e853b0b92157c3e385a0a75b4eb411d8bb6a763105c3b453af95d2013c5a453ada74224541b183d90e9e4dec5ee8bc717862cc420180791796105c2bf83bb0f0a1de43b4804f15e14eae1ec840508122f2c5f18579082e02043b493a9a3020eea9d3c01322f11cd639a870716e94e8648a8bdd0a3e0d8c1ec874f26f60d943b687450eea1bfc3b58777178e2bc49bfc04f0a764dfa9cad1b92675294601c8a5115d94e0e2ed921aa31b19ec8c6536585e2309a1b1c74f043a0d8a5c6c03d17194d862ed8518a6ab144411a53498c7e15d269fc07900f6309c6158cb68a9300c43ba876d0dfe1d1403682d51d4d0d8e2a483631a5334a4290851f178534a6666852717b90d8e2a483630e9d33e628585b699d7105c1bf4c9981ae1b8264ac52f26c9318e08691210c8b191409c4b8d80622bc21b1d383047e4dec35c86c7171a2f0c5ee8bc717d2318c30f8c950252326432984a714020d8c90c8af09933318c5e181d3038a319c9a44c95a7062e3411f8bc317d2318c9bd8c9518ce190c5788b7117aa0ea4097893c992b4e0c5c6823f26f62ef41d3935498c708fc297937b17864e845dd8343068a318c5b88c67177a17d42f9850d0a221a4410c8bbf00364ed411a8bb698c7117c2fa85db17a12e369c1823f26f62e3467c93a918c6325464c803d040e1c9c37e812918e22c7264cc345126e0bb46414c958d721b1c10d864c98ef00f49d3820698e3013c0364c638a7600f4592804f040e1c7c39387210eee1dcc3a2837f06ca10ac2af4b8da70608fc9bd93ab171a4e0c11f937b18c6119c6754c6398c64e5458e4c6398c6119c6a74c47807204b499a4b8da70608fc9bd93ad188e4ec45c68c63174231dc9488c8318e208ec6194c7783a61b1c24883a91a7e281423692ad1a5131c69da82451949318e027803d0a5e0d1410387270e421bf43a2806d26c204a430f82ed0bea24dc2ed8c7f08b631da5c6cc47007a14bc11f937b06862e3410387270ee60d949d98c2918e20b249488c9918c60ea49d74c71a6f631c49da824519294ed61a1834505e227ac4ed89ed05a60b441d48a1f094e24e29d9c24118562d241f38cdea7634dec58e8b09272a4eb29d7c2f113d94e569ca803d06a214bc0f886c1039a0d14103871f0e4e1c843bb87730e8a0d949b0861f0bea14342e785110bb608643d984c7008e006c1bf83d507622c329d6d37b275732cc9d4cccd160a14ec1a2802f009e081c39387210dfa1d1403685610252187c49b82ed18d94d962db92cd8a2217c211fd3a1047e2f0c621828b051e0a1c66c8c91171231b429786911931282e03c937c847f282c11f8be89ab304a49b2423f94164e845dd823f177a319c5b8828d048a2efa633d29117aa11845ec423f86860a241428be916e22efc348833702f6067c11f8bd916622edc1fe803706ca4b345ba4a0b988e0a2c1478287141614bc631824518cd32661a285f70be6143410c82eb1917004c00e810298cf319c5c19291193a115c2fb85db1931318e3488c671706327c94884611939282e01e937b19f2359c6578bad191614ec592804f14160d9463192db1a9211846ac4c63833e35641fe8b6a989b1a442fb4c47a7424dec6318c4718b200f4101852f0e421d149b0861f0bea176c626845b18a94e9e390874526c14e96027812d00d94e8e9c68202a7430d0c1a2939f84fa09ec286939d803a08629cbc343068a33645d98c42988f0d0c1a28c47176633e29c1d383199a2f746af939716394e6e08283350bed4e660438234a72f00f410187270ee61ea41fd8d4ea71701e404f5383a7064e2c5828b21007a080c393877306ca0fec58c5395a6f614ec58453938e4e1dcc1b2538b95e24e0e9bd938319662f1c9c58cf2a7231bc41b2538b807a4e2c1015383a6f64e0c5e18be3074e17241f88a88a71b00c49c5c7270ee6))) (q (q (ReplayFast.packedGroup 6 0x5400985030a36141428385330a620db41b5852d01aa117422c807505be389c6dd8d8905fe497439187c9086e13fc220c3f9233110de92e87210e8a1c8c3e4871f0f2e033c4888e1107aa12cc221846b072e33bc70642df8026005401480d508ba116403a82df1d82146c72c850504061c843a2850313fe080c38f87770e4e1bf4390874526fe3a8c1cb846b0e461f243cb80cf088612cc1ea89111d510b7e00980150052035422e845900ea0b7c7eb832987f2172454442df8026005401480d50a36080c39386fd0e0e0314038806b000e03c40bec063013504ae1fc80c5014901d606785070a0a146c2818357227e3f5475f8e25141601d203bc07b07da027a03ad25d0e4a1d6c393870f0e3e07c4067802906ae05f4804804d00ee1b8403c8075206a35a46b28029002a08d4177823721e2061419480f7065a079c095812d0cf206f43b2834e82fb004c92e87250ea21c9c387871f0f2e07c4067802906ae0864150821b217204b416f80f705c2078c36c818502fa0d343b187650fb21d7431286a50c0217f42ff84430f6615e425e40d5886e3d3a03bc35701aa01dc37044379b42141428d85031c7e11047a88edb1e6a10dc1e94c9f82de132a44ac4b10c1e12aa220cf51193e11048c487c5122111061f6857900f60d5c61b83bd082a10ec22083951d9e14ec0278381112a4e1264fc07b236524462bc85c9122130de03d8579186d31fe29d804f06fd08fe29d823e98eb14f497f4c438a7615824ffc4f9233d0bfe14782971bb237fc14082ef05fe27fc6e34c3787da0eea505c1f10052005c1478297052a30dc83690f121720ad4140900905fe013481a8a0b040527fe2bd820323d227fa61bc28f04fe41b2617c3ff06c9309630d93288eb3081c19687590e45307601a802f1af52df61178175061109be06b828b04de2df41034b7f993e0a2c62a4b4996762d241438b7e96932d6c293803d047a116c5a885db08c22d54948935f167e2d24151854100aa081c1098bada2ea1c825bfcb3f25222d542308b5a9673149c01e820693734ddc3144183830626e459c4b7d8e821c7a59cc243168926e60c182431656119c5ad493987ca2d9238ec1e3256d09a6293803d0405060e0c182691921161e29785f684d32e0c2338c9e8307319c48a81c5039a161c5a28b3b1656068401e85270516081c38f87270e521c3c0c1420d87ca15e42d24183819a0d4411e898505460aac59f8b7d03060bc41068b3883070d0c4f5846501e2060c49c420d847a07cc1a18269062e26e4106820b0e3a1b842bb807304692df6066834501ee11940948b6b18122d522c3cc67122a161c48a8c43051608f41a183450472309c17889db054631b4123822119a631fc6664b35825e01b22c3c58716fa119c62a4ae78af630722aec5c90ab9161e11e81c5039a0a2c5738b3508be119c2328587054606944c245878b0e149c01e8c25175a081c39187c916fd161e2c38c2e975b35b46438d2d1a8630dc2ed8643175a33ca5bfc57907ca2dfa612cc2f185633cc68c8d0318ea141428886430be92eb628285f496ff169433a8239187630946168b798c8617ca59ac527007a2de4615858719e62e445d385770a0a14441f282070e461f242d28b3517592b9e1458527007a08f41a1834505e2081c4ed871f0e4e1c9439082a30e1e1d6c3a28ae716fe08841238ba1174e31fe2e489f095cf0bc41a1834513b608f44db82ab05520a8c126820b06a207cc06684670dc201f463f846506860d144ed823d136e08344f5833903060bb449c861f03ce03c419686d5069e1d944f68561037a15cc573418382520bac07b8a1f03064e629bbc7670fbd319e5e18c6716e2119c5ec4c67922a2f0c9bb8bbd18ce2fa29ccc6d9272718a43ef8767069d4e0636c834ea6f73034228537796622eec1218bbf050a08f41518343068a276c1788239176d4b3628292cc930b0d0c1a289db13ba0c5c4c242118e5608428dec50d0a0e15d28dac343068a2eca699c04d025a019a679c343273133ae66f823c98530134036491586860d1497689151851337e104822298530d0c1a28bb31759303600b80210169245648a8c0d06860d1413e85dd08be34ca48ac259272d101e20393768b0f0d0c2c393988e9f14f43908745233d1bae25a83bc8dc71c7c39387210eee1bf43a2937e86c746d42d0423f809e33aa11ec23d047e1484371874f04061c843a28cef0dd60d8c614840508122454590474f8dd60d8c614840508121b8c11e823f0a420f643a7937b19e6337c2e4857923031684659cce70f9930a661486e3047a08fc29082030e421d146598cef8a76467a659c23d0dc608fc290874f04061c9c38386fd18524dec5848b4923620314003806a985330a4371823d047e14843a7937b16ca33cc6598b2099c71c9c37e936698531bac1b1874f047630a420186e3047a08fc29083d926f60914101871f0e4e1ddc3838ce316924ebc9d88b4c99c74e2c5ba80c51632062c5804c298dc608f411f85210e9e4dec59c8c2915f232ce0278a75818a46f24d4c06b242a157a48ac23f047a14843a7937b19e6338c689853b009e105c3bb837e8dd71b8c3758b05047e1d3c9bd8cb30a7608f4290804f27011bae371823d047e1484101823d047e14841b183d927251b8e11e803d006a00bc5748b0506c6102411e802f006a) (ReplayFast.packedGroup 6 0x2f8627684ef009e01345e4ccf724a2306a5dac74519dd2e9629e855e971f00dc0158b0696ef14846734b178a7a14ec555cbb524a22f2246dc04d00560d943ba86ff26cd027604e88db1761247627684ef0a7a14ec5bb9251171d236e04e84ef15562c5c7518d1d174a24741cd88db013a2aac58b8d1d174a2f8448ec6b709da1b14923891d09552f861cd8cfd00d22ca25d2cea31a9a115469b4b878292489a5b1c45b1a012c7e27684ef0a7a14ec603925119c12c5e04e8ea31a6e2aac04e845b19b92bfe27684ef0a7a14ec5ff925119692b9627684ef181e49446744ac189da13bc610925119f92aae04e8d5c923b0524326478b89da13bc29e853b0c4b304c9288cec813b025c0088625013a1e2c48e8ccb081a0f9c7088d2709d62aac21d8aae955713b4556491d8f1601ec1f5891b123a147c01b83650eea1c2405184eb09a22aba48ec3eb1c2213ac65f84b5155d246e04b840c8f1738446808d0b0de7116c65d409da4b6384404b84110de6246c04e8d2709da13ac58d80c5123a248a04ed25b07b23844555807b012e13b42778ac1082e33949288c0b1626013401580c500d61e2c37d84d10e0a0272560c1c7039e13ac2778abd09a2133c4d38ac70d22069a555c4b508aa1e2c0628b169237340468284551a151bce04b925b0822384448d8d011a162c3c37980c509da247621d8920923714cc02191790736384448d8d27163601a4676491b8a66010c8bc839b1c2213bc37984b511b72c4c67280c5082e247a379c097038e496c0e7891b0f16236c0d386f2923713ac26e85b515ad236e299804322f2075436284eb0d2217cc2fb8643094e17741618a1b12f228fc16680c515fd1e2e27589228c4b384404b81c7039e2e7c5c981a3172a12d446d8bab0a3a15e4312878b0e522dcc46ec0350405236e379818b048a2e1a379c4eb135913f629091aa8257177403fc0dd05010046008891d1a8100460088d5080d3031420b807e802313f46688d6b0de62e9492d83d9002204a427684ab073633c40348ca90a66384469586bf0d6e236c06391411ac61a64688867b082e04aa46dcd6b163e01a46548e111a5613b40e381cf09d62d8c0d380c50316236c21d88dc80d335ac27e8cd10a6638446958357002204a448d8ba5008645e40818101019603740cf8c5d16c607dc58f802b123a35041cd8cf1018a013c03586f70dc201ec03c8068923b35446b58e1108aa34aa48dc0110de635040978b1e8de735ac008812909da12b458f8643025a321227ecd6b1c224eac695406980d23442239c0550a820dfa095c4eb09de2b0455584b5080a3442063c0410a624d42061c787186d01fe27684eb09de246c21d891c80d34f0461a4011a56e00446688523275e34441f2857924de4ca45d28ea31a5610ec58f80310f521dac3ba91890dfe0ef4003806c802335ac94693af1a220d549d0926f15ca138c277812b1a822c7c5f08ba5245a033c01682c90c86491c1cd8cf108e611c420b804f182e1e2c3c286ff0ef201a41bf80c7018613f498d80110c5601fc3ec86f2982f04ac6a093a117c248b43219247275e34441cd8cf1082e4adc1ef8579076e12d46a84be18a662c7c95b93a1008605248bc8c85094e0e6c9848cf118ba2f84292802f050e4ccc638412b8a664e8493781d509da071c277849508da33c49288c17163e053c0aa804d0086496c9e391e5003a0414095802b01662d8a095d2b700da1bec382817b016604ac5b153c7a7424f0e28682eb0be94ade95b8d6b1aa2358c9e18b6308ba116c5d28cd1278b102492d53c39ac635ac6a893c319a2384422d8d2aa787354429793af1a2213ac2778e111a5612d422e8ba5008645e422a8d4107362c7c67880c5082e24729d8c53124bd4ebe27684eb275e34ac27793b107ae008422653b1a75e34ac2888550a75f13bc27593b116c6476420293aea77b0c4419b53b1a7824ec404b8be104964ec46b193bd080235429dec0352762358c29293c1186a01e49de817b0886028a9ded3b11ac614949e08c350af64ef43808709230e1f344c385a505de4eea9e0c4eb09de4efe049859107ad4ef601a938b018a2c7a9ddc675066d4ed62ee8280a76333cc20193af99a24eae22d8d50879f13ac27783d1079e00542828376a7434e846a884eb099e25e29d0c97f17c24e845d28d5112820a3c62e8d6508ba34aa6b2c4ed09d635929d0c101066a071c0e78ca912824e849d581a7007e2f841458c5d275b037408153ab82024e866548d51038e073c5d281a5031224ba9c4c92f12f2135c4bf53858bba17da994c45f256f35ac946ce111a551d5638286fa8cc319843aa92f0a4df13b42778ab9159a10bc49051e989da13ac56451b38db60d228d0d28d0d0146669c3807088a7037c2294ea9893628625b7cea916de2cba754cea316a6116c5af4ea389da13ac7064b6f88be2dbc5a98e118bb61542706c0df0899371e32184ac9acb0d7c8ef4d199a322d2a696c4ed09de04a45758c7100da2d2c0268d19a4a22cda679c4eb09de32ce2c283ce951319cc0bc830e9417017c93749ff85ca0b123cbd2c90abd1bae8aa827e8cf34e24493462580f60fac37544ff85de261a25ec5470729110e38391a0886f32cc220436d8cce130a1b5c52104050bfe2c283d285bf16441ea40d58a3a33bc94d820280eb01040218029002e)) (q (ReplayFast.packedGroup 6 0x2bfe7088ac095ef04a458f491d805e0daa3c5c45915ed14de01783e396ee1f0a170c78b0a7614f4560853b0a7a2b941708a050a6e2472170c53b0a7a0b840ea84ed0d8a13bc2ab8b1715822bfc37883e3050e2d2c92882c50e622fca57fc53b0a7a2b0457285378a6e2bfc708845f076114de29d853d0a6e2cbc5858b1715822cf45a5c2e10a7614f42ab80730de22b2c1f18287052231243738c9696172c2c29b8b2f05c214ec29e8ac10c8614cc2fa85dd18920a3c1f14b1f89da371a585c53b0a7a2c2a170c53b0a7a14dc3c58ae5163e2bfc5978c0304360b82597c4ed09de0e6c1c84b1f8a7614f458f845f15ef2bdc5604b1f8a7614f43c58ae505c22c2e2ab86f1140a2b0257bce1107611e2e29d853d158214ec29e8e110f150b8629d853d05c22b9457b878b876211543c54af78aae2bdc75186f095ef07540e382e101da054429d853d15ca2c5c09886c50aae1adc329862312f90b8629e853b161635941708b2f076313b42778c0b24a23392170cb1f0a7a14ec58b8af7161613c435f86b70aae01cc3788acb07c60ec406e8731007e00bc09482a1020a081c0cf87250ea20b8430f85f304921a6258fc53d0a762b02585cb0b123a48b458f86b70d8a155c913864d167b14ec7088ce5165f11743c54b1f8a7a14dc27684eb09de49441c891e50736007457f845f089a302a585c1d50d8a0b0c29e853b09e214dc1f183b102522bdc01782070e4e1bf45858c0300da011c10c4b0ba3ca011c0364af789da13bc585925115ed0ec629d855701da0f8c2768b1f244e12ac30f83b117922cbc01e802f15fe0e6c5854b2f89e2081c390874526d12c7e2ab86b709da1b1432684ac962f13b42778c7324a22fda583cea318152b2e27684ef1a311d0e017804d0de74e1c0364407807e040a1f1c4ed09de2c5a124c6f100e63a8c1248bd316664f145e2845b17b5092637883b107c6101c12486bf039e328c1458acb18ad101e0398b5e87c70ec4378807309d60f8c5b98407160e1d0c3794b0784923a8c35f81cf19360a2c6278acba60604aa509cea3140a31e41438291189e1b9c64d4a058c862e1a3a1c4b507c61d0c22d8a048e870f8c1d884eb15321bc40398b73007e284c32184a70202040c0cf80dd0e860a1c1488c4094271bc427684ef170e1da61d3925104451d0e635828b18790f8e1d886f11d4614bc03980110086496c20193c522f22d3c5a9874307362bac5a5802f009e105c1f192270ed234b4501c6ff0f010f8e32184a71682040c14380dd16790ec63788ea30a5e01cc00883b107c6284c5a38b5316be010c92d840322f22d3c25a8a03082e2b2c5a54a138c3e4f1457f85210ac21f0c3948207005e2c1a502c4551989280e27584ef14250f8e1d8861f00e600442758b6f080e00f429082070e4e1c843b9874506ca158458f83e30f150ec600885210de23a8c03984eb076200f45b78207080e1c9c3b983651406116c376c3db1a150ec61d886f11d4614bc0398011140a1bb402193c516be45e45a98acb87361d0e22a8b588ddb148475181d50d8a2bfc65f8bff15960b146378731188a175406b82a304da1d0c37691750e4a084c000820695972e1c50f8cc5159604a4583802f009a4cd2565c4ed1d522502502c6f11d4601cc2768b2f16e632d465f8acb170e331423683a914092b2e9e28c6f278a32d42758407197600442768ccb096a2b2c66283a709512b2e27684eb0c4611b45654a039a4e0f8c68043b189de13b492880110a421bc4751852f00e613ac5978b73080e280c1a8803d040e1c7c393877306ca17d42e783b107c62d8a1d8c52103e21e2c68583b10f65280e2758407197613bc2769251196a105c1d38a0296e72dbc5a34b2f8de201cc27584ef1d46496c20193c516a62d7c5a78b4b096a105c50946f180e600445978b7316f61bc45d54b8f856a09f2378c521018e2e2c01e86f109d6101c5c9836507c62e7a1d9c53100822fd21d8c4eb09de0ecc1d88a1296f72ec45bd801116e614840398b2f171e14142998b8b007a339c5c983e506ca2ddc3ba4ce789d613bc04483d696f715e42bd8b9327822dea5f0c04122f12e3e5f08b7300e62cbc00884eb171e2e2c5cf8c17172612d466ec5c915a5305e27584ef080a47625c7c52109d613bc01e8b8f172647641ec8bb9a3360d925c7c1f10a4224741ab803d07ca0d943b587b30b9e1db43a28ea70c3e17d2384c2d7088304e4389834a813b345c25a8d3080e702749e08073088233cc2018b8f17722bcc679840307b2004466e87090eea305c5e24cdd818a3372671c18b0145337667983d927152f867088b9488832f84039809d00224f045dc857b0a3a11043e5870723da2bca649d2c91d4d2f865f380738022324c0398be0979313b4277853d0a762f225f0c03516462f84671836a9873008407e4437809a1f6a039c0730af600d40088521086d01ce04e8c93278200d461c801119ba30c403985210b9246dc27584d715a533762008c3080e700d429084eb09de080c39387230e0e1f24051807307ae15dc2204cd18a5e1a449c24c93813a33cc1ec803500221484668877506ca324a668c03516ee0042649c4eb013a13bc2c283d700e633cc201803500221484665844307b200d4051818b048a324a654c0dd01f9321620b847298bb11b49374c358a3a467a60bc51f06c9) (q (ReplayFast.packedGroup 6 0x2f9e0168daa97af03cc09c4bcfa42a01aa052c64309610286052800301412f2e018806b179347743d44bc585b242025dac3f107f239225d8d1c1091d1e5e3cb836497571f5c314416982d203aa34ec1f90d39175628f92ca84df17541374b3d8936318a28ac58924c109de28a82768fc7148c3f14acf8c262cf255fc1e9159d245648a8abe972701e46714b87852a311a5bdc4dd25c12bfe2a18afe9577039455d4551a48a154221fc039087d2dde28e8cee841b148c10649118a3a244225dc4d109751f5626887d49697149c5a54af382422bca4ffc11913fd2dce01e8c1c96df184c99e4b6383c649ca4a8c4eb12a12d2e01e83649693147c3d4422b80f215ec115417d86aa01ec0be86e0967b145c28a916d004e0e2c2484b37a2d20412599c3c3017a108a597c61b25d52ca62a185450d992c8e296918a963f180c1584b1782de131a587c2951b752c2e0e481c103452c1e2c483d695ff1604294851895ef01640ed4af3842a0b12575caeb1de60a2c7694aeb852e0a347bc4acf868e47543d84acba0da0a3c7a74abf96922d1255dc1cf039a2aae94f8280952f079c09c4a9383f20d6c2a991d0951f078c0f481e7118d28ce2738ace942f36cc6e8828b1bed284e21d84d11e71216e18a8317131915464be8499159d0ed612d8298872716fc28c43818d6a1af434942b58dba192a034c2d305a225f2005c507146500162ab8005001601a42a88b5880d3002c708855700d231741c9409d99e60fe46ab40698aa22d4a005c00b0a6638440348393013a2ff2124c53317f9027660b84ed09de102404e8d271a16355c2e4841708da2aea04ec4ef0492027422a8aab1a01092622a84eb19ba34c2034c00b182e3844002839309d613bc6828d3d1a4212d40638d470b92105c55f400b800a0e4c1a982e109d613bc2ab800b0a3e01a403986f104923a8c15a838116b22f5c6a38d2118a607c401e85d5076a1ecc3b5836507b20f948ec8d04876b15dc2bc8ce71a090e062ab80690de23a8c005845708c2349a15ac39306f2155c002800b00d21bc41248ea3076a1cc415a83a90d8a155c35b86530a3e216c5eb8d47007a0e048f7485b89de216c3118a9290b713b463c8c8908da172454b443d8fb218a2005c069000a33141c985570de23a8c65f846d07260de4276855707522a52002c557001610f40028cd700d20922373c5dd0be10016005843d178a0e4c27584ef0aae1b9c0398b4701aa001465d8ce723b215dc1ec93b28dcf002c21e8bc50a420e4c67787c30e520ed401c843f043631ba21ec0690726384427584ef0aae01cc124843d16d2305c6ab8d17013a105c55e443d8aae01cc373843c8f17129c2fa46e78a3a0e4c67787bb0f861ddc3948c7f082e1b9c5e58b328dcf147460b8bcb179d10f6708839309d613bc2ab8b1300d201cc3788aeb278a305c5918b1b161e172420b84b5157d002e005843d0a3e155c018806900e6092459993a316d110f62ab855115d5002e0058069087910fe14a8206887b147c2ab86f104923a8c6988bd3007a284c103938d1625002e1c98557001601a43788249140a2f9c644843d050e0a4463086e7195910f628f84ed0aae09245f3803d040e31dc393861f0dfa12b40948c711645002e005821b07690e065da876c80170e4c2ab806908b61bc401f838100162f6c64082870522315c3c58ca2870300c401e8af28017116c28f835305c213ac5478acb0eee10f43d9800b070210ec42d443d89da13ac21e843f142d2b2e38f820717b52a3e28f85770af2339c5e78207271a2c3a1dac55700d20ed460786f118422814111477f8a0e005c8bc43b58726155c1da877f17fe01a427684ef00e61bc459b8ea3182e302c603846d082e2a3a3bfc55700d21bc422b8b06876b0ed41c983790aae12541d143b58efe2cdc1da8c07072613bc0638c1b1557172420b8ac28eff155c2a843b58aae0e4c1bc8495076a2cdc2a8c06900e50ed660b83a280d301a41da85511c22119c22f8d268aa3384465f845d19950ed63bf803900d203b41c982e109da13ac277923506be477c226855118ca032c01085cf0a220a3c1eb8d1d165214840f88353009e081c38f87770dc21ecc1da8c7e8eff2fb43bf8e1117a51dfe034845f178901a61c98acb0efe2bfc034845d17a62c4c290802f009e2aac0368129025a2c7c63c4aab8dee1bfc3bb87c318fe33bc20b8d311a02100c1e7406995962bfc17084eb17b6349c58d8521005e013c55586f70dfe1ddc3e18c7f0702157c677843b085601a45574aab9636013c5558af700d92bfe6ae845d1a6d1dfe1ac84ed09d613bc8ef8e11089a1544010851107ae2fb45948c651a3a1484017828f082e081c63f877f0e4d2b2e5658e111aba118c6a64acb95962b96231845d1a412b2e69384591a792aae6408b1b076300b49d240699636349c6ab80c708062d7c0348d0a87270e4c27684ef15550e4e1c983b08f17067c8b843b18aae1bc427684ef1d460ec43c59251159632d422d8cec9597155c0398acb0de23a8c1d884ef09da14843c5925115820d5c0f882e1278a305c6768cf719c212d42bc91e9233e10f4968478b9582155c3788ea3076201cc565803f0f162ffc22d8c128f17300c299917918260e6c22a8ae4872713b4277878b15ca2bfc1d8845f08ba2b04676925117fe0e6c29993a70725) (ReplayFast.packedGroup 6 0x1b0c24981c9098d46ee9f58eda8b9b17349d747d38a42013c8dd413981e204e223bc10d08ed17363e985cc9227020448953fd88b2118c8945255a4aa0bfa70cc45b1c314fee8dc81fea7f3115c7e153f7809a013c7ac53f58a7a30d2942cb39250a2d2a89fc521227d4fce291851f1fa54fc629085250a4e443a9f7c48909954fb6848845f214d4fae22f8fc2a4e70fc493953e9892612b29f3c49715294f9625884a90236124a9f1ca950932259a4a5c2d312954f86769812d1f1546ee01791bb040d4f7e20c91cea7bb3c940969088a7b725840aa53d988ae3862607c7a90062303a9ebd113226e115c8964ffd809e01347fe48f38bce23ca5fcc07917f14f5601c8d94a7a7148c8f041df951e077a9e8c4a323a54f3e0a68153023612a2513c2d5144d3cee16a8f3aa7974f2c55953cd83ce0b749d753cb893a25b29d1c6d927460d3a9e4c0e30899301e2938c06a78f14842215343a686259a9d7c6db069d4a36300928ca757149c630413783ce04da2e6c6db0b994e9629e938ea7270efc21153298db617343e991da80d31b6430f860300d24e4a23ac60108e946668cc8319064a264a8ccca61062e26ca87bc52f0dcd325e2a58c96a1eb1f7c3b39198963f07240e8809512c11b2636586c90b1608d4994808b03b51ef658f81b305f90fa61f490f50f7a10041fe90f6a6474c8c9d1d3770c552416482832711d14e863f48c24a7230154109521389ba484a220c49b08814e362da8698a46f48dc28c4c898db232229c3c42d1585170e89985c30be94da636881e905b24d1c9bb9120a6cf16042db53519dfa40dc1478f82a61b0cbc186415d82ba1cba96bc5b10a31419625192d69b8f16fc1c18dc6920741944ab48f381d21142468c8f3119b234448182db1199234616b82d911a123ce50f88e905ba2322478c8f111e6240a478c8f105b20b4c47248f1a61a287a470c8e106460c9446948e191c20c84478438f871e01829a1c49d153d4cf624d89d0a66b006401180b4a6670e1c030532d8cf60cb2832c2db13e51f8e2bd87e29d531b5c7544c898da22a02601c6cb0d921b0c16381db1912300a524c31b1491322636586c901c232227a3cf471f9a0a3c832532b8db60d2a994c08f25954c0e4cd8a4b063e2a02975c0df01fd4ba656c897b09362b32973c47d074d29361f38f2a933b177413f498f931e27f4526831b13394b8636c8a7ca5a300bc8dd81fe9ff3013c0268ff8983b139c60e52cb8b1608d24afc95f13f9170e28185c2925724ac1938962a5932bcc13b4d5186be35420efc95d03be266a220c10d08814ade16e82d9127928c616c8a308b8714142e1528d8c0628f226fc4df09ae2aba939c52317952f161918bc4932b078c1909199256a06324c7c995131e0c5c4f8499586420c544ca51e98d961af436486b523d149be2c483d2a4c3021404181daa48b004c00a80c0a46b0394180827aa45b01641ca522784b64b9a902c4a325d147a62a68218a3cb145c22851df925e03d44a04d6b824a35ac16351dda40a17c28dbc1fb03fa222c609887aa33f0b7424e8f789d530434300849d05b63aa221ec6030879466e19091f4a333078c190834aa32f078c19287af22bf4ddc5fa51338a1a14442e1413983be04e41a54f7981e2079c19284dd0f5e04e63b187650e221c5409c4f3b8216180c3224f3985ae287a4dcc2dd13724c8a0c7c4dd031d3076300833c8f6f07e40fe82c08273307409c44bb89ce12ec32d87a30f6d150e2a185749de700bc8dd891c872717041c94dd5824a37546124eb19e76115c795444183ce1102754c0f30c8937562f382c69b8f35ac612444181de0c8422048f991f21f5a6dec03f01fd0d7e1af835b091535ae0fe835f0bce14626b1c04900d535468b684908c5b176c2fa462b8c5a1a843154d4182de1142698c16f034534b62008e9299ef124467b848a8e2f486c265418f8d021c5c0c74cfd8fb21f3c67e4d2b8e9a0ac20c9c0f1032519163228628867f139419f4d1d824a0b1a68cc11308f134460a483ac996b132465a466181e203cc4c7433f867e1982565cacb1fa9280e501806a984330846dd4cfd8cfe1a943144cf7823e1142678c1c9058d33be03586e58df21b92671c4c9098605cc90d4ce18e262a5a65ad22b240d32b692883a6979f013c5e793b699470c1c0ed4c9b805e466264bc3830b85322607281da9903457c73e8e7107ca39ca63bc17902e21142639c02f123a013c8dd4c6f824a0b12108c2110e3d31ae01780351b0d174e2e987b298cb1af435a8c6386661a62630c03d2721167e2cf872298bb03946014c49a2663ac41ff9102988f1e8c3b04443806a110c9c54c45806a110c0504c419b3e0a3c6eb4c3d851e36f2610cda1051e376209ec13d1b3906568cb83bc8327064c0d68194835f00e4101413d851e375209dc13d035e04ea60ec1b3031d306e0798efa82bb0574377496592ca298c16e8a8a91e723cc16788e891f31d2c99648cb91f2232c16a82db11c923e647c8a1f059a23424a7c94f143e279416a8942929f306c16d82cf129d306e52382cd1301257e4af82db15052ed65da8faf07e6395a609c1790621303e8ee807098170fec7244c07809a2f2a5f6c6d903ce2fb2242c05d090a0e5a601c30105012ffe37b806a97ef03cc14f4bf58da218a25f9c65b0f692fb699593430695))))) (q (q (q (ReplayFast.packedGroup 6 0x14cc8bc801926050ede1dc84e5112e0e4c297852b290e343c1db8bcd15354ce63c284271a8b0e0c9ca489789ca225a687ccd51a8a119422b8ba9245634ba67dc35d0a5e33ea3c2c3b909c61e14212842706ba0efc1e58383071a1e4ca3e94470bb6175c0e9848e99730d742ed889d0a311e4e1dc85330a5e14aca448793199e172454e4793877214cc297948907e22a1a3c2c3b90f2614cc297852b0f0a0efc20c83a3153a2a1c593cc8d164e3352646c3f1179b1724667479387724ce42ed86c306be16fc2e093ef0a311e161dc85330a56521ca4583b71972333c2e48c8c876f1e141db8d0f179a1724a244785a3121dac3c2878f0f262d2c5ef548b877214bc299948999aa35142308d54a90f0ee429785332906345668a83db19a94ce6361933928f54fbe9f79485917210c440953ef8d7a52140e4889d077e4fbc21154858d861fb444c548387be0fc465c54398d6a1acca1c450f8a1a143c1c6947ea8c72ab4a318920a90305cc0134d4b9a962aa26add4811ab62aa2a40c3c50b52102aa3fc3930842109c1e581d128a2146299cc6bd08324ce4247547d91321462265c1cb0836132aa3dc48d091607443618426965b03c404c8b2ca8f3108421186c328ef074424954759172204c218889ca5a7108421186bd25a54b7626184c50d7a4b72a38c4e91521342665c83ef1a1151ae1ed83dd199151a6335866f0a3151962cd8d54a8c710c45665461808645e22a1c5430aea151c213539589ca2a62916c6c30832124a6b7c2d50f0628fa6b4c019004a03fa61cc0151871356e2748d4b958610c448f4d358a8a184c28c4d1b89d22b0a5aec3d907ea0fe41bb804116b933ee2c2851899b7010405a4c8d89d20f7c1db84330f1e1e12630c01d01fd2d9e5b383f71aa92fae20d922c975f1ca4a034b6d8af6499a593c3ef1aa91e4e27483f128e90ee61dc879328c2336a3e0c3d906dd1e56062945a8f270ee43c985311ade0fd46ad479387720f643c98bfd16d91e4ea3283b88f1b00541bb43b9964e1e3464683b9175e1e4c6b48beb052a4e54096802d00da013410e8c1e8f271e3464683b9175e04b46308cdb0f261e5437f872900de03145b680c71ade2fac28e843e8f1b1e343e043b789d213942bc83b68f8308846b48b270f27318466d84e9086610d42e480c528d11e363c6821b183d1e361108d690f1a1ddc1bd8cfb0f261f043ca86ff07722ebc593802d18c2336c026853d00d601b461a80c5025e35bc5b68d4b07360eca3bcc6ff0f290dee27484e706f50ee66308cdb28c634d468d83b90f1a13a421a87791ade318466d80c7164e03145b6477998c2336ca388d690a5a34d468d9463008613a427284e70af20edc3c2877928d645e2a38cc6119b6518c69a8d1b07721e3427494711ade51d62e48432a8e3318466d94631a6a346c1dc878d09d2031c5b68435018a2c9a1dcc4e909ca46241db83b90af201eca34cd6f018e2db269ad46318c2336c02194691ade34d41bb852d1ad251b62e48ab09a6b51a46ad8c6119b6010c1ac84e909ce51b41e383c5077e228c55c916d28e2352c22a8d35088a2a4491bc35906ce48daa39c77726ad51c62748d6f18c2336c1ba8d690b922b0aa37c2dd0c8951b6a348d6f1ab6318466d84e909ca139c5648abd078651b41ba8cdd1ad151b60218d4b08aa34d406f922b0a0e2b3c8bc546b873a2c9c67d804f06f951a66308cdb28cf010c298840306ed51961fb8d5aa8c70f646308cdb1ab60fd49d88d6e98c32fac2938c6128c30fcc1f8946116d951262749448a8c3091c6b7422da30e01f411681630dc1019ea0e834d03ce019aa2fc6230ac9517600e821504f5516e015806a8a9314f4026876b0a921cac97f5459885e2852a2bc5eb0bda0e4aa2ac3450c221b3216fc09305bd514e02f9452a2a3454410c54538aa60e52a28c6170921513e94f827c8bbf178c2ef86cca89b184c36685e30925512e1fe8b48a8932d2c21987910edd511e2ec85d70d9951160f4943698fb196c267867c98f731f463d81daa88714a42ba54418c1a182c28c543f8d2a4b5e2d592d6a87b0ba493b543b8c1e50e61c187ed03a2109a8c8c077232230daa1bc60127311c4e38993aea867159ca1954358cce198c35d84a1056a17b467b838923a150ce2b691d0a8631b74349542f812e1b040c1819f0d3150b62f582b48913122402e839680e3183c248406f80e20004037542b808250a62969178a84f12446a880a922cd50962c283d68a9f153c3664b29965215d2527d345149d508e90081a2a84314c48bc512b88b644aaa0fc2e522c550760f4834c949f29a418a8a4e8e7f13a41a085bd0e7e095aa0dc11902991c3601c82070e1a03daa0cc1e92745505e110814ca82b176c22554138a1a15d2a08c5470ae9503e1c8839700b21092a06c3350b6a1a6aa05c04306e1501610d82c6800b0014008537d83e201349be81fea6070d6ca025199a3324c0a699c02d1a654fce29393f2a7a716549e952e18dae4b82a04c6670991375630d8dd4840b00bc10254078a4a2372938c66724e131be30d8c6e96df047c5b7531d8cde4c72988c333262105f6015817c97e30d045f853e7a7ce2a7aa02c54b0a31500ea0183f107f239c2a01d08f07e639f2842c3df21092fe601a8bf89ad735ac8c9540187062cba9ffd23f08ca115c79e53eb8d7a) (ReplayFast.packedGroup 6 0x35ba3efc4cb00d21aac27281b10d46139c5648a992872125431487df0ece0d3c53d44cb899613942738ac8899701a435a83b909ca2b5431d943b15310ede26584e500d21acc35a83b90bb6139c56483b71151132e1dc85db00d21ad435886b309ce132c1df84c7162e07245198a3d091e2cb44d584db1a4a116422b8b9d24b6332251eca3300d21ac435a83b90bb6132c1df84c70396109c288891b1a8a1a3499c4a3380d21ac435a83b90bb6132c1df84c70396109c2738aad07062a1a48dc39b1a1d132e21084cb084922a6a3b8426890f03bc4b3435f870651ea0c8c2d3232d01a61af861f00d20ee427284e71592121c0c889ab0f2617bc299852f1a8a2ab4260c3bf081506462738ad109ba139c56884e515921a9c0db81b1159a06445568c9528c9064656883bf24c64b7452d85db063e17bc0c88533123506460c89208890f01a41dc8a3309ca139c5648667114e22a42718487077e0f2c5568a3d1356136c65084c126622a6a260cca109ca139c5648667089e13041868a9b94b60c5c53c4a3d8cce1a64297816f12a2176c9568519072606940e181c50a9e109a519c4e509ce2b2433383b90d22121c1df8aad1a8a14cc8a0899596ba2d9a243cce30bb64b721afc06907721a9c27284e3036e06c435184e7159222a44538a33090e26ac50c80f506be0c4c0c78ad10cce515c2f585ed147a338c95683cb15be265251ec66728ae17ac2f6810719c607341e5899583561b324bad331066d20a60db86a3059226540628aee86bf139c03484871356286407a835f12ea28cc1dc8829170a28f492780dd2292248458180c5168528f627284e7159228f43988c3f04b6296c44bc1790ce60c32414c32114f11fb63f587670699121e03484e709c60ee42728ac91152229c519835f12ea07ac2438ad102de28643f68897153617dc5ab88289537139c2ee85d9249e0c3451e8a5b063a096c61f489780d2139c1af897509c60ee42728ac91152229c51981eb090e1fb418988290bee1764273806909ca2b249448aad159a139c218892090530ee427385330a5e14ac44b8acd105234bc22f8cd48fdb13942738ac902de28cc1dc85db089e17dc927852f0a562b343f686732619121e0b7866728ae17b4938895107964ab40d581a503461b343489141285d0d7e0348a3309ca139c56483b906be26ac50c80f315362b444a892ad15be121a54dc4e700d2286454d8b57864629e254dc67509ce01a41dc8a33143203cc1af89ab09ca2b2444b87930bed225e1dc84e70a6614bc2958acd105233545d492ad1a5e116c6aa482989ce32342e48aad234a329a3f6c4e714b6286451e827d04b6316c2e48c5e8f2717642ed8b1686bf139c1af8a788f0b0c9c909448789ce229c45484e51592138c333945728aa1b3451e8633059a2e021afc0f102f604a427388a71152139456486a709c606dc0d886a306be2b4433394571432040416b8adf170218cc366435fa4260c9c19289f680d30d7c0e8848700d2139456a8a99097f183c25087ec80d3121c1af81d103860ee435584e503621a8c54c838300d2125424e947b12f20eac9a5855702a20b246618a7a80d313941dc835f090e2a641c18a9b038601a4251947b26964cda034c3b909ca06c425f8a3f00d229ea25fc61f0c5a3092243c89706be075c27183b90f0a511c25f848708420d74414847f16ae22643c9947e96af0d7c3c28897097e20a423f848708420f2c30b860f0c36075c27183b9288e2d5c65c85330a560e8a5abc6ab03621a8c5ab80190a1222f44398377074622342ab82d319870d3c9bb862696af0d741dc93ef28fd2cb61dc8d3b07de0fdc6618b570a664502414c78506be225c25f848708420f2c1ae86170c1e075c27183b9288e51ec5e684a319ee17bc28c8951113a204c414883f1ad24cd45964cf795360ee25e6ca87164f24242188a9c890f1aec24384ca897f075c0e884e30d9a12fc1ad838d08360e0c44c9469290e2a1a25fc493097e108244bc35f03ae138c1dc8785288e072c1df926b08420d6c1c1838d19ee183c366866f179a102c297947c8f0b0d7c20f841d25a5120e543889d164d0d7e1dc88970f0a120c1af83830846109c1ae83bf079622749f585db164f2a6c28c435f89061e141af8b2708490d7e3c2835f0906345423e94489a2b108c593c3bf150d120e3c2889706be0ee468a84a10c7e120c59384229a2b34541ec8785112e0d7c1dc93951a1e12c408d88990906108c213922d0bb633ec6a244838f0a34541af847d09064b64a24c41925b94b6633384e325b21b329cac8970706108c213948506ba0ee49ca922d0bb60e4c9f7ccfb0a6635129cac667039212042634d1586be0ee468a84a10be534561ec87850772343c68a83cb1a8a4ce629785b69a8b351466483f11aa92c9e1e5835d07720f64687889902ae2c9c54e52d9839a131a68ac4252906521c9b38d14a427137496c92129a8b0fbc1fa8cd49a1f14cc1b74cf78be60ee23c2c7851a8a108a5e6c53322f2006428c47858f0a0ee4272835d272a0e0c458842707262a6e299852b074d225e2e0838d084d1e161af83b90d5613940d886a30bb62a6424a84a309420e0c4bc8ad5184a2b4c51f82d50c521f7c3b393af14f50d7e1dc84e50f0a4ce41af85db28f60ede1c18a9886bf1b0c1af85bf077233dc1c18419076e)) (q (ReplayFast.packedGroup 6 0x2c12376d36519211ba62928363280d1a9e1f983ef1d711a8e3518f43220a117c89246a39d62119422c90fc8b97079c0f488ce8b8b15ec2d244bba54a2dd204ec09d17b511be0fa80790dc10b8631f84a8813b11bc0088521013a0b842e482471aad11be3518ccb036211bc67641b189da13bc1ce81b088df1a8c665809d182e342c27684ef082e2ae404e86a31996305c685841709de2b0c04e86a31996305c68584170d4e355c57186bf0d6e13ac27785cb0b8a1ba45488abd0742090c0598d3d0d32269c23784bb158d1ba63518ccb013a1a9c6ab8c171a16105c1ef84ef15511a9e3518ccb018e0272170c2e10abe1f0c394891d16351a8e04e93ab09d613bc1ec91d90dd9027604e8b1a8c8b0f64312c0c5088513a696787a8813b02746ae40cb806a29d204ec09d09da13bc026804f0c4902765af80cb013a0f84685409d87b20272067c46d26ad032e5af86bf039e13a468593c1186201e49d58ccb0a66384469383570c8a032c06780d70d462e7a274cb5f0d7e073c1aa807b2756332c2998e111a4e191406580cf01ae2e7c27486a398ae010c09585dd020a0c3c19985f68c8b00d40f886e90e0a46ba274c3af173e496c11d8410819f033c0668c571aca349a271c6d505b21ebc3b18cfd0ec10f1e2988c048773101466d43b78a42247494d8c428423084410143918cba1b4412d82cf07221f9434086030fae1d1c1da846317e90e463a587530f790dee307848a85ab1e8c3cd41bb8166104a0d8c547072103fe2ed920680d301a41dc84e909ce2ae41bd83c701fe0edc0d8839f037625c408d82d5091e175c30792ba85ab139c274806915720ee41bd83b701fe0e240d8839d114a228c2728abd0bb6146416a8d5b0bdd0b5627384e900d22ae41dc837b078e0edc07f838903620e740dd897109ca2af445288a328d2138c3208ac327a2247c0e28431231e2aa42c48581081506ee27489a70ae619120d8c3b709ce13a40348ab90376128430783c7134e0ee435381b703621a8c16a85db285a481c5638a150f0a25c216ac4e900d20edc2738ab90376183c07f8389078e269c1bd88a51146139455e86a709c606dc0d886a30a320b544b880f102022b7c5d18995158e479c2c08ac30b922ea24cad21306260c7c52b823115110b562748069076e139c55c81bb0942183c2728abd078e481c22382d5075a20a6021810485ab06ec27384e900d22ae41db84a1078e269c0a98a1501ea29cc414891e8377139c274806915720edc1e389a706f60ee435581b103761a8c56282d5039226542fa464589d22b142738ab90d5606c40dd86a30c8a0b2456a8a3926121e0a4cac5dd0bb6175c24784a312e2265432242d589d201a41bd84e5157a229445184e7157203fc1db838928d2131c1dc837b0c5905de0bb948081ff01a499f806909d20f1c4d384e715720ee435581b103761a8c07f85db0bae3094902848b147225c42508aee81ff01a427483c7134e0dec2738ab907720b5451980ff023601c42fa40ff89d2139c55c8b2f1472269c35581b103761a8c4b880ff15df2b54562864581e2127432240ff89d2139c55c8b2f147225c456a89a700e2047c07880ff170219041d540ff808603fa56ac2d114e528ce27384e915721aac0d881bb0d46125425084a3158a25c40788a3285ab01a427483c7134e139c55c86ab036206ec35183a5092a12842518ac512e203c432282c905aa28e46378a9b843a0e9a4cac2c905aa1e0c51c44cb8236120e0f5814e878f0ee403484e909ca2af42738ab906f6132c241933f114622944ca8793263a146430b836907122b546a89427078e2a6c2084ad58f2612842fa4a33a8de29ca4cad31d0f26101402080a924e245b48bc85ef094248da241c4cb06f62ff41dc84cb24b613a40348aa909ca2af41bd84e715721a9c0db81b10d4626543c9816f114a228c24186171465132e03484e90996352a519c1a914660cbc52b44cb89960ee403484e909ca2af41bd84130f2616d42fb4a9b8f263132519c595034606a458581eb06261a444b88a73158e19fc3f287eb0ea61d9c17e834b04b20b2416882c31471132e1dc806909d2139455e879302de02cc1bd84e900d2229445184e5157a0ee45548d4528d6120c28591cd1a11120ea348cfb09910dee2748069114a228c2738ab909ca2af41dc851b0a6614bc29583b7090635145548413078e132c6b08d5519aa2f945a5876b0eea1ddc394837b19ea0e2c51980af004e116c2238d2e9467335401e84e9134e13a42728abd048608e41038a89153632aa265c06909d2139455e83b90a5e14cc6a28aa9082614ac28d84cb0b922f7c667803d16961dd43948a33134e090c11c82071512329c54dc31b14ad28ce0598aa8899701a468d4483877214bc299806909d2521c2058aa8876f51c4034c3b700d2120ca1c8bcd00d24b8c2654483899601a497184e728c50ede265806925c60ee4034863b076e17d403486b509ce28cc5568a9b08fa132c21083cb0772227c1db850309052a6e51983b900d21acc35a863b09ce2ab451e9065150d28ce1dc80690c7628ca51ec4b1095a0e0c4544a33899601a41dc92df14663514297868d180928ce03484cb25be0edc1dc853322822d742f7868d16cd1f7e47991928997139403484cb0fbe2a6427284e715920b2435a86b307064194454897911e6) (q (ReplayFast.packedGroup 6 0x250a58dc6dd0ca52c563d78ed2960b1dbc581c7c90b452bd67d48fbb08be3b4a577c11f13e12b9e2ed845095c71b0c35a8652879b02f41e64ae1a7e24fcc7d7851d1f59258e2f585ed0a31254e4b1831d12a52b7e8738f1f08ca431a56ac2671d692b0e3a28ba495230fcc53ac03706c928ce1cc850b07ad27c6307848e813f01ec04f49e99dae0a347be49db80760d924dbc3f1215926d61ad8389023e123c2248518932b147c29e8796930b029c61c43cd879a10924b7c7e90f0501d61b8807506dd24fe08d860f094a123a48ac61b1a39239e6498b4885e70bcc7d847358e6a261a452c13318e12196026937290af154c10d87830431214e29985f68f8b1ddc63f47338e660a3c14b90508e673c7c1458efa8dc3129c0a943eb8c2250f21dec31723e10cb62d2873323f909be9d0878284c7141428885f6841f083c64e832d04de350c5ea8263006a0ef4616807907d61c9c38380a387f2028a1f5cbd504de501c6a143bd841e08dc64e426f841e091464e4263841e3274131820f193a09bc196c24316a909be5ea85250686083c64e817b066e09bc69c867508020c7e2d28baf0f9909be1a1857b0af230b45888d02841f07140e68313041e2e5c0d2826f031234e2137c98d1a92083c5cb828d236a3142107cd49041e002418981d30d821ae40e2925b04de04040aa82eb271a17ca137c1c5039a090605981a6845701ec0c583eb0145083e1078d43048a327418f832d17aa08ac6288c9d041e350c6a4852f007a149c5aa8241185a0bc41378d1f06a3176c2fb432d97aa08ac6288c9d051600f4293820f1a860d8433a831f16aa060c1208207185a1c94178875b04de0cb468f817b01be452218fcd3917aa08ac628828b1a9200f429386c1039a0ff4103845b08ce1c9c68f8b970e0e4d2c5c984c9185630b2131c2451a8508ae8da8d48841f0d0c1a28d49041e2ecc628420f97aa083c04b831f185a148c1b0803d030608ac10387250eb6098c0bd819f193a34e4178932c84c70c7c6168523007a08ac10387230f922b9c33a8261193a19ec69c426186860cda115c20f012e0d840c1831f185a00f42918343051632740cf83371a7219d410183fb16d9083e18f8c2d0af6148c1a8823d16aa0ffc01b807917aa09840bd8b750e021c1c8c38727130e08ac107820684c30c7c6168b5517aa0ef464e8079006e0ffc2bd852306a208f41a187c5230e261c115820f277649a2107c1f304c609843d9820f0dc11f161a187c5277617121decaf50516461c38f925c863f0c7c01e8bd4863f08dc64e83431622340c1f28d490a46214c11c8b5517aa01ec2bc828b24ba49a438f872723121c1c1de80a309660c7c9a5826f1a3d214e11b8c9d06862c446818361172e033442980970305214e1f28351047a07cc5aa807b030a028c38086e1009a2c52427c51108a1208e12d903690430014a2347d789da4a823dec5070b6d1e7e8b48103020a05043cf47b9a6220c3433685f68f5f3f442318fca8f4707140e9814e8e3b1b540b084d70e391e6e35282fc8f0b140c28685f687230c741c8474ba7da3c3a32fc65f1d820fc474d474191e6309238cc8231042009a386c70d1e7225ba386c2d905ba24fa376c1e725811a9e1fb83f51d31197e1f983f9222517462c283d48afb15a42b785188a27245459844f9a2ca39c41ed8e7286731034a12841285f30fc435342f581ce479495742f3a0b20a3c796426d8a4e1484846426b8a3e3f52133c4571d59080601a820717de026a06bd0892142117c78340d18a2614242db406785b20c8c14c40518c220b0a004cbc3047a07cc570834306720d149cb800900a2324414589b713b627ac42982a305560aa41058c6d044234a458288e713e2080401781e901724ebc2dd93050db61c7c3b2875f037a1ed42be822c80a300245e18237048609146138b4519a6003e4c391870e3e501a004d39717860d0c0078b45006a00241458c91046e09146138cd30a4a501c39387230e0e1f2403383370cea01442e24067848a334c11b8c27178600d40bd8b7500a31004663400f8472090c3764009a72e2f0c1a1800905e2309c588823b047232dc6698b450af20fb4292925d1a7e49a4393831f26d500260078345067208f45708bc3272e002463681f3192208dc1218245184e2d1466982f91a7e49748f5871f0e4e093c37e80510556082c37088570442333458288650b8e4d0403340519786090c5a28d3f047a0d14427874a801f0d1419c823d15c22f0c9cb800918da01440f9800f04ce09ac4da80d1192208dc1218245184e2d1466982290a4a497438f87b30a7a088466640d1a72e035c65e834504ce277436083430d720c4c1788319130a309c4f48b11047649c49a5869480130a8c0ff89b513ba1c7c395874111ca27940f480b90b761b6c17a826d0012058c0688213037a1c6429f87650f720bcca0e42f5817207a427c865f0ba2084c35787b50f72014c17a4051a72e2f0c11e81f315c20ce41a28b890306033469f8cd90e1a31b4151933b136a2774427871f0dc21d04029805111ca279413681e90b761b6c32f85d10f6a1abc3dc82f58ebe1cec38c941d05ea0952386cb890f0a1c343218cc108c6331a386d397171203340c18bc303a607141a282ed282e34a43868187198d1e165e1823d068a04a417682210c3e4e94666474ba6fa) (ReplayFast.packedGroup 6 0x3fba0b1c75f0daa21241a08163118206d63018cb10f69058e3af86d510920d0403487b5055a180c30482a31159034e3b087cf0daa21d433f85c921e101f644686d5035a0b241a7875f109201f40b181b501a616ec164822d069d034e41580d310e908b642480b90ebe1d941a081fd03f201a43da81bd0bf604241638872836b21240fe81f9102e201c2dd891519e234644078809183a20620b1c88d0daa06b4164834f00fa1d940b181b510021fdc3af87530eca1c5444681ad044233b4402822d10121a1c66788111006095626b92fa836b0d3c3af8849068201a415687b482cb01a40de416390920d0435685bb102e20ac05c810b037901f63af87530ec61d3444681ad04420b2442481fd03f606cc0ac830900fa1aa42dd8883102e1ffc415831902c605940698875056608b41278f671a36370a069c1fd03f2245468c88ab1182218c24d936880fb07f40fd8159061206dc0da87610f9e1d7c39b888d0daa06b411088490682095c12a87b50a7e01f415286090c02181467680d304e20bdc6e592ff175a0a9a138c8691a322212069c1fd1b523dd497f872d05ee034c13842a78daa00bc0ff82030646149433f42a58ebe1cdc0da884904aa07f40fd81590612203c43e82a5115501f63af8737036a212412a807d04ae07f40fd815906121d4c0fc8915054e1fdc40488070632058c17b822d1eea346c6e542a783fa07e448a875f0e6e06d4424825706821b540db87b50a7e07ec0ac83090ea60a8c43a88830ffe180c15583191eea372c826822d005e4e3a151c75f0e6e06d44248255085e0a8a152c31905ee372c82680c50b923994123904e854707f40fc891503f60564184889911462204439838306320bdc30190471eea372c1db904c835b145c0fe8509035a2152126c6570cb619748db41ad855206b442481fd03f207ec36a8ced049a201442c886303d2507427385bb0eca1d7c39b82a302b20a9c18482c11a122142151c849100a02e41a081fd03f20a9468981bc849b145c0fe85091a3908a63a985bb0cba0bf419e82290cfe16643f041ad83fa07e40fd89151a3e0a8c1268159061206b44338879110e0c5441141ad83fa07e448a8d1f054609340d685170a121b54676834d0ebe3474153c73703fa07ec0ac830910920d04402884d10c621448f985bb0cba0bdc3da87b1054e40da151c1fd03f20aa46768c3f17f631a45e082a3050e2132154c1fd10ce33548a9424d9a3e07f40fc891510920d040fd82a910ce230c40d88790b761b6c0f482cb275e1d943af82ad049a1ed418a86570616221a154cd1f03fa07e448a85170a1233b441881e316c61d943af87371a3a0a92126c849068207f40fc81fb059640dc7f19011055209340de42a590920d040fe8805109a218c05c85bb037a095c15482a5206d20c668f8ced0daa07f40fc8915109233548a98805109a218c418941d0b76333c3af82ad067a2142676c32319d9347e28b81fd0a12215642a8d1d8bee454a156c75f0e6e1d941a080b903d21ec415681bc845b21240fe81ef03f207ec12d900d1eea3f6c82682fd1b9608a4105891d005e08b438f4d1b805e4df2411c2cb104533b66768ccf06460c944184d1983fa07e41738c509a2b1e1c4894cf183fa07e40fd830b06121aec6784d1382120afa685c915095934262fd833c9a073b641448f7e999b07e46664cfd885e228a67dc83f062e220267bc8b109a220fa509cd690a2e009490d8841105622ac50988b299eb07a49d744af922a12ba676c85510ce0c644284cdb8632507216ac2d50fa1284e0788a128d0719743414cd983fa07ec198924899a70c946694cd58a2e14242fb4cd389ae315a667c1fd03f60cbc6264ccd85d620562b982228f371e6c15847338e663e92343c17910291a16343869f0d09332e1398310999318c431d86cc998f022493e4cc39542267c26b8a98998314f42908560975f1b0c35a864a973f48fc5cf8bae997b1b548d08348934b0c8c4d24cb9846e0c4265bc46108aa43fa648c4d109ba2b5a547c1e303c2240240ac1fd03f619cc1884713951e0d1a1aec1e70e262a5a1acc81506ba0d64648489f8c12227a655c6bd0d2d11a60768468994f18441624ca380622f22650c60305a618a264ec6bb0d2d324e0f28f3a8dcb1b9403648bb83ce4eba09cc6d905ba04e244fc43b1a31205644f881511753246205824708191d5e6958756991b116487d4c6d88aa3c8a38ec3250e39317e17586e08d47166c35148158862205262dd3752839315e32d86d50d012b5656a8e9298a318441604c4d82da0c22618c291167130b60f8803500f64a4a615c2971e89309e4db9088982f00bc292918097df08641114be58a76239a2a4c54916912f7e16c944497932f240364bdb8d761ac43274bd5859a2f0e2a09390975f3d1422f912697531aec34a4ba38a3e48625cfc49527fd225625588950925063e07a818e973b436c874845b21852e5e08d84a309192e4e22e845b1b292e269da87e901ca041a5c2c5e308952e06943940b03452db60f5931e96cf07ac6984b5f89ba268a5aecfb121220a547964b578e663b6c1468f8093e30cbc92b43e787fe0f9c689435b86b60e249b089f08b0316042c186cc96ab0fbc1fb8e92968b0e2430d8d6a968714bc1a84b2d8522439a498c5b30b5a146215dc2bb19451986330893101ea)))) (q (q (ReplayFast.packedGroup 6 0x28b420a807d06260d040fe81f9122a346412e88c1115a22442dd84e703d21b6c8d993050eca1d7c08481bd05f61ed42fd89ff113a20b2084c1f903fa245468c88ad0212043415f82e510590976150807d0626212468c8271118222443438ccf19b246cc98288b5108623140f7c76509ae0584218865b0eba4aca069c00d03fa07e416480d318a2490c41682d71121034e06982cd05ae21aa069c00d01a6097466681ef1111097640f82cb103907be165886c81a721dc1658890801b003416482d9059e0b6c069400d9092082c05c881300fa0cfc1108245048618a445c800d04ca13d436b88490b7607f40f781f903f6156c2ac825f0c4240c475a913720c6400c026825c801b21242dd807d06261fec55f8265001a13d60628ebe801b13ec27a800d1002031472c42659c4e1724712425f84ca013412f426590920d040fe81ef03f207ec7ec8fe11ec6402c12b8c1f0af6247439d871f0ba61aba12fc1fd03de07ec4008f811cb23f5c7b8825d805601e42bd826518ea097412f871a84cb1cbc8ba86ef04ca1402400c91d005e1c7c39387210e561bf42b0c74518ea0a842b0462980fa0c4c0fe81f9092a18a444786d9283a51143b188ab0fb2245465088748c53223436b84950c3e01f418981fd03f207a48d994450ec61c443ec8629194217ec40082ed122a0b1c412810917ad200617288728e130434384433f9026082c03e8243055f39fc12ac0c51bd908b60fd9018841707f40fc820b055e206419f8807122a0b04921880f0bf6200424d82db045a095219fc80d1022205c15788190dae21242dd807d06260b3c301833f101201f41898ccf19b2202c401881b0cb6135c65e480d855e2064105881303fa07e434388091132082c15788190d0e2024509849503fa07e4400880d05b6201c12a82c10bf608b603e8335101608b440d4a13902607f40fc8a131002203416d8807122a203c24d90ae9427204c0fe81f91133490c40382cf102b096c821480d84b6204c0fe8801059a410a157c20b03f2205440642559006204c0128019100203f40778f0e8417205c03e83130592202c8d987630eca1d843a687d90e2a1f3c10588191a320bac4038801055e20243438cd9065e204440d880302c20952157c801102607f4012801904b60a8e0818c1a8417202c36d82c91092204c03e82a305ca201c301889910360cc4404825b055e082c0fe86271f023bcc6ec489980fa0e444048687065e204466988028547187c405807d03fa07e440082ed122a203c300849b054608b457f880290fb3cfc8a38f2690d30efc208481380fa2c7c1228cd50486142428b8019004a4e6c19a8a2d03fa07e444c94750ae610441df8cf71e8e204c4348643044521a667b8ccd0ae60eac1c18a1310fa21a258fc5170a1217d2516ca2d11712bfe19a881a95ef126c30082db17e915862b08d5900d922de3438cd9116d28b667e881293731b940a7456d8a5617da02ec05d15ed159e2b685670a31258e0f5922f0341258605f8026926302b405386ac917f14b40208405073a0dca45ec48b165e184c13f4305860a0cda453c26f28a631ba451c6c30d6a193244ec0f305ae12640868ce1068d21f606285c91c3d21a675b85c91d71159619a81a88ac7010c9ac44f18aca13c42b1402d805a2cd22a7c54b0a9d0b5616a889e90cf0b648af934686b30d644b1486386b224c242cc35925ad0bd61ac82f48afb0d642be485786b250fa42ac35928d1143e1ac850e90a30d6469a417786b205da426c359255d20fe1ac9432906b0d64a1a483186b25102411c359250120861ac9456900b0d649ed47ff86b22c7a3fec35925610e4e1ac83928fef0d6457f47e186b24a2a34ec3590d391e6e1ac91e682af0d640ab41ab86b206aa396c35923a11c2e1ac8a2c8dcb0d644b046ad86b245b2013c359004d14661ac85188cff1d8c3af874d0ea61e6a302c07d19b20cd441a40d383fa07e4069886a8a7f041c19b4441898e0ce221fc1e9069d10f636a8cda879b0c4c5ab43c7847a20821dec05f10ad0ee6250943a85471b6415142778a2e09da0dac51703690bde0b88cca84d7149c13542b38a4210fa155c08907710aa620183c6854f16fc1e642a5859e10f2151c2dd088109de30a92c8849f17046e3422d8daa26e2113c2db17ed06d630a8276835b02fc999416383c6466a064c2d117d901f640988b9019207ec03e8431113a02cc2da824a8223009400c8104821f0a2c76e40c981922232069d243103d032606481fd03f601f49248cfa8193058c43980d3109207f40fd807d24922204113883f035a057c3fe8849068207bc4468813151e22e41de80b90eca01a438a870b037a0634064810b0222043c01686e4835b01f40fd8097049616d444e80991025058e409888d107e058c44e84311171058e0fe81f9122a229c27381e303f601f4924888102be21242da88130172058c3b2941d068e1b641648c511179058e03e8849068207f40fc81bd02124a9c16340d381a6223441f8849102622e48f991d50779034e0fe81fb00fa4924440407d917e06b4446807d03c607a40f388031002333c17282eb1012201c4028391103101f60fe81fb00fa195c32e830b110101f644686d5035a0b241a7875f044221241a085170a1201f417282eb19da17c4069822d02c606d440c422d909207e40fd9023049e) (ReplayFast.packedGroup 6 0x38a238c0050a990f3e002869c877700143cd43b9800a463a19fc00522d10b8600286cc83b700140ed42b1866a05bc95c42ad806a00cc76442a389ee0eea132d321156508060c2820084bf15043d940c3990a105c061877a84bb1c843a293b6849b125c50c42418ad61462105c50d0be907662b9855083ab0ffc9d541cf818a311204ec02f18510016002809c838f151c1cc41bd859a28a20d8ccb9066d034e23691be80e703142744011809a00b2002c241039e13b412e80d308ba1154002801100e60e841704073836207540e384eb09de2e646748829020200840aa86412576105c28883d71a090046120800501a6115422e825f1c2206f4275801100e61bc40ec8d4716b210141058cdc800b034c22d845508ba097c1208b8b198a28141268cdf0009093612081bd0a5618fc2fa85110826339c20540d3848238440de83d901a632fc2338461172a34845028c791626099431f824d248d099600885490009034e1208e11039e09741328b950a66010c8bc810501ba313c069801d004204040ea84ed038e13bc0aa82a319ca4f0c1cc42a39c2213ac2778379082e0eac680864107ae09c628892ba81a72e541ba8a0507362c4c0088c7919ca2f4c14380d30fa509961208533039e097470881bd15ca2c4c1328b53080a01046809179082e0e6c6724265830e031446f425f837a16d412f42418d6e1afc12f82410d25097e0e784eb1922097c26789b284bf13ac64889ac84bb097426884eb09de2af212ec4ef134d09062da81bc83b300145028cde839f07640de81c7039e02cc0d141d984820cd47518241033e03b40ec84cf09da09745108b5300e6097c63c82651a42052432484ac84cb13b4568849715ba190469b425f9502075436282c90596291410e82c483b3090418981bd03aa13b40e381cf0d8a13ac2778abd159202cc97a83350346297450d8a7b15ae3a8c32e86d503b20b241658a3f05860b14095820913a634dc56080bb08e21cfa0ecc4eb15ae1b5475180ed04be076422a8c7916a634dc320807283b303b42758a1b09da2b240ec81d5038e073c132897904e22d0463d8c8f0c7e01ca138c4eb14362974174814925da28fc12d8c5284cb079c384425f89da13ac8a585f3191e4b0c6a64241837a071c0e7824084bb13b42758ad108762b5a126cea309da32fc6908bd30a4e00f41b2839f0c7e1dd467284ad16261bfc32a41bd837a245c0de84ef045b2aa42178ab084531c34537895905b627d2105cd05096a34820f7caaf099e2ad20dec1bd07ba07ba0deccf3037907be0f783ef197507be0f783f7018e2d3a0f7c3f507ba345a0dec4eb09de47641e781bd19ae10045a341bd87f60ff45b441b388a2176c3318696831f02cc0d4416785b64c8a089c5a90b5e20c2088c49d1589042645e811f0919034e2178a1c80a716ec994400d801a217a012c1fd03f20b94921400d8416014c088884103c2042443a81b301a600344098a2d082a01f418981fd111e0d1c3b187650e921d74012822d102a220c3438cd91166230c38e926d01321e22012c84100fa0c4c0fe802500320884175882b01fa03bc6108acb09e21f0c394891d053d0446084805310ea06cc069881300fa07f40128019065e220c12d825d05d60a8c41540538212204c03e81fd0226014c36d86d310d6224c12d8335106e044407a8efa80a72234089807d1092090c12285bb03660424069820b0172204c5168313068207a48d99305157e1d943af87610ea61f3c0c781ef049a1fe443c843110de21a443884e502ce06f40298228849b01f408988130416034c0d98245062646cc3af87530ec61d241218a2d03fa009400c825b25e210c4126886904ba0bac1518826849b01f4189825b004a007c011801904ba0bac38c80f3053107be03e8313066a1b7441992f1036e20f20c7c0d300fa0c4c8d9875f0ea61d9438a820b03d20bbc1228109102605ec19b86dd031e06dc8fa8870831f057c03e831304b60bf432b8692822701f412281b301a6082c409831302260cc430286dd10f646cc0c7887f036f199c349418f8eca1c540f0807d062647d2089c8490b7606cc08480d3041602e403e8313068207f40fd818f112621e444381e90db646cc66788b70eca1d7c42284e502c20ab40de87b50216044c32b882f115e0c4417584a523f5063e44081b30212034c1058a2d082a07f40fd8687199e07bc0c781590622195c35e81b71116058441b41b7836e1b4c42485bb00fa0c4c1a091b30ebe1ed430488b102c220ec1dc883883df01f4189884910d621c441991b303de4c120c7cccf0d0e1b4c069820b00fa0c4c12f824d106e07840c7425f909216ec03e83132366097c35582ac84bf01f418991b30ebe01a436988490b760d043da865b116106ce08480d3001a082c03e831310920d0446088770b7606cc12f88850d0e22d4272889119b21b6c8d988c50ebe0ab45f9425f8212003443b88c101a6082c516807d06260914121889123661d7c3a992f1116a10c443488a08367212400688c10b76042443b80d3102628b403e8313036606dc0ac826511221b6c8d987630ebe1d3413888ad04be221412d82b10bf6419444d42fb8e022dd2138c849068207f40fd86090f6a489c32b83111109099643b82ed04ba221412fc687199e22d40b0884284bb07f440a410981a60034424820b0172)) (q (ReplayFast.packedGroup 6 0x8b448b4bad82da28fa5ccc6bb0d62192a5cac2df112e2c425c5c4270d861af42f4839296db116c8934b698a423112502c6dd14092d6688092851f89295e2178a5696af0e4c21347bd8a221ef25aacb55052e0a2c77b4b55a09a0a3c78d4b539eee3b341468f94834307040d04201852e08025a7c49717bd1fce0e187f2966b079c59a413b85b604ea5a3c5250b892d1636c8ca08a1f140c2874835907e20d21e8c5e507a12d06006802688e308242384b3783c2316a1adc35b00e10d561aa8c2c8f7305b43dc4b35892e50da09cc49d02710aee1a282ba96532d145974b2383d6508a3fec1fd0ff92c7e26c89b2958b39dc1f09098907b0a5c78743db87b220f213cc3f107b6427a0b8c17104f12b065608eff08b2421a55fcac5157d2c4e771828f1fb92bfe88283f522012b0622b84651e09284e2ee8a12946328c45608323064a2632572ca8109b229aa567c2c30f6e1c2a45ec8bd03f20afa455c3f707de3a021eec3dd1155221622e888521fd2b161f783f5211d2b064fd8327133528c64d98a81064228822f3c5e718ee1fa2411c7b7104525a616b896890d721ac1658a30944b0b641678a2493272acc506894d85b229aa469c8d313260fdc73841bd837a2b044a082cb12992b0616882d713c525269a982cb05ae252213cc07d04f20c3a55fd0b307e2422a557c0e503b501de03b92a523512aae84491c31e0d264e469908a90b7264c42d89fb0636292a42dc85b064227ba4c9c99b10b6264a554caeb14ef3c5c7ce828f209129765aa8eaf07e64402526c6d10c4d09e61188279061925164a28df8948b1ab42474a3f811e08d251dc98913e60c9450449598d5a11f40304945a1d23e7c1db90c8915725644a288aa945b183c58d47d78fae0b82271c32309c5284e2ed80ea940b20c4456868905c10f46181827c812302441e849b5860614024d4c1e3069d25e627692ba92df1af434c43498db20d222c9c6bb0b2511c611e847092b3251474a487187120e2c438490d82ee13123e9c1cd0fa523d60e480950e1523a618781710e3a0c2a289c513030519ce33987168e7f391c1fb8f9e817702ec39f43dd87ee0f741f78e8e91cb2abc26889a28a931524a2885188c2f185c2aa487f8c2e21fa469c3ef07e639e2464c34303b5231e01f84e68bdf140c28685ee918b101459148c38afe020420b93a9190912f69d384bc9183186c25648bd90e60b0a45cc87324fd22de02194208ce32b3c4da8b6e8acf19c43368566916b24d499e89d69167149c9e98fd6916313b42fa4879862219b443c464f8d861ad432748518cda19c42be45938b262142457c66d0621228635d88a0915b20c432548ab87b63a92450c59310e522763398c12913713b4980489987861092449c96f232522460028396911f0084060461d89da17d4281861c911b4e7413f41918c060642225cce30895222e35d83030585132e25184ca90df3e444378f0c91131b742744887a3820422442c4670c5106f64fd81bd12b9220e2c1866d0a311f5e3eb86170a31204e4098a7e910323a446482d111c921fe1c4855490f7257424c8a7890f319c428c40e381c6486a43bca4d1e650f967198e3d07ca38da43ac1eb03450e562a7839490e7186430a85188cf319e4467487190aa05dc264458d8b1a0b82437c28f208121b6319863d05c104ee24e80f30275049e25a819d0332049a31bc6370c8e0b82435ca23059e299a434d08121e2188c873485f83d60682424d14721c2119c78b43b1876241fa422c8310c99210e0a0814703b521062aa872c907b169c1f443b1876243ba41dc45d21791a5636e86949073072c41bc1c3034920ce35d86b10c99049e09381da905f07ac8bf427984f21462416c68d09d920ae7bf828d1db120a67cc84171f2d1e5e28f8796904f109499f4825809a14f44d4481f88e2086240ec84d03b5206e06e802686a314cc1a848199032232407a88c6903303c407988d2902f205c72b851d1ca9205e29085251d7904769da827d023a1fe240ac8f5121a0b4c47e4813859e28a2408c2d3143d203e0bb84c6901b07340e281a2901721542614809852a3f2a403c5dd0afa43da401d36f03fd1fee53b82d114751fe665382c50a8a15d23e9c6c109911e7e2928f508f374cc4588474d8d5a123204fc035013d1cbe36386b90c9d06562bc819486030c04183824a8e3b139413f471b8516418238cc58d07ad1c3633d85a2865b15ec196470990aa1322130c2e10d2609820bac1750de305c401342f582de0bd2377c1c325051b361a2811903b51b161748611094e15cc58d46bf818a37fa35bc8511aa11abe02d805703b51aae0e591d722c216fc213407380620fcc03943b19e3a37f486683b10df21c841598fa28d3b190c28185f48d0f490c637844e8cab0084081463589ce065c0ed411f891e481c08f81028c533d2c79e845b1e59188604781da8c130bac0a9460587a60f442c684c68bf717ec3028133025e3b22302cda70262362a2fdd3e11b650176a0985ee800b001402e454f800a153a2efc0051991174e002944e8b0300142c045af800a2db215dc005057516a6002879e8ab3001431a454d800a4f222a4c005289914060028aaa89f7001459444f5800a4982277c0050bbd13b6002944689d700148a844e9800a5152273c005166d1396002929e896b001498b40e3800a) (q (ReplayFast.packedGroup 6 0x12842f18d6904d735245b9826b04061c9c3b98eb11b8e2fe438d8e8d1156352a5fccd2f17f223ba747c07d0b621cb434b4d69a5da17e45b6c5e51545210603e85b11081178e0d4807d01be06cc706922102de143428387bd0bc6069c3849289038a473c74743398352052417681a9095a245406e8d5502062db4612801507060ce4a1283dd1ad12fe66a493ab17f23c9665b80c51d353c1678292db0476091431488f31aaa0f346b7831921d93c8e38582c69e4322ac75248418d2e1af44204f058b6a4b6c11d82450c523554773c3cd1a712e163338b849dbb342c176426b84d614848884aa5921e10c45524eb19c423aec0628a91086e3fca752cfa52756431a5fcce211d7640a40628bf89a933f446a48fb09d4703147234e8f89de48826e3d12b222129865308dc69c6f282426e89889c333e7c94290c0996f38647054b6da32a2c5a530ccb716da441a18cc319063b0c74191831514c138468738461218d355e0f58d569b97046c24787d78d661f5a6b5d1930aa10c6618c89fa836749340d948f3951223cc6b54dc7a262443422b91289adf263426e84db144216d45064d6b86160c242f18c769ad30e9c1c1822c924323ec47b892305aa24826b2c8e5099a136c4d64ad3899e2af64918abd085e2b4a6b0c16f098935764d984cf13591f5e35d86c30fad356e0d3816b0fc135566aa88f29aaf06a4906807e9aab2a243f443898b5a0e2464b84e510c5350e6a190ec9a9b2a2497c471b85161c6c22d90589a974eac5b480c51bdd352622d8fc29a8f09f489985d2978745dc5e14d459a8a35246a34d45852e35126a4c28f275641126a3cecb27563c426a2c28b27563bc26a1cfd1051641a24d7d0e720c60a2c7e549a7935e237c21789a69a7f481c69ec6bb0d861b1c3eb48c9919209fa69dc5f31476330c8764d399a5e283269bcf9f1d96061c7234d3587b24c3c67b8431092e2b32698c3d90ba20f7260dcc1b128134be9b68a1c9a57108c6144c9fa5ee327a693c7e12445342668485a09a4b47e470484011af5277e4ef89629a4302343f04bc9806201345e44a8b94c62a2c16c8a009a3f3a041f78e869a3b2a7c16c8a6499fb013429e8cfc96bf2d7c55a4d1b8af615e480d4d199026287c4fd82d313c5290e04588429027204c16582d9148532063728060950b21cc93b4a6f83d2138a533ca63120e2a2c5428b4f1401289616989e093bf02b405386e5244521ae43589de944729bc51289f48c43022c31049df943e277c16989f2815f02bc05486e492d3037428049499cfe0fcc848460f8c1a183a166d3531292255c1668a22920b1a2c2ef438f85be3202091c123071d0d8e2bd836292070ffc70248e192064adc4b48a1e871f02fc1c748d591c2241446a4a3b864e28ea481c90314cd345e04683d495ff2bfc1f783f1225d34268d1836491eb074447a497d9a12345c4be895c9a2f0b6c16b8a7e8123483c54480909a27456474090c508024302684ca1f13f60b744a0497d85b225f2682c031007a369a680cf83250a41c267ed2170abd33ee6068dbc904702b4053882299f313d405a43638a4a0d8c1034cf79242125c4934cf39bb20a1c6dd4cf184621462676c013072d33a60628908849b093450f4ce7943e12744a0459f8b3e080a13cc279210a423a672d08927563e2a671d07127563e0a2a4c52300e503fe08d87d70a921b0c07f930299c3010c2734b2d965a42ba30ec68b0c3a0b82448c5471121337e2e484f099bb21cc162460f8c1e0e5a66dc48f0aa131860098c6099b321cc1604cd78a3e148c85b458fa49623ca2c5c58b0b1e0ee266acaaf0505333e021942890e321c4915456d8c7218bc1dd84ed0ad93336072830e965b2cb47e54ccb84fe47045774c8d8842108c36192fc95b30e4c21049a1a75e0d3c9708ad8863327bc18c8a20864f26845348327132d31b67778f71051e403a43ed14710fa118c636487da28e323443e4cc99e4a3cdc22d8f3e9093212485f4c4fa662313a564c45d21f1268619183211341296e52d91c71591331644e8237112d0c76525831d1501293e9a28a4f14111a9e773828f1fbd0be617c86a6998310c49c346a78d4e442c1fc8e94997f46ec7d84ac795b624a42178ac6997b2b4424c897e97a70fe47e74a118eee11ca4ccceed1dc23c4c4618f14931726644fa898b064a28424d2cfb105164162399c5ab17a50f361e687329333269453883271331269619089a499772ab424c896c89732d547d0416182c212e265cc385078214620d0c1c9034132c603e819f1ad12ce614b8b3891431b0c4504ca18e8212b2647c28122661402643c3d927552abe0708aae867f0cfc08148858d8e1ae43294629a47a22143144c7b8d8e1ae432648779e163e3c147903e87cb0f9443b83ed07fe3c8263cc521253a080a634c68b0bed316e2f38c249193039407088c904f9314e2c483d4989f2c5c19b4c3f8dba1932616c5f70b1b44cc27645898b121632427c84f07ad1c6638c8b0709d130a650e945911dd0f8e1f18cc0983f098c99c4c1d85ba3ce260dc49914311b262118421038607443644c138b1e162c4364bfb885e273a5fbc3450c2216025f9c50319f1152690185488cf319e421892e897db2cfc1ff8c86908b1b744224bdf8dba1a5a5ebc4270b4d2f4e2d88a04860f0c1c9aa8282978325ec24c8acc845b) (ReplayFast.packedGroup 6 0x6440d982b1058e091411d839b1082128c22780bd05521b7c2d6811f0742086c30c86bd0986091c1ec88c30d7e3cf2461d0c921a6407c4618fea8c3306cc11d8245001a14c44ee84e50a323cfc2aa86bb0c3223a24eec245048e06a44aa8cae83230b1c122823b03660e6c42084a3092a091c08f81a9017a0aa41e68a1f1ade30a421092d30d7a0b9418589dd131a28840c889e29083086c5fc42c7823e0ac42d680bd0dbe08ec1228247157621046aa82c69d5f0e142e08420858f06a41638a311d5d3cfe172827c9d5f4ff478f4d35848a439a420c245001a06cc29883cd1082093469e906518512106122824703520f346b788411d5e3cfc0c2898c9653091412381a9079a35bc8764abb848a091c08f81a903660ac42d680bd0a620bb410d8b290aa20b1e51890e6823f06cc15883690b5a003429882c7029206cc298800d056216b41b48245048e047c36186bd04423a541d593031ff617a208fc1b30a62003415885ad06d20b1c09f8145017a1b7c1548245048e047c8ae85af034e10940b78abb115b30a46a18f3d063a1afa163c2ed04360b1a08fc1b304760914123800d0a62040408280dd01b6037c184811f2332210435f8cf6908309144d78d6f21c111168708e85018a3cf2158c0bd0dbe08ec12281b30a624d9c2db87bd2036111477382b104f911162c18343230623a4158c3450572160205ec245001a06cc29885ab0436088415880bd0dba22b41cd8840817b091425782b10442086c2d585b5001a06cc69a93b107362104358822d084e10840e580bd07aa131c2228e8d889e3b9a69ac2210b6a08ec1228247261e08b41d58383204606a47468d352053125c5564e8da262439c6b28a8910b51afe35f8e8ca04716d480dd3b10365403e21284230b820e5a2c7c58f0fd140361c98424957b1084211805723d127e655e89a693ef116486f49eb87c2230a4eec9eb13f2277416a89f69ff703740818105028a0b9497a827a9d2b010c2b180df028a05248bc81050756069c74a816f071638327f9c2ed2326279a163c873058d1d3606f874c980b00343de8c0515b208b25eccbd9030e2dc27f1c2b906060b827efc961084d3f661a1827a9f7730e49758a449133009c4b088989efb3ea482a828b217d19e633c896a860b0cdc1a183049eef3ca414790569e8f1064206430583b60c14170477980de1de421a44d5956a135456b43dd980a0f72747c49d123d1b2658886c890b30164060483780fa15ac1cf88591d1d13ee344868d09f51aae21386ab106d347e68f86e503593d0e212822c990332040134e91924e3a444774f3d9252133c4914f39809e3fea758c43112113a5603e8d5b1645216642c85db0bae4fa2748c92911ee0e4447d4a5394a60e4455a4e81818a303a719c7e709ce223c0824a3f834e483451f4d4b806200ec6c54d45814e02b40134d3f814e02b468fc1eb0fc226e2660c68d195716342fa49ed93da27cc18b8988993b282c8c99378992f43648604bf9895a3b7475882ec885705249d6422d885608b2314d19911e618a2385c2e70431047e08f86c71b950b1e32a81030e1603741634955868646624a9c953062a0c8c4aa4b9d8616466256dc1ad17f12af626b8abc924b10bc539491f919e25c4217897a8857330448f842b1249297620c83a6940b29f42188900932324a42188ada92c302f44b0484980ae109a287c315132112be35a8caa85631acc64e41b3848e06cc25782b1183e16b43218641075a14bc11d82451686161c8ff8a4f0a1e185e43e88488a1f190c32083ad23fe293c1ec863d00fa0bac740810102f6459c79c93e3173a352c71642b1836612bc3218641075a0ac42da8a86856306cc257824500fa16ac2da86430c8214bc11d824707ba143c50288210562185a287c00907e6144a158c6430c820eb41ee807d06b223cc158856510b622ac68f8ce91bf10ac6956934b01be143c1e980150caa0ac408244af836617cc0d9868d095e091429785ab0b6a0ce403e8247192e176c69f8a5d150d34fe9f38d3f2685325e0d9852f0be92dfe0c28ed6895f06cc25785f291cb3a54719845d1d2112be0d9852f2612091403e82470b6a16ac10d8c970bea06ac25785db029215949f28d45039a002428983f3020e239490e8b7f1419351629785f50d1a20b42c6841907ba2a1a64bc1b30a5e17d42ed8247192e0024289929107e64eac90e4c97836614bc1228221074e17d42ed868d0b5616d49848247105a163464b8419095a0f740a4921d1a8a2832716d2291f8932cea258e2c895f12bc1764617a4aa32ca1c6c38d0c2d3ce669e848e9e6f35a46264f33827e076a790cd552325195600a86549e0b2454758cd5518493a067428e8308ae3a026e3c0950d592fe6932802688ff031457844458b62111423f885907261552108c53d042106ce12281b3044208ec530826b11e62fe45cc8bdf075a293a5fcc247048a086c5fc81b314c208ec6aa8dc70352088403e82ed03d603ec0d383ad02de21347068e1182464cfa6e3d167122a0b1c35985e297f306cc122823b14c223cc122885b04d50ce611083ac84d7384487641b38442086c11d8245048e3c140d4833917f20b9c3238d69048a08ec1238c4d02f6281c1358d430352037c0d98a4f1e412fe60d4814909610ce612282471e0a06a40bd8221043608ec19c82e70c8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23d252dc05109bd26d6148909091eb34e4261807f22a51a0e477894103ca28844fd89ef06321a0a25ec39b09791fee47a87fa90fb4c5426140918b4e0242183c49510f9023e04783068ce71ac433945c185ba2cd205fc0bf257d02a60549318871b17041c6481b83fa206a08ec5dd0239256600989588ce3141c33845938d86164a403c1fd100d18d601f863486b712841ad485780fa215a339c6bd136905e60bc86728bc704242f1840306d20034127823b0ffe0e841cd8531017a088c104823d14b62fe45d881471c652fe65998baf15792ec605e86ef098634aa52dc24f021202f400681eb13be4bd4420915d042a4afc5d845e3849e128c08483d90b6a178c5188ea48bc716d436f81b30b6604a4006896303d603ec8b385e325ea069c420816b008e2ebc98a8a5a97634c546144baf8b5a337413b821710c5278e2a8940110073a3c98d44e584464de41d5424f8212278c20183690812093c1ec80bd10060404272480382f62ebc596897d1f1639dc40190988a5314a4120489991e622624f1c24f067204242da85ad0b66091c11d83d9001a1b7c4f18bb1175d200e03d880297630e24080916719ce15448a988e91a7a2ec25d7cce709864eb48a94adb898632a48a94a27898617e48a949e392fa339247ac2dd144d23ce1c38fde910707240e88dc690e721cc41e4803806a200a420c84d034d1d2e13f8ccd04f9093e084824f073616cc2d685b5001a12b436f8d3d09ca4c4c2b180d90925139605e85b5031e130c6b7897d146241ea17ad0b522b64242127c2f5036604242da83d909ca25f46808a31036616d411d800d049e31341ec897d06323402272c10905ea06cc00691530202093e06e823b049e17e45b6827a849f16cc0d985b50dbe093c4208862849f0d1406e827509ca323c12784ac871302c402242f5821216d436f8247047606cc26183d9001a011425683890ad60e7c10e886318de2dbc49b8d0111e630a43a581a102460bd456d43898366137c1d3834507121e0a41ec8f50585039613f827d01ca483a366c21b12290b564f78a1b14320b544f1467985ca506a2d7c07f0bf204642d744f9843a32b2084c0bd02110f3e104823d079d0426123810909f219e43de86cd107a4ec407c80fb03d600340d3816f109a1144023812914b520f600689de8d9b07ac0069153098601fc06e85f901f605b436685d192c208b227ccd390cf21ef441e915300fe2fcc006810904762a8c44185311512091c4be86550ba213e45cecf932756424241ecd39098720f42618fa505263b6a41ed081107a3e4a33cc0bd0cf125263598d3c8cf3042469c800d22a619e44ef823b048e4aac4a44679821234e48a98b9d175e2cb411d92ab0fd24c548c98678975f2e740848d3922a608b411d92ab0fd24c544a884ad070632825cec109048e06a24a4c0fb03d601fc976827702d6069a084c0bd02122524518908095a7085409081ac821302f469c822d22a6003408485ab0b622ca413a8ad2965321cc28c83930ad6085c1c2855495a72b4c4a4cd39261e0b644a44ad390b64202502d0b51a920a448764949940a264a375c21d075909ae441830e821302f413581091a720f344a4853107420ddc1118013002e1bac9cf4949879a47043a583cd238232fc261c29505223c7a135c7e7021202f411d8d3922a64c542fc91550bca1ef4111830f073e12bc0e58427045904261358101017a091c4a4853106ee004c00b8d39079a130c8e0827f04f615440849155073a088a4a4c101126e34e42618949279509ae05e815323f64ec456987bd0bf208ec184919904d52b4e05e815323f608ec99793151a712aee1c1822c94b735245b981ff0e4e1bf403689f9996e38824eec679215123ce8cc88f30e95266610e8c6e91d33c843c148ad9e6a0f8471f48418ad619b610b82228c3327f416e89428b6f232c218894e89bf0e9c9bc822289ab2abc13d44c3a1ce30ac7e542e989be1352163c0c525a10ac693a81b283bf37d40628e8283233a1c0628df8823f3f0c22c8eda817b047c0d98531048a08ec05e836f0b6a45e4021818f05ce28ec50383cd21da3534661411f836614c4122823b017a0dbc20185b50b5a45e4021818f0026047c25882e5140e0f346a68d3a823f08ec122800d267e28ec5038d35079a4d0c6aa87a324f2372c80740bd848a091c0ef81a9047609140d98531017a0aa408f861f032219241cd81df0562129c10d82e71a9a30141ec8369058e28c44a2899901e64e22163c00d1ade30a44a2842315b2466493d8960856300341e68d6f128a30a48cc8ad90cda0c2a0efc11f032206cc1cd8649017a0aa411d8245048e14c402192db08563a548ae8c4d1ac2108c456419184760914163819103660ac40c7811f017a0aa4164822105ce0bac5d78b991a9a077c18781cb084a28c456389f921d9077e0ef8245047635346aa8259233209ec69a8aef10f62f04995875f0ea643b49c4849914b50b1e12282b10322063c08f80bd047608845cc8b9d16510ac60d9819106d2047c11d824505620374082810305d235a2158c1b30a62047c05e82a9048a091c158915d04423a545d78d61084a30a45638ad31a850ac608f82eb0201064608f81b3017a14c42db87bd24be0ddc00b819105ce09fa0c8c245048e06a411d918323322ca208fc0bd048a091c08f81a91462) (ReplayFast.packedGroup 6 0x24e45a643fb87f6450a02ec52b00b925be8b5908b2146115c85448858d6a25ba1fed35d11090fee1fd8d2d22090fee1fe83fb1d65301617082b90ba51bce01786f2948703ec07c81fb004e21345214849a6f2212410c40eb839603aa133c2671d35300e1fe8ec097f3102434d4bf788121a4a5f7c5030a0e22325efc3a709612ec66db812f1dad152e2a593de904b17244124481895a4b9c25840e38902038a5d7c353009e33ba5becd7507f2375a5b4c63f14912cd60cc8f3294af295c7e54b298442054a560d3ab1c15035e56080d6863f149418f4ab19f8e17247e44a778ca22c6c2fb4a5f9476487c4a54a57a7f23ec24f6c54f072d252e4f6850f92960c842874a49a37a4aea523c5251105285e69882f88d2b19a434a47418e821e0a4f4d06f1fae0a3c7a848b3916647824f2c3a1285520ee233883a93c714cca30426b80fa09aa4eec209047a506c91784ea93670bbc09549ad98de0fac254420b8a06082a4d5cc5b0f0526964a48492932f1774072495b91e636a24a5ca49132d249635c92c691e736ec1458dd891d3485403748d985960b6452348ab93fa204640889e489732d544f484b8911f223c74b8ebd07f63ada447c88f221e0ff489c488f88020ffc884453fa66214fa443c50d0a0e15d45f748859416088a441cfd510f7148428e8fd6811f076c557808e906f3f3c7a4828f20cd172e2e5883703ca2402075c1d101d62582439cd4307de207a41bc5cb12b920b659788868ef303143bc481f934a431a38ec901124a29f2302cfd90e39131630284c49027116c86f47ff833203f23d1c281111e300a39fc013003a23ca399c94b12b51bc612280948d7f11c410c46838736108a33ec1df1c3116e625385f28a53295c52f44f988ae3b42269c6d10cf90ba617489a31366134c4d6444586122df4378435b81f20f3a127ca2109b228320efcf9f20960a1c83d41dda16a43b41488fd082af0e145ab410986b63c6a04ac095036604241b484030b5a16d41ec8531017a088416482470476165400685f306a2161c3c282eb0c86202c2ee91ff07560774080919903be12e41ad824f02ae35721adcecb1dda364c71885210c49077e08084f918520e0c60d41dd801a1e1440585f307b205ec8b3915d031e0d6c0768103003a21041cc81dd084a16e42948319088a21ec5e091b326521d8c3a4829f0d063cf422a81de8d073a1c0c88b68888b111450b4529940a1a0a246c88309190f1e3d182ec82af093c69b8187078d04261238095036602f492d81a9021214c411d8c1f0d12055c2fa93090bb647fc29482ed2402131c6b28d3910b617361278f188a534c2417289e310b629dc69c44ef892e26aa0abc095017a003460f85ab021208840ab83ab070a08b2084c095017a190c0d98c95047614c49849249048e496c2b2839b0442086c2fa85db10b634e425c8109049e13bc22e80f503be2362277c24f0e7e0fdc1e3c28f1cc9093e7cf828f209504267898ecb1b263b842a0804f0a42200204ac4ef02120da420185ad0b6a14c41e382470476003429485f3049e054c9ad87f323f61ffc0ed809503d62ebc3f384e510360e748a98d2a8a5314c400685730bc620c42c385dd107a139227cd0e121ae117478b410989de14c41e38247047613e40848c9524b606a42d5925b02a600342fa81ab06ee14342ed85dd23fe004c2948219126e088c1ce848b0aa2216c83c452991d222f40e481071aca25f44ee44f9878e00342b9888515c6178c3998c1e89df1afc27784f90b6a17ca27cc6bf09de14bc1e382470b2a003464a85ab0d121a3427c8557043a14a42ed85dd19b220dc40f935b01fe20b42dc8a0d102633dc5588a6b03d24ca42e68291050a48a47bd481f926e207a41bcd1911a5207e9e58ce4902738b49d58f7c8d7f15cc27cc3c7075913be1e385e3021216d412383c70bc6093c08485ad001a13e4111856b0a5204249ad83a5081a1b7c9ef84ef14c1178e2b9865089f31bac1e3c00d0bc60f1c27c458d992a4ce431d86310b010f1e1d08223041208f4297824704760f1c2da85ab0d121a341bb81ab08e2004c0ab8519103e17743c1927f09590f1e104823d074214bc2f98263183e161c154863b06d217741e3858d017e21cc8f444f98bc6003427c852f0bea175c2ee823b048e20dc2f985ab0d7e0b048ff85b51a72216c409907b1156338a35fc52f0bea17742eb85f30d1a082410e823d078e0e9c26f8cc108322b5c022887289f314bc1238573094218ec35f8223074e137c27c81d3070a2fdc59481571e8e13b256bc1010fce49fc8f44a059442133c50d48378bc6091c8b3800d0d7e17cc12381a90a5e459c35f930922ba16ac34688bd09be08741cf883700c207ac6ad46bf8ae6128431d863104460e9c26f84f9070a0b0c5fb81570bba218a314cf8d2756422a2f1c2470bc6187c2b984a710662f7c35f86290736281451889448c531afc12385e30ae620cc5ef84a7140a08ec31490ec940b04042618d6e8c53040431448f580f201ec8164769899a136456b46bf848e178c2b9883304762a8c8b381a917be129c006865511ea16cc35f83690736100c1118baf157a21f461446bf848e178c2b984a1094e20cc5ef823b154623d41ec81a90b2a1da47068b35140a3cf46a493ab136a1afa59acd49250a1a0c7928f3c8ed34a243b448f58f7a)) (q (ReplayFast.packedGroup 6 0x348a2dbc5b7007e4ab42ed823d0412071411193d10ae6496449892ea8b6f091c004809718ce4eac293823d0412088c2b985b702521d0c1f88b208b6f0f643608345130a49f458b820d24b214448e585b704f1298e28c86e5842e2a1227dc52f09f513e627c8af482a307ac5318d3b05d60544241c1eb001a0cbc4f89239015a1b9208bc483022e07ac0068d3f13e1298e1758d4c94032a345318323140135366a68d3b22c60cbc79b4d4d83d634ec07d822f1a7b00344024d3b801a34ec07c816d0686210c07d896103d60cbc90683cf07d6353469e86bd226617e41864d4d8d6208e41874d3d865e181411c8c4c9a7705b40f58d35865e06923ffc0db0ffd25c601a938a822304444b84d278b923e3a67cc03507c533be7b28f9127723e1a66bd3b5098505d60ba920e984f3ef422c8ed4980f1acc15c860497af15f441947d78fae122a59cc147028233e258dc53317c1276e1de8a0a85670acc09689da95ab14ac9a449dba37201ba400c53d0a42013440046199f0218647f089db20da37640268ad51cde2c160628ef295ab3e044ed906d0c323f8429e8dd9048e247483787210e8a30d253ac24522a5276e4ed8a7520b9283e1f980c5180d276e30c8fe11bb201347c0802f13b6283c82c852d15aa01ac37b86f90eee1c84642905f28ce450483794071cdd2b564ed8a0f20b20dd4831852d1bb23e0401786191fc2031473782212086219437b8777190a450482f4a0f941e3e0253acf8114ea4164507ca0f275529d64ed852d073a5182507c3ef20d1276e7c08efb007218647f0822120863764096829527f60272326c04f28b518666ec86190436193482146198c3208748368e6f048e17248374619941e08748368f810436410c6ec891d0e4e1c843b9874513b639bc278824322a6186212ec52104ba247252ac2ef269d2916290804f0de5283e094821d20da07e47c0821b20863764017891d0e4e1bf4638905d00be4de41de8a0b023249fc37886bb0c9a39bc121823920a21b641859199014e349a326c0c51f020874836891d0e4e1dcc37e8c7320ba1934831813300dd276e10e906d1f021484a2f90630c9a4edc82e464d9f0208748368521077a282c1cd864c904b184461f47cb818a47b43e3c75528b51eb6015851d018a20923b8c52307e23422326ca9120b11696202918a8aef14742af87c7234d13863f4891489670b842ef92bd0355083604a864d041a28fc55f420d8c9a025451f820d211e12cc3ba8b4b1f2112ce39482691f210836326820d096628fc7388931211a147433a84e10e461f242e485a289c328fc46e8f84896724c43268a3f041a423419a9071016617245078a6d062a33bc52a420d841a12cc059946c89670834056864d1262025466b833520fa12cc78589db0eea1ca459c8f8e89674d64858845b214908363268931012a335c51f867502f615dc73d8037041a427456a901714ea1dc43d684b308260b7a259c931216219d40bd84b309c115de04a833504961934498809519ae19d40bd85770b4a1f2c3b98b49148a08346bb4a45948a34c432680951262335c51f83350cea2c142c88093110a45740d48413163625441ea45778c9a02545228d31147e0cd42bb857917ae22148ae81a9082619546138b1b12a12c1673985c9160a2a42613c41307aa426a5ebc5790aee2914698864d012a28fc19a888522ba06a42098655163625441ea845b212d2c6e21c85db16364d7c5eb4b1ba4e24d2c84b4a459a62193404a8a3f066a2c6c5228c2703524ab44b74c27812a193458d8a3f184e28fc3268b1b211202548568523126242ac11c8f8b202a00f42bd8bb8948b24c48ce833500fa28b45228931145a467419a92a722ce18b42474a45815a029c95e85f50356176c5224b1b92622c6c5168d350166193404a8a3f1a6f2afc9e54b1b812a0cd495389311636154269ac64d012a28fc4988335254e2c6ca018413279534c604a91c8841b01ec10692a5253119363268931147e137c166464d92fa24c419a807d0dba184432685ed1a621cb410b86111046459c6534d318dba025419a86989a5b0eb45e64d2b8de22f3251fca3f1a031bc45d44a3fa39228fc299837699df08e49554a3f8aca472419a925b008602cc8ae8a3f262233362088b11049528fe2ee85af275915362a681eb095924c619a80950d360cd466680951262459c2b292a70ae6088410e82c50e624c4495e8a3e99bb2364507493184420cd404a92a7043a208c66e852b00fa3334059857319de14443c985db06ee472c49b8279279633941cf84ad1262124a677c3350a5601f4666856b0a323334676c57325790a0e01382150505337619a8ccd014e02b40598cdc82d303e40b44cdd80fa1b94110821d1a4e06b41164ccd94921b7404a83350a5601f42b4872d0d31330e0598bcc812b16d419a809517992ea62da92748d571aac8e646d98d662ea21bbc0b3015a0dda313c6d90c4d28fe0d4824b147e08d40f586548b3f14942cf4c638cd2318a660c36f06e2140c6764ca18d26328465640e381c6076a65bd40505d932b6419869299431994331857c991f00d49b888dc98b7190c9844ad596ea4a942e2426784ce2b52615cf930c463f5227ccc2b08ca13e2615cfa708b23b325a6d1c126624be230ec61d0be50b063db82c10bba146249cca6b12da0b5c50643e787ce) (ReplayFast.packedGroup 6 0x323a289cb290a25124e249818383060c145b544938686124c5888009012e0f9c9d58be88927025c12541f78e0208f40fb8af1009a08845de849300120d1423f9273102a1bc45f1470183ee08845de83450ae60b340fb822126b618fc5f4449398ce07de249870104422cf4004852703ee2c0457e8c310e4e1dcc54880088c9b0d1449b8573059907de00481f70c9a124c0ea8700967b0024440ca0f04791c062898b6a8c9b002424981f7048a08f45b28a0f164107de59e800909262cc41f9847f046e00dc11e834315e22edc5f4804d00f24e2c110812b0e021c0c5de8bbb0df207dc440864d17a2083c5e385db26bd2cf659e81830442002411e8b7115e22ef4026812d048a2f8c29183ff19452cf612280090306124c11093ab0a4e08f45f683ff16422e9c0268b8696530c140c149a98db626a2582c8b30742220a57ac41d08212b0e4b0842294e3061c70f40778b92031403b4a6d818a235a2cec7c90e8a1672178c2f10659097e1a9825e84af16ec12b4a11853e0a7416492d48c6f0b9c1e88636856b48ec15a49598a321cb42c086988a9301e42a448b187f222b61fa8eb6914b0f7c1fa911e8c6b30e405a401f8036007a28bc5110a2d0d5e182863482eb01f40ba41f786ae07da03dc52500f52206018886490f716d469541698d86301a08ac11502d119ce3608672907b12547f9456d8a5615b208ec52b02391ede3db883c908b148c68446718a6622c200fc01f12b1145e28b867090834f6470d479f860e3322369cbc308e51a7672293ab1ce1171e1ac94308b0b01f40f588408af30bac3284537808645ba120c5710481135e7e88edb08ba3f0a0fdc1fb26622c4448644bd9e460bb2029c1e900a51216286869c8887172460b431f90fa281a12ec25d0db61b5455b425d94da1b4c538419599ba29b20c5c1951ea2062c79683f104ba3b6a0f2c04d0062148c5a4853d0ed626545e58ca311ce1cac2e381e51e7631d212ec18b27563cb20cacedb03163cb412393ab07e638fa0c5c4d7032a36840c5839d1e62013c1d08f451e1e04cc76d825d0f3e1bca12ec25d048e38fa12ec19503160e747988f0f07423d146d08edb005e229437c8721009e0314a038f51048a130c96841f9805e080c21b871f085e28420c5cedb032a36840c58f4503f21e7c26b8f0f026608743a18ee883f336841d98ce91c7d062e6d0825d03f2101471f80c51e96100c1ec8edb0f3e110c6228eef031608dc78f41f9832a14b429b8f31097a10542a3848509ae3c3c18f8da11e6a15e43fc85851c7e00ac06281f9048a130c4404585a85606522bcc21d032914de12e83d9032a3684296804f0a6e3cd457a8be11c7d14de6d0825d080a38fc06284031ea2013ca2d86f90e42501c76d44d78442065218fc19504421bbc0ca8da1063e50a40208e3f018a0974009852d267e150c252900f26ba100c1df84271e960e0479e431f9652065212ecc11032907e68c88f50832b07e46d0407b87da01eca0381950af20fb464784d7063d07e67a78edb0a6e07e412e8e3f15863d4443d82c90a6222b479a85850552091442284c3143e188c7a2891d0e421d1439386fd0e3e1ddc290802b018a4dfc64d8f3102520e6c47048ad9e9e3b6c48e87270e0e097471f83af11592bd603d802b018a0a8c5ff487b90f63c3a561cf4f04ba38fc76d8a8d923a1f4e39087450939097612e87d31e9d21ee10d85371db50976020825d07663d4411c8eef1db615ec60b83d906e109767a7825d1e620e6c7a282471db621ec48e85370e421d14a2f821b1e1d09767a7825d1db5261695291a68daf013c01786f304061f6c1db825d03ca1c7c36b8b3d28e522b604b8f35115a027c0628da0893b14842e483f922f61ba2109c02f06d61c843a285210a7a3a9c109849d0e85084e29e804d005e0dac38f872b04261c843a287270dfa1484753806b174a1d0c36b8c928fa717240638f508edb1484017804d1de61db41b545379dd2013429b8b051c7d14de774853d0fa63d4429b8c348fa73ba43e980c71e591f4e9d58a0f1c7e0fc41238f508edb1c842188ac28e5f0a1c30c46ad80f22eba1bfc1cb0386068a151d1890eee013c20b82a306fd0afe35689a483ef07dc64c412182420afa2b0c76b0eea1db439586ff0ac116de9538885077512ce35986bb0d8612ca182c3050927002404b8c67048e09a439387730012319c293803d06ca0fc41f78d52860b1cbc3e98305029232c411e820903a6075c363803f096212b41cd80610926037c54692ea860b16dc0e986c10d96075c35c81c50d8e26148a48c0d17ee25541828cae930b2bd40068985047a082401f80b3014e347c1164af5930a083c3e981d30d8e00fc6588551091e3eec24880df07162a360538026930b083c3e986c1039a1b1c01f917926860dc49f38507080a32d23e9c72f0b6e1ae436387d30442192a3e9c6cb03ae00fc39782eb02021f4c1cd84270fdf02cc11647d381660dc2397c5b70fa61cbc1ba8c7a8fa708f4104822303a607143638375041e055466787ef0aa116de2db8b270b6e278c00480972756319a2dbc23d041216dc9e2853322820ddc3e9934b130a2a3411181d30d8e15cc4f28cdb041d2a3611e820926c5261608082eb0be6090c49245b7812e08f40048c670a4e16dc948820f08c2115c4c281290e862c624c2c03f26b2))) (q (q (ReplayFast.packedGroup 6 0x1aba002c0090009153e004854e8bbf00242ef45d38012174a2c0c0090b0116a600485a88ab300242ac45018012140227ac00909e913b600484ec89d7002427544e78012139a25ac00909690eee00483ba877300241dc42e180120b820edc00903b5038e00480e28c8b0eac5f045c7a0e241e422b90768a270e6c20544c99922357224ec287052a3bda24dc2951e51124e0048621046903960729248892300548c2447f843a0faa237c0091916030419f43e795660f9c51a42118a4208421f3ca53141907860f081e311fd0f1e00481eb10390bee23782fa86e7002461643558cea29521a2ccb920190d0e232818a861f002435986bb0d860c3c4b44305852e00e43ac42c7a6f2464c9284285851646aa11ed1711aae4eb2035c2851e36087403540cb8a5a4502035c2851e3607fc78880cb00d63c7476585251dc2364c017804d047a22fc78982391dda15ec10187db03f307e438f8c170eee10b4239423d9dc20a1478d81ff1e22364c0268ecb005e01ac78e85251e2a0b1c1ce8f13190a1e0437a86ff0e5201b411e8206858f0a1478d81ff1e2250ac065ce311b263b2c0358f1d280e1c9c383806b1e3a3b2c8d880070a4a032a142cecb1b2624740358f1d1b263b2c5468e310b9214940ff8f110e421d145bb8ba51e263b84142839b1636062a0ffcd9303fe3b2a142cf1700d63c7410d8efd0b92517a130c00912f108f6110821d1dfa2f5477041ff80d63c7429182690e4e1dcc3d4806b07e23c72084d35718e2126c621406b80d63c6c7658d93123a1c9c3b9823b048e1bc40ff85310f8204220ffce3109263c42035c06b048e38c2035c06b1e220fcc0ff406b8de23c646c9821d1dc201341d98e311d9600bc06283f700d61bec382897104763bb2115cba9055107fe9d58eca83b30a4414282931d8d075e16e93a283a7010c01f8412839b42fc87281d51f3907166158fca82fb325405e40c380fa08e4058844480f74aa41d34009847a08240e9822303ae01ec00480c313c607140e6817d16622f640d1847f11ad05f600480c3163501ee03d81d7236a002406189e30a66074c1a18be11a1e2c745288aed15f62ba41ec8521051e081c393870702fa2be458882370e0105f600480c313c60984576407b83ae46d403d40f784964af411a407b801214cc0618be11a1e03dc48e87270e0e00bc4f1817d16562e6c0ec8b9100f608ac5d382451705076648e87210e8a0024201849d174d05f6004853301862f8468780f7123a1c9c383852107b200bc1a1817d18aa2cec0c38b75191e308c5888c4a82fb24743908745047a14f406180091a1e14cc5f0817d03b2100c61a8b6483b3002429980c317c22d6c8bc80170d8207342648ae708ba2d420bec0cd051e148400480c30a6645e400b8d0f17c208f402686c1039a0d540be8d0709922b9c22e8cfe82fb247439087450012100c24e82c681ef0f64017823d0012030c4f181d303e60d0c5d08c5916c20a3c06681ff0e3e1c9c38787071a9e061c5ba80f702fa30cc5888d0c83af075c5f48b2503b20c146b641d983b2030c004853104760ecc1b98c3b0c8a2daa182c1d31ace2474390874527ea08f2130cb75030e2c6203dc07b1655083e3768a9683b3074c2908d6683af002436586b903b205ec02086c106861b1c05e81d71622098412541d781861b2c0eb882683b300240218041101a00241a286cb0d72005c30280430082030c4c68c2114da2daa0e9c009018630440e981c503b207340d1800d001214b406186c106861b2c0eb933f084e10942a183c10a8e2c4420185c7066e092a03dcb9b00f62e420ecc0c3199e00220e9c0090a5a030c5f041838ff61ccc4b940c38306030c18281c5039a1bc41218bbf124a06944aa4183838a00240c180c3060a074c1d0814f041e1b1c1ce849103b1060e0c180c30486249411e82090446030c1828a510306002411e83450a2614841f1861f05da0f1c094839b0e860f9a289c0c304860c145d08ca5052e255417fc0b31a71060e06180c70011030e3788183018608f45b282ff16c214f461a87c30e52247459842ff830600241d08221167e4d6c3264183818608f4026802b0de2060c11080c500d61bfc37c87c30e420bfc6af940717b90bfe11e804d0a7a3bcc61a8be2830700240e986c719d60e741d085730922083c9ad85508187002411e834301860e7458e8ae90a7a1bc459083f90a3a17242af85770f7e2be43e48b1112222c32061cae90686060c588823b047a2c2458680c31641060e5848af903ae1b2c2138009047a27ac586818307422c7417f8b2107f24ee217fc0090a62100c3c682fe8307074c363820f09220eac1108573030615421f3caf1163a2c845848a5101a90b1e11e804d16ca0b1c5f141f7809a1f2a0c1d34d001307dc1f38009048a2c82004c1f715e2060c0ea800883ef07dc0c1c513030507de00481f71a520f9c40a8afd047a14f40268345048a22045f183ff11ce35646514815902a08f21f3c00903ee0f9c58081b3048e2ef46418b3f007a0dac393877309252c061648afd83ee33aa249c51f15210f9e0fb849307ce2c74004823d0a2620565078bdc87cf07dc11e8209044600242498513012e0d0c1258b1107ce147c11e8345102a0bb49d5812917922bc2380caf116022bb43808b0c902b00245c6823d0a7a187c2ea4701830a) (ReplayFast.packedGroup 6 0x27a4b1c96307ee3c224b1cec90a42258c786862504763baa4b1ca8d1d9125764ae8f0d1b2208ec1238eeb1c5e149c764495d87e24eac764452780f2149c03947919e0610447868d9104723bac1ef8ec888671e44219468d8d1a0b82372c00d0a06142c372492d818a24622bfc3f51e11110e11f84171a2a1dea1efc57f07be110a067ca51019d1abe31785890d5d00de01b8031007a35ca3d1c7a3083e37b23d1cda7161e362a38cc7a30e3224b249ec39f15a9241e062852511ba1f6c393800714b123960068ae8918302549534121842a048242fc851241521568148ab2905f113c63791c08feb011454a81008e3303c407a893c88cb1c649128e0108ca384a3d1c0f101e6262238ccd951b32115c6cb46c58de2092a348c4c7020e1e1442a4629883e3f4230dc6bf0445020e04183570ca902d601f80b519f5145601793d489eb02b40224451818a39e220fc29503150e5602b805a824b00fc10a81250f0613d440d42b9807e03741e78ca882eb038400a801b004218840ba93b484e703bc190806a83fb0084139823481d317d430882e710be29da070c6910e3217740fe80e110be0eb2070c1fd01d217b44b185dd0c220cc414080e105ce329c10e8a7681d3258c984852b01d22bec15e82b9044503a63488719048603a42ee8c5d089e041c19882810042145450140e98c362bec0fe8b2f23261fa42ee80e908a2492c20c868b0d1e0e5400d926f0d2217d429987f483fb258c0fe82e506621a444ae871904861fa4095841f05f218a4483441f8d2207f411086430d1e0cc4345882f0bba2e3c14080e1003a02444b1807b03da1bb420f87a28c5348749d588e5018a38145c98e0083fb1a4419885dd050218a40fe86ed012207b2314c6910e32090c17c833112ba2e240488963179a1b146b289930c5107f6198812b12c6070ca0d85dd06620a04070801d00421a4438c896303fa230436182c50182087420f882117bd230634789630d1613a44608afa952b1b04022496386622eca4aec7f50e33090c2ee81fd0a660cc4140827d1712005c01085f522e61c64208495198524c6c16c871c90bf15cc95d47198d1e1a2c27488210e31024619a80908b5f0b649cc45158bba07f428a8b070a660e4a220c4951ad502464b180910bba0a0401087e912a204ac2828885035220e405983d51e850e2e1d28bcc81234aac0b685af01220b94398885e81234aac1c5822f01210e2e2d7805912c614cc295838b0b9629e44ae8a7d14fe3aa44fd438b80b2154425685cb059226843b187d922ae0eb49709121152902461c5805912c616bc17682730bba11449388af90572471495585330a5608e42098091179a1204a1c438b8b5e01644b182ed04e605b4334853303fa464c61284b107060e2c0138b01080e11041164b01a556258c2998239008916be0b692ab12c614ac10685dd10be16bc07d808b1036015c111485f8472217a4b1d30900b3025419a80588d9745cc00b9382867b004c00d8d3d1915016636e8c63067a0164365896304191b2e02c833d00fa17b4106824b03d603ec3658631106208cc69e46cb867a08340f58059049624c436e85eb0bda29dc0a08621259622041704059867a01f42f585ed0dba1b2c0cb92a7110a24c410680a714ee0d6c36087e100b21552365c33d00fa277c106433d85d60cf412586cb046a19540d4433d8c8619040598a3f1a5901a6034833c95fb01a45f847b580d21ed257dc68f0d160b8257ccc650fd12bc640d8ace95db07ac91781a295d31b746504561809a14f42b04aaf81f60f1a538c119078d29b60cf869a9407103c5014a6788262f3252ac961267d294e55084dd133d0d5e09f814506ad1fde5278c4d14751abe29584ed0a310bee0c382fa8b070e6c94740d181a21a44357807d0fed03460688bf30b051abe27d86890771160e3fb852b2886160c28c43338d5e03ec4b0423d825617748b8823d275a0ccc0a885f286f71f5c1bd92cc89fb0a5c27e45838b060ee205ac0b5027e051427a4635908618d2528c7770f76310a521c0370a4630ba047c6f10462092a02dc05b042a023a51ace4507f23e42506cddd2756369a4fbc06b13ee439a005c27b001609f2501c3e914cd27b611083aa93d738847e88a45223126e60f5800d247226e24d4cffd00d925e617585f285631bc42da82b092e71d9ca0e49718afa482a322c645075125a60138447101d256612b91d51351255663f804f14052496292926704052416613845508c63b42440c6650d164a8a2aad2a70aaa220247fcf9311cf062c46bc28f0c31231e2928f92917f24747b2489b9b3e29c46c34891a3ee062a31bce5516fe3e82004c0090c6d2206004895890db002466a44b3801212ca19fc009067d16de00485b689f7002427d484380122ce2310c0090c411876004861c8a9b00242a647d780121f5a417c0091809209e00489ec903b00245214815801232aa406c00916691fee0048ce08f83002446344d5801213523c6c0091fc51e060048d46811f0024047458d801216323acc0091b951cce0048e328e1f00244b4470180122412338c0090ce103fe00480fe8adb00242b646f9801222422c5c0090b151bd60048c528ddb002455746cb8012304a2c4c0090b111b1e004889a824f002409346c18012210a1cac00907291ae6004886c8d5f0024417464d8012)) (q (ReplayFast.packedGroup 6 0x90451d42cf84961b14a2141e1945627f41678a82832b2364408408f857608741aa82c9007e00644d1810109be078454586c5011e15c41128a851446065447886db23e61cdc3af834d0642289450f45ab89460eb215dc3550576264a26fc9cd138a0b644de42bb8592137c2d585b10446010c01f8bcd0de21b141ed83ad074e0fa40a3841b172a0aec58845b186aa25f22d5c35513260914021803f05f115762188a7c89bf0b2402184df179913ce2b98bcc893f129c49c435586aa010c01f849f179a1bc417c8938893f129c5e6446d89b62c7a1eec5ab0b6220c21aac2c906aa0f74021803f002a004c2368c1f05f111b61be8a170cce11b406882f888db088c3068ae3111208621eec043150e0df62b983ac86ab0b242f18bcc85870f7417c40cb96ea0d542e240718d76222c38782c280530d9c1d14003962e31844074001a28a00a430f80370f66278c8b983d9000200ac01a80031b6601c41c192ad019501c600080350056187c8a287b3006e278c014917307b2000c6d98071019736c422a8db4800700d40158037082a0dd41cd8db71b5a14ec8be877b0eee1e1c3dd800328ce36e428e855c800710546d78c37122636e411d8da480031ecc8a28037005245cc1ec89e3082a000c30f87b71ae600041ba839b1caa392c63f87770f76310c27988170196100c7264001806e45143d989e30f6e39440008383255a393c22a8e528003451401b87b30f6e39446b989e3005245cc20a80010c3e392c1d586411c8a04cc0388e4f08da0df43be87a1093d01c6956807126951ede4f1802922e6105401787b70f7a35fc956934b070601c603881d127251ef601784150f6e360422a8d828f6f00bc4f1861f06ea0e6c6c28d7d0a42453a3d9c7b3005e00ac72c413f827e05140ed47b39b1200d46dd4791801a2b0a01bc03716e636ac0158e488adb2f6c2b6920a8edb0c34951473f82020164131467d87b219f2306c5030a1a183453b456d8ad215b2206c40d17990ab601382ad00723912225c5db0895175629d85d4886710cc85a435d821a0d72385c63f24b1142628487b28da31b543f68c568d57057c977468d8986281a341c8a10f6d18b6299862c8cb310bc566464787822b6231ac06b26a20a541448f748bfb177407085f68a8b18fc1d08ad50a8e15149f245a58d121a322acc1a91b36268a293c6f1116e06ca18ec1490639146e2b988248a0312c49a1809e89b32a3c4cd44338e5e3f42115c6b30d761b0c551850083f310cc3bd409f813e3792068c0d1237a17ac3de409f813e136485581f92856027c1158247215908ae84483f119c907e611581f90a3642220fcc22b215a027c11c90150af613648558f8b0a4a00bc1ce821d21263fe410187db03f23f9228dc9b719c908ae123809f8a361bc428d84d921563e2c73b821d1fca027c507822b2111146e7c58e77120e42b204fce771f1603140269099158a1f1c04f44d98a3642b42ab8527075a46747c58a8d123a39dc39187c912221362293c51b215a46747c5802f151a247473b87270e461dcc3e491ef122242242d290988a3746b4378919d018a08ec1228f8b202a41e429093c70a4e01e410083d9155514262fe86590da21ed45d544d9a2824262262c6f3118e42ea17ac2f50e5e3522223c03d1a9500ee01d803917cd0dc649b82ed004d0d1e080806a863b0374989430f99de3e3a181c6470dbd039e0738d408337108c116401f808245cc00f419784f62db413f40e385c20c0c280401f803e3004020807517fa031c28285072396038c1a3922b14da066c0cf82391a72065c62691530106086c8a981490592350c076849508de3234a3c831c832f067c0cb8d6908564eb4187835b24ed0d1e00f8bfd0a0a472c94380e3048620e4341822c81c70d1c12180e2868f010431a40e3818e007c0718c0109ae22441a384d7005e031c34d8bfd0a0a472c28d82e9040e1c8c3e4913d2246244489d43478d360ba41b840e397fa141c9bd401f8082007c31a801f24be14242838503180201d494393b124b601040b78a6d0336067c11c8a89014e0d1c06f85d101c50d1e0b780ed092a2c5c26286bb0d7a22a439f881b0fc228f441982c90e163c8c69c8d43063b172c572831d1fde0d1c3b18711088e0fd46fe8fa30eda43ba223c96d264e2a5a141c4d91321007e03a801f25a608b200fc23904862a24020807501120aac41c914122e6141428386ab0d7a2c5c746807d12d2111c00f82831dcd12ee5ab84c486e343b4194c297031501d61cd927506e20ca448d912d073601d21b8c39b08fa33021b7c039052e4632194c39b12364a1c1b7837100ea30542818013072e11f425d8e4f06523efa25dc4bb0ab235fc2bfc7d3280d15665468eac89773aac4838e1486c721442ac41118976469a065d3a918fd009e4b18e2f06c6257477f802701963c0a013c95d1dfe0d8c29689631c5e01041d78bfd13ca2f840a98f07073a3c0420b80270ae60442013c0bf16661084211800d004e0e4c0e581d116de284c327855086c7258c717895d1dfe031c786857f12ba3bfc3c885331d923c2c78685c912c638bc6c88239048600bc77584c306c51e464b18e2f12ba3bfc5fe895d1dfe3c2c4b18e2f080a1e424b1cd9112c63c344838ec892c7257477f89631e16031476486f1043a2ea476f82a9009a3c0ca2d83e10eaa) (q (ReplayFast.packedGroup 6 0x23409085270821048602d800d01f203ec2e8835480c3016c07c80fb06aa00344b0814900c2029e1d5933e80ff01fc162406993d644ea02dc1eb00c2016c034860d02a215e4095924f01f600344028155049e029c8b3406980c2016c09081510c3e04a42538179116e091c1118333048a00dc527822f00d241cc6ed907d04da4862117cf951f4236a45d18f9680d30184034805b094e22dc07d82230282054407c800d050e4cfc5e6896107b20f1c9d5945d208905e60bc805b094e07ac00680f901f629542d4417980d208bc030915304460e540bc424f833213ac111422f80b605440f5814100c20484131849302f30184111835b04950486006817880d3016c030800d00d204842538a0902f3016461f83dd24750486034805b00c215e402c8a20817725cc3f5406980b601a42538a0680d319d44fd86d500b605444f7865d063223bc03080fb03d6482ca0e87610f9e1a04502824f25ca34f202dc0f901f607ac0068121045e082412a849500b632240348179140e23bc4fd89bf27a2286430094451a320854538884d0fc220744b0808d142a02ec32b865b0cba286c4f7889d04ea1c5a0bcc06902422882034c12100b60954117835b092a103c0f5826527a201a45408929089a5114568406983d60484117840f04aa12541ad805b04ca4f442f9806905b21bc485d406984aa1254090805b19120504207822f041203e407d800d138e29e430082af042a29c442687e1103a25840468a730b7a01a43f28c7d14f6327c97b8717089e144428388b880d3271c1a087b500d2196c5258a7b113a45540bc42af8c02346451488f917e909962f9826514d2243c16c82ae84cb2994537890880b72a7c3788255063e016c07c80fb03d600342d4896104c90c7e117825506b603ec0f5800d00b606642d4831f0821016e50f8255028208bc1ad81210be6016c8a9439583d60e5440e405b81f203ec0f5800d26362584362805b078d0c7e3268d2084ab095403081eb23a60eac18f440f881e095409085f30b2a04a484a8ded009e13147c9444d94422a0416c8adc881f08bc68c800d01f203ec10a8a7112c22542051c7050145095603081eb04aa4f44199822284ab08bc12a80fb03d604642a9800d00be2134275425581f203ec006805f04aa494218fc4a927ce507c18f43339416046c07c80fb001a017ca29825592c22aba090c121045f018411141218242458c12a80f901f600344d684a9042a213440e83332556229a090c0f901f60034117840f095204842268333267d1136254800d1c222132090c4a906b64de422681cb033205bc46093e52696048434d444da6f205040f5800d0d82193427587e10a06142c286808d134a49c4915440f845e07ac8e993e7063f21ac04f422f80c208bc111825586b607ac37883350d8a2074326869b257a2eb2117c061147e0eb2030c931063e07ac11093d100c21fcc07d8d3d283e15cc053840d04aa4bb4464832f045e0c22206cd19013d09562f9824d19ee346412a82ba835b0f0c207406182820c7c10e806101f203ec0068961035a0f1a030c37500c20cf68d2822c80c30c7c0a087ef043a0e7c362881d22ba018218fc0f901f6003452a840d063e03ec0f586c1027e34f419e80a70b091036122819f01f650a453341cd839a3a1218fc1c902da06640f58221043a05544d68b69063d04860f5800d01f605ac402884d02de05b40cc88b701f2179c2268121094a11f4206884f084e12bc4358a4f21011c3e1f889948d570bac2f142d38a0e0b4a2d8c73f25790c6e18d86aa8a370b9c28d425f8a4a469a0f9c1f304bd009601285b082af140c0ab45178c26145a372c54712791a1e04a80908a2b00f428a46419076325a184caa302da179418446158d862b5a28fc51f177118161898a5e8b630b9453144f38e5e424226fc0310ee1127e36e8cac888b01f422241578a1a055a1eac03f10850d560a2880c81c7181415e80e2869b062c30c828911fd0b4e28885dd11710b3e6938f90857739fc3978e5884c304bc0134003979a0984253807509e6003411682bb0086496c92f8563114620cc28284270842000c68b42bb979a0984253896d1a7203cc0138bcd093e0986279865124b6054c4b684f30ca2496c0a982611272194492d809f004e04bc22c8de284c30d4451686ca846314cc62d41ff852a0a440ff41e1894e0df20cac08f008600fc07d823103c20b5c0ca89668463065453241e1940e0656378841282b3257c60e894305b22602047c2c906aa0aec10e808f01f6234449b822918de10c44af8c1d128626045a78976811f023c15d821d059204040ac927700ff490c30a807e82b30d544788159046206540f0423184620b641658431146d05664788a1f11560564118c43114450566169843113c1023e15d821d06aa0b24021803f01da00540478313048a08dc19885f3020222cc11888f110d609840ac882f246a04a429f8a611a9227e41cf86f30e86359479c41598a22331445783d502b20fa44d1825d1446359459b426185760d54047803f008608741988101046217cc2fc8cc5245635243978d3884630054164868712ea285c4c9408f85760d541648043007e023c080823104c208ec689426184961b141678bf3237a1b940724231857608741aa82c9007e006468c92770dca1acc35d86c30c2a098442b82cf0462) (ReplayFast.packedGroup 6 0xfac39882390486088405891fb001a14ac43c87f3000a278c99f8423104246646638a530cf90a0e0d980eb0ad20884058800d0fe618e43578429267d06ce075852b044202c42ba91bd0a8e1fcc0068b57267d067e07582210162054c5e6805d13c6104a075c283073a06cc92d8221016247ec0cf8b970a5615cc984821d24861fcc0028557058a450421180ea858b0884058840d19ee346402a8451018a115473a419f801a14ac2ed934b04820f140cf4283844215cc2959309043a490c05887dd1a3225ba0f9c5f12332176418641b38442053e058815281d74c6c0d9828281a7189c9bb9380818730641bd40b18a56034c00686e516d202c407785d70bba07cc2a2805d07b218fc07585f312624b6c08087e724fe346420982430186216c67140eb8a56034c00686e516d202c407785dd03e6151402e863f071203ac21385f3234a2212077c647048102c631f92bb01a60b6c05982c5016202ac006863f0bba175c0a7810101dd0b6e0f9854500ba104c06942c58aae125431f8b690b7224c4141c95118524c6c38e89a70c564b8487a41d783ae4c6a138c9a5095903be98d8c29134e247c07782db004d075e38e85cb03ae247a114ccd9126d07ce31f87dc807700ec76641079b2a0a3c6e640d396d218fc2f980d3073e0e8402e82f9020e08b421082431109041e06989310742017417c856b001a0e7c31f852b198e07cc28c91cb0bb6041c0df81c9134a505c25641f383e60e84069805d05f224c4663800d073e18fc295851116ae07440e182f9044208741219417157e4a9c162893683e70e84069805d05f218fc13891cc81a718fc24a855701a64c3c5359419122d034e31f82290592003431f852b0506346202ac055055a1bc46f580d307420e7c2a08ddd1bbe148c17d876b0ede1ddc3e4821d1b7e32142398de1082a169c6e0857b0b8a07cc33a85cf0e15034e15686f10a82027c0698a0c86a725ac04f40d3855a0e746ef805524b6009c3788deb043a36fc6d38525035e1c7c3bb91bf01a611ac3658de285f72d2c6d342ad80aa343c02e85411419015602a852713c6009c6f382fb118a35dc0c382ad08c6027a17dc52700aa0bec31f89e515aa17bc27d841085f7015429389e3004e027c2318de6855b14ac31f8545183228fc4cf405587b201541ce8a0c80ab1bc42ae8ddd07420da404f8de700aa0ab42318026855b379c6f583d91b4e149415684050a763782156cde700fa027c29584110496164404986b7255a0ab202ac55d1bba0e8404f8de700aa009c0c782ad88aa378a02ac52b0bfa37246f38ddf06a60f64066821d1b7e01540768243046e35dc15682fb1b8115761b085268a8337ac1fa8de68a77090c11c8ddb1b820dbc33d82f1065a009c29bc9b31b91149e1ec8a0c8a1737746bb8deb03aa369a277c567241513ae25386aa898b12ac04f4497816615921a5c1010cc2009a18dc383077e4b4a0f1c15f05ae078c190810b04b619fc1a5869f0d421d5c18d4357800a488a158c78d238102f637880bc855300148b841b3892e0d5a0c7c563000a14da05ec0bd0a5e06cc15882a91a1e278c00685870f0a2d0c2ee880b140e08ec12291ff031e466426485cc897b14b41ce9410895f19943318bd688fb0164a068bcc88f7181c2a0847a88db0cc490f444d800a2c8a220c0050995022e0458093085110ae37880ab0821100e2688a1a80bb091402e41df800a1822068c00502a50176378842b00ba18e431f85690c5e1604110852b00fa15f411d91ff043a0b042ed880701a20f6420181df00c20b343fb8ce283bf466452981de880714ac03e80d10806278c405818f099246640efc1df140d10ae2da80d0881f101421043dd8c1617a21e3d171000a4eb21cac51104ea08d21c8c14503d90d6e1f988da8307232c4a7842f03050d5e67b865915710d5627789b0868b19ac3378970866714f429d8ffe863f149489f42ff86d2145c91b42df8946113a157c8ad1d790a0e169878a84db03749898005020909963288a1e84ab0d145ab424f84422662123c46d16bd08be29e8576834b00140f581a4843f2d8c623926c8227016436e864b022648ea0d3c00513bd067e00694090f0a1c220b5c16b120202cc2ae8a6a82fb001462f416b82d605e60028aec82d705ac4fd817915020b9451482eb14fe0e441978a4a82f30cd40b5c005035105563cd82de81f3349407c414f843e192425e40838106053c059925b06722f32041c14f0106001401f935902062bbc0cf93ad14c2031c53680b31a7226bc6a182831975020e0418005007e4d62041c03f000a4eb40a7819f01060bb4220815500fa230410d8f2282ab17cc4d782fe829f053c00284ad02aa190c536803f0856053c24a819f000a03b416480b3003e0b9c9ac816b10e634ba0b5c96d04ba4c9c10789f51a86207c6a4871b102505560a780050de212aa0a7ccc3007e10ac25080050243086c76e40fb9082382a07ccd831206387a07bc0210e99039e8618fe9100237ba030c00503d6053c4dc80ad0341016e9799276800b016c1758061000a0ac40be400580c2001402d814905d603e407d81eb001a039c2e8835681cf48340d3824b02d6039c07b869a81cf05ac2f982350a0a144492f80e714c1018600281eb00c24bd40598ccc80c3149c02d400580b607ac006819f03320d5403080050fc2))))) (q (q (q (ReplayFast.packedGroup 6 0xb44f1807d0a66450401f864501be0e5448e806e872b37dc6fc84551be90e2e00d8dfe86f7069c106435389621f7a1a4c5210a3a3e8a1a2ca99099e2a82153c101054d0d0e24c87f0855702f434d4235a57a17cc90f8234854738e473c812d1b0508fe00d822283f3165c28440ff8b921c3a040ce8521ca2a346fb406f810203fc037806a81ff03fc4f18fa480df3e7c03784631f3903fe11f80ff005a14740378f9d1b523a8c2e481f91f0604cc474945e83f303fc016823f1c8e36a43d681f8847f03fc03783ab00823e7403e8f9f047e3e948a0846308aa01ac7cd80df8bb6037a11fc5331f4907e610d8f5481ff006c7d2406f9b5201bc723801f07b210242028fa303f20e6c1d080ff005907e60378e4716363e9207fc5c91f323e5c41481f9047d01be037808183223e8a037c0811b52025c751806f1f2e0e6c07f406f812e02040168da90b921474751806e81ff00b42e4890a810302c47d2406f80562f3a016cfa1005a43bc0c890c327560fbc874402d9bf60d2403782231bf63fb402683451f42149401782030e4e1bf404084050556007c04190e3005a01aa040c8a51f4214940378dfb005e080c39187c921aa46a438f91891fda10dc217891304724082037cdfb069208e47d085251bf600bc10187230f921c9c37e871f06920d1481091891bf6086c83e80ff21aa2294040891323520a8c2178343219601bc1cd813321c503fe10d907d1bf61014155801f01fe438c099896d07ea43a21a4cfa1120e3a221a2d0c307e24eac7d04343882a105ca2990ca84cb21a413243119f4243bc74489071bf50c3666b81be85f703842f942db908a0b0627b879684db010c13642ad953e0b6450342a98caa11ba146c00516cd095628682170bf1070e6fc90e921a64324221901e8323340429886f1116e070c9c286f1116e02f412284c3032107661de9250838f19540e341c38de209140448191876606a44758a3b1c6e06420d6c0bd0445022605e8089035a091431a41bf8c6a06b60ec8027052e0a347b941a38de221ec11d82450fee3dd20abc1a3028a051c0ab89e3199e19420abc1a3028e051402181eb038606fc00682a90a66496c8b8818f127e1a4412a84ef061a0c440d6823908224efc2c8815706b206c212ac01b0fce496c299800d15c60eac3068399084a095415594670bd6132419b91991f3e37e487590e9151a3a1a154c1a3028e05142f141a385d6068c62f81a302fa010c27381a3094e1fca0d1c1a30552004c02182ad249e054c37782c1094a4cfc1fe842685831af435a861a855b0aa40218153034602c41a68a06855350a40d1924f22f24a3c28188a3267e212411141a383060bac30484a7001a053491782a9034602bc5c042a98dde506c30484a5089e48bc16082a9055a129c50382c58c5242d2154c6ed055a359426485b505510b0626393310bca21b2156c609094a129c0068231251e14cc2ee80130dde4cfc1fe8b5685531a6c3399430823f047c7e540e981d23f2a153c71900d509e6243899e849f0cc434a42418202067c01342339f9e394c1ff8faa84531a1c2f941d788da4a8a0e9c51d22f6167a06fc0df10e2486a0e3c2bf0959017e02f83aa835b1bc44f1418380860aa208ec39519e20a0207fc0b3003e0182077c3490ec61f645a240eb81d60fe41fb90b281d739f41fa8e7881d30d0c7d840d79f723f3c1f68e5281a7340c7c840c3852a0a1c77c40898a621bc4a304087a76e2f3c3dd842d0f89021604f802708b2429a02ec0f30315008e0c582971b75006e042805d0046102c00d83c101fe03ac2ab880303ad006e06180230162021402e800d003614ac07f821d01d6088412085db010e027c2a8851703a6035a011c0ff097a003407585570112030c0eb8ced0045030e07f8a48811303fc52480ff097a02c4042800d00360884295836901de144413b80230819021e49b80e9257a0472042c0eb00ba021407f897c810b03fc05880eb0442027c69b80b10442027c07f80eb097a1544316947b0459008e07f80eb016214ac12085db0fae154200dc08501d6006c01180ff044214ac984821d19da08a2042c0ff00ba006c0758015016250a49a18aff12ca102c04484128037088407580b1013e03fc06985510112021404380eb0036008c01080ff016214ac0619343074a031c2c9940915ce122a069c0b10442027c00d80230042005407f80eb0a56034c2a880c303062b9c3eb83c9046612320c1c66725c9034e00d8015016245cc1c5401b844203fc25e854700ba060c069852b003615d41c180eb01620d4c05581ac830703fc2958547003603ac1108023054e087428c811d8bba08a2069c2790112500a00dc0ff0036071c12780eb0aae060c98d871d0b96034c3018a41147210bc47b40ff8ae603fc4f1805d01d62f3420980b3020103fe2b982ad01fe087407582c1059a08742b982210a5631442fe811c858315a42b9862f044214ac16082cc81ff088405880fe855b15cc0758966850720841dd411d8b16088429587f918a2072494a811c836716fc212419fa3be03c4079898c81ff0ab4130809e81d70884058815301d606cc31c800d044202c42b4819f01fe0ee43578345269624fca0740ff833e03ac0d9822101621fcc2a5933f0d7a18e4002800d016214ac2df80ff0fce403a0cfc283036603ac0cf821d0ad2) (ReplayFast.packedGroup 6 0x21606e80bd035a09c46958153003a470410c939f23d2143411d85b5048a1d2c358846d0d8e24dc04242718de2005ca1080dd017a06b48e0822300362e7a100c809083e3b4a0d6c6f10359070610b83c4835b09c469580bd0b6606b410e87f918de07240e081d10df208043278246840334ac2d98200835b34ac2da824504e202f432881ad042e0f1413a8a4f10d22a7a138cd2b017a006c2ee866d0789091e213933e840b4c6c16e891e8403150c99f419b80de3e520c2c5d918d1035636e82430d31021e1b48388806b001401f80430826091c2f982f9131643b2003c00510362d0406d93bc8007064492d801f182a01d40018817000e395474f8d85055e38ec0278293134603c43794007a4b6064400f8c1500ea066c0018007228a006401a8d7d01aa35ca01ac8170cea00d472585c916ee021c58187be806b172433a891d2536074a003c817228a395c71e8ea11d7a361c74582970dc60812001c19b22e6005400c867500ea007c0c8925b000609c400380df1b3e36e414981850a420c144d182ef07c2092c3648e0f0b220f4a003c2710006066c68780750322496c0628447006a14843ed8c73000e080479742718006066c03a8c150322496c0168e231e9a3f4c88d80c5052e013c96840038336305400f925b07f2000c14989a30c6e241c920400387f2172449685c90a3a0fe4001819b003219d4299925b01be0a4c2d189a30f9a06143948d8b050a4c246c7419b982a496c231819b04e20fe414989a30afe241c70e81871b3909c60cd84630032038492d801f228a01d460a8191077203141388f4d22720d2483543b98336064492d8e1f1b3e0fdc259845d1c2d09c6062827120b6445c797834987ee0a3c476427192aa1054116419b88c60064070925b003e451403a8c150322205c1388e3d1d423af46c38e6d051e1b8c0cd42718322007c60a881724b6451403a834907ea0abc1388e9d010e360a1a4c191003e305440b84630032038433a807524b6131425d83491d6e0ee46c144c5a28a38d406a8e3a8977064400f8c15102e118c00c80e10cea11742598eab1cce35fc14783b987720812259c0030c59118e00f819124b6118c7298e291cae0fd4001845d0c5a393a231c44724b60fe40018463018a36d46c5845d0c5a36c2231c3f9182a118c7e685c91231118e1fc8003182a496c48c85c91dae11743168fbe888f064492d8ed91f9e0fdc22e80030c5a3f02149ca3f003107fe0ff84471f1a0a4c7cf4447852e0a5483d41ff9e4e3b540ff802686a720dc1fc83499cd238e41478e52861707a446f4213910a118a01dc4470a2a00ea0d7cee504263d02048c243017a221410d8243012206bc3438c0d02d2177413f89ff04722a2433486b904860d4c55d8f04835f19a411c830a812302f412192a7110a09240488c0d276a086c48a81af17990a9e4a582a6835f088443f85ab05da17b41a4409180b2020c04882ed09962f32048c0bd01221b32006c00d035d0dee006837a838f00340e3411d801a0472141c00d050512be00684ae85a7003416940f7801a03da17fc00d05fd044e0068112891b0034640448b801a1a0a243c00d0ad911be006864688db003442f4363801a0d8a235c00d1a89118e0068554834f00340d34459801a2e2a228c00d09650afe00682be888700342db4437801a3c8a216c00d113110a60068cd8884b00344074421801a1d6220bc00d129110360068cb8815f00340574409801a2a121fec00d15b10fbe0068b5687db003438443c9801a22e21acc00d06b10f160068862878300342be4177801a05da1ddc00d107d0ece0068834872b00344104393801a35421c5c00d07250d2600683ba835700340d54347801a1cb2151c00d0a3109c62e488b0840f4f8c262419b98d6081a0bcc26d22a504b61d08222818721bc06180d2803300642f980038c86000a00cc12d16f20062096c58d003e02c468785f3094e190c0968347125d0066299925b003e2c2c1bf817922e6006400a80751a1e09c4318863b09421b2c15186f5033504b62c691730032005400f853300ea343c92d8129025a091c1bf8b0b04e212843658769054705bc3c984ba84e314cc60c92cd04e104b615180eb07f23d240968e1e868f0d1c26d8002868f000c075838b24b60d1c1a483f905450e2e92d8153094e343a1a4c00324b603ac1a388b10b9225ea1a3c89b1e923f3c75c91390567031415942cb94ca0b2c51741af8a5e4c041c985a481bf36a41c5802d01be06bc0c88dfd047215fc6bc40df81be06be6f793ab07de37e206fc0df032237f206fcdc30af60d1c6ff802d0a4217242d087cd0e52037c9d981af008237c4035858300f90d1e1fa8df881030fc428f40358afe064401a80970a4237f406280df19363bcc63987270252001c866870701360e6c0bd8081025e0d1a06fc521123a23746bc407da4b60f644f180430a6600b403e93c52282191406f806f06920ecc04187e7121a0f041ca8df321a62474264867507710e5648887cd0e5224741ca43b3a78a01f429991410086278c32280df07660f0687590e508aa43721d9c9e300fa14cc8a080430c8a037c1d990d121a6115486743b3805a01f429991410086278c32280df278a01bc1e083950b920d241ef823907664074390874528bd0f066ed907507be08e480843b98b921c8c2ce87208767)) (q (ReplayFast.packedGroup 6 0x62403783b101be00bc68d89248313062418b802703420814917932e8387071c38e89a703860c8461441c380de0ec406f802d203e0f7c86940ab86ce0ddc11c840507b202ac4d38ac705821c7419281c281570d9c1bb80ab047210141ec8041081e3abc969879107fa02fc35e84c902e206d410c8395a332230a1aec0f305ae12641ae42c1934e1374563403187e200c416084de8727321c5e643859b6e17246dc437d95c20034167869d018a326a1b9c97902010dbe0e5848c86c325b44bf859b12f50b16219826d05890d661458618868f1d54050432d9c1a48ac3099204860f08dc76242ff883e3f5a15ac02505690bc647980de85ab13848c942d39cb60a3c71542ab87f226148f642a7a11a3e3c85b81d51cf50a161d48a9c838f0a140ec822d038204040dd81d90b6214cc0218583031e071c012863b06e50a160ec801b267e08b41d683ab2626040432a8c8b0b62036417f83990f0a044c105423d833a0aa20ecc285008600140ec81450e65076699f801b054e0eac11e82850a664c240ec8222854f051c1428043000a1cca142c01b267e34441d683a70446128c928423d87664cfa0c3c14d01a2172a046c08d10b103ae469819101d5020620b839280ab104492d4033880200ca006c00d046e0152006c00d1aee090c02a400d8556369c0068ddd032237ac6e0857b010237a42e486e88067061c0198b7480ab37b40068ddd032237ac11e8de11bce037c02a802706de369a02ac00d1bba0644040823d050a37ac02a8de90a3a37846f380df0cf608e46e082f10a6e0cb2142c41124b6156211ec0df1bce02040068ddd032237ac153802700860b4c2028d77055637a428e85c90e1a1f343948ded047a37241428da685a700346ee925b1bd90a9e1538de9055701546f642a781be379c0c4800d1bba06446f5867b0102172415384051aee1c343e6872909fa369a153c9a3147e2ada141c3c7052502060068ddd03221502006cded010237ac297805308a202bc0128de7001a116c2ed8de281030a0c68282391b8215ec040428386c2165428540819bda01540408de884e70094328424798be055c1be4217865e225a0f0c1e102ae317a109c02511c9029e0538a0681ab009436e86930776127a053c08b014e070401286dd0d26199c201898c814f009428d84a1092a070436e80a7036e0b52053c0250382093a045c33500b3009415580250dba12bc34b40258036084c0e086dd014e1a64905808b004a01641758272814f084c04580a701aa28b4928823e81ab1b7434580a70a9e0d6404581c10c66162406a8216814f084c04580a68427022c0e086dd0c62190c109868b15f6090c11f8471239e085e208822c8427190c0e085ed0dba1a6415381c10dba1a6433485ed088622140458643004a17ac10982170ba606fc614408b8bda0e5412386430bbe19a414182a701164a5a153ca93047d0a0e1ca82470e02070432186310506092c2ef86670cd217ac2f680590c3e08fc5498217273e0fbc0e583d5074e450455e4247872a1b7412386b90c1a13a4424823e848f0e540e085eb0bda1b74334920b048e00841538be105a50a9e1a3868b070a086c1094021802a00848b9842d251d091e0128609241619a43458395004a016436e82e70ba60c1c153402580b204040e081570bd617b417583c507a61a2c3348665055a04ac0128141028e124c12583050f820f640e5824687ab18144cf894509a22a62123c605048d0f4e02c810105d608fc0e087e70dba1a64070924f0d7d0f1602c81010767055c0f04273923e269c61482730e390c1e345805307662e1430b830709f21e7c5758aff16b24a14564426583d64f3a08cc3870751016e08c805a824f0014093400d801a0992141c5ed05050f060708996812b025420943b9817a092a0f7c76903dd01c635880708713264455a4117800a045a1bdc08322910d2619a837a8617165452340558442015207bc01701ed09d62828274816b020c05a4309800a120a182c00507a9068e0d18f7e85bb070420942d38d12220203bc3f900ed0b0e1ec82c2855f07041ed42ad8d7a121a038c6bd00e10a4e6798dec824b049463742758a2211ba138cb1b0d3508ee4778323125103968ff80e4838334ac2da80ae829b2a3c0a641a18a5223ea0a6c30b09b102be37880af140e299455083231a560f640c880bd048a338c16582d7047e259c16981c08177113c65f40af940e02bc1938a9d0b2a294c5328aa10db61a1405d8908815f34ac057823b14c902be05e800503d605340578245034108ee1388d2b12ce0b5c12280bd2102293c2d6823b15460c241e0883284e302f453282ad04ea2a9c191827084eb064405e82ad048a2f145528b9c84e3091484042658de24cfa0d6c147033a07b2042c4452331014e0d682650de2021405e824522a608ec2ab8595153a27cc4dd88eb04ea014a132c6f1048a09c411d8085035a02f4132827590f61fda138c0bd035a021453a426b9d263ea48818cf91fe106b643d8c1f07b206b411d86f1048a021405e87f70322091e50382cb19c506b66958085017a1e0c29786f10b5a10a445e8a0b03a217cc37880bd00362b8c1234085835a09c437882cd017a06b4042827f0a1a141c11d827b048a09c437891c10bc209ac0e4848f040d09c60d6808504fe09ec283850d017a47ec11d824504d5) (q (ReplayFast.packedGroup 6 0xd41ec838e806b0a9c01a8f8717ca3e12092c007043601fc09281b596f2190c0a4c6871db9049603f8d31017a01fc041824b000e0254092804304da063c9898655191603648ae8d4303f607bc44a841106ce164422c83d6824b01fc0418221024905067d2812d90023fba092c0bd024a344c7524125817a0be41d384131401038e11d890080ff001c08040718692040202bc6d7275643ca01acae1054e4eac36b9082800f00d40388007029208fc14982dc806b001c02b83a700ae129c003801b060a1bc40a48129012a038c1e3807f0d3600d2071c271065a0fcc15d407f80ae001c038801b0ae20c140a0814900fe0f1c198808f05862e7203dc9c713ae2d3c4e8407180ae2a6c003c00500ae124425386f10292007c13683190396001c12682350495001e002805701c60524136801f00860e843f38491094e1bc40a08237024a49fc0da80710d6601ec3498006824b086468c820b001a42ec73f890707f20c3a071c149025a015e0a480e328c20dd413681570632140c111814900ae1e0c25440e3838e08740e38149000a038c0e081250a6a09bc0fa829314a60772149c243007e0c5a0eec1c10922025419b81dd049621f406e8255023909be0a481c701c607040928005049e294c0ee80dd229205da0eec433012904960a480050fce124431880250f0a0864578803f02ed038e0a48147038e00143f38a9d0252038c2f9820b038212a410c89ab184a1d04360916f248a049417c926b011e0df2071c14903ba090c12280e3066212a4137886b0649038e0e381dd048a14d411b8243000a1f9c248814102920c9419b886b00e212a436f82f7000e1e0c4d580e322aa1b041c5924483bb00140a4824d01ba452424881c7038214d412581dd0db24f9412a811d238107760028149012a294c0ee4193806e234c0c941c7838e4c1c14991bd0bf205244d64293a60e05240a0807f01ba00141f58363038245242fc830122661b0420e82dd07d22a1a03fc07f25d9071e0a482230036052409480950526454c138824511662a7475893ab27ee328a0c9cae1001a064c0e387a92119064e0c9800c865b22cc14982bb1d0209c2192ce7f217642440ea8f92863300140a387fa83e71b9c0f94317878e093217fc0950be60a2485c42fd86523f520d2c0c5070905be0b781a4857f017448f412387062ccc13a8123071a0e9c1b3836905460afc2248b4085830b2424a84a305ca4a349cc4289883e3f52138c4f31f6109368a98094843f1cbc85d41d19f4641fc0dcc29500d506de0ae86ef09a905de16e8bcc82e70bfc85d4161837e02520aec34d0129015e02b821882b7056c14482951ef5056e77a82871da9023620d808c82a332fc19492328273130c04a41378d0e4c4205cc1c125c60efc93581b706da05cc18d9382814f0c4c02c8a3102a20c6204aca1d03721d9404a875d014d02565038095143e078405c40a78272263404a8a1f13f630a45038d39075e0efc50d821f09a228840b080a702ed02e64778095143e04e40cf894103721d7c39b87630f3a1c443b2898d13f607a419d885d10c230a450389bf0b7602e43d8811b1432306c086834308f604dc0b282d100ca018c97f815b02b906e609c898d13f6025450f8b6323e228841898058827334e40e081390166104209cc095143e23bc6148a071a7210bc1d783bf1436022c5108a050cb626fc2dd817d037212542508a19087612dc3d287a70f3a1cec44f81390da61ec20dcc095143e281c47789bf185234e41df8a1b0116288432d8a05075e27ec0f48177096e1e9c3d5873b0ece47cc21e8cf523b608944f782c9062611b45514177887210ec1af8a18827328644a08c1b08ed046e25f81d1246102564778d39140e30a404a83bf1d5e02fc08d836906ce05dc1f6411b838234e42608c28812b27ec6148a07037226fc1c18a1b012a263426881390946046c5cb9211065a49e209cc0b90c3e2504080819f12fa04e41b8930512b20c4c11282091e0902560f48d3904e202cc1268a3f012909364a093cd0ec21f3c30f897d19ce286c5108a050cb6134c2e49418837310bc69c8c29143628644fd81e90c3e09340dc85c1128210ec2188271131a13443ea87d1075e1e244df930523e60b2439c879d0f3211d41bc842308d21bba138ca1b03d60014059849713e2288450283190da106e621d86010f4a1e9c3ce873b08f2227c23a81b90da6095c4df4205a3f6487a0fac025093d07c614393ab148a414a0e3c19306ca3e145229082834308cc2008c0a83271dd43b787290f92064c2e290b7123a3e420c9c8bf202d0636062813303264ad438941899852247c16b871c82bf3d647b08b771ebd031e347861c8157001443a409784ae1ec46b1401f8082025c9478243003e0dd4110868c803f007c04b82430166031c1388a53047228ec0c44097818e010400f8405048608e41b3837701560e6c1d083d9012e103c75792d30f221af4442821b099205c41ca4097829a0b2400f8495012e269c38e81c717f20164118931b13424e6492487650ebe1a940d087150ea6057c18b82fd031a01bc1478c28838f269c56382c1064a06220e1c1f103ea3dba0c4c405018e0622055c01f04860e6c1d080aa831301bc06f802d203e434c1ef90ea81570d9c1bb8239080a0f6406380ab0cea2fe402c8885081e269c38e81c70386) (ReplayFast.packedGroup 6 0x19c91a80aa80cf45144f48c21061601343a1806d1cb21bec03c80a280cb07ac002867906920d5c37785f3061213540ae4063938e01ec04580b9183a275445d87630e2202544eb898301e204ec03183150646270c4ec81372819018e05c812913921d8c03180650116238c4ea8495116a50045fd406580c6019404580b9025202cc0e0806713b20cd451f940d043605240e64067811602e44ea89d7108e212c3a48c1d03ce025419d886702ce138c35485ff0ab607e438f891d044d019604580b90252275c3ec8749012a08344ec8af713a21e0c12c80f300cd018e04580b9025227544eb88e30fb21d2460e80950db60bb44e0800d041a180c15280c900ca018c4ec8a4d025e084414f40f193aa03c4471407b93aa238c03d80f18862272a03dc08b0172025460e89d511761d9438a810b012a01ec4e440b98116275c04a80f105b2275447189c9130633d43b087cf0862272c05c89d919a6274c03dc8e30116275421789cf063601ea05cc09501e2260c4e482d913aa238c67a87650e2a10bc4e780b90217058c4e940f1926a025404588e31392110403d408b939203c4123893501e22754471808b00b2025416b80f306ba33d43b187610e921f3c4ec89d1064601ac14c9325020209644e982171386046c12d89c081e3275425384a1012a24d41ae89d08117238c0458095065e270c0be89d50db60c4ca0e87630e921c440f4893505ae03cc1a183b513a22704250811a8117022c4e082e703c224d404a82d70481022e04589d906260a8407882eb09d6317c2538731032103c64c184dd13aa1b6ca0e87630e2207a449a80f105a2042c7bc818d0269022e37880250a3613ac045824f138224d44c1809503c6270a08dc2e71125020600281eb283500a6250811b07860e0c1d1827500520da404041b3812a2cb40038138835b27dc194811e834302541e691c102a10646156817d23f606c2090cb5d083e0ffc72c4111815a11fc99f841500a60254094809304860b2c08840ad815a024c1218176815b15c40564111801a500c3bc869c815b090c0888093015a014c10e84091a320034a01869d018a245a088c093234902b604983a502a61fcc19e851101260e0c0d983cb08a64af453040938a5a02b41ce83a1044215cc10e80930fe6054c04a812112a234641f785110811024e0568573043a024c121801b04420e841ce8095022225f4090c01b015a024c110821d046e1bc41ce800d024206447b293f70f963e420c8c9072175048602180930486006c11083c70575044604a87a30222048446780c51cfe051e04a8159126e107c21782a11c821b4c725410d82ae1b82049c221015a0e8400d8139049a037404987f32625024e29680ad073a043410e86f10496088400d8139049a051c049842b24bd051e06e8043091a040a086c22100360a4c09c40ad8036088466780ad02a604340a3812112cd051e66787a30129043608680ad199e08840a98035013d04962cd8aa0824304cc130410d8442333c0568095021a0446100809e821b333c0ae80ad097a20b40a989e6815b08840588ccf027208dc0e0809502e61e8c00f821d182202b420f810d1ec639647b880c523da1d54699410d9d860c1c0fb8e28815b0f6400f8f93118e40643128e7e806b15cc04a8a6505ae259a00ac0fb14ae1bcc3a1804f1ffd001e01a81c1002a040405684a3094e001c20982f9012a1254556930f0c0229ac0a685ae800f02b401a8101028e124496d81c1000e1f0493e82930a26106c0ec40ad806a04040a381c1002a001c5e6933f0826102c20d87c0806b070400a81bb179a00540e081bb000e00d417c8abb000a025424a80ed095a022c02bc96d14d6097416b820f021a2ab201ac007073e001400a803f0106101c1e383490526036452d85f2802b001c1cd94610a0601d40c8826d0086160c00f8095267e10441df8beb06320cfc08081ad281a0d146a14007800e040400a8335006a2de410d822102f6001c12282370486015c021826d047a1054090861f000202840568125227644641db8110824b0fdc1fa8ec082232f4c75d40ad815a0c7c03f81cf0e421d1438f87771d82337c88e84731cc102b69fb80ad1d82395472193b91c9502b606283470f2902866c48e251c4e14742bf85c907f204446d24057802a0cd401a8b79043608841228243092a03b402b80f9158236ea02bc8b30592015c447807110021b5c7ff4071846606846018fae80af0b2445980712756015c88840719ec63ec47ea81e51fad00d600a832f0332067419a8007048a090c0768071047e006c2f987850256193432a861f0c6208645678195008600d2038c01502f6001c121809500e2010c13682c5047a0a0c15d841507ee031405087030f1e10d203fc31f040501c600a824504860c94003819526b202541e382f4802b049404a80ad22a609b406e800700e202bc00a821d00fe065c11c83c7032a0c920eece7f173a0ffc85d41978496065c1158822802b049404a80ad22a6088c12a826d01ba001c057853503ba2b6c6de8015049507760928095015a454c13680af0a6a088c12a80dd038f0f3c12583c7002b004c00a811d043102b6092800701da006c2d881010caa322c10685f30f0a02bc30f8631047e08640568af104da0ae40ca8035801a500c01a40ad81da2b3c05681950086092c951800d198a)))) (q (q (ReplayFast.packedGroup 6 0x2d342649033227a003c75d40759c4e0274805406984f61dfc13e4061866e07ac26a4009807a00240a182e5246a052c0ed91c105d604a405e801501260c748a2807f0e461f2439386fd046e086c18f807501160244052830300d204a400a833700161e042e9806107b2107412f91a9205d029600a80930cea0cc400583d9168e168c2e49034812326a4713408b802a00f403a91c10252024c9f286b30d86174c1988069865e25d4264806880eb050c91a814b03b602f403a808d0821013671d89071e99012e048857f0149005e2a58410801300f400a82370436002417684b1095a0adc1cd8c251baa1fa42c78c7706620cbc36f81ed0562076c20e808a801302f400a8093063a451403f87270e0e187c00482e707022d34026817b065e09ec005827d002e0f6428391790736012c75f8b752069013605e84c91c4244f489d804d1d7502966c48c751cc5025e19b9331099102467138c75201501363d6900680970ccc63c403d802a00f41368138807b025400a824504da024c3d18173083e39fc54690b8803b4c2402c9384802b00f405e821b0442007400a80dd06f6012c8e0873104ce4f5c0ea80488097005401e80dd06f6088410d80bd05ce0b9408082290092197c9d5404581be05040164015803a01148e08015012a185c14b879e808b005404a801d009600f4110821b056e0b9c8a692bd0be61a1c0f68175012e0a5c02693ab07b2011411c80911aaa15440d78464808b02f400a804507722c9c95182af02321ff2025c32915bd01268888e0b10023fda00ec03d0442086c04a80bd002a001c0258b79009247041e08239003a0a5c02693ab07b205541f24049802a00f40258b790d0e190c95e8007007602f41108ae10436025415082b705ca07b405284ad040605d438f872b012e0a5c02493ab07b2024402283b925460abc56987fc812f025403580f501e624ba026cee31e5220046ca404980923ca2025c007017a0884570821b012a0ca406f806b1fde013407986f280933b8c63a8d94807b01240318015015600f43988015034e0834057801b15c202ac06e823f079e2dcc10187210e8a1c943ad87270ee61bf4125822502560bbc104800701da02540bd8259042a0af405c819504520034153861f0ca613c463c85cb0d9e16ec04b85390e721cdc57e87490ebe0a641a7832b0cee39f4548908e807b005405580dd0092069c10680af012a06cc071803d04d21c9c053821d032e012c11c829103b9029e00a80dd0092069c10680af044614d412a81c6811f125405881b2809302dc00a80490e62023c05b80490e6203741119379000e09fc32883a90fce221a024c0b7002a012400d808f843a0254071803d000e014c45981b304061c9c0258291001a3f9c5ce874307b204a467d80ea80971bf406f8fef10ca4202024c08f044602dc10482a101ba018c080914902520534003805315c204ac177809501da0d0400a825916e6092c10182250e4a1d6c0788291001a1bcc024804b04a21cf439b81650ebe029c2f989a10cea0cac0c0817f1cf103c65708b7304061c843a287250ea2037c01686f3039a012412887390e6e1d243af82990c46517c8ed82e2811f02dc06e80150382025407193ab07b20f1c8a4808f0649038e4da90c6816f0054055c0950156009c14b907108ce07fa01cc5c903a50076320806a802b007401c85f90a1a48d48e092ed0e62001c04a8053002a088457080dd02d20b24076831304b2018c19781010fce04a409f9207016e0eb41cb828505321d1c39b82570e8603ea01cc01505ce0b9400e800702020cbc1148038802b005410e801d105e006c0038a60802b007400383ad002a0bec00e8007012a014c12180151a3a0c9201cc7e914c1005600e800700a600e400d821d0ae615bc45980e30bf24bb48e08511078e004c1978101025210849ae801481df404c847800f1ce1038e2b9821d18de0fac01a8206807300740038243075a05da00ec0f101c217cc077821b01e208dc11080e30bba0384668861f05ce18f44ce8bb323820f44665801d05de0eb441382851542045c1218038822f1a8c9d5403980762b84101871f230e042c1358039130e40948138dc5019e40aa077c0f101c6006c1d680e302a6259c1c980ee81c703c40708b7901c5042e74b8d7b10023972071c24301c603c4668810a81c7090c07880e1023616e466880b100762b8410187210e8a1c8c3e48095022e038c278855f0c3e13dc0ac82f90b42423a08dc0f119a202c454e809501c6045e24d82a681df03bc0068e0302623652078c24301e202f408580f11c160884888880104363fda085c2f9275503c604a841f038205cc84881d51cfd03be8f193dc81c717248478f2b1d320acc70440c98c5a00941a840399e56443c7fa803907c502e609587fd0e6102ae14881b88147127443b408b934e1c7498d891f233e2b1a03dccbd0b362f02033c06b051e3f6a032c3ab0aa20e0c401406180ca05ac49381eb000a19e447b81eb000a19e42208067147e125c19a891700c205bc24a8923099a068409b892080cf23c40718e91022e1254077406582d607a40328067066a0184160915680cf07ac002806702da34d2033c0630b761b6c03282c9087e1d7c39b87b1260a08940f580050cf2019c36280b308620f9a033c0650be6025411081eb000a19e40bd86f10486) (ReplayFast.packedGroup 6 0x28a008c00f00020254004801102c2001c029801501be0a440064015802a00248a981610aae088c290802f123a1c7c39387210eee1bf43a28109003a0a2c14390730b8e0ef4956401d805e155c111891d0e3e1ddc39386fd0a421c843a281090ee600248a98161003a0a4482291ef209d0076004903b20720ef422b92ad20790046008800700a60004290800f012a00241218b7306d61c9c3b9801d001a0a1c6e68b7d06c9007604a8001001e0044003805304862dcc1b587230f921c9c3b98707046e148400e828711a62dcc3d4869d202603bc065908e803b0004007855704460044003805304862dcc1b587210e8a007430f8273076e13c4375800913b62a8482d90530b364eaa00ec001001e155c1118011000e090c5b9836b0e4e1dcc2908009003a0eb404a800700a6002447089db02520be40f8404980120aec10f81d504e1004604a80010022003c121804880230044004800d052a363a024c03b06d61c9c3b98095002200ec2908009003a0a540ad8cb31de1007681c88d306c9003e00080950012024c007801d007300b4148828b207d007604a80090126000400780a3007214cc02180070002024c00e82228073002439790b8801f00040498223001e002404a91530a66058402180070126012402c80388093002404a91530a6605842f9820b257a0d2408087e70792086200ac009013e0a441439048801f000404a8009001e00346798287052a03246e78d8f000e374422a8dd2801f003c02180070002024c111809504860054299801d803a09cc01cc1570c1a098c645865503562bc410c401d801217cc954868f0692185427640158012022415d8a8d043d0046143828f004d003e004809501120004061891d0e421d14007861f19bd003e0048095069a0224061891d0e421d1401785f30cea00e2000c21b0442025400480010022012400a80df001e0a2c05a8c871b99005604a8009002a12e401680b505160f649d59056802b005405a83d910024eac00e4015802a0252024c24300210116735905703aa41aa00ec0950012039c1458fdc8023000410d8221017a004407c93ab1c0e02f407c93ab021615fc70440118442086c0008011017a223c9d5810b120e443a008c221043600040088007017a0074400804508c2397c0ea9004808b088405e80010436200408589071fe9007605e83fb003a4eac881401da75620047f84011817a02540048011008a00740ea804a803b0024083401196e602f457080950012080c39387730022200458982d32756512c1a9401180123ddc44793aa8003000410d82210012004400f8049003a020c11c807d06e6492442d40498486004600082210436004400e8533017a002402481010b6219543dc92a2809302f400482eb028a001495492bd0ff612442ec81cb0ed9007604a800916aa003c00ac8010012005414b810e802b00240334011800214cc05e80090022496c0218185002a4c4c08085b101b2067425a81ab003a1ae465b401d95ea0aa200ac0110086000492d80bd05d6051400285f309ce1f9c248868f01822bd433840118436088405e809500120054008801d008a0124a03804b9ae20a3c6ba40498a421d3a022c009188100760048c3d1b19005610d8221017a025400a8009009a0a3c735890720d5005605e8095001220041698a8d0d4d0046004813c801f002406f82970516363a000c095002a086c1108009001e025405e8221000200440038b73043601fc3938773003a01249d58461017a223c07c8801200d007605e831f1c363ad4883801d07fe31244009000803b386c3d491068003025400a821b04420024000800f8486003c1784001812a005405e8221043600240008311025a0bc200ac00906b10006110821b002a010c0048237003a012c030807502f6005402187ff031e001c05e822d179a0d7c1d58387008a2e641738001098e049c03f80a1011a1c9c0f787071d76031447a809a808b00540c780070116011489a4075802a0f640ce817b0086063c00380bd063e104403a808b02060cfc577808d07564f8a045c065107901d670d81cf1d6901863ff8007044203f40d880d90d762e6465b404b800e02f419a82b5247630e421b82ec803b088411b804b0662002466282ef002a001405e801d05d2388475d9033127644f200ec221002a00140a282eb000e010c05e84110ff6041400e808d01ed012e1758015000a0cdc0a28129031e001c05e831f2476481c3fd81cb0a7e00746b28e2122623aec64d83550132215200ec015028a00143fd8007012a00140a680bd063e002446b82c9082202341d58a9f27ce299470d91150dae4e8a00ac0950023239c004c04b002a007400a80090082012c00883c702710046025801500120104049821b078e0042025c243001300242ee803d00290076299801c807b214c01292a88013002400a8093007a086c1368010808b02f475a8061226d004604a83290089003e096802c801300541368009007a086c00a8093017a451403f871f0e4e1cac37e800f0542012c0084061a0061eb470d400f807a02f400a8093228a01fc39087450e4e1bf4007800904360bb430f801107c613c42e4900a8023062c89a8e2500224022007c015030600f405e80150126451403f87230f921c9c37e800924f20b9409482370436003c03080a500e9003e1778331065e)) (q (ReplayFast.packedGroup 6 0x2544cf80f51db2172476b400b8bea01642fb40038006004c00b821b036a000404a80130016005c00f8007003a128405d8acb184227a401882f2803b000400f8007090232fa00bc00b002602540018441094e02cc121802f16f24af4343816f282a472c1168115017e11aa005c001012a004c003801700162ed410d802308260052005c001002e025400980070006086c005849716f200a4173801d2382135a014cb79000e12b409182be8017004c0018a3f16f2000404a8003002628fc10d803307120b9c00e800b065e01bc0268323005229f2019c001002e0bb4150801304360e6c11684151ec61b4c7db4029800217247eb401d800e0f3411b803e802f004c0039145002e086c01240178026129c0018441147e2de40038001051a0dfc2a684d68027000c00980b30006004c04183ad048602541248239079a35540d6401380260eb200ac0f312d9004e001801306d20d9c226821b008a044c1d58015031e4eb4645810315de005c3c2863d0bee0e6427684190821005e0c7836902062bbc645865506ce2e641ee8411162e103451940158756004c0018095089a086c022811306ce005431e85f7002e13b200ac049002a00745e08029057d0076000804b070a00e446740138006007410d83ab0026010c0c7925b191601145cc8001056a10940f78fcd1b6a3d747e787ad1ca5004e0228abb000206a415a803322e61e1413185330c7a18cc0098399054606141708793083207bc06b8cbb1f8900ce15a8001162a1ebc65d807b1db1007622680038006007410d80330002001c00f803b033e3b0c76c8ed701fe3b32019c003003a007c003821b048600cc5bc82e50002025401d82390782039425c8b5310b600047d180ff1ea900ce04a801d000600be1218007003e0f3416f81508007086c00e800700064514012cae1005d008e0008ae1228a362c7618ed91dae38a476685611485000e0008095003a001c8a2802504360e6c037800304622c1417e80230066172402080f31d861eb4714404180024fdc0368cfd0dfe1f0c0af403380023f5a001c001003a0254003802500de0e6c10d83cd0972190c2998b79007a12140018edd0bb20da40a1814b0772188401985c9105500ce4c7817106de487a012c02515c200740039145043600be03e807e804b000411b801d000e086c1cd8025033e362c76c8e2900ce3b12012c01d004a08c416f80070002135a012c095003a086c0178041046e001c8a280330002396417989e918da009452186750ed60cdc8c384fe80830004172801d094e128c0178095000e451411b80410cea0094063868b0b862974225921c8083000400385b9066e39644f48c6d05de01c40128b7b0e6900be0008095003a001c10d802f0066396456589e918421eb406288191d8500ce3218d0b181100be000801d094e04a41cd8095000e451410d823700aa00bc01f85330d1e205420a80331b72368c6b98da507f214f403a8576807f00040038b051cb227a46108c6d00c20aaa017c001000e16e419b8e5913d2308463682ef1275007600e802f007e0f1c017823904860104924833900ef000442d806e80830074017823904860ce43f38040805f0ce400e8043078e00bc00e8095020205140ab80770d3612443fd92bd0396075a03bc00100de23542f98e59018a256a017c02f0671015600080891fa500be00e8043072227b40178055011a139a017c01d13da063c0218391020a139c06d853f0002220c04684111aca00bc72c8fcd1f9e3ee40158076810b063c04b401d803a0ce2012c00105e627a403887e318d90076042801d013208e4121809b012a009498580651551026e000806f0a6646648ff85f68133026c00e8085043602640008a3100dd026e00e8085043608dc064809701330094022409780020cdc04b82ef1b6a3f3c729893b1ed50076000801d00de1a6c518401d810a086c1218237003901260008e58803b000472c80490002005472c801d0132389c6d183851b4a0fe411740498092233a04cc00117623f1a042c001010a14cc9008609013201bc0f99309243e216a04cc001010a032429992010c12090c11b853f01321a2c34789ed257a06ac170854b082235947e28001120900ce00093f700da1bdc37d87770e0a31fc7da8fb31d9e3da40198e4a8133477419b4085a29a025404283cd238206b2042c001048608dc042800111062b2c4f48c211cb231b42e482aa810b470408f404180020104042806e80fb00045708bb500f902462e4802c81172a742e4804c8113000472a8db71ebe07dc7b640318b9200c203ec07d0112000472a8db706b63d7a03fc00100fd02262e482da80ff395c6dc8f6106b63eba03ec0011b563d5c7d687ad1c910186000914507360e1403a8e571db2070c7b781a31f6a012c03040758002172472a80011b6e3db4033d3f70f95018606686ac80a7000472c8dbb1ec61eb47eb404d80023f52025c00103490126062802e808b0004022401d800200740978e28808b01947ad8fc71f9236cc3d68e508073000400e8f5b1f8e1eb47e4401d80022ec4097801d1db100be0008dba803b1eb4761401580023f2a008c9e90b922b2a007c40d078609da004c125153900060008095001200440079153003600e2007c0950002004400a800700a6003c00482430092006c153828700890056004834d0036) (q (ReplayFast.packedGroup 6 0x5200bc001064e09e40354009838200140018243046e00240de800d009a011403c80170033024c00d8057116601ca00bc1c1005d00460e082f9059a015c02a85d500b9002604a80050006000400484ab0f0600442ee803c8023001c0114009848600040bb4005800a025400180010012001c2528011034e01640b08327089e00e2008c0050382000c1098003012a0024003800100220cbc0f58081036e08fc3c289dc8023267c52980f5003100260008a9d00c616ec0028095038204a40ef860901da004402c8aa1064e037c010801d001216646078ca317921ec4023804f007e1ce40198c9d26f21d242a9860f091201a2008c003000a0004008811104e5004618980050c1203b4001818723f6077c1568063012a00040d88259001e04442bc400f953a16ec11f805304121d1c3a487370ec61ec48ed88fc800b0014000821d003646f400180950022001c0078a27165a31bc9f3400f80220004002800700060442002c001153a018c2dd80030446082404a8011000e47ec00280ed002e003c193850f0c0a483c12c822504a61ce43a48d1d006d005e0088001012a001c0018a9f00da278c11b82430446070409485f30cea03844ed8d1d032500460008003012a34740138265002d003e016804b004a188c54f4003817a088400140018082004400780010de2006c021824d043a037401d8239032e36f201dc0950082000400785730de2004400d80430076251c12680dd0ae215ac12586550239010e000801b0022003c09c4041801e0044000808f23f6010400d824d01ba15c410e804300b64b142044043801e0934000808f012647045304041829e04e2008c0010036003c008803b000215cc4be401180020044003800f0ae602b2018c8b3001a015c026835b00810046000801b012a0004007857301261bc445981730f4608dc121821d002204845ae8031119a01bc1cf80c5028d00c6094815319460e7c0304011801a012402b80450a920132007c22100030004378800f00b2000c00882230062001c32886550f0a322c10c861115e2010c1d6401f80aa012428e801e80631bc4000805f0061005600a8160807301ac00e845f0071017e007800302c2128422781390bba00f402f4031812a1bc40078003027205842ee82230002016400882ad00ce00c403289531546214c1d4925309ea1ff49bc403181be00b400e803103a101964958323064224ca008c0010766000425386f10006054a000c0010de200444be40018de2000c0088001041a003c03886f1000600440324071892a17cc0d9406580ca027a000c6f10022000c4be834b00020b3a037c00101d101b600081c480d300045084067800217ea030c00127ed017e000921c80bb00047c3405780023e1202ac0011f1d014e000829c809b0004722404b80023e0a024c0011f2101160008f64808300047a9403f80023d5201dc0011f2500e60008f9a806f000414d403380023e5a012c0011f3900860008fa2803b00040cd401980023b52009c00101be04cc7ce40118006003c00981a7092a088c04a8007002206cc377922f037e00ec2dc92bd0416177433a888d042a006411c920f050230341ec885b000207440cd87e31ecd006604a8007037e1b143fa801583fa1ff41864013875a003c00180d102a6010c00985f3078e081403b401382f20252008c007092a02540d9930b037d003e008800301aa000c0088243046e003c017897d0002001c04a86ef005e004c5da8413129a4c3a009c39b12a2346421386c324fe4c2c1c0400f8022000c11b824304e600cc0018011069208dc12183ad0002088c0a982730086063c00981c507561394163930f06ce0f1c007848a8027038434786150ce100460008095048608dc0088013092a129c2508019176a0b7400a80568033001c25084a700060e6c0178189003a006401e8087166609dc0de4013875a000c008865115c608dc04a810d0192088c1d5805f09ca0b1c30880130086040492d80a915e1004e00086110a6604342fd93850042034c567836906c1004611b8243012a000c0128011006e25f40094037800e16e417f87a302e600c45ae40118002001c00185f302ba00bc144801105be135a012c3ad046e090c0018025006725f4017c001001a3e3c7c88f651c8a349c28e82aa804b08dc121800302a60344042401f800200347c7809f1f0e033c7c44011800e05cc1cd80110b92056200ec00102ba113c26b4013800200347c78f9100623e12008c0011f1e28d467740038002000c04a801f000e004400e8013004a11f43218aa100ba3e941918956804b007c00e80030961007e0018013003e11f45508011012a00bc5e680b3043600dc012402f800201bc014c32314c9007e0008003153a00749a18ab08023000c00f801d012a00440038643004701744b340118006004c00f801d012a090c1978a67000211f4008865519160664021818f13c62d045cc8aef098e008a008c00108fa2a7458580110c6614cc064848f030a313c011401180220b9c0344023a7c60d147e2401f803a086c176801300060cbc2588001153a0b544f38ab0803b0bac00980050006007424b8bcc803b00042f9808b1fad004e00180950026267c00e832114c900760008a9d01223e8a009c0030486299c00180130486278c10d823700a6015200bc0f5133d004e0008003153a) (ReplayFast.packedGroup 3 0xa000c000800711c21402003c00500060004003800900b22a8400580290129002e025801312cd002600380050382000c0008243046e00241668967001a01340228067005601e400c861f044619449bc89e30021002612180050382000c00480930036087401a80308013001c0018001000a018c189809512ce019c07682ad0c3e172c0e0822304e61944007825913b601443c181c901b24ab40d8801f032a040a003c0050006125404a80070012023c0d981610446177400a8bef0015005624a81b3000e05842ee803d0c6201640e0800115e6005c27a8cc3092a06cc003824b04c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34360 : (runProg 6 (evenMask 217) (s34360,get4 s34360 0) p34360).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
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
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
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
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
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
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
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
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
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
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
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
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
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
  intro h36 h40 h42 h48 h58 h68 h82 h84 h86 h88 h90 h104 h106 h110 h112
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34360 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3974 u72 72),Z7390,(R u1 Z3 1)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R Z5542 u36 36) u90 90),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1944,Z6258,Z1944,Z1944⟩,⟨(R u63 Z3024 63),(R Z6842 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4498 u48 48) u112 112),(R Z7642 u58 58),(R u1 Z213 1)⟩,⟨(R Z1286 u90 90),(R (R (R Z5749 u48 48) u96 96) u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2219,(R Z6480 u110 110),Z2219,Z2219⟩,⟨(R Z3200 u58 58),Z6982,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R (R (R Z4855 u48 48) u72 72) u96 96) u112 112),(R Z7759 u110 110),(R (R Z508 u90 90) u106 106)⟩,⟨Z1479,(R Z5986 u68 68),Z1479,Z1479⟩,⟨(R u49 Z2524 49),Z6608,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3372,Z7109,Z3372,Z3372⟩⟩,⟨⟨Z681,(R Z5054 u120 120),Z681,Z681⟩,⟨(R Z1789 u36 36),Z6123,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2727 113),(R Z6726 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3651,(R (R Z7226 u58 58) u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4086,Z7441,(R u65 Z28 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R (R Z5583 u48 48) u90 90) u112 112),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2024 u104 104),(R Z6292 u58 58),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3079,(R (R (R Z6880 u58 58) u68 68) u110 110),Z3079,Z3079⟩⟩,⟨⟨(R Z271 u22 22),Z4614,Z7673,(R Z271 u22 22)⟩,⟨Z1341,(R (R (R Z5785 u36 36) u48 48) u112 112),Z1341,Z1341⟩,⟨Z2276,(R Z6519 u110 110),Z2276,Z2276⟩,⟨(R u63 Z3233 63),Z7007,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4890 u48 48) u72 72) u112 112),(R Z7813 u110 110),(R u79 Z555 79)⟩,⟨Z1512,(R Z6022 u68 68),Z1512,Z1512⟩,⟨(R u49 Z2545 49),Z6656,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3489,Z7129,Z3489,Z3489⟩⟩,⟨⟨Z718,(R Z5156 u36 36),Z718,Z718⟩,⟨Z1858,Z6158,Z1858,Z1858⟩,⟨(R Z2776 u22 22),(R (R Z6747 u58 58) u68 68),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3729,(R Z7245 u82 82),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4178 u120 120),Z7576,(R u65 Z68 65)⟩,⟨(R u86 Z1112 86),(R (R (R Z5647 u48 48) u112 112) u120 120),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u42 Z2090 42),Z6408,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨Z3112,(R Z6901 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4722 u120 120),(R Z7693 u110 110),(R (R Z349 u72 72) u87 87)⟩,⟨Z1389,Z5831,Z1389,Z1389⟩,⟨Z2339,Z6550,Z2339,Z2339⟩,⟨(R u127 Z3256 127),(R Z7036 u58 58),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z595,(R (R (R Z4975 u48 48) u90 90) u112 112),Z595,Z595⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6056,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),Z6680,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3553,Z7164,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5439 u48 48) u87 87) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1900,(R Z6191 u82 82),Z1900,Z1900⟩,⟨(R u127 Z2849 127),(R Z6781 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3799,(R Z7281 u82 82),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R (R Z4407 u48 48) u90 90) u112 112),(R Z7622 u58 58),(R Z139 u68 68)⟩,⟨Z1241,(R (R Z5704 u48 48) u112 112),Z1241,Z1241⟩,⟨(R u42 Z2147 42),Z6444,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u63 Z3140 63),Z6929,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4767 u72 72),(R Z7723 u110 110),(R u65 Z446 65)⟩,⟨(R Z1418 u20 20),Z5915,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R Z2372 u48 48),Z6572,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3317,Z7057,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z622 15),(R Z5010 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1712,Z6090,Z1712,Z1712⟩,⟨(R (R Z2671 u20 20) u36 36),Z6703,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3615,(R Z7186 u82 82),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z760 15),(R Z5512 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z1928 40),(R Z6224 u82 82),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u113 Z2953 113),(R Z6821 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3866,(R Z7331 u58 58),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4002 u72 72),(R Z7396 u58 58),(R u1 Z9 1)⟩,⟨Z917,(R (R Z5550 u36 36) u90 90),Z917,Z917⟩,⟨Z1969,Z6270,Z1969,Z1969⟩,⟨(R u63 Z3037 63),(R Z6846 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4514 u36 36) u96 96),Z7647,(R u65 Z227 65)⟩,⟨Z1291,(R (R Z5758 u36 36) u120 120),Z1291,Z1291⟩,⟨Z2230,Z6488,Z2230,Z2230⟩,⟨Z3208,Z6989,Z3208,Z3208⟩⟩,⟨⟨Z512,(R (R (R (R Z4864 u36 36) u48 48) u72 72) u112 112),(R Z7763 u110 110),Z512⟩,⟨Z1494,(R Z5994 u68 68),Z1494,Z1494⟩,⟨(R u113 Z2529 113),(R Z6615 u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3380,(R Z7114 u110 110),Z3380,Z3380⟩⟩,⟨⟨Z690,(R (R Z5105 u36 36) u90 90),Z690,Z690⟩,⟨Z1799,Z6130,Z1799,Z1799⟩,⟨(R u113 Z2738 113),(R (R Z6730 u58 58) u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3668,(R Z7232 u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4106 u48 48) u112 112),(R Z7449 u110 110),Z35⟩,⟨Z1038,(R (R (R Z5604 u48 48) u96 96) u112 112),Z1038,Z1038⟩,⟨Z2029,Z6314,Z2029,Z2029⟩,⟨(R Z3094 u58 58),(R Z6884 u82 82),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨Z282,(R (R Z4680 u48 48) u112 112),(R Z7678 u110 110),Z282⟩,⟨Z1355,(R (R Z5792 u48 48) u112 112),Z1355,Z1355⟩,⟨(R (R Z2289 u106 106) u112 112),Z6524,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u63 Z3241 63),(R Z7015 u58 58),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z565,(R (R (R Z4900 u48 48) u72 72) u112 112),(R (R Z7839 u58 58) u110 110),Z565⟩,⟨(R Z1521 u22 22),(R (R Z6028 u58 58) u68 68),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2568 113),Z6662,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3496,Z7134,Z3496,Z3496⟩⟩,⟨⟨(R Z722 u110 110),(R Z5169 u120 120),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R Z1868 u68 68),Z6163,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2787,(R (R Z6753 u68 68) u82 82),Z2787,Z2787⟩,⟨Z3739,(R Z7252 u82 82),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4354 u48 48) u87 87) u112 112),Z7583,(R u1 Z89 1)⟩,⟨(R u86 Z1122 86),(R (R Z5653 u36 36) u96 96),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2125,Z6416,Z2125,Z2125⟩,⟨Z3117,(R Z6907 u82 82),Z3117,Z3117⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4737 u72 72) u90 90),(R Z7701 u110 110),(R Z374 u24 24)⟩,⟨Z1394,(R (R Z5853 u48 48) u112 112),Z1394,Z1394⟩,⟨(R Z2345 u110 110),(R Z6555 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3260 127),(R Z7041 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z607,(R Z4981 u36 36),Z607,Z607⟩,⟨(R Z1628 u24 24),Z6066,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2624 113),(R Z6686 u58 58),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3566,(R Z7168 u110 110),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R (R Z5469 u36 36) u48 48) u87 87) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1907,(R Z6200 u82 82),Z1907,Z1907⟩,⟨(R u40 Z2871 40),(R Z6806 u68 68),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3813,(R Z7285 u82 82),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4422,(R (R Z7629 u58 58) u110 110),(R Z163 u36 36)⟩,⟨Z1248,(R (R Z5716 u36 36) u96 96),Z1248,Z1248⟩,⟨(R (R u42 Z2159 42) u58 58),Z6451,(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨(R u127 Z3154 127),(R Z6967 u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4815 u72 72) u90 90) u96 96),(R Z7727 u110 110),(R u65 Z452 65)⟩,⟨Z1430,(R Z5954 u68 68),Z1430,Z1430⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6584,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3321,(R Z7067 u58 58),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z645 79),(R Z5019 u36 36),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1751,Z6096,Z1751,Z1751⟩,⟨(R u84 Z2682 84),(R Z6707 u58 58),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3620,(R Z7193 u82 82),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z766 15),(R Z5520 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1932,(R (R Z6230 u58 58) u82 82),Z1932,Z1932⟩,⟨Z2961,(R Z6826 u68 68),Z2961,Z2961⟩,⟨Z3875,Z7343,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4030 u72 72),Z7423,(R u1 Z18 1)⟩,⟨(R Z940 u20 20),(R Z5558 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6278 u110 110),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u127 Z3051 127),(R (R Z6862 u58 58) u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4546 u96 96),(R Z7651 u58 58),(R u65 Z238 65)⟩,⟨Z1299,(R (R (R Z5764 u36 36) u48 48) u112 112),Z1299,Z1299⟩,⟨Z2240,Z6494,Z2240,Z2240⟩,⟨Z3221,Z6995,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z529 15),(R Z4868 u72 72),(R Z7767 u58 58),(R u15 Z529 15)⟩,⟨Z1499,(R Z6006 u68 68),Z1499,Z1499⟩,⟨(R u113 Z2534 113),Z6620,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3434,Z7118,Z3434,Z3434⟩⟩,⟨⟨Z695,(R Z5128 u36 36),Z695,Z695⟩,⟨Z1812,Z6138,Z1812,Z1812⟩,⟨(R u113 Z2745 113),(R Z6736 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3691,(R Z7236 u82 82),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4134 u90 90),(R Z7482 u58 58),(R u1 Z39 1)⟩,⟨(R u86 Z1058 86),(R Z5615 u36 36),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u40 Z2046 40),(R Z6336 u110 110),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3100,Z6890,Z3100,Z3100⟩⟩,⟨⟨(R u86 Z292 86),(R (R Z4694 u48 48) u112 112),(R Z7682 u110 110),(R u86 Z292 86)⟩,⟨Z1364,(R (R (R Z5811 u48 48) u112 112) u120 120),Z1364,Z1364⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z6531 u58 58),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R u127 Z3248 127),Z7028,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z581,(R Z4918 u120 120),(R (R Z7845 u58 58) u110 110),Z581⟩,⟨(R u86 Z1535 86),(R Z6034 u82 82),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2573 113),Z6668,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3506,(R Z7144 u58 58),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5188 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1874,(R Z6168 u58 58),Z1874,Z1874⟩,⟨(R u86 Z2797 86),(R (R Z6758 u68 68) u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3763,(R (R Z7256 u58 58) u82 82),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4374 u90 90),(R Z7587 u58 58),(R u1 Z100 1)⟩,⟨(R Z1150 u24 24),Z5674,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2134 u106 106),Z6430,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3121,(R Z6912 u82 82),Z3121,Z3121⟩⟩,⟨⟨(R u1 Z420 1),(R Z4749 u72 72),Z7707,(R u1 Z420 1)⟩,⟨Z1400,(R (R Z5859 u48 48) u112 112),Z1400,Z1400⟩,⟨(R u42 Z2355 42),Z6560,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3265 63),(R Z7047 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z614,Z4989,Z614,Z614⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6078,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6692 u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3585,(R Z7172 u58 58),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5495 u48 48) u87 87) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1919,(R Z6210 u82 82),Z1919,Z1919⟩,⟨(R u49 Z2927 49),(R Z6813 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3830,(R (R (R Z7289 u58 58) u82 82) u110 110),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4450,Z7633,(R (R Z167 u20 20) u36 36)⟩,⟨Z1261,(R Z5724 u96 96),Z1261,Z1261⟩,⟨Z2203,Z6458,Z2203,Z2203⟩,⟨(R u127 Z3165 127),Z6972,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4825 u72 72) u90 90),(R Z7731 u58 58),(R u42 Z472 42)⟩,⟨Z1452,(R (R Z5962 u68 68) u82 82),Z1452,Z1452⟩,⟨(R u49 Z2509 49),Z6592,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3326,Z7097,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5032 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1760 u106 106),(R Z6102 u82 82),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u84 Z2689 84),(R Z6713 u68 68),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3637,(R (R Z7201 u58 58) u82 82),Z3637,Z3637⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5529 u90 90) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z1936 40),Z6242,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R Z3013 u90 90),(R Z6830 u68 68),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3882,Z7357,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4042 u72 72),(R Z7433 u58 58),(R u65 Z22 65)⟩,⟨(R Z969 u87 87),(R (R (R Z5573 u48 48) u90 90) u112 112),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2015,Z6286,Z2015,Z2015⟩,⟨(R u127 Z3062 127),(R (R Z6873 u58 58) u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z262,(R (R (R Z4574 u36 36) u48 48) u112 112),Z7662,Z262⟩,⟨(R Z1311 u58 58),(R (R (R Z5779 u36 36) u48 48) u112 112),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u42 Z2246 42),Z6510,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R Z3227 u110 110),Z6999,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4873 u72 72) u120 120),(R (R Z7793 u58 58) u110 110),(R u79 Z544 79)⟩,⟨Z1504,(R (R Z6014 u68 68) u110 110),Z1504,Z1504⟩,⟨(R u113 Z2540 113),(R Z6626 u58 58),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3463,(R Z7124 u110 110),Z3463,Z3463⟩⟩,⟨⟨Z703,(R Z5139 u96 96),Z703,Z703⟩,⟨Z1817,Z6152,Z1817,Z1817⟩,⟨Z2764,(R Z6743 u68 68),Z2764,Z2764⟩,⟨Z3710,(R Z7240 u82 82),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4150 u36 36),Z7568,(R u1 Z43 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5628 u48 48) u112 112),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2083,Z6344,Z2083,Z2083⟩,⟨Z3108,(R Z6897 u110 110),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4710 u48 48) u112 112) u120 120),(R Z7686 u58 58),(R u15 Z308 15)⟩,⟨Z1371,(R (R Z5824 u48 48) u112 112),Z1371,Z1371⟩,⟨Z2317,Z6539,Z2317,Z2317⟩,⟨(R u127 Z3252 127),(R Z7032 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z588,(R Z4967 u90 90),(R Z7849 u110 110),Z588⟩,⟨Z1553,Z6042,Z1553,Z1553⟩,⟨(R u49 Z2596 49),(R Z6674 u110 110),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3539,(R Z7159 u110 110),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5420 u87 87) u90 90) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1893,(R Z6176 u82 82),Z1893,Z1893⟩,⟨Z2806,(R (R Z6762 u68 68) u82 82),Z2806,Z2806⟩,⟨Z3774,(R (R Z7268 u82 82) u110 110),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4398 u90 90),(R Z7596 u58 58),(R u65 Z127 65)⟩,⟨Z1235,(R Z5684 u120 120),Z1235,Z1235⟩,⟨(R u42 Z2140 42),Z6438,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u63 Z3125 63),(R (R Z6916 u58 58) u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4759 u72 72),(R Z7719 u110 110),(R u65 Z434 65)⟩,⟨Z1407,(R (R (R Z5869 u48 48) u112 112) u120 120),Z1407,Z1407⟩,⟨(R u42 Z2365 42),(R Z6566 u58 58),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u63 Z3271 63),(R Z7051 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z618,(R Z5003 u96 96),Z618,Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6084,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2652,(R (R Z6698 u58 58) u110 110),Z2652,Z2652⟩,⟨Z3601,(R Z7179 u82 82),Z3601,Z3601⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5505 u48 48) u87 87) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1924,(R (R Z6218 u82 82) u110 110),Z1924,Z1924⟩,⟨(R u113 Z2943 113),(R (R Z6817 u58 58) u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3860,(R Z7306 u58 58),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4466,Z7638,(R u1 Z200 1)⟩,⟨Z1280,(R (R (R Z5739 u48 48) u96 96) u112 112),Z1280,Z1280⟩,⟨Z2212,Z6472,Z2212,Z2212⟩,⟨Z3192,(R Z6978 u110 110),Z3192,Z3192⟩⟩,⟨⟨Z486,(R Z4836 u72 72),Z7754,Z486⟩,⟨Z1465,(R Z5970 u68 68),Z1465,Z1465⟩,⟨(R u49 Z2515 49),(R Z6598 u58 58),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3352,Z7105,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5047 u48 48) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1765,Z6110,Z1765,Z1765⟩,⟨(R u49 Z2706 49),(R Z6720 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3644,(R Z7222 u82 82),Z3644,Z3644⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5537 u90 90) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1940 40),Z6250,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z6835 u68 68) u110 110),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,⟨Z3923,Z7365,Z3923,Z3923⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3978 u72 72),(R Z7391 u58 58),(R u1 Z4 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5543 u36 36) u90 90),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1956,Z6260,Z1956,Z1956⟩,⟨(R u63 Z3025 63),(R Z6843 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4502 u120 120),Z7643,(R u65 Z221 65)⟩,⟨Z1287,(R (R Z5750 u96 96) u120 120),Z1287,Z1287⟩,⟨Z2223,Z6482,Z2223,Z2223⟩,⟨Z3201,Z6986,Z3201,Z3201⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z4857 u72 72) u96 96),Z7760,(R (R Z509 u90 90) u106 106)⟩,⟨Z1480,(R Z5987 u68 68),Z1480,Z1480⟩,⟨(R u113 Z2525 113),Z6610,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3373,Z7110,Z3373,Z3373⟩⟩,⟨⟨Z683,(R (R (R Z5098 u48 48) u87 87) u112 112),Z683,Z683⟩,⟨Z1796,Z6126,Z1796,Z1796⟩,⟨(R u113 Z2731 113),(R (R Z6727 u68 68) u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3661,(R Z7227 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4088,(R Z7443 u58 58),(R u65 Z29 65)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R (R Z5598 u36 36) u96 96),(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨(R Z2025 u104 104),Z6298,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3091,(R Z6881 u68 68),Z3091,Z3091⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4634 u48 48) u112 112),(R Z7674 u110 110),(R Z272 u22 22)⟩,⟨Z1343,(R (R Z5786 u36 36) u120 120),Z1343,Z1343⟩,⟨Z2277,(R Z6520 u110 110),Z2277,Z2277⟩,⟨(R u63 Z3235 63),(R Z7008 u58 58),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4894 u48 48) u72 72) u112 112),(R (R Z7814 u58 58) u110 110),(R u79 Z556 79)⟩,⟨Z1513,(R Z6024 u68 68),Z1513,Z1513⟩,⟨(R u49 Z2547 49),(R Z6658 u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3491,Z7131,Z3491,Z3491⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z5161 u48 48) u112 112),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1865 u104 104),Z6159,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2777 u22 22),(R (R Z6748 u68 68) u82 82),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3735,(R Z7246 u82 82),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4182,(R Z7577 u58 58),(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z5648 u48 48) u112 112),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2109,Z6410,Z2109,Z2109⟩,⟨Z3113,(R Z6902 u82 82),Z3113,Z3113⟩⟩,⟨⟨(R u40 Z360 40),(R Z4726 u120 120),Z7694,(R u40 Z360 40)⟩,⟨Z1390,(R (R (R Z5832 u48 48) u112 112) u120 120),Z1390,Z1390⟩,⟨(R Z2342 u110 110),Z6551,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3257 127),(R Z7037 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z601,(R (R Z4976 u90 90) u120 120),Z601,Z601⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6059,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2621 113),Z6682,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3555,Z7165,Z3555,Z3555⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5450 u48 48) u87 87) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1901,(R Z6194 u82 82),Z1901,Z1901⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6782 u68 68),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3800,(R (R Z7282 u58 58) u82 82),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4410 u90 90) u120 120),(R Z7626 u58 58),Z146⟩,⟨Z1242,(R (R Z5708 u36 36) u96 96),Z1242,Z1242⟩,⟨(R u42 Z2149 42),(R Z6446 u58 58),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u127 Z3151 127),(R Z6931 u58 58),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z4809 u48 48) u72 72) u87 87) u112 112),Z7724,(R u65 Z447 65)⟩,⟨(R Z1419 u20 20),(R Z5938 u110 110),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2401,Z6578,Z2401,Z2401⟩,⟨Z3318,Z7058,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z630 15),(R Z5011 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u42 Z1730 42),Z6092,(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6704,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3616,(R (R Z7187 u58 58) u82 82),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5517 u48 48) u90 90) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1929,(R Z6226 u82 82),Z1929,Z1929⟩,⟨(R u113 Z2955 113),(R Z6823 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3868,Z7332,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4006 u72 72) u96 96),(R Z7397 u58 58),(R u1 Z10 1)⟩,⟨Z934,(R Z5553 u90 90),Z934,Z934⟩,⟨(R (R Z1971 u104 104) u110 110),Z6272,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u127 Z3045 127),(R (R Z6847 u58 58) u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4534 u96 96),(R Z7648 u110 110),(R u65 Z232 65)⟩,⟨Z1293,(R Z5759 u36 36),Z1293,Z1293⟩,⟨Z2236,(R Z6490 u58 58),Z2236,Z2236⟩,⟨Z3210,Z6990,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4865 u36 36) u72 72) u120 120),(R Z7764 u110 110),(R u15 Z518 15)⟩,⟨Z1495,(R Z5996 u68 68),Z1495,Z1495⟩,⟨(R u113 Z2530 113),(R Z6616 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3397,Z7115,Z3397,Z3397⟩⟩,⟨⟨Z691,(R Z5106 u90 90),Z691,Z691⟩,⟨Z1800,Z6132,Z1800,Z1800⟩,⟨(R u113 Z2739 113),(R (R Z6731 u68 68) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3670,(R Z7233 u82 82),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4110 u120 120),Z7450,(R u1 Z36 1)⟩,⟨(R Z1046 u22 22),(R (R Z5605 u96 96) u120 120),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u40 Z2033 40),Z6318,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R Z3095 u58 58),Z6885,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u86 Z283 86),(R Z4682 u120 120),Z7679,(R u86 Z283 86)⟩,⟨Z1356,Z5795,Z1356,Z1356⟩,⟨(R (R Z2290 u106 106) u112 112),Z6527,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u63 Z3242 63),Z7024,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z567,(R Z4910 u96 96),(R Z7841 u58 58),Z567⟩,⟨(R Z1524 u22 22),Z6030,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u113 Z2569 113),Z6664,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3498,Z7135,Z3498,Z3498⟩⟩,⟨⟨(R Z723 u110 110),(R (R Z5179 u48 48) u112 112),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R (R Z1869 u68 68) u104 104),Z6164,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u86 Z2788 86),(R (R Z6754 u68 68) u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3741,(R (R Z7253 u82 82) u110 110),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4355 u48 48) u87 87) u112 112),(R Z7584 u110 110),(R u1 Z90 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R (R Z5659 u48 48) u96 96) u112 112),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R Z2130 u106 106),Z6418,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3118,(R Z6908 u82 82),Z3118,Z3118⟩⟩,⟨⟨Z406,(R Z4738 u72 72),Z7702,Z406⟩,⟨Z1395,Z5855,Z1395,Z1395⟩,⟨Z2347,(R Z6556 u110 110),Z2347,Z2347⟩,⟨(R u127 Z3261 127),(R Z7042 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z610,Z4983,Z610,Z610⟩,⟨Z1629,Z6068,Z1629,Z1629⟩,⟨(R u113 Z2632 113),(R Z6687 u58 58),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3572,(R (R Z7169 u58 58) u110 110),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5477 u48 48) u87 87) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1911,(R Z6202 u82 82),Z1911,Z1911⟩,⟨(R u40 Z2873 40),(R Z6807 u68 68),(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3816,(R (R Z7286 u58 58) u82 82),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4426 u96 96),Z7630,(R (R Z164 u20 20) u36 36)⟩,⟨Z1254,(R (R (R Z5721 u48 48) u96 96) u112 112),Z1254,Z1254⟩,⟨Z2189,Z6452,Z2189,Z2189⟩,⟨(R u127 Z3162 127),Z6968,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z455,(R (R (R Z4816 u36 36) u72 72) u90 90),(R Z7728 u110 110),Z455⟩,⟨(R u84 Z1440 84),(R Z5956 u68 68),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6586 u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3322,Z7070,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z646 79),Z5023,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1754,(R Z6098 u58 58),Z1754,Z1754⟩,⟨(R u84 Z2683 84),(R Z6708 u58 58),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3632,(R (R Z7198 u82 82) u110 110),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z785 79),(R (R Z5521 u90 90) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1933,(R (R Z6231 u58 58) u82 82),Z1933,Z1933⟩,⟨Z2992,(R Z6827 u68 68),Z2992,Z2992⟩,⟨Z3879,(R Z7349 u110 110),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4034 u48 48) u72 72) u112 112),Z7424,(R u65 Z19 65)⟩,⟨(R Z941 u20 20),(R Z5561 u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6280 u110 110),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u127 Z3056 127),(R Z6869 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4550 u96 96),Z7655,(R u65 Z239 65)⟩,⟨Z1300,(R Z5766 u36 36),Z1300,Z1300⟩,⟨Z2241,Z6496,Z2241,Z2241⟩,⟨(R Z3224 u110 110),Z6996,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4870 u72 72),(R Z7768 u58 58),(R u15 Z531 15)⟩,⟨Z1500,(R Z6008 u68 68),Z1500,Z1500⟩,⟨(R u113 Z2536 113),Z6622,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3437,Z7119,Z3437,Z3437⟩⟩,⟨⟨Z696,(R (R Z5134 u48 48) u112 112),Z696,Z696⟩,⟨Z1813,Z6140,Z1813,Z1813⟩,⟨Z2750,(R Z6737 u68 68),Z2750,Z2750⟩,⟨Z3694,(R (R Z7237 u58 58) u82 82),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4138,(R (R Z7485 u58 58) u110 110),(R u1 Z40 1)⟩,⟨(R u86 Z1059 86),Z5619,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R (R u40 (R Z2051 u36 36) 40) u48 48),Z6338,(R (R u40 (R Z2051 u36 36) 40) u48 48),(R (R u40 (R Z2051 u36 36) 40) u48 48)⟩,⟨Z3101,Z6891,Z3101,Z3101⟩⟩,⟨⟨(R u86 Z293 86),(R Z4698 u120 120),(R Z7683 u110 110),(R u86 Z293 86)⟩,⟨Z1366,(R (R Z5812 u48 48) u112 112),Z1366,Z1366⟩,⟨Z2295,Z6534,Z2295,Z2295⟩,⟨(R u127 Z3249 127),Z7029,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z585,Z4920,Z7846,Z585⟩,⟨Z1536,(R Z6036 u82 82),Z1536,Z1536⟩,⟨(R u113 Z2575 113),(R Z6670 u58 58),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3517,Z7150,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5189 u48 48) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1879,(R Z6170 u82 82),Z1879,Z1879⟩,⟨(R u86 Z2798 86),(R (R Z6759 u68 68) u82 82),(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3765,(R (R Z7261 u82 82) u110 110),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4375 u90 90),Z7588,(R u1 Z102 1)⟩,⟨(R Z1151 u24 24),(R (R Z5676 u48 48) u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2135,Z6432,Z2135,Z2135⟩,⟨Z3122,(R (R Z6913 u82 82) u110 110),Z3122,Z3122⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4754 u72 72) u90 90),(R Z7708 u110 110),(R u1 Z423 1)⟩,⟨Z1401,(R (R (R Z5863 u48 48) u112 112) u120 120),Z1401,Z1401⟩,⟨Z2356,Z6562,Z2356,Z2356⟩,⟨(R u63 Z3266 63),(R Z7048 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z615 u68 68),(R Z4991 u96 96),(R Z615 u68 68),(R Z615 u68 68)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6080,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6694 u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3589,(R Z7176 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5499 u48 48) u87 87) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1920,(R Z6212 u82 82),Z1920,Z1920⟩,⟨(R u49 Z2930 49),(R (R Z6814 u68 68) u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3832,(R Z7290 u82 82),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4454 u48 48) u112 112),Z7634,Z194⟩,⟨Z1273,(R (R (R Z5728 u48 48) u96 96) u112 112),Z1273,Z1273⟩,⟨Z2204,Z6460,Z2204,Z2204⟩,⟨(R u127 Z3166 127),Z6974,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u42 Z475 42),(R (R Z4827 u72 72) u96 96),(R Z7740 u58 58),(R u42 Z475 42)⟩,⟨Z1454,(R (R Z5964 u68 68) u82 82),Z1454,Z1454⟩,⟨(R u49 Z2510 49),Z6594,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3327,Z7102,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z657 79),Z5034,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1761,(R Z6104 u82 82),Z1761,Z1761⟩,⟨(R u84 Z2693 84),(R (R Z6714 u68 68) u82 82),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3639,(R Z7215 u82 82),Z3639,Z3639⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5532 u36 36) u90 90) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1937 40),Z6244,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6831 u68 68),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,⟨Z3884,(R Z7358 u110 110),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4046 u72 72),Z7436,(R u65 Z24 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R (R Z5577 u48 48) u90 90) u112 112),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2016,Z6288,Z2016,Z2016⟩,⟨(R u127 Z3063 127),(R (R Z6877 u58 58) u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4582 u36 36),(R Z7663 u110 110),(R Z268 u22 22)⟩,⟨(R Z1312 u58 58),(R (R Z5780 u36 36) u120 120),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2252,Z6512,Z2252,Z2252⟩,⟨(R Z3228 u110 110),(R Z7000 u58 58),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4877 u72 72),Z7794,(R u79 Z545 79)⟩,⟨Z1506,(R (R Z6016 u68 68) u110 110),Z1506,Z1506⟩,⟨Z2541,(R Z6627 u58 58),Z2541,Z2541⟩,⟨Z3465,Z7125,Z3465,Z3465⟩⟩,⟨⟨Z708,(R (R (R Z5144 u48 48) u96 96) u112 112),Z708,Z708⟩,⟨Z1846,(R Z6154 u110 110),Z1846,Z1846⟩,⟨Z2767,(R (R Z6744 u68 68) u110 110),Z2767,Z2767⟩,⟨Z3718,(R Z7242 u82 82),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4166,Z7569,(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5630,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u42 Z2084 42),(R Z6346 u58 58),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3109,Z6898,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4712 u48 48) u112 112) u120 120),(R Z7687 u58 58),(R u15 Z320 15)⟩,⟨Z1381,(R Z5825 u120 120),Z1381,Z1381⟩,⟨Z2318,Z6540,Z2318,Z2318⟩,⟨(R u127 Z3253 127),(R (R Z7033 u58 58) u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z589,(R (R Z4968 u90 90) u96 96),(R (R Z7850 u58 58) u110 110),Z589⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6050,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6675 u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3540,Z7161,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5421 u36 36) u87 87) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1894,(R Z6182 u82 82),Z1894,Z1894⟩,⟨(R u63 Z2815 63),(R (R (R Z6763 u58 58) u68 68) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3793,(R Z7278 u82 82),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4401 u90 90),Z7603,(R u65 Z128 65)⟩,⟨Z1236,(R (R Z5694 u48 48) u112 112),Z1236,Z1236⟩,⟨(R u42 Z2141 42),Z6439,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u63 Z3127 63),Z6919,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4762 u72 72),Z7720,(R u65 Z437 65)⟩,⟨Z1410,(R (R (R Z5870 u48 48) u112 112) u120 120),Z1410,Z1410⟩,⟨(R u42 Z2366 42),(R Z6567 u58 58),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u63 Z3273 63),(R (R Z7052 u58 58) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z5004 u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6086 u110 110),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2658,(R (R Z6699 u58 58) u110 110),Z2658,Z2658⟩,⟨Z3602,(R Z7183 u82 82),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z757 79),(R Z5509 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 Z1925 40),(R (R Z6220 u82 82) u110 110),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2946 113),(R Z6818 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3861,Z7321,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4470 u96 96),(R Z7639 u110 110),(R u1 Z201 1)⟩,⟨(R Z1282 u90 90),(R (R (R Z5743 u48 48) u96 96) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2214,Z6474,Z2214,Z2214⟩,⟨Z3197,Z6979,Z3197,Z3197⟩⟩,⟨⟨Z496,(R (R (R Z4845 u48 48) u72 72) u112 112),(R Z7755 u110 110),Z496⟩,⟨Z1467,(R Z5978 u68 68),Z1467,Z1467⟩,⟨(R u49 Z2516 49),(R Z6599 u58 58),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3353,(R Z7106 u58 58),Z3353,Z3353⟩⟩,⟨⟨Z671,(R (R (R Z5051 u48 48) u112 112) u120 120),Z671,Z671⟩,⟨(R Z1786 u36 36),Z6112,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2707 49),(R Z6721 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3645,(R (R Z7223 u82 82) u110 110),Z3645,Z3645⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R (R Z5538 u48 48) u90 90) u96 96) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1941,Z6251,Z1941,Z1941⟩,⟨Z3018,(R Z6836 u68 68),Z3018,Z3018⟩,⟨(R Z3931 u96 96),(R Z7366 u110 110),(R Z3931 u96 96),(R Z3931 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3994 u72 72) u90 90),(R Z7393 u110 110),(R u1 Z7 1)⟩,⟨(R Z888 u20 20),(R (R Z5545 u36 36) u90 90),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1957,Z6262,Z1957,Z1957⟩,⟨(R u63 Z3030 63),(R (R Z6844 u68 68) u110 110),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4506,Z7644,(R u65 Z225 65)⟩,⟨Z1289,(R Z5755 u36 36),Z1289,Z1289⟩,⟨Z2224,Z6484,Z2224,Z2224⟩,⟨(R Z3202 u58 58),Z6987,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4858 u72 72) u96 96),Z7761,(R (R Z510 u90 90) u106 106)⟩,⟨Z1483,(R Z5990 u68 68),Z1483,Z1483⟩,⟨(R u113 Z2526 113),Z6612,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,Z7112,Z3375,Z3375⟩⟩,⟨⟨Z688,(R Z5102 u90 90),Z688,Z688⟩,⟨Z1797,Z6127,Z1797,Z1797⟩,⟨(R u113 Z2732 113),(R Z6728 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3663,(R Z7228 u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4098,Z7444,(R u65 Z31 65)⟩,⟨Z1023,(R Z5599 u96 96),Z1023,Z1023⟩,⟨(R Z2027 u104 104),Z6302,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3092 u58 58),(R (R Z6882 u58 58) u68 68),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4636 u48 48) u112 112),Z7675,(R Z273 u22 22)⟩,⟨Z1349,(R (R Z5787 u36 36) u120 120),Z1349,Z1349⟩,⟨Z2278,Z6522,Z2278,Z2278⟩,⟨(R u63 Z3237 63),(R Z7012 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R (R Z4898 u48 48) u72 72) u112 112) u120 120),Z7835,(R u79 Z557 79)⟩,⟨Z1516,(R (R Z6026 u58 58) u68 68),Z1516,Z1516⟩,⟨(R u49 Z2548 49),(R Z6659 u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3493,Z7132,Z3493,Z3493⟩⟩,⟨⟨(R Z720 u110 110),Z5164,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R (R Z1866 u68 68) u104 104),Z6160,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R Z2778 u22 22),(R (R Z6749 u68 68) u82 82),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3737,(R (R Z7247 u58 58) u82 82),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4186,Z7578,(R (R Z87 u68 68) u82 82)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z5649 u48 48) u112 112),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2121,Z6412,Z2121,Z2121⟩,⟨Z3114,(R Z6905 u82 82),Z3114,Z3114⟩⟩,⟨⟨(R u40 Z366 40),Z4730,Z7695,(R u40 Z366 40)⟩,⟨Z1392,(R (R Z5833 u48 48) u112 112),Z1392,Z1392⟩,⟨(R Z2343 u110 110),Z6552,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3258 127),(R Z7038 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z603,(R Z4977 u90 90),Z603,Z603⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6062,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2622 113),Z6683,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3559,(R Z7166 u58 58),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5455 u87 87) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1905,(R Z6196 u82 82),Z1905,Z1905⟩,⟨(R u40 Z2862 40),(R Z6783 u68 68),(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3810,(R (R Z7283 u82 82) u110 110),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4411 u90 90) u120 120),(R Z7627 u110 110),Z152⟩,⟨Z1245,(R (R (R (R Z5713 u36 36) u48 48) u96 96) u112 112),Z1245,Z1245⟩,⟨(R u42 Z2151 42),(R Z6448 u58 58),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u127 Z3152 127),Z6960,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4813 u72 72) u90 90),Z7725,(R u65 Z449 65)⟩,⟨(R u84 Z1428 84),Z5942,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6580,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3319,Z7063,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z632 15),(R Z5012 u36 36),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1735 u36 36),Z6094,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6705 u58 58),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3618,(R Z7190 u82 82),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5518 u90 90) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1930,(R Z6227 u82 82),Z1930,Z1930⟩,⟨(R u113 Z2956 113),(R Z6824 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3873,Z7338,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4010 u36 36) u72 72),Z7412,(R u1 Z11 1)⟩,⟨Z935,(R (R (R Z5555 u48 48) u90 90) u112 112),Z935,Z935⟩,⟨(R (R Z1972 u104 104) u110 110),Z6274,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u127 Z3049 127),(R (R Z6855 u58 58) u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4538 u48 48) u96 96) u112 112),Z7649,(R u65 Z233 65)⟩,⟨Z1294,(R Z5760 u36 36),Z1294,Z1294⟩,⟨Z2237,(R Z6491 u58 58),Z2237,Z2237⟩,⟨Z3214,(R Z6991 u58 58),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4866 u36 36) u72 72),(R (R Z7765 u58 58) u110 110),(R u15 Z519 15)⟩,⟨Z1496,(R Z5998 u68 68),Z1496,Z1496⟩,⟨(R u113 Z2531 113),Z6618,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,Z7116,Z3417,Z3417⟩⟩,⟨⟨Z692,(R (R (R Z5111 u48 48) u90 90) u112 112),Z692,Z692⟩,⟨Z1808,Z6134,Z1808,Z1808⟩,⟨(R u113 Z2743 113),(R Z6732 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3689,(R (R Z7234 u82 82) u110 110),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4114,(R Z7464 u110 110),(R u1 Z37 1)⟩,⟨(R Z1048 u22 22),(R Z5606 u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u40 Z2034 40),Z6330,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R Z3097 u58 58),Z6888,(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u86 Z290 86),Z4686,Z7680,(R u86 Z290 86)⟩,⟨Z1361,(R (R Z5803 u48 48) u112 112),Z1361,Z1361⟩,⟨(R (R Z2291 u106 106) u112 112),Z6528,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u63 Z3244 63),(R Z7026 u58 58),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z579,(R Z4911 u36 36),(R Z7842 u58 58),Z579⟩,⟨(R Z1525 u22 22),Z6031,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2570 113),Z6666,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3500,(R Z7136 u58 58),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5183 u48 48) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z6166 u58 58),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u86 Z2789 86),(R (R Z6755 u68 68) u82 82),(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3746,(R Z7254 u82 82),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4370 u90 90),Z7585,(R u1 Z91 1)⟩,⟨Z1141,(R (R Z5660 u96 96) u120 120),Z1141,Z1141⟩,⟨(R Z2131 u106 106),Z6426,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3119,(R Z6909 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4740 u72 72) u96 96),Z7703,(R u1 Z414 1)⟩,⟨Z1397,(R (R (R Z5857 u48 48) u112 112) u120 120),Z1397,Z1397⟩,⟨(R u42 Z2353 42),Z6558,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u127 Z3263 127),(R Z7043 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z612 u68 68),(R (R Z4987 u48 48) u112 112),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R Z1630 u24 24),Z6070,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2633 113),(R Z6688 u58 58),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3575,Z7170,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z749 79),(R Z5479 u87 87),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1913,(R Z6203 u82 82),Z1913,Z1913⟩,⟨(R Z2881 u24 24),(R Z6808 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3817,(R (R Z7287 u82 82) u110 110),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4430 u36 36),(R Z7631 u58 58),(R (R Z165 u20 20) u36 36)⟩,⟨Z1259,(R (R Z5722 u96 96) u120 120),Z1259,Z1259⟩,⟨Z2191,Z6454,Z2191,Z2191⟩,⟨(R u127 Z3163 127),Z6969,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z459,(R (R Z4817 u72 72) u90 90),(R (R Z7729 u58 58) u110 110),Z459⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5958 u68 68),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6588 u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3324,Z7071,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5025 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1757,(R Z6099 u58 58),Z1757,Z1757⟩,⟨Z2687,(R Z6710 u58 58),Z2687,Z2687⟩,⟨Z3633,(R Z7199 u82 82),Z3633,Z3633⟩⟩,⟨⟨(R (R (R Z810 u72 72) u96 96) u112 112),(R (R Z5522 u36 36) u90 90),(R (R (R Z810 u72 72) u96 96) u112 112),(R (R (R Z810 u72 72) u96 96) u112 112)⟩,⟨Z1934,(R (R Z6232 u58 58) u82 82),Z1934,Z1934⟩,⟨Z3002,(R (R Z6828 u58 58) u68 68),Z3002,Z3002⟩,⟨Z3880,Z7350,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4036 u48 48) u72 72) u112 112),Z7429,(R u65 Z20 65)⟩,⟨(R u84 Z951 84),(R (R (R Z5562 u48 48) u90 90) u112 112),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1977,Z6282,Z1977,Z1977⟩,⟨(R u127 Z3057 127),(R Z6871 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z244,(R Z4553 u36 36),(R Z7659 u58 58),Z244⟩,⟨Z1302,(R (R (R Z5775 u36 36) u48 48) u112 112),Z1302,Z1302⟩,⟨Z2242,Z6498,Z2242,Z2242⟩,⟨Z3225,(R Z6997 u110 110),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z539 79),(R Z4871 u72 72),(R Z7790 u58 58),(R u79 Z539 79)⟩,⟨Z1501,(R Z6010 u68 68),Z1501,Z1501⟩,⟨(R u113 Z2537 113),Z6623,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3456,Z7120,Z3456,Z3456⟩⟩,⟨⟨Z697,(R Z5135 u120 120),Z697,Z697⟩,⟨Z1814,Z6148,Z1814,Z1814⟩,⟨Z2753,(R Z6738 u68 68),Z2753,Z2753⟩,⟨Z3696,(R Z7238 u82 82),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4142,(R Z7487 u58 58),(R u1 Z41 1)⟩,⟨(R Z1075 u87 87),(R (R Z5621 u48 48) u112 112),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R (R u40 (R Z2052 u36 36) 40) u48 48),Z6340,(R (R u40 (R Z2052 u36 36) 40) u48 48),(R (R u40 (R Z2052 u36 36) 40) u48 48)⟩,⟨Z3105,Z6892,Z3105,Z3105⟩⟩,⟨⟨(R Z295 u72 72),Z4702,(R (R Z7684 u58 58) u110 110),(R Z295 u72 72)⟩,⟨Z1369,(R (R Z5813 u48 48) u112 112),Z1369,Z1369⟩,⟨Z2300,Z6536,Z2300,Z2300⟩,⟨(R u127 Z3250 127),(R Z7030 u58 58),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z586,(R (R (R Z4962 u48 48) u87 87) u112 112),(R Z7847 u58 58),Z586⟩,⟨(R u86 Z1546 86),Z6038,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2593 u82 82),(R Z6671 u58 58),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3524,(R Z7151 u58 58),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5418 u87 87) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1887,(R Z6172 u82 82),Z1887,Z1887⟩,⟨(R u86 Z2799 86),(R (R (R Z6760 u68 68) u82 82) u110 110),(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3767,(R Z7263 u82 82),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4378 u90 90) u96 96),Z7592,(R u1 Z104 1)⟩,⟨(R Z1153 u24 24),(R Z5677 u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2137 42),(R Z6434 u110 110),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z3123,(R Z6914 u82 82),Z3123,Z3123⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4757 u72 72) u96 96),Z7709,(R u1 Z424 1)⟩,⟨Z1404,(R (R Z5864 u48 48) u112 112),Z1404,Z1404⟩,⟨Z2357,Z6563,Z2357,Z2357⟩,⟨(R u63 Z3268 63),(R (R Z7049 u82 82) u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z616 u68 68),Z5001,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6082,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2645,(R Z6695 u110 110),Z2645,Z2645⟩,⟨Z3591,(R Z7177 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R (R Z5503 u48 48) u87 87) u112 112) u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1922,(R Z6214 u82 82),Z1922,Z1922⟩,⟨(R u49 Z2932 49),(R Z6815 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3854,(R (R Z7291 u58 58) u82 82),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4458 u120 120),Z7635,(R u1 Z195 1)⟩,⟨Z1274,(R (R Z5729 u96 96) u120 120),Z1274,Z1274⟩,⟨Z2210,Z6462,Z2210,Z2210⟩,⟨Z3177,Z6976,Z3177,Z3177⟩⟩,⟨⟨(R u42 Z478 42),(R (R Z4828 u36 36) u72 72),(R Z7744 u110 110),(R u42 Z478 42)⟩,⟨Z1455,(R Z5966 u68 68),Z1455,Z1455⟩,⟨(R u49 Z2512 49),Z6595,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3328,(R Z7103 u110 110),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5043 u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1762 u106 106),Z6106,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2694 u120 120),(R Z6718 u68 68),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3641,(R Z7216 u82 82),Z3641,Z3641⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5533 u90 90) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1938 40),Z6246,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6833 u68 68),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,⟨Z3886,Z7360,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4070,Z7439,(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R (R (R Z5581 u48 48) u90 90) u112 112) u120 120),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2019,(R Z6290 u58 58),Z2019,Z2019⟩,⟨Z3068,(R (R Z6878 u68 68) u110 110),Z3068,Z3068⟩⟩,⟨⟨Z269,(R (R Z4606 u48 48) u112 112),Z7664,Z269⟩,⟨(R Z1313 u58 58),(R (R (R (R Z5783 u36 36) u48 48) u112 112) u120 120),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R u42 Z2258 42),Z6514,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R Z3229 u110 110),(R Z7005 u110 110),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4878 u72 72),(R Z7795 u58 58),(R u79 Z550 79)⟩,⟨Z1507,(R Z6018 u68 68),Z1507,Z1507⟩,⟨(R u49 Z2542 49),(R Z6628 u58 58),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3467,Z7126,Z3467,Z3467⟩⟩,⟨⟨Z709,(R (R Z5145 u96 96) u120 120),Z709,Z709⟩,⟨Z1847,(R Z6155 u110 110),Z1847,Z1847⟩,⟨Z2774,(R Z6745 u68 68),Z2774,Z2774⟩,⟨Z3719,(R Z7243 u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4170,Z7572,(R u1 Z45 1)⟩,⟨(R u86 Z1110 86),(R (R Z5639 u48 48) u112 112),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u42 Z2086 42),Z6404,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨Z3110,Z6899,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4714 u48 48) u112 112),Z7691,(R u79 Z341 79)⟩,⟨Z1382,(R (R Z5828 u48 48) u112 112),Z1382,Z1382⟩,⟨Z2319,Z6546,Z2319,Z2319⟩,⟨(R u127 Z3254 127),Z7034,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z591,(R (R Z4969 u36 36) u90 90),(R (R Z7851 u58 58) u110 110),Z591⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6052,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2598 49),(R Z6676 u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3542,(R Z7162 u58 58),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5422 u87 87) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1896,(R Z6186 u82 82),Z1896,Z1896⟩,⟨(R u63 Z2826 63),(R Z6766 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3794,(R (R Z7279 u82 82) u110 110),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4405 u48 48) u90 90) u112 112),(R Z7604 u58 58),(R u65 Z129 65)⟩,⟨Z1238,(R (R Z5698 u48 48) u112 112),Z1238,Z1238⟩,⟨(R u42 Z2143 42),Z6440,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u63 Z3128 63),Z6922,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4763 u72 72),Z7721,(R u65 Z440 65)⟩,⟨Z1413,(R (R Z5871 u48 48) u112 112),Z1413,Z1413⟩,⟨(R u42 Z2367 42),(R Z6568 u58 58),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3291 127),Z7055,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z5008 u48 48) u96 96) u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6087 u110 110),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2669 u20 20),(R (R Z6700 u58 58) u110 110),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3613,(R (R Z7184 u82 82) u110 110),Z3613,Z3613⟩⟩,⟨⟨Z758,(R (R Z5510 u90 90) u96 96),Z758,Z758⟩,⟨(R u40 Z1926 40),(R Z6222 u82 82),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2947 113),(R Z6819 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3863,Z7322,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4490,Z7640,(R u1 Z211 1)⟩,⟨(R Z1283 u90 90),(R (R (R (R Z5747 u48 48) u96 96) u112 112) u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2217,Z6476,Z2217,Z2217⟩,⟨(R Z3198 u58 58),Z6980,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R Z506 u90 90),(R (R (R Z4849 u36 36) u72 72) u96 96),Z7757,(R Z506 u90 90)⟩,⟨Z1470,(R Z5982 u68 68),Z1470,Z1470⟩,⟨(R u49 Z2517 49),(R Z6600 u58 58),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3357,Z7107,Z3357,Z3357⟩⟩,⟨⟨Z676,(R (R Z5052 u48 48) u112 112),Z676,Z676⟩,⟨(R Z1787 u36 36),Z6118,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2718 49),(R Z6722 u68 68),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3647,(R Z7224 u82 82),Z3647,Z3647⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5539 u90 90) u96 96) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1942,Z6254,Z1942,Z1942⟩,⟨(R u63 Z3019 63),(R Z6837 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨(R (R Z3959 u48 48) u112 112),Z7368,(R (R Z3959 u48 48) u112 112),(R (R Z3959 u48 48) u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3998 u72 72),(R (R Z7394 u58 58) u110 110),(R u1 Z8 1)⟩,⟨(R Z889 u22 22),(R (R (R (R Z5547 u36 36) u48 48) u90 90) u112 112),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1960,Z6264,Z1960,Z1960⟩,⟨(R u63 Z3035 63),(R Z6845 u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4510,Z7646,(R u65 Z226 65)⟩,⟨Z1290,(R (R (R Z5757 u36 36) u48 48) u112 112),Z1290,Z1290⟩,⟨Z2229,Z6486,Z2229,Z2229⟩,⟨(R Z3203 u58 58),(R Z6988 u110 110),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z4859 u36 36) u72 72),(R Z7762 u58 58),(R (R Z511 u90 90) u106 106)⟩,⟨Z1490,(R Z5992 u68 68),Z1490,Z1490⟩,⟨(R u113 Z2527 113),(R Z6614 u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3378,Z7113,Z3378,Z3378⟩⟩,⟨⟨Z689,(R Z5103 u90 90),Z689,Z689⟩,⟨Z1798,Z6128,Z1798,Z1798⟩,⟨(R u113 Z2733 113),(R Z6729 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3665,(R Z7229 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4102,Z7447,(R u65 Z34 65)⟩,⟨Z1037,(R Z5600 u96 96),Z1037,Z1037⟩,⟨(R Z2028 u104 104),Z6310,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3093 u58 58),(R (R Z6883 u58 58) u68 68),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4678 u48 48) u112 112),(R Z7677 u58 58),(R u86 Z281 86)⟩,⟨Z1350,(R Z5788 u36 36),Z1350,Z1350⟩,⟨Z2288,Z6523,Z2288,Z2288⟩,⟨(R u63 Z3239 63),Z7014,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z562,(R (R (R Z4899 u48 48) u72 72) u112 112),(R Z7836 u58 58),Z562⟩,⟨Z1519,(R (R Z6027 u58 58) u68 68),Z1519,Z1519⟩,⟨(R u49 Z2551 49),(R Z6660 u110 110),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3495,(R Z7133 u110 110),Z3495,Z3495⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z5168 u48 48) u112 112),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R Z1867 u68 68) u104 104),Z6162,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R Z2779 u22 22),(R (R Z6752 u68 68) u82 82),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3738,(R Z7251 u82 82),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4353 u48 48) u87 87) u112 112),Z7579,Z88⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5650 u120 120),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2122,Z6414,Z2122,Z2122⟩,⟨Z3116,(R Z6906 u82 82),Z3116,Z3116⟩⟩,⟨⟨(R u40 Z371 40),(R Z4733 u72 72),(R Z7696 u58 58),(R u40 Z371 40)⟩,⟨Z1393,(R (R Z5834 u48 48) u112 112),Z1393,Z1393⟩,⟨(R Z2344 u110 110),(R Z6554 u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3259 127),(R Z7040 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z604,(R Z4980 u96 96),Z604,Z604⟩,⟨(R Z1627 u24 24),Z6064,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2623 113),Z6684,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3563,(R Z7167 u110 110),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R (R Z5460 u48 48) u87 87) u96 96) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1906,(R Z6198 u82 82),Z1906,Z1906⟩,⟨Z2870,(R (R Z6792 u58 58) u68 68),Z2870,Z2870⟩,⟨Z3811,(R Z7284 u82 82),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4418 u90 90),(R Z7628 u110 110),(R Z162 u20 20)⟩,⟨Z1247,(R (R Z5715 u36 36) u96 96),Z1247,Z1247⟩,⟨(R u42 Z2154 42),Z6450,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3153 127),Z6965,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4814 u72 72) u90 90),(R Z7726 u58 58),(R u65 Z450 65)⟩,⟨(R u84 Z1429 84),Z5943,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6582,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3320,Z7066,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5017 u36 36) u48 48) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1750,Z6095,Z1750,Z1750⟩,⟨Z2681,(R Z6706 u58 58),Z2681,Z2681⟩,⟨Z3619,(R Z7191 u82 82),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z764 15),(R Z5519 u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1931,(R Z6228 u82 82),Z1931,Z1931⟩,⟨(R u113 Z2958 113),(R (R Z6825 u68 68) u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3874,(R Z7342 u58 58),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4026 u72 72),(R Z7422 u58 58),(R u1 Z16 1)⟩,⟨Z936,(R (R Z5556 u90 90) u120 120),Z936,Z936⟩,⟨(R Z1973 u104 104),Z6276,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z3050 127),(R Z6861 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4542 u96 96) u120 120),Z7650,(R u65 Z237 65)⟩,⟨Z1296,(R Z5762 u36 36),Z1296,Z1296⟩,⟨Z2238,(R Z6492 u58 58),Z2238,Z2238⟩,⟨Z3216,Z6993,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4867 u36 36) u72 72),Z7766,(R u15 Z524 15)⟩,⟨Z1497,(R Z6000 u68 68),Z1497,Z1497⟩,⟨(R u113 Z2533 113),Z6619,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3418,(R Z7117 u58 58),Z3418,Z3418⟩⟩,⟨⟨Z694,(R (R Z5112 u90 90) u120 120),Z694,Z694⟩,⟨Z1809,Z6136,Z1809,Z1809⟩,⟨(R u113 Z2744 113),(R Z6735 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3690,(R Z7235 u82 82),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4118,(R Z7467 u58 58),(R u1 Z38 1)⟩,⟨(R u86 Z1057 86),(R (R (R Z5613 u36 36) u48 48) u112 112),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u40 Z2040 40),(R Z6334 u110 110),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3099,Z6889,Z3099,Z3099⟩⟩,⟨⟨Z291,Z4690,(R Z7681 u58 58),Z291⟩,⟨Z1363,(R (R Z5807 u48 48) u112 112),Z1363,Z1363⟩,⟨(R Z2292 u106 106),(R Z6530 u58 58),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u63 Z3247 63),(R Z7027 u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z580,(R (R Z4917 u48 48) u112 112),(R Z7844 u110 110),Z580⟩,⟨(R u86 Z1534 86),Z6032,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2572 113),Z6667,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3505,Z7143,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5187 u48 48) u112 112) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1871,(R Z6167 u58 58),Z1871,Z1871⟩,⟨Z2796,(R (R Z6756 u68 68) u82 82),Z2796,Z2796⟩,⟨Z3756,(R Z7255 u82 82),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4371 u90 90),Z7586,(R u1 Z92 1)⟩,⟨Z1142,(R Z5671 u36 36),Z1142,Z1142⟩,⟨(R Z2133 u106 106),Z6428,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3120,(R Z6911 u82 82),Z3120,Z3120⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4747 u48 48) u72 72) u112 112),Z7706,(R u1 Z415 1)⟩,⟨Z1398,(R (R Z5858 u48 48) u112 112),Z1398,Z1398⟩,⟨(R u42 Z2354 42),Z6559,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3264,(R Z7044 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R Z613 u68 68),(R Z4988 u120 120),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R Z1631 u24 24),Z6072,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2634 113),(R Z6690 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3578,(R Z7171 u58 58),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5484 u48 48) u87 87) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1918,(R Z6204 u82 82),Z1918,Z1918⟩,⟨Z2912,(R Z6812 u68 68),Z2912,Z2912⟩,⟨Z3823,(R (R Z7288 u82 82) u110 110),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4434,(R Z7632 u58 58),(R (R Z166 u20 20) u36 36)⟩,⟨Z1260,(R Z5723 u96 96),Z1260,Z1260⟩,⟨Z2197,Z6456,Z2197,Z2197⟩,⟨(R u127 Z3164 127),(R Z6970 u58 58),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z471,(R (R (R (R Z4822 u48 48) u72 72) u90 90) u112 112),Z7730,Z471⟩,⟨Z1447,(R Z5959 u68 68),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6590,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3325,(R Z7081 u58 58),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z648 79),Z5027,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1759 u106 106),(R Z6100 u58 58),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u84 Z2688 84),(R Z6711 u58 58),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3635,(R Z7200 u82 82),Z3635,Z3635⟩⟩,⟨⟨Z811,(R (R (R Z5528 u48 48) u90 90) u112 112),Z811,Z811⟩,⟨(R u40 Z1935 40),Z6234,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R Z3012 u106 106),(R Z6829 u68 68),(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3881,(R Z7352 u58 58),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4038 u72 72) u120 120),Z7431,(R u65 Z21 65)⟩,⟨(R u84 Z952 84),(R Z5572 u90 90),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u40 Z1978 40),Z6284,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z3061 127),(R Z6872 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z247,(R Z4570 u36 36),Z7661,Z247⟩,⟨Z1305,(R (R Z5776 u36 36) u120 120),Z1305,Z1305⟩,⟨(R u42 Z2245 42),Z6500,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R Z3226 u110 110),Z6998,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z543 79),(R (R (R Z4872 u48 48) u72 72) u112 112),(R Z7792 u110 110),(R u79 Z543 79)⟩,⟨Z1503,(R Z6012 u68 68),Z1503,Z1503⟩,⟨(R u113 Z2538 113),Z6624,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3458,Z7123,Z3458,Z3458⟩⟩,⟨⟨Z702,(R (R Z5138 u36 36) u96 96),Z702,Z702⟩,⟨Z1815,Z6150,Z1815,Z1815⟩,⟨Z2755,(R Z6742 u68 68),Z2755,Z2755⟩,⟨Z3697,(R Z7239 u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4146 u96 96),Z7567,(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z5623,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u40 (R Z2053 u36 36) 40),Z6342,(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨Z3107,Z6893,Z3107,Z3107⟩⟩,⟨⟨Z300,Z4706,Z7685,Z300⟩,⟨Z1370,(R Z5815 u120 120),Z1370,Z1370⟩,⟨Z2316,Z6538,Z2316,Z2316⟩,⟨(R u127 Z3251 127),(R Z7031 u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z587,(R Z4966 u90 90),(R Z7848 u58 58),Z587⟩,⟨(R (R Z1549 u90 90) u96 96),Z6040,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2594,(R Z6672 u58 58),Z2594,Z2594⟩,⟨Z3536,Z7158,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5419 u87 87) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1892,(R Z6174 u82 82),Z1892,Z1892⟩,⟨(R Z2800 u120 120),(R (R Z6761 u68 68) u82 82),(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3773,(R (R Z7264 u58 58) u82 82),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4379 u90 90) u96 96),Z7594,(R u65 Z126 65)⟩,⟨(R Z1154 u24 24),(R (R Z5683 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2138 42),(R Z6436 u110 110),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3124,(R Z6915 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4758 u36 36) u72 72),Z7718,(R u1 Z426 1)⟩,⟨Z1406,(R (R Z5865 u48 48) u112 112),Z1406,Z1406⟩,⟨Z2358,Z6564,Z2358,Z2358⟩,⟨(R u63 Z3269 63),(R Z7050 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z617 u68 68),(R (R Z5002 u36 36) u96 96),(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6083,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2647,(R Z6696 u110 110),Z2647,Z2647⟩,⟨Z3593,(R Z7178 u82 82),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5504 u48 48) u87 87) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1923,(R Z6216 u82 82),Z1923,Z1923⟩,⟨(R u113 Z2940 113),(R Z6816 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3858,(R (R Z7292 u58 58) u82 82),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4462,Z7637,(R u1 Z199 1)⟩,⟨Z1277,(R Z5730 u96 96),Z1277,Z1277⟩,⟨Z2211,Z6470,Z2211,Z2211⟩,⟨Z3186,Z6977,Z3186,Z3186⟩⟩,⟨⟨Z480,(R (R (R Z4834 u48 48) u72 72) u112 112),Z7746,Z480⟩,⟨Z1464,(R Z5968 u68 68),Z1464,Z1464⟩,⟨(R u49 Z2514 49),Z6596,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3351,Z7104,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z659 79),(R Z5044 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1763 u106 106),Z6108,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2700,(R Z6719 u68 68),Z2700,Z2700⟩,⟨Z3642,(R Z7217 u82 82),Z3642,Z3642⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5536 u90 90) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1939 40),Z6248,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6834 u68 68),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,⟨(R Z3895 u72 72),(R Z7361 u58 58),(R Z3895 u72 72),(R Z3895 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4078 u96 96),(R Z7440 u110 110),(R u65 Z26 65)⟩,⟨(R u84 Z1005 84),(R (R (R Z5582 u48 48) u90 90) u112 112),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2022,(R Z6291 u58 58),Z2022,Z2022⟩,⟨Z3071,(R (R Z6879 u68 68) u110 110),Z3071,Z3071⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4608 u48 48) u112 112),Z7665,(R Z270 u22 22)⟩,⟨(R Z1314 u58 58),(R (R (R Z5784 u36 36) u48 48) u112 112),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨(R (R Z2267 u36 36) u48 48),(R Z6518 u110 110),(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,⟨(R u63 Z3232 63),Z7006,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4879 u48 48) u72 72) u112 112),(R Z7812 u110 110),(R u79 Z551 79)⟩,⟨Z1510,(R Z6020 u68 68),Z1510,Z1510⟩,⟨(R u49 Z2544 49),Z6654,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3488,(R Z7127 u58 58),Z3488,Z3488⟩⟩,⟨⟨Z714,(R (R (R Z5153 u36 36) u48 48) u112 112),Z714,Z714⟩,⟨Z1852,(R Z6156 u110 110),Z1852,Z1852⟩,⟨(R Z2775 u22 22),(R Z6746 u68 68),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3722,(R (R Z7244 u82 82) u110 110),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4174 u48 48) u112 112),Z7575,(R u65 Z66 65)⟩,⟨(R u86 Z1111 86),(R (R Z5643 u48 48) u112 112),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u42 Z2089 42),Z6407,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z3111,(R Z6900 u58 58),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4718 u48 48) u112 112),Z7692,(R u79 Z344 79)⟩,⟨Z1388,(R Z5829 u120 120),Z1388,Z1388⟩,⟨Z2338,Z6548,Z2338,Z2338⟩,⟨(R u127 Z3255 127),(R Z7035 u58 58),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z594,(R Z4970 u90 90),(R Z7852 u58 58),Z594⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6054,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2609 49),Z6678,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3543,(R Z7163 u110 110),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R (R Z5427 u48 48) u87 87) u90 90) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1899,(R Z6190 u82 82),Z1899,Z1899⟩,⟨(R u127 Z2846 127),(R Z6767 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3795,(R Z7280 u82 82),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4406 u48 48) u90 90) u112 112),(R Z7611 u58 58),(R u65 Z130 65)⟩,⟨Z1239,(R (R (R Z5702 u48 48) u112 112) u120 120),Z1239,Z1239⟩,⟨(R u42 Z2145 42),Z6443,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u63 Z3137 63),(R Z6928 u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4764 u48 48) u72 72) u112 112),(R Z7722 u58 58),(R u65 Z441 65)⟩,⟨(R Z1415 u20 20),Z5883,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2368,Z6570,Z2368,Z2368⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),Z7056,(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5009 u96 96) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6088 u110 110),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6702,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3614,(R Z7185 u82 82),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5511 u36 36) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z1927 40),(R Z6223 u82 82),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2952 113),(R Z6820 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3864,Z7330,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4494,Z7641,(R u1 Z212 1)⟩,⟨(R Z1285 u90 90),(R (R (R Z5748 u48 48) u96 96) u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2218,(R Z6478 u110 110),Z2218,Z2218⟩,⟨(R Z3199 u58 58),(R Z6981 u58 58),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4850 u72 72) u96 96),(R Z7758 u58 58),(R Z507 u106 106)⟩,⟨Z1478,(R Z5984 u68 68),Z1478,Z1478⟩,⟨(R u49 Z2518 49),Z6606,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3359,Z7108,Z3359,Z3359⟩⟩,⟨⟨Z679,(R (R Z5053 u48 48) u112 112),Z679,Z679⟩,⟨(R Z1788 u36 36),Z6122,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2719 49),(R Z6725 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3649,(R Z7225 u82 82),Z3649,Z3649⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R (R Z5540 u90 90) u96 96),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1943,Z6256,Z1943,Z1943⟩,⟨(R u63 Z3023 63),(R (R Z6838 u58 58) u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨(R Z3963 u120 120),(R Z7369 u58 58),(R Z3963 u120 120),(R Z3963 u120 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34360 ok34360)
