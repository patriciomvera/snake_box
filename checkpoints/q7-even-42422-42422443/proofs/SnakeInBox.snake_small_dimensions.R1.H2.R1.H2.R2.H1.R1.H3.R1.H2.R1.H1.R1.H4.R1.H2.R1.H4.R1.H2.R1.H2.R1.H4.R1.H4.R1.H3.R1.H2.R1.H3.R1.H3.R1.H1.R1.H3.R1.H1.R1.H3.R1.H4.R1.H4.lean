import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s38034 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 7305649324896429572116) (lf 57349)) (node (lf 532513) (lf 1080943082922508304) (lf 532513) (lf 532513)) (node (lf 14497161412) (lf 9298140897932261146678) (lf 14497161412) (lf 14497161412)) (node (lf 7047258149) (lf 1004418177033715754) (lf 7047258149) (lf 7047258149))) (node (node (lf 1138699) (lf 3490127) (lf 7969759141945038684196) (lf 1138699)) (node (lf 16040452239) (lf 1134986279256752144) (lf 16040452239) (lf 16040452239)) (node (lf 8781650092016033906830) (lf 963880277192114248) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 1004423677276291154) (lf 16040943823) (lf 16040943823))) (node (node (lf 87970662170764) (lf 3506557) (lf 9002956955159259398182) (lf 87970662170764)) (node (lf 9076653869361651925142) (lf 1135019264605519896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104419557713690646) (lf 105012755791880) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 70926621122665) (lf 891806189405683720) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14698127515) (lf 963872585778118714) (lf 7969885260326791331908) (lf 14698127515)) (node (lf 680003) (lf 9298140883638609985564) (lf 680003) (lf 680003)) (node (lf 8191345281055680184474) (lf 1004403881905946644) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056383) (lf 7231862344203410636812) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1204359) (lf 3359023) (lf 7969759133148945661972) (lf 1204359)) (node (lf 1351813) (lf 8043564121643404345360) (lf 1351813) (lf 1351813)) (node (lf 129207314800843) (lf 927843783457488954) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449927719) (lf 105015306682418) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155085) (lf 3391835) (lf 7305793448880598712356) (lf 1155085)) (node (lf 63225878437907) (lf 981870486713761816) (lf 63225878437907) (lf 63225878437907)) (node (lf 1728595) (lf 8855365009061525962828) (lf 1728595) (lf 1728595)) (node (lf 8255332435) (lf 738667307118723080) (lf 8255332435) (lf 8255332435))) (node (node (lf 14161240211) (lf 900827137522073616) (lf 828755796904312874) (lf 14161240211)) (node (lf 1581241) (lf 1117012562409111576) (lf 1581241) (lf 1581241)) (node (lf 5973401685) (lf 108864469516296) (lf 5973401685) (lf 5973401685)) (node (lf 1153058410315284664) (lf 909828284765110280) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 86322065875085) (lf 1135012670153392192) (lf 909835983359918150) (lf 86322065875085)) (node (lf 918844288368394372) (lf 7527172397661583638574) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6241755165) (lf 860280998322323492) (lf 6241755165) (lf 6241755165)) (node (lf 8657969217) (lf 747674510937079820) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483200005) (lf 3359035) (lf 7969876226739257507860) (lf 2483200005)) (node (lf 1368229) (lf 7379562399781945344016) (lf 1368229) (lf 1368229)) (node (lf 5167996941) (lf 7600977398250670227520) (lf 5167996941) (lf 5167996941)) (node (lf 13282196226605860028488) (lf 891820491177246788) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 918813498284261508) (lf 3342691) (lf 945846088681275428) (lf 918813498284261508)) (node (lf 16443187379) (lf 100061195714584) (lf 16443187379) (lf 16443187379)) (node (lf 981902380672499858) (lf 981897974504915022) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727329415253) (lf 801722100888010760) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1677910035) (lf 13086916632) (lf 7305739413381651562546) (lf 1677910035)) (node (lf 9224227823600260169882) (lf 7379562406379015110684) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973286937) (lf 1004392886252634124) (lf 5973286937) (lf 5973286937)) (node (lf 16846250203) (lf 108858631045128) (lf 16846250203) (lf 16846250203))) (node (node (lf 270363) (lf 1117004868713644108) (lf 9003002018643323879512) (lf 270363)) (node (lf 118211393151111) (lf 9298239972726016966702) (lf 118211393151111) (lf 118211393151111)) (node (lf 1827031) (lf 972882533879054372) (lf 1827031) (lf 1827031)) (node (lf 3318163) (lf 7305739392490930634764) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764917767) (lf 3227973) (lf 1098959680724336660) (lf 4764917767)) (node (lf 2885984269) (lf 7600977371862391160848) (lf 2885984269) (lf 2885984269)) (node (lf 112713499443340) (lf 9298140903429819285568) (lf 112713499443340) (lf 112713499443340)) (node (lf 925797) (lf 1004418178912763974) (lf 925797) (lf 925797))) (node (node (lf 13892722831) (lf 3195253) (lf 7231952430489609371686) (lf 13892722831)) (node (lf 16443023509) (lf 1116998268757737496) (lf 16443023509) (lf 16443023509)) (node (lf 51133264076821) (lf 1135026961187029076) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147479) (lf 945846087204503560) (lf 8121147479) (lf 8121147479))) (node (node (lf 48929945329673) (lf 1116982328255512604) (lf 7969885253729721565240) (lf 48929945329673)) (node (lf 1564859) (lf 918820091528314908) (lf 1564859) (lf 1564859)) (node (lf 67626072694859) (lf 1004418175020449804) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249050845) (lf 6124985642184786214924) (lf 17249050845) (lf 17249050845))) (node (node (lf 1237135) (lf 138549404860500) (lf 1237135) (lf 1237135)) (node (lf 5973286981) (lf 9150485880549023481910) (lf 5973286981) (lf 5973286981)) (node (lf 1876163) (lf 1004411579695415334) (lf 1876163) (lf 1876163)) (node (lf 3277077) (lf 891789699013197836) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548869) (lf 3227941) (lf 8117306064141126238228) (lf 548869)) (node (lf 1335331) (lf 7379400270195359711248) (lf 1335331) (lf 1335331)) (node (lf 58829174300683) (lf 7379562422871689527354) (lf 58829174300683) (lf 58829174300683)) (node (lf 7852564549) (lf 1004423674591936554) (lf 7852564549) (lf 7852564549))) (node (node (lf 5033287691) (lf 3162451) (lf 7231925407792333471780) (lf 5033287691)) (node (lf 8781505959233624260750) (lf 9298140877041540218896) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 925775) (lf 1135017065582329928) (lf 925775) (lf 925775)) (node (lf 16040714415) (lf 1099000918718709842) (lf 16040714415) (lf 16040714415))) (node (node (lf 3422724115) (lf 3408255) (lf 990883184466690086) (lf 3422724115)) (node (lf 35737953558553) (lf 1080977167783411736) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804250415303) (lf 105014366601224) (lf 135804250415303) (lf 135804250415303)) (node (lf 70926621024313) (lf 93465468026888) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 14698111115) (lf 1135009371618508858) (lf 909834883848290372) (lf 14698111115)) (node (lf 1728707) (lf 7084369475098456277038) (lf 1728707) (lf 1728707)) (node (lf 1810525) (lf 1004413777510744084) (lf 1810525) (lf 1810525)) (node (lf 1958111) (lf 7969732107153134878732) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1335435) (lf 3162419) (lf 801722104512135188) (lf 1335435)) (node (lf 30239724199943) (lf 7084369458605781860368) (lf 30239724199943) (lf 30239724199943)) (node (lf 8043708269824413548682) (lf 1080966172667183162) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911015) (lf 882810542673657912) (lf 16040911015) (lf 16040911015))) (node (node (lf 1946263557) (lf 3318163) (lf 882795693897973796) (lf 1946263557)) (node (lf 11289920815357025861650) (lf 819750793317302296) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 63228026216531) (lf 1080976068271833164) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846332147) (lf 828739301008310280) (lf 16846332147) (lf 16846332147))) (node (node (lf 15944596496403) (lf 963859940119330832) (lf 8117450191423830261802) (lf 15944596496403)) (node (lf 32439015923739) (lf 1135043453861691416) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973401673) (lf 115461539381256) (lf 5973401673) (lf 5973401673)) (node (lf 1153058410180837560) (lf 101162049536008) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 121506572230797) (lf 109964249694280) (lf 9003002008747719229510) (lf 121506572230797)) (node (lf 1630279) (lf 918829987132964910) (lf 1630279) (lf 1630279)) (node (lf 68725718556701) (lf 828752495617966116) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249018097) (lf 7231889365801174908940) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11074117765) (lf 3506491) (lf 8117459186528457113620) (lf 11074117765)) (node (lf 12349391012) (lf 7896071233846752313360) (lf 12349391012) (lf 12349391012)) (node (lf 761933) (lf 9298077853035035983936) (lf 761933) (lf 761933)) (node (lf 876587) (lf 945863686705791044) (lf 876587) (lf 876587))) (node (node (lf 1171471) (lf 3260777) (lf 9002983975657512042532) (lf 1171471)) (node (lf 12013838485) (lf 864793387331960856) (lf 12013838485) (lf 12013838485)) (node (lf 51133264076883) (lf 8043744299713359953998) (lf 51133264076883) (lf 51133264076883)) (node (lf 13724918087124272316500) (lf 945837291111350280) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3691175955) (lf 136350381572120) (lf 909824988243640370) (lf 3691175955)) (node (lf 16980074653) (lf 8043645193033766928412) (lf 16980074653) (lf 16980074653)) (node (lf 136354006221000) (lf 1004396184787566604) (lf 136354006221000) (lf 136354006221000)) (node (lf 2072701) (lf 111057654333448) (lf 2072701) (lf 2072701))) (node (node (lf 221199) (lf 981897979403911246) (lf 221199) (lf 221199)) (node (lf 8486466154191170060422) (lf 9150422830154240180278) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1585337443753328672) (lf 105014367158308) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3211529) (lf 8117396131735627300876) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3162439) (lf 7305658340891777351716) (lf 13355835527)) (node (lf 164929563033612) (lf 8855355968876922372112) (lf 164929563033612) (lf 164929563033612)) (node (lf 1695823) (lf 7600977402648716738632) (lf 1695823) (lf 1695823)) (node (lf 1024077) (lf 108864469794886) (lf 1024077) (lf 1024077))) (node (node (lf 13892706439) (lf 3342709) (lf 828753597881057318) (lf 13892706439)) (node (lf 31339772796951) (lf 109956800512024) (lf 31339772796951) (lf 31339772796951)) (node (lf 64327672045637) (lf 8855419057754612645974) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130803) (lf 1098968476816801800) (lf 16712130803) (lf 16712130803))) (node (node (lf 84628054252200188107210760) (lf 1080959579020197934) (lf 7969903268128231079992) (lf 84628054252200188107210760)) (node (lf 1441187619047669792) (lf 9150503880653881835548) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 12765696388745191374874) (lf 105012756545548) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1056879) (lf 7231790286609372577804) (lf 1056879) (lf 1056879))) (node (node (lf 1826959) (lf 1135026963804553306) (lf 1826959) (lf 1826959)) (node (lf 48933166948361) (lf 8855355989767643299894) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892547) (lf 1004421475300212774) (lf 1892547) (lf 1892547)) (node (lf 3424537) (lf 945832894541742092) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 286739) (lf 3162407) (lf 7231871355800711905300) (lf 286739)) (node (lf 417827) (lf 8043483056850111528976) (lf 417827) (lf 417827)) (node (lf 99740291179273090748661770) (lf 9150449853951027707962) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443547813) (lf 882810542271004722) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476770955) (lf 3342675) (lf 9002812838871671652388) (lf 11476770955)) (node (lf 1581201) (lf 783712100156669976) (lf 1581201) (lf 1581201)) (node (lf 5167980561) (lf 8855419050058031251528) (lf 5167980561) (lf 5167980561)) (node (lf 925807) (lf 122610042863704) (lf 925807) (lf 925807))) (node (node (lf 5570453523) (lf 89619861889040) (lf 7748434245155675324458) (lf 5570453523)) (node (lf 1405158271937331224) (lf 119852807913496) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 118211661586583) (lf 122606686879752) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775554777) (lf 909824986230177800) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 51129237069837) (lf 927847087293972544) (lf 9002956971651933814852) (lf 51129237069837)) (node (lf 97926681079912863791333380) (lf 837765193840148526) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6241869853) (lf 1004421474092253204) (lf 6241869853) (lf 6241869853)) (node (lf 8658067577) (lf 6272640659568023879692) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1089541) (lf 3326259) (lf 7453313349478921994260) (lf 1089541)) (node (lf 12282355879) (lf 8855256889685120040976) (lf 12282355879) (lf 12282355879)) (node (lf 1679437) (lf 7527172407557188288576) (lf 1679437) (lf 1679437)) (node (lf 1108016365720617126) (lf 1004418177973239864) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112709673787531) (lf 3490145) (lf 8117459195324550135844) (lf 112709673787531)) (node (lf 16308986035) (lf 95663149137944) (lf 16308986035) (lf 16308986035)) (node (lf 102157552558725185994768402) (lf 9150548943038434689100) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880243) (lf 945832893064773640) (lf 16577880243) (lf 16577880243))) (node (node (lf 46730922074117) (lf 1134996725959720976) (lf 909820590197129258) (lf 46730922074117)) (node (lf 11585104751532957843482) (lf 9297942725255005323292) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 66526426882073) (lf 122610311200776) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389615675) (lf 945863679390810120) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805813389) (lf 1080973874818842696) (lf 9003002010946742485066) (lf 10805813389)) (node (lf 98531217785703672605851654) (lf 963865983540953134) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139103053652125) (lf 1004410480049553444) (lf 139103053652125) (lf 139103053652125)) (node (lf 3162371) (lf 765688909446594572) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221798021) (lf 3408193) (lf 8117513229723985657876) (lf 13221798021)) (node (lf 7181033515) (lf 9298023783451228373008) (lf 7181033515) (lf 7181033515)) (node (lf 51132458639373) (lf 9150512907644345892928) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943819) (lf 1004423676336767044) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154239499) (lf 3195245) (lf 6567806593440074252326) (lf 3154239499)) (node (lf 1515669) (lf 1116994970222805016) (lf 1515669) (lf 1515669)) (node (lf 51132995625029) (lf 9150666037728258162766) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980549875) (lf 1098959680723648520) (lf 16980549875) (lf 16980549875))) (node (node (lf 14429642899) (lf 864780749122306076) (lf 7453367412465659838520) (lf 14429642899)) (node (lf 2072733) (lf 7527172387765978988572) (lf 2072733) (lf 2072733)) (node (lf 136354006221000) (lf 1004403881369075724) (lf 136354006221000) (lf 136354006221000)) (node (lf 8658067573) (lf 1098993765584617480) (lf 8658067573) (lf 8658067573))) (node (node (lf 1319063) (lf 1135020366734786638) (lf 1319063) (lf 1319063)) (node (lf 57729259987013) (lf 864791189650931766) (lf 57729259987013) (lf 57729259987013)) (node (lf 942183) (lf 860280998456541222) (lf 942183) (lf 942183)) (node (lf 3326217) (lf 7453367388276404027404) (lf 3326217) (lf 3326217)))) (node (node (node (lf 891803995751956615) (lf 3293511) (lf 747687705076613156) (lf 891803995751956615)) (node (lf 11142328850567594852390) (lf 7896134284241535614992) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 61028197556295) (lf 9150503904843137646664) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449960527) (lf 972888583004946506) (lf 7449960527) (lf 7449960527))) (node (node (lf 9346855575561) (lf 3449251) (lf 8117450189224807006246) (lf 9346855575561)) (node (lf 93696104730989123407855654) (lf 1117002666804314136) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762089264516544363790356) (lf 9298276025712291807322) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880279) (lf 882796790993436680) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107144219) (lf 1080971125167358006) (lf 7969939296925250109496) (lf 6107144219)) (node (lf 1581241) (lf 8855364982673246896156) (lf 1581241) (lf 1581241)) (node (lf 121510733439131) (lf 860277698713649172) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105595) (lf 7969660049559096819724) (lf 2105595) (lf 2105595))) (node (node (lf 2214830097) (lf 819734300642705424) (lf 2214830097) (lf 2214830097)) (node (lf 7047028745) (lf 8855364996966898057270) (lf 7047028745) (lf 7047028745)) (node (lf 1925283) (lf 1099000915765919782) (lf 1925283) (lf 1925283)) (node (lf 3391773) (lf 9002983962463372509196) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 747678908983590932) (lf 1204357)) (node (lf 1466531) (lf 7084333429808762830864) (lf 1466531) (lf 1466531)) (node (lf 113813212455051) (lf 8855337977568157040698) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449944167) (lf 1004418177570586674) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476885643) (lf 3424599) (lf 7969822192339821985828) (lf 11476885643)) (node (lf 1466419) (lf 900805692213133336) (lf 1466419) (lf 1466419)) (node (lf 925769) (lf 9298239987019668127816) (lf 925769) (lf 925769)) (node (lf 17181843694) (lf 1099000919389798492) (lf 17181843694) (lf 17181843694))) (node (node (lf 14161191059) (lf 819744752043212816) (lf 7305739408983605051434) (lf 14161191059)) (node (lf 1515703) (lf 1080981565829988376) (lf 1515703) (lf 1515703)) (node (lf 9076798002144061571222) (lf 105015708942344) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956283577) (lf 97863514603528) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10478164982626875818004) (lf 981890282822516800) (lf 990899677141106756) (lf 10478164982626875818004)) (node (lf 112713432342661) (lf 864786791604420654) (lf 112713432342661) (lf 112713432342661)) (node (lf 6241820749) (lf 1098983322371915796) (lf 6241820749) (lf 6241820749)) (node (lf 8658034801) (lf 7305658327697637818380) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630585349) (lf 3178809) (lf 828743702276407316) (lf 4630585349)) (node (lf 15503646887) (lf 837748701165731856) (lf 15503646887) (lf 15503646887)) (node (lf 5167996997) (lf 8043681241621995257920) (lf 5167996997) (lf 5167996997)) (node (lf 13282196226605860044900) (lf 105015709335608) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 112710479126669) (lf 3195235) (lf 8117477209723059650596) (lf 112710479126669)) (node (lf 133603213598867) (lf 864791188308672536) (lf 133603213598867) (lf 133603213598867)) (node (lf 120410953375891) (lf 9150666036628746534988) (lf 120410953375891) (lf 120410953375891)) (node (lf 9224480056519836713138) (lf 1098955282677071880) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537312403) (lf 109962102112280) (lf 9002983978956046925866) (lf 10537312403)) (node (lf 12550758555) (lf 9150404801462079504412) (lf 12550758555) (lf 12550758555)) (node (lf 66526426865737) (lf 134155384815624) (lf 66526426865737) (lf 66526426865737)) (node (lf 16980599019) (lf 1098986069003108360) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572181645) (lf 112155823800355) (lf 990907373722501202) (lf 121506572181645)) (node (lf 113812943986823) (lf 1135002771931168814) (lf 113812943986823) (lf 113812943986823)) (node (lf 1135028616763637916) (lf 909832139095752740) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3227907) (lf 7969795157547918180364) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1543577607) (lf 3522881) (lf 972858890352525332) (lf 1543577607)) (node (lf 1053944579064422562) (lf 8043681215233716191248) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 121509793849485) (lf 1116998268757901376) (lf 121509793849485) (lf 121509793849485)) (node (lf 15772246187) (lf 1099000917779185732) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301985295) (lf 3211631) (lf 765703203097755686) (lf 5301985295)) (node (lf 16443187349) (lf 105558753935384) (lf 16443187349) (lf 16443187349)) (node (lf 46734814781461) (lf 1117010363385823316) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549861) (lf 828752495148040200) (lf 16980549861) (lf 16980549861))) (node (node (lf 963870385950048390) (lf 89620667334684) (lf 882806689014251576) (lf 963870385950048390)) (node (lf 516155) (lf 8855337961075482624028) (lf 516155) (lf 516155)) (node (lf 67626206978131) (lf 891817738975625228) (lf 67626206978131) (lf 67626206978131)) (node (lf 139105067245789) (lf 120953259130888) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1269911) (lf 131952334995540) (lf 1269911) (lf 1269911)) (node (lf 4899528713) (lf 7600959378354602573878) (lf 4899528713) (lf 4899528713)) (node (lf 106994141370981130044981282) (lf 1004403883113906214) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457297) (lf 882782499758440460) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9740205138888510980100) (lf 3244363) (lf 7231889378995314442276) (lf 9740205138888510980100)) (node (lf 11745452175) (lf 9298086833846011674640) (lf 11745452175) (lf 11745452175)) (node (lf 1071978770998051014) (lf 8043708267617806041160) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194347) (lf 122609103339594) (lf 16175194347) (lf 16175194347))) (node (node (lf 2214731785) (lf 3219847) (lf 8117459196424061763622) (lf 2214731785)) (node (lf 135801968418983) (lf 963882476215304216) (lf 135801968418983) (lf 135801968418983)) (node (lf 47834326425623) (lf 122608834625599) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577650871) (lf 1098969576328445960) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107389979) (lf 900822184887869498) (lf 972878681561825336) (lf 6107389979)) (node (lf 12953526433) (lf 1134992876326518812) (lf 12953526433) (lf 12953526433)) (node (lf 138003407855819) (lf 860280997248581652) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105535) (lf 6125057699778824273932) (lf 2105535) (lf 2105535))) (node (node (lf 4362346521) (lf 927820693310210064) (lf 4362346521) (lf 4362346521)) (node (lf 118760746303684) (lf 1116992771199762486) (lf 118760746303684) (lf 118760746303684)) (node (lf 1876069) (lf 1004410480452206634) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 6272631656766815633428) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90117) (lf 3522847) (lf 7453223277486374420500) (lf 90117)) (node (lf 10805813393) (lf 1116971880478343184) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 9150666024534118629430) (lf 1663051) (lf 1663051)) (node (lf 958565) (lf 972882534281707562) (lf 958565) (lf 958565))) (node (node (lf 2885787659) (lf 3211601) (lf 8117333094534983532580) (lf 2885787659)) (node (lf 96218744414351) (lf 8043744265628499492880) (lf 96218744414351) (lf 96218744414351)) (node (lf 647245) (lf 981894675970031688) (lf 647245) (lf 647245)) (node (lf 16040943791) (lf 115461539561554) (lf 16040943791) (lf 16040943791))) (node (node (lf 1204243) (lf 3539325) (lf 8117540261217354580006) (lf 1204243)) (node (lf 9076653869361651826838) (lf 113255335444504) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748167) (lf 122604941836296) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528306077785) (lf 909820588183601160) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12550627475) (lf 981886984287633466) (lf 8117459212916736180292) (lf 12550627475)) (node (lf 1614019) (lf 9150666010240467468316) (lf 1614019) (lf 1614019)) (node (lf 9224371956933029675162) (lf 882810540257738772) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023663) (lf 7305649320498383061004) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335431) (lf 3408175) (lf 8117333085738890510356) (lf 1335431)) (node (lf 1876133) (lf 8855220860888101011472) (lf 1876133) (lf 1876133)) (node (lf 129206509461643) (lf 8855364999165921312826) (lf 129206509461643) (lf 129206509461643)) (node (lf 7986798631) (lf 122607492726834) (lf 7986798631) (lf 7986798631))) (node (node (lf 1140957189) (lf 3440987) (lf 7748515306650433257508) (lf 1140957189)) (node (lf 11289668611578869858322) (lf 1080949679992307736) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 50033618231379) (lf 9150512914241415659596) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255332403) (lf 747674506507681800) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161436819) (lf 918823943845543952) (lf 9002839863767970807850) (lf 14161436819)) (node (lf 2039993) (lf 1135026961187029016) (lf 2039993) (lf 2039993)) (node (lf 48934106603593) (lf 122608834625544) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445854497302812229816) (lf 945857082320945160) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10537361557) (lf 918844286085726280) (lf 8117513257211776352326) (lf 10537361557)) (node (lf 8412634141899923931268) (lf 900815588623450158) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8389369885) (lf 1004396186398179364) (lf 8389369885) (lf 8389369885)) (node (lf 1056833) (lf 9002758782482003574796) (lf 1056833) (lf 1056833)))) (node (node (node (lf 4630683653) (lf 3391803) (lf 8117450179329202356244) (lf 4630683653)) (node (lf 12416508069) (lf 7527136352371890192400) (lf 12416508069) (lf 12416508069)) (node (lf 6241755205) (lf 918839882737614912) (lf 6241755205) (lf 6241755205)) (node (lf 1925227) (lf 1004411581708681284) (lf 1925227) (lf 1925227))) (node (node (lf 918820095555379338) (lf 3178857) (lf 9002956954059747770404) (lf 918820095555379338)) (node (lf 1466533) (lf 981884780365135896) (lf 1466533) (lf 1466533)) (node (lf 1089988771729391762) (lf 1080977167783460942) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867093) (lf 828743699054886920) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1677910023) (lf 117658683621400) (lf 828760194950823986) (lf 1677910023)) (node (lf 1581243) (lf 7527136358968959959068) (lf 1581243) (lf 1581243)) (node (lf 8120901657) (lf 860278797688422412) (lf 8120901657) (lf 8120901657)) (node (lf 16846250171) (lf 1098987168514752520) (lf 16846250171) (lf 16846250171))) (node (node (lf 270359) (lf 1135019267223158860) (lf 1098997064119681112) (lf 270359)) (node (lf 8486466157489772093634) (lf 7084387493895012302902) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1827023) (lf 1004421475165995044) (lf 1827023) (lf 1827023)) (node (lf 3326211) (lf 7453313345080875483148) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4765048839) (lf 3260741) (lf 6272640672762163413028) (lf 4765048839)) (node (lf 352293) (lf 918813494458548240) (lf 352293) (lf 352293)) (node (lf 120960038027404) (lf 9150666030031676768320) (lf 120960038027404) (lf 120960038027404)) (node (lf 1024113) (lf 972886383981690950) (lf 1024113) (lf 1024113))) (node (node (lf 11745222795) (lf 3228021) (lf 7305739406784581795878) (lf 11745222795)) (node (lf 1098979476094877844) (lf 1135012667535654936) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 64327403610181) (lf 1117024657037197396) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121147447) (lf 972867685371379720) (lf 8121147447) (lf 8121147447))) (node (node (lf 48932092846101) (lf 1134996726765027356) (lf 8117459206319666413624) (lf 48932092846101)) (node (lf 1564855) (lf 7896125283639350624284) (lf 1564855) (lf 1564855)) (node (lf 50033349713947) (lf 972882532268441612) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980549853) (lf 6272559594774731063308) (lf 16980549853) (lf 16980549853))) (node (node (lf 1564823) (lf 1117010366271782998) (lf 1564823) (lf 1564823)) (node (lf 7047028805) (lf 9298059833138968330294) (lf 7047028805) (lf 7047028805)) (node (lf 1876131) (lf 1004413778718703654) (lf 1876131) (lf 1876131)) (node (lf 3293461) (lf 7969903243938975268876) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 90119) (lf 3260709) (lf 738671709728833556) (lf 90119)) (node (lf 303139) (lf 7526974222785304559632) (lf 303139) (lf 303139)) (node (lf 58829979607051) (lf 7527136375461634375738) (lf 58829979607051) (lf 58829979607051)) (node (lf 7852564517) (lf 105014769811498) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033517067) (lf 3227987) (lf 7305712384087305895972) (lf 5033517067)) (node (lf 1581231) (lf 9150666003643397701648) (lf 1581231) (lf 1581231)) (node (lf 647185) (lf 8855401035659521736776) (lf 647185) (lf 647185)) (node (lf 8855513644349823500462) (lf 990910678095855704) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570207763) (lf 3441023) (lf 9003001991155533185062) (lf 5570207763)) (node (lf 66524816023607) (lf 1117005965339246616) (lf 66524816023607) (lf 66524816023607)) (node (lf 119311441649815) (lf 122606552645640) (lf 119311441649815) (lf 119311441649815)) (node (lf 66527500640313) (lf 1098971775351734280) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698373275) (lf 900825489529700416) (lf 7969939303522319876164) (lf 14698373275)) (node (lf 1613893) (lf 7379517380278345973806) (lf 1613893) (lf 1613893)) (node (lf 6241869909) (lf 945860935041040404) (lf 6241869909) (lf 6241869909)) (node (lf 1958079) (lf 8117306059743079727116) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597579) (lf 3195187) (lf 9002812830075578630164) (lf 1597579)) (node (lf 56628540137479) (lf 7379517363785671557136) (lf 56628540137479) (lf 56628540137479)) (node (lf 8634004080183119200394) (lf 9150566947541339553850) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577781959) (lf 1004410481391730744) (lf 16577781959) (lf 16577781959))) (node (node (lf 5167620109) (lf 3375457) (lf 9002893903664964468772) (lf 5167620109)) (node (lf 12550856883) (lf 864786790262095896) (lf 12550856883) (lf 12550856883)) (node (lf 50033618214931) (lf 1117004865827668044) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662547) (lf 882782497342062600) (lf 16443662547) (lf 16443662547))) (node (node (lf 46730922074131) (lf 981874338628845584) (lf 882798992432857130) (lf 46730922074131)) (node (lf 11584834533905444192282) (lf 7379481341585722294300) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 8120901719) (lf 122609640030216) (lf 8120901719) (lf 8120901719)) (node (lf 2056315) (lf 1098979471933243400) (lf 2056315) (lf 2056315))) (node (node (lf 14832345243) (lf 963880284506996808) (lf 1098987168515031110) (lf 14832345243)) (node (lf 47833655336967) (lf 8855355985369596788782) (lf 47833655336967) (lf 47833655336967)) (node (lf 139103053766861) (lf 860288694903832612) (lf 139103053766861) (lf 139103053766861)) (node (lf 17249018049) (lf 7305676342096147333132) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221601413) (lf 3522875) (lf 891794097059708948) (lf 13221601413)) (node (lf 1400875) (lf 8043645186436697161744) (lf 1400875) (lf 1400875)) (node (lf 6241755149) (lf 927847081992372288) (lf 6241755149) (lf 6241755149)) (node (lf 7449960523) (lf 1004418178778546244) (lf 7449960523) (lf 7449960523))) (node (node (lf 1140973575) (lf 3309929) (lf 990882084955062308) (lf 1140973575)) (node (lf 16443138213) (lf 900822184887795736) (lf 16443138213) (lf 16443138213)) (node (lf 48933972369477) (lf 8855401038958056620110) (lf 48933972369477) (lf 48933972369477)) (node (lf 13724936101522781798484) (lf 972858889278226440) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5838659603) (lf 136352529055768) (lf 972875383026942002) (lf 5838659603)) (node (lf 1581213) (lf 8855301932278463594524) (lf 1581213) (lf 1581213)) (node (lf 14564376776) (lf 860285394758287372) (lf 14564376776) (lf 14564376776)) (node (lf 8389615733) (lf 972892974139195400) (lf 8389615733) (lf 8389615733))) (node (node (lf 188431) (lf 1080977167783411747) (lf 188431) (lf 188431)) (node (lf 8486466157489704943750) (lf 7379562420672666271798) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 843877) (lf 122606553202724) (lf 843877) (lf 843877)) (node (lf 3227913) (lf 828739304229896204) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208417415) (lf 3211591) (lf 7453232293481722200100) (lf 11208417415)) (node (lf 1433647) (lf 9150503874056812068880) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 918844280784126024) (lf 5302214727) (lf 5302214727)) (node (lf 13429788193594113032268) (lf 122608834904134) (lf 13429788193594113032268) (lf 13429788193594113032268))) (node (node (lf 13892968591) (lf 3252619) (lf 9002839861568947552294) (lf 13892968591)) (node (lf 65424767508531) (lf 963880277192015896) (lf 65424767508531) (lf 65424767508531)) (node (lf 51132995510293) (lf 9298239994716249522262) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 765703198936973320) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 1135002774548742190) (lf 8117477220718175928376) (lf 1269787)) (node (lf 11806492703664705568800) (lf 9298077833243826683932) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 12765696388745191309338) (lf 122604942589964) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1007735) (lf 7305577262904345001996) (lf 1007735) (lf 1007735))) (node (node (lf 8191210140627507527822) (lf 1117024657037197347) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729259970569) (lf 9150503894947532996662) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892515) (lf 1004423674323501094) (lf 1892515) (lf 1892515)) (node (lf 3490073) (lf 9002956940865608237068) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 7305658332095684329492) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 8855139796094808195088) (lf 1351843) (lf 1351843)) (node (lf 99740291233316286277107722) (lf 7527172404258653405242) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15369543845) (lf 1004410480989077554) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624254603) (lf 3424597) (lf 7231952429390097743908) (lf 13624254603)) (node (lf 1974465) (lf 819740897712504856) (lf 1974465) (lf 1974465)) (node (lf 925773) (lf 9150566955237920948296) (lf 925773) (lf 925773)) (node (lf 7584211049) (lf 1098997069152944216) (lf 7584211049) (lf 7584211049))) (node (node (lf 10134659219) (lf 138549404860483) (lf 7969795174040592597034) (lf 10134659219)) (node (lf 1405189058732695606) (lf 131948912214040) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 135804116066455) (lf 105014769303560) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775554745) (lf 945853783786012680) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 51129505521677) (lf 927848738507571264) (lf 8117540277710028996676) (lf 51129505521677)) (node (lf 97926681115941660810297348) (lf 8855274920576303972398) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68725718605909) (lf 1004423673115541524) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067569) (lf 6567788564747913576460) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 872488965) (lf 3359031) (lf 7748461254658811691028) (lf 872488965)) (node (lf 11745419399) (lf 9150404794865009737744) (lf 11745419399) (lf 11745419399)) (node (lf 5167996997) (lf 7600959383852160712768) (lf 5167996997) (lf 5167996997)) (node (lf 66527500755017) (lf 972882535221231672) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112710479093899) (lf 3514795) (lf 891802893152731172) (lf 112710479093899)) (node (lf 102816619585683) (lf 1080959575597105176) (lf 102816619585683) (lf 102816619585683)) (node (lf 102158438002440724053245970) (lf 9298122895628379537484) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315731) (lf 972854491231649800) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182728842672787832836) (lf 89620666875928) (lf 8117513241818613563434) (lf 10182728842672787832836)) (node (lf 12550824107) (lf 7084369465202851627036) (lf 12550824107) (lf 12550824107)) (node (lf 5973385289) (lf 12818645000) (lf 5973385289) (lf 5973385289)) (node (lf 8255266907) (lf 972885277557686280) (lf 8255266907) (lf 8255266907))) (node (node (lf 121506840682637) (lf 1117002671837872200) (lf 1098989367538286666) (lf 121506840682637)) (node (lf 98531217821732469624815622) (lf 981880382318870574) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 138553297944780) (lf 891802890870972452) (lf 138553297944780) (lf 138553297944780)) (node (lf 3187075) (lf 9002776796880513089548) (lf 3187075) (lf 3187075)))) (node (node (node (lf 882795696851353733) (lf 3440961) (lf 945837292588253204) (lf 882795696851353733)) (node (lf 129204361715851) (lf 7527172381168909221904) (lf 129204361715851) (lf 129204361715851)) (node (lf 5167947789) (lf 9298086860234290741312) (lf 5167947789) (lf 5167947789)) (node (lf 16040943787) (lf 107764958167108) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301723147) (lf 3244397) (lf 6789167522324991524902) (lf 5301723147)) (node (lf 2007225) (lf 900825483422728216) (lf 2007225) (lf 2007225)) (node (lf 64327672045651) (lf 9298239990318203011150) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028069) (lf 747687700647411720) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282159239) (lf 900809546141335580) (lf 7748515317645549535288) (lf 12282159239)) (node (lf 138551351525532) (lf 7600959364060951412764) (lf 138551351525532) (lf 138551351525532)) (node (lf 16644776136) (lf 882810539720867852) (lf 16644776136) (lf 16644776136)) (node (lf 70926889558109) (lf 990910671452045320) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1319055) (lf 117660831105108) (lf 1319055) (lf 1319055)) (node (lf 40136939708425) (lf 8855301946572114755638) (lf 40136939708425) (lf 40136939708425)) (node (lf 843811) (lf 860285396503117862) (lf 843811) (lf 843811)) (node (lf 3244301) (lf 7748515293456293724172) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13745036271623) (lf 3342663) (lf 9002758795676143108132) (lf 13745036271623)) (node (lf 11142328850567594852366) (lf 8043708236831480463376) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12322920480632667160590) (lf 9298077857433082495048) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7449960495) (lf 1004421477716131914) (lf 7449960495) (lf 7449960495))) (node (node (lf 1140973577) (lf 3506553) (lf 882796793409601574) (lf 1140973577)) (node (lf 93696104730989123407855638) (lf 1135017065582231576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 9298276037806919712880) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 909818389160312840) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959644179) (lf 1135007172595253302) (lf 8117513249515194957880) (lf 3959644179)) (node (lf 17248559289) (lf 981870486714220572) (lf 17248559289) (lf 17248559289)) (node (lf 138003542139083) (lf 1004392886789505044) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105591) (lf 8117234002149041668108) (lf 2105591) (lf 2105591))) (node (node (lf 4362346525) (lf 864770297587499024) (lf 4362346525) (lf 4362346525)) (node (lf 57730333745161) (lf 9150512902146787754038) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990851) (lf 860285396771553322) (lf 1990851) (lf 1990851)) (node (lf 3473693) (lf 990868890815528972) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 9002758786880050085908) (lf 1335429)) (node (lf 1351717) (lf 7527055287578597376016) (lf 1351717) (lf 1351717)) (node (lf 129207314784459) (lf 9150485882748046737466) (lf 129207314784459) (lf 129207314784459)) (node (lf 7986815079) (lf 972882534818578482) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624369291) (lf 3490135) (lf 8117396144929766834212) (lf 13624369291)) (node (lf 32439284424723) (lf 918820090991050776) (lf 32439284424723) (lf 32439284424723)) (node (lf 598033) (lf 9298276015816687157320) (lf 598033) (lf 598033)) (node (lf 1990771) (lf 134153237332072) (lf 1990771) (lf 1990771))) (node (node (lf 12013723795) (lf 837759150552727568) (lf 7453313361573549899818) (lf 12013723795)) (node (lf 16711622839) (lf 1117010363385823256) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061472918) (lf 122607894986760) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641107641) (lf 1098976173398310920) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10478164982626875817996) (lf 1080969471201927232) (lf 9003002007648207601732) (lf 10478164982626875817996)) (node (lf 125907571875973) (lf 8855301942174068244526) (lf 125907571875973) (lf 125907571875973)) (node (lf 8389369941) (lf 1099000914557960212) (lf 8389369941) (lf 8389369941)) (node (lf 1056889) (lf 7748380185467472363532) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1409392645) (lf 3211577) (lf 9002839851673342902292) (lf 1409392645)) (node (lf 15503515783) (lf 8855274904083629555728) (lf 15503515783) (lf 15503515783)) (node (lf 42336231399437) (lf 8855337980866691924032) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282160193960349040712) (lf 122607895380024) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112710479093893) (lf 3228003) (lf 909817291662245924) (lf 112710479093893)) (node (lf 8929061901273685835922) (lf 900819985864507416) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 133605092909203) (lf 9298239989218691383372) (lf 133605092909203) (lf 133605092909203)) (node (lf 2007157) (lf 738671705165299720) (lf 2007157) (lf 2007157))) (node (node (lf 10537312389) (lf 109964249595928) (lf 990885383489945642) (lf 10537312389)) (node (lf 16845856939) (lf 9297978754052024352796) (lf 16845856939) (lf 16845856939)) (node (lf 48933972287513) (lf 860268902083624972) (lf 48933972287513) (lf 48933972287513)) (node (lf 16980599003) (lf 945864778902454280) (lf 16980599003) (lf 16980599003))) (node (node (lf 14832345237) (lf 112161125466188) (lf 9003002015344788996178) (lf 14832345237)) (node (lf 127008023060679) (lf 8855401021365870575662) (lf 127008023060679) (lf 127008023060679)) (node (lf 1135028616763637916) (lf 1004413778584485924) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3260675) (lf 801717706465624076) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 9002983966861419020308) (lf 2617319431)) (node (lf 1053937981793255562) (lf 8855337954478412857360) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 121509793800333) (lf 1135012667535818816) (lf 121509793800333) (lf 121509793800333)) (node (lf 1126030764498567338) (lf 909835989198389318) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 9731956875) (lf 3285391) (lf 6789203551122010554406) (lf 9731956875)) (node (lf 1351829) (lf 963875879145439256) (lf 1351829) (lf 1351829)) (node (lf 64327135158293) (lf 1135024762163740756) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982863588) (lf 882795691481792520) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13745439023113) (lf 963859940924637212) (lf 9002893914660080746552) (lf 13745439023113)) (node (lf 516151) (lf 9150485866255372320796) (lf 516151) (lf 516151)) (node (lf 51133398278171) (lf 1004411577950584844) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599029) (lf 1098999263142838280) (lf 16980599029) (lf 16980599029))) (node (node (lf 1269903) (lf 136347495596067) (lf 1269903) (lf 1269903)) (node (lf 57730333745223) (lf 900819986669961270) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892581) (lf 882810541465698342) (lf 1892581) (lf 1892581)) (node (lf 3490065) (lf 9002893890470824935436) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9740205143286557491204) (lf 3260747) (lf 7305676355290286866468) (lf 9740205143286557491204)) (node (lf 16040452267) (lf 981863889644453904) (lf 16040452267) (lf 16040452267)) (node (lf 999912930287337614) (lf 8855365006862502707272) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194343) (lf 1099000918181838922) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035172900632860393480) (lf 3375485) (lf 9002902911963730853926) (lf 10035172900632860393480)) (node (lf 135801968320663) (lf 981896874993221656) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104419557713788998) (lf 122609103093823) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9150697582724241866934) (lf 801734195516096520) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537361555) (lf 918836589504331834) (lf 990893080071340088) (lf 10537361555)) (node (lf 565315) (lf 8855401011470265925660) (lf 565315) (lf 565315)) (node (lf 120410684874907) (lf 1004396185324437524) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056439) (lf 6272631652368769122316) (lf 2056439) (lf 2056439))) (node (node (lf 270361) (lf 79170474541072) (lf 270361) (lf 270361)) (node (lf 13490503876) (lf 1135007169977679926) (lf 13490503876) (lf 13490503876)) (node (lf 860261) (lf 891817740988891178) (lf 860261) (lf 860261)) (node (lf 3408159) (lf 6567779561946705330196) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 7748371182666264117268) (lf 155653)) (node (lf 12953329809) (lf 1134986279256260624) (lf 12953329809) (lf 12953329809)) (node (lf 50032947060747) (lf 9298239977124063477814) (lf 50032947060747) (lf 50032947060747)) (node (lf 827461) (lf 1004421475568648234) (lf 827461) (lf 827461))) (node (node (lf 5033271307) (lf 3244369) (lf 765702103586127908) (lf 5033271307)) (node (lf 131403384971431) (lf 8855401004873196158992) (lf 131403384971431) (lf 131403384971431)) (node (lf 5302231057) (lf 1080973869248577608) (lf 5302231057) (lf 5302231057)) (node (lf 16040911055) (lf 122609640210514) (lf 16040911055) (lf 16040911055))) (node (node (lf 1543675923) (lf 3359103) (lf 972868785957175334) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 963883575726948376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415315) (lf 105013292728328) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528306077753) (lf 972870983906312200) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698111123) (lf 1080966176089964602) (lf 891820485338775620) (lf 14698111123)) (node (lf 1630403) (lf 9298239962830412316700) (lf 1630403) (lf 1630403)) (node (lf 9224371956933029609626) (lf 1004410478975811604) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023647) (lf 7453223273088327909388) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1597575) (lf 3457327) (lf 765693307493105684) (lf 1597575)) (node (lf 15369281669) (lf 9297942718657935556624) (lf 15369281669) (lf 15369281669)) (node (lf 129207314768011) (lf 9298086856935755857978) (lf 129207314768011) (lf 129207314768011)) (node (lf 6912794663) (lf 1098983324385181746) (lf 6912794663) (lf 6912794663))) (node (node (lf 1946296333) (lf 3490139) (lf 7969876235535350530084) (lf 1946296333)) (node (lf 11289920815357227327522) (lf 1116978477548142616) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 63227757764691) (lf 963882476215369804) (lf 63227757764691) (lf 63227757764691)) (node (lf 7718199347) (lf 765688905285599240) (lf 7718199347) (lf 7718199347))) (node (node (lf 7748434236364146507923) (lf 927831143100301328) (lf 7305793452179133595690) (lf 7748434236364146507923)) (node (lf 16711688377) (lf 1117024657037197336) (lf 16711688377) (lf 16711688377)) (node (lf 66526426882133) (lf 111063492804616) (lf 66526426882133) (lf 66526426882133)) (node (lf 1121531563521802424) (lf 972878680487821320) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 121506572230805) (lf 927851487487967304) (lf 945864780378947654) (lf 121506572230805)) (node (lf 1026930679425286276) (lf 9150485876150976970798) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68725718556749) (lf 860285396368900132) (lf 68725718556749) (lf 68725718556749)) (node (lf 17249050873) (lf 6567806579146423091212) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630814725) (lf 3440955) (lf 882786897804951572) (lf 4630814725)) (node (lf 1515687) (lf 7600923328666862616592) (lf 1515687) (lf 1515687)) (node (lf 630853) (lf 8855355995265201438784) (lf 630853) (lf 630853)) (node (lf 909419) (lf 909834889686761540) (lf 909419) (lf 909419))) (node (node (lf 918820095354028164) (lf 3211625) (lf 8117540260117842952228) (lf 918820095354028164)) (node (lf 1466517) (lf 1080963973643681816) (lf 1466517) (lf 1466517)) (node (lf 1089990970752647314) (lf 1117005965339295822) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434676557187077582389332) (lf 882786895388639240) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3691192343) (lf 117660831105048) (lf 9002839868166017318962) (lf 3691192343)) (node (lf 1532061) (lf 7600923335263932383260) (lf 1532061) (lf 1532061)) (node (lf 66526426767385) (lf 1004393985764278284) (lf 66526426767385) (lf 66526426767385)) (node (lf 16846119099) (lf 945866977925742600) (lf 16846119099) (lf 16846119099))) (node (node (lf 270351) (lf 113255335444515) (lf 1098999263142936668) (lf 270351)) (node (lf 7896134315035445444742) (lf 7379535399074901999670) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 761945) (lf 990896932388569124) (lf 761945) (lf 761945)) (node (lf 3522823) (lf 7748461250260765179916) (lf 3522823) (lf 3522823)))) (node (node (node (lf 79187223900077411688054791) (lf 3293509) (lf 6567788577942053109796) (lf 79187223900077411688054791)) (node (lf 352269) (lf 7896125277042280857616) (lf 352269) (lf 352269)) (node (lf 990904631520952460) (lf 9298239982621621616704) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 925773) (lf 1004421477447696454) (lf 925773) (lf 925773))) (node (node (lf 13892706443) (lf 3277173) (lf 7969822193439333613606) (lf 13892706443)) (node (lf 1499191) (lf 918844280247222296) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 1135039055815114836) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986896951) (lf 990882084149297160) (lf 7986896951) (lf 7986896951))) (node (node (lf 48932092846089) (lf 864786796906020910) (lf 891813888269008952) (lf 48932092846089)) (node (lf 1564847) (lf 8043699236229295472668) (lf 1564847) (lf 1564847)) (node (lf 67626072694811) (lf 1004421473555382284) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153060609606975708) (lf 6567707499954620760076) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1826967) (lf 1080983768276009050) (lf 1826967) (lf 1826967)) (node (lf 4899512329) (lf 7600977392753112088630) (lf 4899512329) (lf 4899512329)) (node (lf 1925351) (lf 1004418176765280294) (lf 1925351) (lf 1925351)) (node (lf 3326229) (lf 8117477196528920117260) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155655) (lf 3309861) (lf 9002749779680795328532) (lf 155655)) (node (lf 319523) (lf 7600761199080276983824) (lf 319523) (lf 319523)) (node (lf 99740291233317385855918146) (lf 8043645209526441345082) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 6778560549) (lf 1098983323848310826) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 3277139) (lf 7969795170742057713700) (lf 9597722763)) (node (lf 1433745) (lf 9298239956233342550032) (lf 1433745) (lf 1433745)) (node (lf 7583948817) (lf 9150548940839411433544) (lf 7583948817) (lf 7583948817)) (node (lf 1974385) (lf 1004423677678944344) (lf 1974385) (lf 1974385))) (node (node (lf 3422773267) (lf 3506559) (lf 1098969576328986662) (lf 3422773267)) (node (lf 66524279136281) (lf 1135020364117164056) (lf 66524279136281) (lf 66524279136281)) (node (lf 135804250415255) (lf 91263693275144) (lf 135804250415255) (lf 135804250415255)) (node (lf 113643749955258445950812216) (lf 828760191729549320) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8043618171440365453450) (lf 918839888039215168) (lf 8117513256112264724548) (lf 8043618171440365453450)) (node (lf 97926681115943860034904130) (lf 819750795330633774) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6241869901) (lf 1004418175557320724) (lf 6241869901) (lf 6241869901)) (node (lf 9445859000902036996286) (lf 738667311682322444) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1335443) (lf 3277107) (lf 7231952420594004721684) (lf 1335443)) (node (lf 10847144907794593103878) (lf 7527091316375616405520) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8634058123378647646346) (lf 9150666026733141884986) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577781927) (lf 1004411580903374904) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000833945388945089052676) (lf 3408225) (lf 7453376408669798318116) (lf 81000833945388945089052676)) (node (lf 12282388627) (lf 900815587817930776) (lf 12282388627) (lf 12282388627)) (node (lf 63228026183699) (lf 1135019264605585484) (lf 63228026183699) (lf 63228026183699)) (node (lf 16443662515) (lf 891789696731021320) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944596496389) (lf 1080953530431176720) (lf 8117459198623085019178) (lf 15944596496389)) (node (lf 11585104751532957909034) (lf 783712102706954268) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 5973401625) (lf 118760074313736) (lf 5973401625) (lf 5973401625)) (node (lf 8389615731) (lf 891820483057057800) (lf 8389615731) (lf 8389615731))) (node (node (lf 88521223348365) (lf 981894680869027912) (lf 972888577166475338) (lf 88521223348365)) (node (lf 47834057990151) (lf 927837186387722286) (lf 47834057990151) (lf 47834057990151)) (node (lf 121510733389981) (lf 1004403882979688484) (lf 121510733389981) (lf 121510733389981)) (node (lf 17248952513) (lf 7969759128750899150860) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 909808495569223700) (lf 11074183301)) (node (lf 3959808043) (lf 8855301925681393827856) (lf 3959808043) (lf 3959808043)) (node (lf 630797) (lf 8043708263219759530048) (lf 630797) (lf 630797)) (node (lf 8255266891) (lf 972885277557686335) (lf 8255266891) (lf 8255266891))) (node (node (lf 3154255887) (lf 3342697) (lf 9003001990056021557284) (lf 3154255887)) (node (lf 16443138197) (lf 927843783054671896) (lf 16443138197) (lf 16443138197)) (node (lf 64327403610195) (lf 8855419053356566134862) (lf 64327403610195) (lf 64327403610195)) (node (lf 13724936103172250566740) (lf 990873288056143880) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5838921751) (lf 138549404860440) (lf 1098976173398753330) (lf 5838921751)) (node (lf 2072769) (lf 9150449837458353291292) (lf 2072769) (lf 2072769)) (node (lf 16644776150) (lf 1004400582834143244) (lf 16644776150) (lf 16644776150)) (node (lf 68727732084829) (lf 990907372917112840) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10551816850932691550222) (lf 1080977171206242382) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1646665) (lf 7527136373262611120182) (lf 1646665) (lf 1646665)) (node (lf 942181) (lf 1098983323445657636) (lf 942181) (lf 942181)) (node (lf 3260681) (lf 9002839847275296391180) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13355901063) (lf 3227975) (lf 7748380198661611896868) (lf 13355901063)) (node (lf 61026049777679) (lf 9298077826646756917264) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449731147) (lf 8043699260418551283784) (lf 7449731147) (lf 7449731147)) (node (lf 1957999) (lf 1099000917913403462) (lf 1957999) (lf 1957999))) (node (node (lf 7600842263877932630150) (lf 3375481) (lf 7748515307749944885286) (lf 7600842263877932630150)) (node (lf 31339772698647) (lf 981894675969933336) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327672045589) (lf 9150666044325327929434) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130775) (lf 801731996492808200) (lf 16712130775) (lf 16712130775))) (node (node (lf 1946378251) (lf 864791194952532022) (lf 909828286778523704) (lf 1946378251)) (node (lf 1441222253865320480) (lf 927827290783072284) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 121510733439179) (lf 1098983321835044876) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007727) (lf 7453151215494289850380) (lf 1007727) (lf 1007727))) (node (node (lf 1318945) (lf 1135039058432458864) (lf 1318945) (lf 1318945)) (node (lf 7047159881) (lf 9298077847537477845046) (lf 7047159881) (lf 7047159881)) (node (lf 1990891) (lf 105014501376038) (lf 1990891) (lf 1990891)) (node (lf 3522841) (lf 8117540246923703418892) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 7748380189865518874644) (lf 1106053)) (node (lf 1368227) (lf 9297861653864642740240) (lf 1368227) (lf 1368227)) (node (lf 120410416455883) (lf 7600959380553625829434) (lf 120410416455883) (lf 120410416455883)) (node (lf 134155788124324) (lf 1004411580500721714) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 11476787339) (lf 3359063) (lf 7305739405685070168100) (lf 11476787339)) (node (lf 1974417) (lf 837755296490422296) (lf 1974417) (lf 1974417)) (node (lf 630801) (lf 9298140907827865796680) (lf 630801) (lf 630801)) (node (lf 925801) (lf 1099000919121363032) (lf 925801) (lf 925801))) (node (node (lf 10403094675) (lf 89619861536784) (lf 801734199140040746) (lf 10403094675)) (node (lf 1405189058262908952) (lf 136347495596056) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 9076798002144061571270) (lf 105015306240008) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775325369) (lf 972875381952888840) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 51129237020685) (lf 105564055699520) (lf 972885278631592004) (lf 51129237020685)) (node (lf 97926681115943859833552900) (lf 7379562416274619760686) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 51133398294557) (lf 105013293416468) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056893) (lf 6789149493632830849036) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 7969822183543728963604) (lf 1409359877)) (node (lf 15503581351) (lf 9297978747454954586128) (lf 15503581351) (lf 15503581351)) (node (lf 630859) (lf 900825484228100160) (lf 630859) (lf 630859)) (node (lf 66528037642313) (lf 1004421476508172344) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 86321394720901) (lf 3539297) (lf 9002902910864219226148) (lf 86321394720901)) (node (lf 133603213631667) (lf 1116988373152940056) (lf 133603213631667) (lf 133603213631667)) (node (lf 102158438020455122562727954) (lf 8855419052257054507084) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315699) (lf 990868890009567240) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182981044251920580612) (lf 95668450738200) (lf 8117540263416377835562) (lf 10182981044251920580612)) (node (lf 12550824091) (lf 7527091322972686172188) (lf 12550824091) (lf 12550824091)) (node (lf 8120901717) (lf 14966128648) (lf 8120901717) (lf 8120901717)) (node (lf 8255135803) (lf 990899676335603720) (lf 8255135803) (lf 8255135803))) (node (node (lf 14832378013) (lf 1135017068199903304) (lf 8117540285406610391122) (lf 14832378013)) (node (lf 118211393167559) (lf 1080959575597416494) (lf 118211393167559) (lf 118211393167559)) (node (lf 121510666272924) (lf 891817740586237988) (lf 121510666272924) (lf 121510666272924)) (node (lf 3195139) (lf 6789203536828359393292) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3473729) (lf 9002956945263654748180) (lf 1105927)) (node (lf 129205167022219) (lf 7600959357463881646096) (lf 129205167022219) (lf 129205167022219)) (node (lf 121509793849541) (lf 981890277923520576) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846250187) (lf 122608700686404) (lf 16846250187) (lf 16846250187))) (node (node (lf 3154239495) (lf 3260781) (lf 7231889380094826070054) (lf 3154239495)) (node (lf 12416491669) (lf 918839882200645656) (lf 12416491669) (lf 12416491669)) (node (lf 51132995624981) (lf 981902372551442516) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980582645) (lf 765702099425329160) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429642887) (lf 918823944650850332) (lf 7969876246530466807864) (lf 14429642887)) (node (lf 1564735) (lf 900805693018800156) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 1004410478438940684) (lf 1794139) (lf 1794139)) (node (lf 8389566557) (lf 118754235842568) (lf 8389566557) (lf 8389566557))) (node (node (lf 1564833) (lf 119857706909780) (lf 1564833) (lf 1564833)) (node (lf 5973286983) (lf 9298023804341949300790) (lf 5973286983) (lf 5973286983)) (node (lf 942187) (lf 1004400584578973734) (lf 942187) (lf 942187)) (node (lf 3326221) (lf 7969876222341210996748) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13745036271621) (lf 3162443) (lf 6567806592340562624548) (lf 13745036271621)) (node (lf 11142328850567594819598) (lf 8855364976076177129488) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131405532717255) (lf 927851480038883400) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449731119) (lf 1004423676739420234) (lf 7449731119) (lf 7449731119))) (node (node (lf 18143082815497) (lf 3539321) (lf 9002893904764476096550) (lf 18143082815497)) (node (lf 93696104730989123407757334) (lf 927853678659469336) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106587207) (lf 122605479125012) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781975) (lf 972868784883023880) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107127827) (lf 864793393975787578) (lf 9002956965054864048184) (lf 6107127827)) (node (lf 1581217) (lf 1080949679992766492) (lf 1581217) (lf 1581217)) (node (lf 121510733373595) (lf 860278798225293332) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105583) (lf 666609717644263436) (lf 2105583) (lf 2105583))) (node (node (lf 270365) (lf 900799095143333904) (lf 270365) (lf 270365)) (node (lf 119310502125765) (lf 9298086854736732602422) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990819) (lf 1004403883382341674) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 1098955282677825548) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 6789167512429386874900) (lf 1597573)) (node (lf 6778298373) (lf 7600842263873569800208) (lf 6778298373) (lf 6778298373)) (node (lf 120410282221707) (lf 918836584202731578) (lf 120410282221707) (lf 120410282221707)) (node (lf 7047274567) (lf 1004421476105519154) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624500363) (lf 3539287) (lf 828752498369429540) (lf 13624500363)) (node (lf 63225878470707) (lf 927827290380009496) (lf 63225878470707) (lf 63225878470707)) (node (lf 925713) (lf 927853679062138956) (lf 925713) (lf 925713)) (node (lf 7852679251) (lf 134155384815720) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161207443) (lf 864780748316999696) (lf 7969822195638356869162) (lf 14161207443)) (node (lf 136902151184567) (lf 1135024762163740696) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798001593970114710) (lf 107764957872136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956054201) (lf 882806686598234120) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10478164980977407000588) (lf 1080971125838446656) (lf 1098986069003403332) (lf 10478164980977407000588)) (node (lf 125907840311429) (lf 9150449847353957941294) (lf 125907840311429) (lf 125907840311429)) (node (lf 6241820701) (lf 860278799299035172) (lf 6241820701) (lf 6241820701)) (node (lf 8658034753) (lf 7969741114352389636108) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2483134469) (lf 3277113) (lf 7305793440084505690132) (lf 2483134469)) (node (lf 127005875364007) (lf 9150422809263519252496) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241755211) (lf 9150485886046581620800) (lf 6241755211) (lf 6241755211)) (node (lf 13282196222757368004680) (lf 1098983324787834936) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 702640716170477700) (lf 3260771) (lf 9002920925262728740900) (lf 702640716170477700)) (node (lf 1515699) (lf 918834384642424856) (lf 1515699) (lf 1515699)) (node (lf 133605361344659) (lf 9298276018015710412876) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727597867123) (lf 747678904554258440) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 85771907383428) (lf 112161125400600) (lf 9003001993354556440618) (lf 85771907383428)) (node (lf 16845856923) (lf 7379535384781250838556) (lf 16845856923) (lf 16845856923)) (node (lf 66526426865689) (lf 1004384090159480844) (lf 66526426865689) (lf 66526426865689)) (node (lf 16846315739) (lf 972886377069330440) (lf 16846315739) (lf 16846315739))) (node (node (lf 14832345229) (lf 112155823800387) (lf 1098993765584797778) (lf 14832345229)) (node (lf 118210990497927) (lf 9298122879135705120814) (lf 118210990497927) (lf 118210990497927)) (node (lf 138553297830044) (lf 945860936114782244) (lf 138553297830044) (lf 138553297830044)) (node (lf 3285391) (lf 9002812825677532119052) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764803079) (lf 3178821) (lf 990873288862040084) (lf 4764803079)) (node (lf 1053944578863022218) (lf 9150485859658302554128) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120960038027460) (lf 8855401031261475225664) (lf 120960038027460) (lf 120960038027460)) (node (lf 7584178253) (lf 1004413780866187334) (lf 7584178253) (lf 7584178253))) (node (node (lf 9731956871) (lf 3482023) (lf 7231925408891845099558) (lf 9731956871)) (node (lf 2007205) (lf 981890277923356696) (lf 2007205) (lf 2007205)) (node (lf 51133264076869) (lf 1080983764853276756) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023543) (lf 891802890870751240) (lf 2023543) (lf 2023543))) (node (node (lf 18143619751945) (lf 981874339434151964) (lf 7453376419664914595896) (lf 18143619751945)) (node (lf 516143) (lf 9298059818845317169180) (lf 516143) (lf 516143)) (node (lf 67626206978123) (lf 909832137485139980) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599005) (lf 134148204068872) (lf 16980599005) (lf 16980599005))) (node (node (lf 1564827) (lf 136350381572180) (lf 1564827) (lf 1564827)) (node (lf 48933166964745) (lf 8043681236124437119030) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925349) (lf 1004410480183771174) (lf 1925349) (lf 1925349)) (node (lf 3178773) (lf 7453376395475658784780) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740205143287027277830) (lf 3293515) (lf 7453250307880231714852) (lf 9740205143287027277830)) (node (lf 11745419407) (lf 1080943082922999824) (lf 11745419407) (lf 11745419407)) (node (lf 1071978770998050958) (lf 9150512912042392404040) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194319) (lf 972892981051457618) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956877) (lf 3391869) (lf 7969903258232626429990) (lf 9731956877)) (node (lf 7010591510958326464662) (lf 1080976068271767576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12617969311018801217558) (lf 122609640030271) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2039929) (lf 828755793682972680) (lf 2039929) (lf 2039929))) (node (node (lf 10537361547) (lf 927843788759089210) (lf 9003002001051137835064) (lf 10537361547)) (node (lf 581699) (lf 8855419025868775440412) (lf 581699) (lf 581699)) (node (lf 138003407855771) (lf 1004400583371014164) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056431) (lf 6567779557548658819084) (lf 2056431) (lf 2056431))) (node (node (lf 4362346513) (lf 963849490866044944) (lf 4362346513) (lf 4362346513)) (node (lf 118760746303684) (lf 8855401025763917086774) (lf 118760746303684) (lf 118760746303684)) (node (lf 7852597349) (lf 1004411579963850794) (lf 7852597349) (lf 7852597349)) (node (lf 3440927) (lf 6789140490831622602772) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 7969732111551181389844) (lf 286725)) (node (lf 105563922071696) (lf 7084252365015470014480) (lf 105563922071696) (lf 105563922071696)) (node (lf 58829979639883) (lf 9298276005921082507318) (lf 58829979639883) (lf 58829979639883)) (node (lf 827429) (lf 990896932791222314) (lf 827429) (lf 827429))) (node (node (lf 2885804043) (lf 3293521) (lf 9002776810074652622884) (lf 2885804043)) (node (lf 131403384971407) (lf 8855419019271705673744) (lf 131403384971407) (lf 131403384971407)) (node (lf 647241) (lf 1117002666804412488) (lf 647241) (lf 647241)) (node (lf 16040911023) (lf 1098993770618060882) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812111379) (lf 3383707) (lf 9002983976757023670310) (lf 1812111379)) (node (lf 1515577) (lf 981897974504865816) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 122605478772744) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528305946681) (lf 990885382684229640) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12550627467) (lf 1116994973108994106) (lf 9002902928456405270596) (lf 12550627467)) (node (lf 1663171) (lf 9298275991627431346204) (lf 1663171) (lf 1663171)) (node (lf 9224371956382669815962) (lf 1004411578487455764) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023615) (lf 7748371178268217606156) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1204363) (lf 3506479) (lf 9002776801278559600660) (lf 1204363)) (node (lf 1368103) (lf 6863008529720864587792) (lf 1368103) (lf 1368103)) (node (lf 8634058124478226456770) (lf 963872580610719802) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040911047) (lf 1099000916571226162) (lf 16040911047) (lf 16040911047))) (node (node (lf 5167521805) (lf 3539291) (lf 8117450188125295378468) (lf 5167521805)) (node (lf 11289920813158002606098) (lf 1134992876326060056) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 47834460741651) (lf 981896874993287244) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577896691) (lf 801717702841434120) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 89619862028304) (lf 7969876238833885413418) (lf 1220629)) (node (lf 1531963) (lf 1135039055815114776) (lf 1531963) (lf 1531963)) (node (lf 48934106603545) (lf 122609103093768) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153058410315055288) (lf 990893079265738760) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10537361549) (lf 109962102210632) (lf 972886378143219782) (lf 10537361549)) (node (lf 1026932878448541828) (lf 7600977388355065577518) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 51132995575837) (lf 1004400584444756004) (lf 51132995575837) (lf 51132995575837)) (node (lf 17249050865) (lf 6789167508031340363788) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10000375941) (lf 3473723) (lf 9002893894868871446548) (lf 10000375941)) (node (lf 1515685) (lf 864770298930003984) (lf 1515685) (lf 1515685)) (node (lf 5167947789) (lf 9150503900445091135552) (lf 5167947789) (lf 5167947789)) (node (lf 876619) (lf 1004413780731969604) (lf 876619) (lf 876619))) (node (node (lf 918820095555379332) (lf 3228009) (lf 972867686445547556) (lf 918820095555379332)) (node (lf 2007219) (lf 1135007169977434136) (lf 2007219) (lf 2007219)) (node (lf 8929206034056095482002) (lf 1135020364117213262) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936103172250681444) (lf 891794094777597960) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5838675991) (lf 119857706909720) (lf 882803390479368242) (lf 5838675991)) (node (lf 2072763) (lf 864776895999770652) (lf 2072763) (lf 2072763)) (node (lf 136903762043081) (lf 860280996711710732) (lf 136903762043081) (lf 136903762043081)) (node (lf 9298289549712696230074) (lf 972888576092618760) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 221207) (lf 113260637093966) (lf 221207) (lf 221207)) (node (lf 8486430125394151096454) (lf 8855274924974350483510) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 761889) (lf 1004423674189283364) (lf 761889) (lf 761889)) (node (lf 3178761) (lf 7969822179145682452492) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3342661) (lf 7231871364596804927524) (lf 11208351879)) (node (lf 303117) (lf 8043699229632225706000) (lf 303117) (lf 303117)) (node (lf 120960037978252) (lf 9298276011418640646208) (lf 120960037978252) (lf 120960037978252)) (node (lf 1024101) (lf 1004423676470984774) (lf 1024101) (lf 1024101))) (node (node (lf 11745222791) (lf 3309941) (lf 8117396146029278461990) (lf 11745222791)) (node (lf 31339772796967) (lf 927851479636181016) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327403610133) (lf 1135043453861691476) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986667575) (lf 90166933094408) (lf 7986667575) (lf 7986667575))) (node (node (lf 84628054252200188107210772) (lf 95668451049518) (lf 9002902921859335503928) (lf 84628054252200188107210772)) (node (lf 1581121) (lf 8855355975473992138780) (lf 1581121) (lf 1581121)) (node (lf 12765561280206010400794) (lf 1004423672578670604) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1056891) (lf 6789068428839538032652) (lf 1056891) (lf 1056891))) (node (node (lf 1564815) (lf 1117012565295038554) (lf 1564815) (lf 1564815)) (node (lf 57730333745221) (lf 918834385179476022) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990887) (lf 972882534013272102) (lf 1990887) (lf 1990887)) (node (lf 3375385) (lf 909804097522712588) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 155659) (lf 3326245) (lf 6789149498030877360148) (lf 155659)) (node (lf 352291) (lf 702640712344371216) (lf 352291) (lf 352291)) (node (lf 99739700883462732043010058) (lf 8855301948771138011194) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16443547845) (lf 1099000916034355242) (lf 16443547845) (lf 16443547845))) (node (node (lf 10403029131) (lf 3293523) (lf 801730900605157412) (lf 10403029131)) (node (lf 1974447) (lf 9298275985030361579536) (lf 1974447) (lf 1974447)) (node (lf 630857) (lf 9298122893429356281928) (lf 630857) (lf 630857)) (node (lf 7584211049) (lf 118760074444888) (lf 7584211049) (lf 7584211049))) (node (node (lf 5570256915) (lf 3539327) (lf 6789203553321033809962) (lf 5570256915)) (node (lf 66524816023577) (lf 117653516222488) (lf 66524816023577) (lf 66524816023577)) (node (lf 135804116164807) (lf 105014500835336) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445145505848) (lf 882803388063301640) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1286173) (lf 918841539252813888) (lf 945863680867319876) (lf 1286173)) (node (lf 97926090784102505085681668) (lf 9150404811357684154414) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8389369947) (lf 972882532805312532) (lf 8389369947) (lf 8389369947)) (node (lf 2105473) (lf 9002749775282748817420) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7158066364012550996100) (lf 3309875) (lf 7305739396888977145876) (lf 7158066364012550996100)) (node (lf 10847144912192639614982) (lf 819734302656217104) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8634058124478159274122) (lf 9298239979323086733370) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15503777959) (lf 945860937456959544) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321394720907) (lf 3440993) (lf 7969885242734605287460) (lf 86321394720907)) (node (lf 16308953267) (lf 927837185984806936) (lf 16308953267) (lf 16308953267)) (node (lf 102158438020456222141603906) (lf 8855401037858544992332) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880275) (lf 909804095508938760) (lf 16577880275) (lf 16577880275))) (node (node (lf 46731190542357) (lf 1116982327450206224) (lf 891806191687614506) (lf 46731190542357)) (node (lf 11585104751532957909018) (lf 8855220867485170778140) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 48934106505241) (lf 122610042732552) (lf 48934106505241) (lf 48934106505241)) (node (lf 8389615707) (lf 909834881834975240) (lf 8389615707) (lf 8389615707))) (node (node (lf 10805813397) (lf 1080973872671359048) (lf 990902975675990090) (lf 10805813397)) (node (lf 98530627489893313900199942) (lf 9298086850338686091310) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139103053766813) (lf 882810541331480612) (lf 139103053766813) (lf 139103053766813)) (node (lf 1157563659344281792) (lf 8117333081340843999244) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 7969939277134040809492) (lf 13221666949)) (node (lf 3154468875) (lf 9150449830861283524624) (lf 3154468875) (lf 3154468875)) (node (lf 6241755205) (lf 8855365002464456196160) (lf 6241755205) (lf 6241755205)) (node (lf 7181262891) (lf 1004421477313478724) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301739535) (lf 3178861) (lf 1098968476817358884) (lf 5301739535)) (node (lf 1515685) (lf 1080966172666970136) (lf 1515685) (lf 1515685)) (node (lf 48933972369429) (lf 9298140911126400680014) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712114419) (lf 81370839941128) (lf 16712114419) (lf 16712114419))) (node (node (lf 12282159251) (lf 783715955829489692) (lf 7305793459875714990136) (lf 12282159251)) (node (lf 16980123805) (lf 9298023790048298139676) (lf 16980123805) (lf 16980123805)) (node (lf 136354006221000) (lf 860288693293219852) (lf 136354006221000) (lf 136354006221000)) (node (lf 8389615709) (lf 115455700910088) (lf 8389615709) (lf 8389615709))) (node (node (lf 1319067) (lf 1117005968225271886) (lf 1319067) (lf 1319067)) (node (lf 4899528773) (lf 7600923349557583544374) (lf 4899528773) (lf 4899528773)) (node (lf 876647) (lf 1099000915631702052) (lf 876647) (lf 876647)) (node (lf 3293449) (lf 7305793435686459179020) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13356032135) (lf 3260743) (lf 7969741127546529169444) (lf 13356032135)) (node (lf 11142112669538808283150) (lf 927820693713305616) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5302214671) (lf 8855355999663247949896) (lf 5302214671) (lf 5302214671)) (node (lf 7584210991) (lf 1004418179181199434) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 3424633) (lf 7969876236634862157862) (lf 1187857)) (node (lf 30239992635415) (lf 1080973869248479256) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135043605) (lf 9298239996915272777818) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130743) (lf 828753594659684360) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959660571) (lf 900827140072210486) (lf 9002920936257845018680) (lf 3959660571)) (node (lf 11806492703664705568800) (lf 7896134290838605381660) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 138003542139091) (lf 1099000914021089292) (lf 138003542139091) (lf 138003542139091)) (node (lf 14093889000144529899582) (lf 7748299120674179547148) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 2214830105) (lf 702640708586242064) (lf 2214830105) (lf 2214830105)) (node (lf 5973286921) (lf 927841584434233398) (lf 5973286921) (lf 5973286921)) (node (lf 1925315) (lf 1098983323579875366) (lf 1925315) (lf 1925315)) (node (lf 3375389) (lf 972854492306014220) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 8117315071340380995604) (lf 1138821)) (node (lf 1400995) (lf 6862972500923845558288) (lf 1400995) (lf 1400995)) (node (lf 129206509478091) (lf 8043681238323460374586) (lf 129206509478091) (lf 129206509478091)) (node (lf 1892455) (lf 1004413779524010034) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3408215) (lf 7453313358275015016484) (lf 13624270987)) (node (lf 131954281660560) (lf 864776894657298456) (lf 131954281660560) (lf 131954281660560)) (node (lf 7583932433) (lf 9150666034429723279432) (lf 7583932433) (lf 7583932433)) (node (lf 8657969257) (lf 122610311299164) (lf 8657969257) (lf 8657969257))) (node (node (lf 12013707411) (lf 734172510832263184) (lf 7231952432688632627242) (lf 12013707411)) (node (lf 1405189058732695576) (lf 138546787287064) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 8191327264458147414166) (lf 122607492284424) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956283609) (lf 990889780730806280) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10477894764999764770828) (lf 963875884313002048) (lf 9002983993249698086980) (lf 10477894764999764770828)) (node (lf 125907840344261) (lf 7527136368864564609070) (lf 125907840344261) (lf 125907840344261)) (node (lf 68725718605853) (lf 122605479460884) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067521) (lf 7231871351402665394188) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2483101701) (lf 3506487) (lf 8117396136133673811988) (lf 2483101701)) (node (lf 12282290311) (lf 7379535378184181071888) (lf 12282290311) (lf 12282290311)) (node (lf 5167996941) (lf 7896107289032050409536) (lf 5167996941) (lf 5167996941)) (node (lf 108807751488355205487820872) (lf 1004423675531460664) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 112709673787525) (lf 3162467) (lf 7969903257133114802212) (lf 112709673787525)) (node (lf 133602945163411) (lf 837769590141796376) (lf 133602945163411) (lf 133602945163411)) (node (lf 133605361377491) (lf 9298140910026889052236) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 76972793364488) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182981046450943836164) (lf 105564055535640) (lf 972870984980430890) (lf 10182981046450943836164)) (node (lf 16845856947) (lf 8855256896282189807644) (lf 16845856947) (lf 16845856947)) (node (lf 5973385241) (lf 134153237331976) (lf 5973385241) (lf 5973385241)) (node (lf 16980599027) (lf 107759119400968) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537312397) (lf 1135017070347386952) (lf 9002984000946279481426) (lf 10537312397)) (node (lf 127007486189767) (lf 1116988373153251374) (lf 127007486189767) (lf 127007486189767)) (node (lf 138553297944732) (lf 1004411579561197604) (lf 138553297944732) (lf 138553297944732)) (node (lf 3219847) (lf 7748434228663000907788) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 3506497) (lf 8117540251321749930004) (lf 1006706695)) (node (lf 837765199679471754) (lf 900799095949033488) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 112713566560397) (lf 1080969471202066496) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846250155) (lf 1098986074036666436) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301723143) (lf 3342701) (lf 7969759143044550311974) (lf 5301723143)) (node (lf 16443187365) (lf 927847081589604376) (lf 16443187365) (lf 16443187365)) (node (lf 64327135158341) (lf 1080981565829988436) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712114405) (lf 801730896981164040) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429905047) (lf 927831143905607708) (lf 8117450199120411656248) (lf 14429905047)) (node (lf 532543) (lf 8043681221830785957916) (lf 532543) (lf 532543)) (node (lf 51133398278219) (lf 891789696731439116) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102025499227619420) (lf 1098997064119549960) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1826977) (lf 131948912214051) (lf 1826977) (lf 1826977)) (node (lf 7047028807) (lf 7527172402059630149686) (lf 7047028807) (lf 7047028807)) (node (lf 876579) (lf 860288695038050342) (lf 876579) (lf 876579)) (node (lf 3375377) (lf 8117450174931155845132) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9739988966106397196292) (lf 3195211) (lf 6789167521225479897124) (lf 9739988966106397196292)) (node (lf 11745452199) (lf 9150512881256066826256) (lf 11745452199) (lf 11745452199)) (node (lf 113813078204559) (lf 7896134315027861192776) (lf 113813078204559) (lf 113813078204559)) (node (lf 110620845065368920025317422) (lf 111063493050442) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1140957193) (lf 3187075) (lf 7969885243834116915238) (lf 1140957193)) (node (lf 100617327796375) (lf 112155823800344) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106587159) (lf 122608700391487) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781943) (lf 91266444738568) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959644171) (lf 900822190994817082) (lf 8117540271112959230008) (lf 3959644171)) (node (lf 2105537) (lf 1116978477548601372) (lf 2105537) (lf 2105537)) (node (lf 138003542139035) (lf 1004393986301149204) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105567) (lf 9002677717688710758412) (lf 2105567) (lf 2105567))) (node (node (lf 2214797329) (lf 918813493921251344) (lf 2214797329) (lf 2214797329)) (node (lf 118760746303684) (lf 1080963973643927606) (lf 118760746303684) (lf 118760746303684)) (node (lf 8929278100447367282850) (lf 882810541734133802) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522845) (lf 6125057704176870785044) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3506477) (lf 7231889370199221420052) (lf 1138823)) (node (lf 1315106069256880132) (lf 783705505637187600) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 129206375243915) (lf 9298077849736501100602) (lf 129206375243915) (lf 129206375243915)) (node (lf 7047274535) (lf 1004423675128807474) (lf 7047274535) (lf 7047274535))) (node (node (lf 7453250302387237781643) (lf 3359067) (lf 9002839860469435924516) (lf 7453250302387237781643)) (node (lf 63225610002451) (lf 85767544340504) (lf 63225610002451) (lf 63225610002451)) (node (lf 12396716463577138528272) (lf 8043708269816829296716) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 7852679219) (lf 666609712007053320) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013756563) (lf 878307490117713936) (lf 8117396148228301717546) (lf 12013756563)) (node (lf 16711622839) (lf 1080983764853276696) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 122608700391432) (lf 1777753) (lf 1777753)) (node (lf 1153058410315284696) (lf 891813885987192840) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10478164982626875768844) (lf 1116998271643877440) (lf 7969903275824812474438) (lf 10478164982626875768844)) (node (lf 1026932878649893058) (lf 9298023799943902789678) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8389369933) (lf 1004393987374891044) (lf 8389369933) (lf 8389369933)) (node (lf 1056881) (lf 8117315066942334484492) (lf 1056881) (lf 1056881)))) (node (node (node (lf 4630618117) (lf 3309881) (lf 7748515297854340235284) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 9297996761853464100880) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458688525) (lf 9298059838636526469184) (lf 51132458688525) (lf 51132458688525)) (node (lf 13282196226605860044872) (lf 1099000916973879352) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 7526974222789667537028) (lf 3309923) (lf 8117513238520078680100) (lf 7526974222789667537028)) (node (lf 12416606357) (lf 927841584031383576) (lf 12416606357) (lf 12416606357)) (node (lf 1089990970954113218) (lf 963883575726997582) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528306159701) (lf 765693303332175880) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1237015) (lf 10939432984) (lf 1098971775352242218) (lf 1237015)) (node (lf 102816351084699) (lf 8855274910680699322396) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120901705) (lf 860277698176778252) (lf 8120901705) (lf 8120901705)) (node (lf 16846315707) (lf 990900775847247880) (lf 16846315707) (lf 16846315707))) (node (node (lf 8117288054694580748428) (lf 1080976071694614604) (lf 990910672257384536) (lf 8117288054694580748428)) (node (lf 127008023109831) (lf 9150666020136072118318) (lf 127008023109831) (lf 127008023109831)) (node (lf 1827035) (lf 1004418176631062564) (lf 1827035) (lf 1827035)) (node (lf 3293443) (lf 7231952416195958210572) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3195205) (lf 9003001981259928535060) (lf 2617368583)) (node (lf 8633913991695749628042) (lf 9298059812248247402512) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 990904631520952460) (lf 8855419045659984740416) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1024107) (lf 945864786217418822) (lf 1024107) (lf 1024107))) (node (node (lf 11745239183) (lf 3178869) (lf 9002812839971183280166) (lf 11745239183)) (node (lf 2007189) (lf 1080969471201902616) (lf 2007189) (lf 2007189)) (node (lf 64327672078421) (lf 1117012562409111636) (lf 64327672078421) (lf 64327672078421)) (node (lf 8121147507) (lf 909817289648668680) (lf 8121147507) (lf 8121147507))) (node (node (lf 31337759285257) (lf 1080953531236483100) (lf 7748524324844804292664) (lf 31337759285257)) (node (lf 1581247) (lf 7600977378459460927516) (lf 1581247) (lf 1581247)) (node (lf 51133398212635) (lf 1004413776973873164) (lf 51133398212635) (lf 51133398212635)) (node (lf 141304224719069) (lf 6051198665889813790732) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1826971) (lf 136352529055828) (lf 1826971) (lf 1826971)) (node (lf 57729259986953) (lf 8855337975369133785142) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990885) (lf 891817740720455718) (lf 1990885) (lf 1990885)) (node (lf 3195157) (lf 7969885229540465754124) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9740205143287027277828) (lf 3342667) (lf 7748398213060121411620) (lf 9740205143287027277828)) (node (lf 16040452263) (lf 1116971880478834704) (lf 16040452263) (lf 16040452263)) (node (lf 1071978770998018190) (lf 9298086864632337252424) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194287) (lf 1004421478253002834) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715085) (lf 3416479) (lf 909818391173873702) (lf 10805715085)) (node (lf 9076653869361651925158) (lf 1117004865827602456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104419557713788950) (lf 14966128703) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 66528440393833) (lf 882798990016725000) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12550643867) (lf 102265520816186) (lf 1098979471933636664) (lf 12550643867)) (node (lf 614467) (lf 9150566931048665137180) (lf 614467) (lf 614467)) (node (lf 9224371956933029675210) (lf 860288693830090772) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056415) (lf 6789140486433576091660) (lf 2056415) (lf 2056415))) (node (node (lf 270353) (lf 981863889643962384) (lf 270353) (lf 270353)) (node (lf 14497161414) (lf 8855419040162426601526) (lf 14497161414) (lf 14497161414)) (node (lf 7047258181) (lf 909832139498405930) (lf 7047258181) (lf 7047258181)) (node (lf 3473695) (lf 7231862348601457147924) (lf 3473695) (lf 3473695)))))))
set_option maxRecDepth 524288 in
private def p38034 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbfa181c36306050c161b18304897f0e2425f434186c20d0211fc215047d097610b825ca3bb02548ee44c78712131a260c38909810f261c283c88a3b170428e451b8b82146a28cc5c10a310bf61b182fc86030d8c18042bb84320aea12fc21704bd0f2e1c283ca878f0e141e343c3870a0f0a1e2c385078910ae1c3842a885b0e1c21644c58712131228ac5c10a29145e2e08516a3c719f48f145878b7e161a2c1c5bf0b0516062df85808b0b16fc2c251d9870e4762976c38525d94aee1c492baa557085c95552298b8248a291bc363246d4c0e02791f0a603059c45787e991e21fa297fcf9504ca434a3fdc7fb03994bf62cd92c6a5f7010c1c952f9826e4a541c952f7906e226e459889a906b23c441a52f580ce07aa979c6c907262194473510182124b2a80ad01522014bc613c809504b54bbe3f188e68c5b18b439052ed80de18bc1e540e781ce038c017439386f60e4a975c7a30b9149b6249926ca5c71e8c29b859d025e4b4493392e2a5d34b5434c52e7a5ce133427384e3207d4b9e97384db09ae4102973d04f09de462a261c38909854056973901509de43b2973c4db09ae4042972c59d258d4b8e0f992e182de066296fc4db23194b7627784db231d070e0b792d90946227c450890711fe1fbc44b8199038613fa96dc79b0a6a167496881f5116a06643fbc85b0fed4b1e10092c6a5b305e439a92d7894615a22a4c5c10a914b5633d86790bed4b4e45788ef91e223ba968c1f50b3a1722967d05f233613648dd52cd8ee61dec3b252cb86f6010c09a92950725130e35b84c2a593170437a83bb0a35440680d910109b243d2261c12309854b1e3d185c924ba4782962c3870cb217da961c047243948b6025922c874f11541d352c180a20e9a95fc11909894af62e0854ca57716fc2e084bea57318b4314878c854f084415352b7871204642614f4b9e963d342678f529e97138426a8f4aa4af1e9c92b52b58712130a959c61d00ba18f4958c07b255f232c3e7c8a90f9d4ab60668274a557196404e825ca55317fc31e52a78d0e1a0c2fb438f86f60e3a952ca53014a2d42951d2a3232a0f7c8c052a387d60f4c8d352a1954a0294501529fa53e05940b08f66a53f3f1c0af8f70a53b0fac2ff8392a5373bf480e816122394a663bd87710e4d4a5e01f86050729219645488648fc722a43f1529590ce1f9642687e4a5274a4c27684d51ea14a4e7a684db1eb51d1e2f285e70e8d4a463be877f076a11e2947c5350b914a36337835d019a09ca1b6c79506ae08041b6528b8f2e0daa944c37b088a18141c852878d3e139c0848135054e20a43ee5285a4ca1e943c65283870a170c2e083caa50305842738134905323dc414527f81c2040293ec6070c0642aa93dc123098d0bce1ad82f2a4f31f2442f52778a4214b457b436f86ae0dba93ac03907210ade01791e7056e0c02939c093085149c60c0817d085149be2e091e9005e05ec0f5526d893a1224530526b909e20864838820a4d307540f38100a4cf22b43f8c8ff0fe1499639c87370bed031e328868a8187030c00b80c6a4c7024c215526182e215aa23ec5c301d611f292fc0930859497642b88b1916622c21b7c20106dd496e0239211005d49661b0874324af19e43c652558b7e0d843a2878ca4a713bc0848136843f180410f52518c4a018c1d9524f80f2493640387c991f21f22909c2230492088c9099098a46706f42de52138bc61774131923324264472394c20b100a087a392c7290ee61c92925c1bd018949263d38764a48f099c7e352458416087a921c73b0ec949063aa84ed0d9548fe05e81a1035a07aa91ec33903d548ee43088d391d6234a91cc6950c7548d691a91548f7b1ef447286caa46f1be40ab830090eb21d447b885ca46b0f8c8bc523384c6099c88e80911f8d0e960158017074948c6304804309de0e52917c5f30bbe48b622d83a6a457136c0858136a4531be40ab8518a44f07d40e685c90ff2241c455522590161f8646d87e0a447012c1d15221828e1b840b4870f243f1fac45988f2a43b024405e521b886a002290cc3870cb20274215521785ba0b3c81d520d85ba0b0c8154007800e001490652158122484e13b825aa423045408981eaa40720a447b88de9023480c408520f8c3a1f063e091fc88fb1a2423e44818b861a2424043a187060e828fbc06d005d0026004800323ed483634f82a6a417170c23e5209902e21c64548870a40f23dc43a486987060e9a3d9c7b310d14816434920391ee230a8f8c38323e141f6324864720f91f06438863d0f82232a900c86b10ed47fe41c8314911b1ef444651fd801200048fdc61d0761231631e87b78f6e23128fcc63d0ba21b12416c7bd105921ae3db886aa3ef191c208488b90f223ac44551f587060e92409c81311f220aa8f9c8f9102547c630783a690fb1f0443e51eba3d63e328f7c8f7102147b630f863ca3d7184c7ec47d991ba1f628f4c15102aa00ba8f3c153029e00ba8f2c73b0302160a8f1c5bf082a11f28f0c35706d9477e05280faa3bb08541418256a3b714dc29a8521163547660be81810859475e385816515fd475624e8a52a3a7125452d51d180ce01ac0f551c78096471a8e7c4cb09ba41428e6d1cb239a00cc01b8f5ea39b472c75d803d1d3d472e01a803b00823a828e4c453089e3fb28e3c457074d) (ReplayFast.packedGroup 6 0x4f5458a853315e132369f08c8ca7cf150429f8aa4a7c315049f053e582ae14729f1c58f154d05a60fd8168991b4f8c646854315d54f8e295852d15e14f8629f852916354f7e370870ca7bb048408e81eaa7b7167c2d0858d17014f663328b26a39347248c953d78a8214dc64353d58a7e14d457453d38b3e16842cc8b7894ef12542418a76a7a30d840bf81eaa79f060420d8584a79b33142458a7ea797122c62853c983b60ea423b84fd094216029e3c59b0a6e4b1a9e2cc97090e33429e1c23105114de612d868126f14f069e08a8b091633429e0c49d091229da9dfc68901d611fa999c24d26654ef60d79210a7770cc49da91e0a7730804989c24d0e6a05e498993b786624ed64218850a76749ac13953b184024c4a9d7c84106614cc639a93308cdb213c41082730cda1a629d6d3ad14ee121c52e53ad8936122c63e53ab890612542478a54a753124c24c8c70a74f4e9c545849314d54e9e24a849d19714e960a686e7039a20de41b82f2a747016c11753a18cae09729cfd39503314e4e2cd81fb27254e760ab851aa72714dc945c5c925161d5a946c24d251a4e4c198441d883a4e6e0c48584a73310543b88775272f16140ed920aa66b4cd40cd53958fea21229c9c84310454e4602d861f24ad4e3e02380bca71b076c2c2538b8f6e22da9c4c7d510cd4e1e43c87b8a70b18f49c1c7b710bd4e06101927ea6ff14dc975537d813a096a9bdc7e910a60daa9bcc65924154dde31583c8a6431cec99053758f4e48829b9c3b908f54dc63f8819aa6df096c12b865926714db63be8698a6d722844565369a3c2066c9b3c7f510ad4d969a18392a6c702d4937536182860504153935f905a1eea0bdc17b02fa00ba9aec14502d14d6e378878c8d631ac43c653598cea09ca9abc63d26ab1edc403535382de1cc419853518c1e47d29a7c24d066122f645e88990a014d360c09320a697080c05c927ea6931edc468534780960e829a2d2452687203c4335341a3ce0c0a99fc7450b0d4cf62de8584a6771b9c0a6850085731cfc0c182b906814ce60c58584a66f1fc43fd53358fee240a999c1790e6a0cc27d6c2671f594cc60bc856aa65f0acc17e532d84ae4aac05984628cff19fc34c532b8f2e4782994c1810b094c9e31783c8a64b076c080532382e2165c397856aa64310542c2531f882a11f298ec18b0e8a161298dc3b508f54c661da847f0f06146a98bc1f3262b1e848f047db8fb6215a989c7a323c14c46933819aa61f05c40cd530d82de066a985c09301894c2639d8584a5af1d9c8f047eb8fd6215a959c1710e5e4b5a956c67504e94a764468862a52f23643dd528f8e5e15a2945c8db11594a1e05c81bea503119c23084150b6d49d604e920aa4af1efc3ff5253839a22fa920c67d08fd48fe30492f2a44319f434c5215876a146a906c79523f7168c2e451f99d76136c77451df8c061d5a0e1c5950385243e023923e856f0d8c15b490d8bfa47e2485c3df256524261089286920f14c49104905806a4a0247fc79b251d23f6301924091f307c48ef48f788a64a5a478c03925391ce639c9256874f0e1c1d348eb86ba4ab2472c357251523761bd927491670df48fd421f8416087a454c04324a5229616d920c90b7085c90a42a384220a8a139c35d04e50ece1be83b285eb0d6c17a422f841a08ba116c20d045909d61ae827484df0d74137441186fe1042178c35b05e10cb61ac832c84e30d7413842a984220aa2152c21105490dae1ab836a86d30d5c1b4439186f60e421c6c37b07190e561bd839489670e0425943af86fa0eba1d8c37d076112be1c084ae89630e0425847f990b61fe2032c85b00c9216642d88589097216c42547ed90b61fb20e6c8b303991fd645987f4910322cc440484d916622923edc8b30fb51fae45987ea80272134009480f909a203a3eac84d0fa91f4642687d09063213441847bf91521efa443c8a9110d223e454888e904b2374412481d91ba2072449c8f111252266478889891b723fc47e48a191fe2282421c8ff1085206e47f881a9177241c45d47c3920e1f0a44fc907113d225648388949083241c4204833920e20ca46cc8db11c920f646d883c910b23ac442487991d621e23e9c8eb0fa519de47c8676910723e4441483b91f220ea401c8f710051ec647b87b0911323dc444476f921e1dba460c9090edd22fe486876e917b242c3b748bb920a1dba33bc8d90ced176645e85d8917322ec2ec48b791721762401c8b70bb1200646085d88fff22fc2ec41cd900207323fec7ff03991fe640181cc8f8b1ff40e647c38ff20732032c7c500c9004e3e180128f7f1efc00947bb8f76004a3dcc7b900251ed63da80128f631ec40095307809e21a2195c35906550cbe1ac832e86630d64198440f86fe103a209c37f082510361bf840c896b0e0425a51cf89ca473a978c21725e14bae10092eaa45b0e0c91652c187064b02962c21725894afe1c492bea60b1e8c1b75271870e49c2939c38724e549ee35b927aa4bf0e1c92f523186f648c2931c38724c549461be9250a45f012c91752238706488a8f2c5af23c90a261b2828884af085c12b425b842e096a12cc21704b1471e1c391c687470e0c1d1457f8b7e15fa1cfc383073d10be1c3842e88530e1c2144427870e109a23dc5c308f511e62e1847888ff170c23f42ff86c6)) (q (ReplayFast.packedGroup 6 0x42c6d28de71b79391693c83928107020c0428df728b23912a43c039072649e403c4cb19a1e090465854858072219c42f87d10f6e01ec18692a8a87b0d841b183651c830964a1e8256996332c47209483a90618042ff8daea907394c3068dc89c8332c47208d0ea9030fac954547f86c20d8c08b82baa43f487c0b3547d80723422a3dc8d90d9151e62b684bea20313bc8805473808a51cc922547780ba01eaa3ac04102be5022a39c8070f6e5092a38d365248951a6a349244a8cf01740af807a9cd3057c6844e5b87a20fac6904e419c82394c6e48d33288a39a41e980451cb639dc21c934511b9396ea2c82631c15390672094671cb551be3db863aa8cf0d84131945d2556344aa2ec78106c21e2c1b1836528ba179432d823f003e095aa2ec36106ca098c12c8d129cb73424720d44528ce39046da804507d6517472d8439072251b6433946b901e087aa2ed44528b25172a33d4450f161de41ef94671b5e1a641fd8695088a31baa34c03907be20344329288a8cf18741ef805d006e087c402880d100e1ecc3e787b728bf22cc03c848d0c75516e03c863b01de1a3414b545986c20d946ffc659013a097a6f9c89b117d32c6687944506c20d8c1b28cb10bb617e42ee85df0c26183c11f8055003e008412f945928b637cc6e682631c1937ce1b0836305760d9412f8dff1b4a098c6f95449a48a51242594dff86c20d9412f878b03ce517c6ff8dc91c1600dc324847f248a10ac4028e77240e11ac0459461886a10426ffc37d0d3e08441e6836106ca097c30e94670f66200ca3088b308d2191c2158dfea8cf0f34a32c8c32471518e01b821ea8c318741be8d5ca8bf0d841b2825f1b6a51761318dfaa8b7343c658836506c6176c11f80150741505ea0b88fca8b33424a2bc2631a2551569c5863ca6ab4d5431d4d5d8c92200a658ccb11a1e357469994451a42079c3c5847f06c20d8c1b292c110d2342400a80170062012c11f821f1a021794402842b04be481c6928d1308d60214a20c64f0821398e57f8e5fa8aa2faa6acc037006a35c26a3c01910d132c668794450f16079c1b1836508fe32c44348015002e08fc2f2842a9963343ca2281e70f1611fc65884f31aba1e041b081dd06c60d949608869002a005c00c8031009e012c11f92690bca179c12f82bb256a351c2c38d592882397c07b8a630946299a658ccb11aba343ca2281e30f020d843c581e703ba0d8c3c38365258221a41cf8015002e0064018804f009608fc23f92690bca179c215825f0576351c731851d0a8e13142c2824505c61d8c36d545586120c34623544181ee11ac5304e6381ee2992658cd0f288a32c47478e6307be187402e83b310e6203c96088691b8200c410f4cb19aba1e1c687944503c6146c57c816102ca5104652853d064632c2a20c7790f0e1c9c6bf8cb1260651026aecd5d1a1d514e084944d25de2412a26c5fd289921be446886ea6af18049ab821ea8a3182c922544f81b207324f8c9f1061627caa17c109285d513634f9414a897182c74d5449911e2032a23c6a510053576a2283610f16079c1b1836508fe4b044348015002e0064018804f009608fc2f285e704be10ac15d8d47086e35666ff82611b71351e6b48d3b1ab2352c6ae8d011a7e351c1be821102120174045821f0f7e2032a22c36306ca510e317806f047d5106a2094431d261c1474754438e161c1c74d54419c6638e43818e3ca87f01040af942ea87b179400f823ea87701143069345072950e640792449bdf1bf42a94dd182ca01ea6cec08b0c9e104a687cd0f1b3a37bc1318dd0a86f06f41a954198ec60d4aa0ac70309ce1b226edc18f1bb52e26307922c95572e241868aaa9bdf343c6ce8dd3282937b635586da9bcf0d841b18ddf82461adc15d4ddb8e920d4a6ebc04b10d135d61868ae29a87318c1868bd29a1f343c16d8d749a1f0b746f68d431ba637441238dd706c21de43c383651bde1c843828d0f02be2ad41268ad09ba70d841b294309a87091c6eb87790f0e0d7c16d82dd1aea37bc6a18ded0e421c14687815f15c1350e6f68d4305b635d401d82dd1bde0b0c6e982471bae17f4382941909ce13bc6f38ddb00a2184c8fa83f51a1e377ca1ac15f1215506634f810928320a9c41788290fc6237c09a830f0d9150661858309026a4bbc36453f9a832491297bd2f727f150ce34a8640a863024412b542f826a489410f542d87be187402e83b2a8570104a14c135284f4894922542587a2187495454238d3250861b2835f052d507e28192b6a83b1a9408884b2a8371de43c38720a8331b24a0bc8d9101550561338d42a8271a7c36453f38a624fcaa08c3590e6222ea52dc833109d295652d849d0912295252dca5b091631ea35ac4bb0a391ac635a86b0a81f1ec43ee8134a81b025c0468460a81700dc305940980f6501e9269244a3ef016c01c807b24f20e3a44ac1eb27ba47da3f3c6e1028e07ec0b387e7112a5016280940387520feaa00c18b0e8a160a945c79525154ffe06d80dd005d4ff647c87db8fb60daa9fdc16f0e620cba9fcc6e7029a0bd29fbc24d26a54fd62d1819aa7e7051c37084fea7e34f7401753c5a3ce00bc1568300a4b7024410b925a98fb4f1424c848918f94fbe24c848716e14fb62448b58a7d707d40b8859126234c442e453e9861a051437182f4a7ab) (q (ReplayFast.packedGroup 6 0x50e425984b509e615541e4842d1fc23f9c20294a8a893042c02e8fe1079213cca245439a8722242a59c20b0d3a042c1c087b10026237c44894b0a957099c773869d021652ac259889111121f9446f922b0d9623f40c787490b7a432aa55c26709e60f24a5590b2a96312cc36484f30dfa153aa57d00b295b099c7ba54ab889a52a61ec8c6a87bb0f741e484f329563fd475b8161295152aea55816104ce3b9aa55d4a904ce433aa54c10b0d3a12cc44894a78fca04d21eec3dd1fc2099c85943dda94e0f74a5254a795d20584a52cee728ff099c75b542788a60e429f2c6f927c9506620083c29d0f00f401b8eaa9d0735e49224d538c1a01149224d3b9a76354a6edc60b0d3e49141538d79905220126a9c3291a4b354c6e98d249a770ca41608cb1008a18346bc8d4b1a7604246ed8e831a9d376e6ed84ef1d0d376e6ed8e8785a635b26edc2c11a96042430680450d3e376c9224e8385ce491440291ef10520a9c2e8822f00b634026bcce8304c635e2703c1f326d135e66e9836106be35e427584ef1c0e38340de94189d07183402282631d0e374c7054ddb86c20d7c406880b0fc6236409b8ddb0d9539a6a1381369b57044435284b49b4b058403d4907839a215a400c2a910622002473c79d0e1a23d442c836a89231e741b54329858236bc2488dab1b4a34fc483836106be0b441698d711b9a0424021869f1cd2239c3f18137031e0ca41a94e698c12010c1b0835f0d961d241a9818f037a04dc6e287e110c6110c1ca4da18ada10a2194cdcd0d3e1824021810906f634fc65883550e921b2c6e988df11ce23a46d088290fc6219415382a9026e04d41ca8145065207bc02f87c30fde110c0cd405f841a021c02f8012920f0b441698d7109de3732248cd3f0922241c1b0835f1b7a35c42758e829b7b0d841af81b706a5241e7348dbd06a251fc16f8906a8ff0c1c1719459808e50de08c813c9cd3135c2688dcd0ec637126dcc5dd0bda1b6a483cd7109de13ac6e68dc50ec60d841af9436892318146d28cb105ce34fc1b1835f092235c44838bd1061e0b7c6d28cb105ce011c6e6869f0d9206dc46f813d1052040c153490799620b9c1b18ac08923369465882e70212010c4838e69026a4b2c3f08863072a0d8c2488a2e8ad7174415342c185820b0c2b582c71b99241e65880ef120e34222b5c2c11bce0b0c6de869d0ad634fc6d784d71b7251fc6b8836106c60aec00c8103004e5164365874906be23f474154598086135c47387e310ca04dc918818f086203126dccdb928b252926dccdb9294b0b146b84db98bda379c6de84d70d3a36e447386cb0e9252926dcc69d1b7152961b0835f0eaa3a0ea1b8dc49b7321946dc8431246136e626c888f10ca12d491885550872497c6dc48f387c6057c965465da3de08b22b5c56b0bfa1824729456b858215ac2ff8e9b0bfe0b2c6e4456b9b5e0b2c72b42c18436520c47982c50cba379c6ca8e83058213640858045248a52942b542c19bce3a0c26c810b008a3a6c1608e39248a529640687e3026a057c69954a38032009c060549d803e030205fc019004e02faa4dc393253b4a7425954998032009c062545f861a0c3c5e8490780b60f94a4348f38cba394a2b5d2450d3a136c0858381196208341aa8805101a202c44487e311b212cc25a922b026a1b2436585310dc2051c397859702e207bc3c8870f120e23cc02d884d039a1ec4044856a80ef016c0af8076a8b750e44744e2f86160c3c5544d9980b601ea694c4d71c5d1976658820d0c3e516c1bd80451a5251fc34d821f100a2034403880310ca1edc658861f07c60e4432e863a9b171c143644d29a8b6086c6f38d291b16517c26b8d99058251f6658946d844e0922a2fc04506f63414a3688f09d0f087c406886528bd34a6a2d8045043e20344328d2909de517a694c0451962087c6f3947d1d0e0b047178d2900b60faca3a547d901a219426c945f87c60e4aa2dd45b043e01041628d82a8b7347440387b7101a1f3c658861f06ca0d7c02d803707e2516aa22c557082537ee1f8945e9bef0174a4b4db587be51da690c7b71a1f187434a83d70c7532c6a3e8db51bee32c4687943d1a421804a22878b0ef20d941af8699052e03bc1318dfb0c3a0f7c02e869528bb01e4689d2af0c7532c66da8cb11a1e344c680845728b9344e687943d1b6a09846894e5b8e1618f26fbcd211bee343c6da947d0c0232c421894451cb60e44433880f1a4236d410f947c9bef343ca1e8db51a4b098c6fb4d219b6a00dc01e804528fa32c468794451a3a340469083d708ae4804692549788d60ec2a48c163026951f66da8d0f04c650f47054db5a93a52646da520188d6486c90091fc9b6b52440008cb11a1e51146e48db51a1251f41ef8daf292e526aa50c879118d508e3c5877928455246a4e94911962343ca22943d293237246da8daf1b4234241eb805d292d527668782412939527e30e863aa93b34fca4e82651b415276a1e8d0ea93750f46d054998482343aa4bc43108ae36e4323846b011622cca4ad2010821524e00a91f4a923343ca4882411b9152462ff8cb10862343ca228e5b0722217c3db88670fa221743d982411b6a3424a2fc05d0c3a517aa47c0411ab23412a46c6ab25694d0e9229343072151f6022947ca91706dc062548997960c3461e54598212) (ReplayFast.packedGroup 6 0x529c4334b798b7e2de42c88ce0aa0b16fc2e19503813a196421754f988aa53e2a80c0f7141d53ee3b185b6a9c31d242db54db803e02f2590d4e103d2075c2df94db1d0a2c846b581011a6a03dc4ff84a313f5538e07b846b13f12c86a6d8e850b7e2c84a7187490b6e53ec22d81b92a02395426c8d96a9b753ec59094cd1b2e540c6b5845b2a02536c72a55038b7e4aec2f685c30b821304013842f1cf20dfc2f38021250639aca668d970986388c10881031642538c3a485b7031e00ec04281330fba1ec402e8d34aa031e243bb94ff8d3253d2a7ed4cd1d090fa61f48d34a9c7538ca7dcb210b7e16d41a885b2a9f316fc2e18429084e005c2ee8868a9bb537421c8e78a9ef120c2448afca9cf2bd42498b08a9c72c842c494e10f121ddc2e194e31b2e539c34c94f529b6395422a8e7929ee1484963834d15ad53de2358e6b29c2148424484871d220fd457754f58b862c0c2448b12a9cf170c58687890eee122434c8b2681af034c06b87b0a9c753842df94cd1d0a538c59184a3162d538ea7186d529cd538ea7085c10a9a3a448ed94e2a9cf533474287770b821e1474e82d11c761c842a68e91099a1c1c58a54e38a562c52590cb211d2e16fc2c794e696433a5c2df8b2129c62c8a54fc5bf153d53ce2e085bf298553c62e085bf0b860f0c1e285e5003e10baa75c45107292c86a758b20a9df04d4977d2ef0d9553ae3bf877729cb0b4c3b24b219d2e1ddc3c285bf29d61c84a72835129de2c842c88aa4a9df38ec3bb878529d61c8474e8707257a3a42a76c30106060abca74c2390bed539674b94e51d2e16fca7454eb9d2e16fca7594ed27c74f8c2c885a3164553b62e085bf0daa1b4495d854d1d0a3a442648a9f9622164454f54eb9d2e16fc1a894e529d32c8ca73c59b162153962c794e38b162c5a9acc0d926b153862e085c3160a537c245829513f9537e2e085c3160a122458c54d9808a53629d9c0d90cea4ecaa6ec5bf0b8649cc2298d6aa9b713bc26c8e9d29923a12674c7d30f9533262e085bf0b8633a42448cc8a9b3091c6e554d78a7e535674883f11a5d534e26594cd1ac1534608c84c6a99f236446454cd8b8216fca6354cb8e424af2a64c6ab2575531e08c84c0a5e7170497994c58dfa1532a61c38924f553060dd85b6a97f1bf495e54bd90be1edc43387d110ba1ecc6fd54bb9ab64bb46a254b996f24fbe2c78b728d471a8c39882a8a64f01bc99352d38b361b0c47f92d30e194fb69f793ed16a54f8e9f18aa0a9671ea439354afa70618ea72dc3e70bfe396aa54d3dd25694c960e79324a82b17f4a0a488f8fc6223c09a853109655116042843f2889518635086a5065d50e63d4871f24571e0c34c51f9896600341d94fb9894216247dc4ffb8e7615fa7dcc57f0aae10fc6534e838a862bda1eec6590859056e0258051009e00c400b838b0c1e0e741cd815b07ba136c74191f904ce3ae2741c01700620f747dc84db0bf23e3c2ee8e829fe30c8c2a94e838216098c7d9825d064e0ccc7418fbc9af335e41544fb9802e00c41ee84db2892042c2ee826704ca421c12e825b064e0ccc1358277212241cc352861f00b63ee41164e838d4a3a0c15443dd87ba52ba2ecc5531b6a1ea43c643dd87560f742ec8267201917662ee869d04ce09942ec8ff91fee097412d861f00b60c9c199826b1ff608b40888fb9902a20b41544f718b6606042de4f6d8b6616f46fbc1810b0d36d62a986ed0a9517661328ff904ee096a1eec5f91ebe3ddc266821f1ee2201c3db83f10d2a37bc320415b8bba17e42ed8031002e00541c083dd02b60eaca548f5f1eee082c34e821f100a1ecc90388890bb23db432388030c3a3dac1e383c908d213cc259800f28c11766216842b0aaa11a425788e909e60f247b545bb8c3e016c1164405810a191c20243ab9d76099c74f415b8bba17e42ed8031002e00540858ff10d3a056c2dd8ea10756224444487e511be1a7491586cb11fa063c3a485bd1dc90eae1c084b3096a13cc2aa83c9085a3b7476f861d010a191c2208c6b13720eac92b45bb8d3a042c1c0820b04ce2f6c25984b509e615541e4842d1d5a3abc30e86470aae176475a88d90fc21b2c9158749031e16ea5edd46b1121056e2fc85db2952056a474c61d07be01741d8486f8c3a0f7c6fb47df896a21bc459415b8d3a042c0ad87df248a2014406880b11121f8c46c84b3096a241491586cb0d9213cc2aa818f0e92165c37e85bb0a9e3fb23efcbdb0d3a23a436487050fbd2f6e08587e5026a057c3efc2bd1efd057630f93a282b71a74085815b026a1f743ef87e111121f2440584b3043e13cc1e48db51f05056e34e816102b63e247dc9439248a36ac406880b0aaa1f8c46c922b0d9623f40c787490b763fb20adc15d02be056c1f8869d02160b8c19183210632153c6438c3517b613cc38086ff06d612cc42988571122222441a87f50fca20c446f82f324560aa4365875526193fc62fc803129663fc475c54b78c3a0f7c31e4ff182163e3ca1f8fcd248a2014406880711121f8c3db813502c23fc4191854f09e612cc2e894b587e248e2a59d4a92957099c77454a9889a0fc46354405888210421eec5db00620054a5783dd080a512686782671fe9101620291eba18e099c7f744058062005c00a869d021617742fc85db295647ac75b94492966)))) (q (q (ReplayFast.packedGroup 6 0x4fca087c45109d203c401f85ff072a219c3ea80f507d6217c3db8cfd015a0644a4094870dfe1c0402c925281e30fac2ff805701e1034e2ea85cf195e35ac366801108a200fc09885ff014217042e184d1072a217444482bf19f639ec69383eb01a636ac25784b5001e003408782d509f2378c976855a81e303c4a4340f588a200fc0c980f50159156e05081e903ae03dc22f810107f6294a27cc3eb10ba47bc228803f02ba08b43a9948501b24e9216ac5bf0b861eea069c3eb19f6114401f85ff09a20e5442f87b710ba47bc3d985cf0b82170c399855b01a623a472e92ed1bc6016c0ae822d23ee18f4a43863b0dc619bc0a2870101e203d492940d387d633ec338855b0e66114401f85ff09a20e5443188d910ce1f5442e88890f6617542c786c50dfe1c0445f888101a611cc2e384f90955034e06982d48b8f171c0e647e78fda1dba255c5d50b9e47e21d6c4ab075a1ec216ac451007e164416a47bb88be327a16ac48b01590afe6578d6b0d9a0044228803f026217fc268839510ba22246e582bf1c4e0b246e78867101e00fc10f42bf8baa35ac65786cd00221344228803f026217fc1ca885d1112155c257886311b2028436487050dfa147c2e0855108be16fc3f38afa8023533428f81310b82391c72c8e4b0bfa1a7426982bf0dfa1c147158551118a00443dd82d51b6100462ab837f288a21ec43e888d0ffe004425a48c58b82170c30f861d117b37749768e428f7733dc09886ff0e0200f4269869d17b6192c32688bf1136155c25784b5029650123a9c19301ea1d3667480ac857f3964a668e4b09a61a7409885fd19ee147c15f87bb1b62082c3a685cf0d922314470474d89a6155c34e85fd06fe511443d887d11b222343ff86c5095e12d430c861b0c3a1d343a9814b11791eee2fe87bb0592384a3ddc4d30d3a372c44488df0d910afe72c94cd1c96134c2ab81310eee1e141e68e6b0e420afc72183df1a3d0afea668e4b010a17042e192ed078a377402a820d1a3e00cc3dd82bf1c251eee1bf8dcb02221eea366ccaf1ad604c43bb87850e3e1b347238e591c9e1c0c26f8e6b0aae53347254e6b8b7e337a2afc55f0aba494a366c7851ad61ddc38f8caf026217fc01f8e9129d621743d98e6b0d9a1c0c7dc8d2f00b6535c07b94869f7304c474e8e7310de34ba74ec5c10b8637a49768e649cd704c474a83e7007e17fc74894eb1cf6219c3e887850eee1c7c3668e9d1cd6179c7dc854328ee34e27dcc5c10b8650647364e9d9d2a17042df8e891d2f155c2958cd49d2313a426e8e949d0b17042e18df125da39b2366c6cd1cf63a5426e94cd0b7e3a2473cc55719bd39ae2e085bf29a11b3601f85ff0b7e13a4a75886311b2337c2c786cc995f39d473594cd1d0204c43c487770b8216fc22086990d2a32d465784a31951388e2e085c30c3e18746cbcdeb25da399a6b5c1311c4639e46b582e104ce371a6b5cd97299210fc74285ff007e0f8c1c88d6b10c13a1617082671b6135ae43c8d6a9cf34c0c735c0a108c539562ab8e3b83d2075c2df85c31982122c0808a7a9c47532405081e903ae077c2df8d931b1206fc6c685571c46341c08080f71421388e6c48d9329923634050877f0b3a118c7dc4dcb8aae36aa6cbc26705c236ea6b5c647288a099c1708dbe9a6b17042448c8a99d333a403c4b2189ea11ac5904cff8a8617042968cd8964317042e18537197d04c60988b2105be365a590cb2119fe3a440b08d3499ff04c459085c10a9a34d438d815f1c75228e22c927287d3018c31283b082630fa4218813129ba3952098c3e9026211346b543e987d239544518131aa263a5c0988e9d0f121dfc3bb85c30eca1a643aa8cc7091233923ddc88d0f75228e4518d351ad60fa472a813103d2075c08080f70f121ddc244869914f9229e2e085bf09824aec01085e72505228e69a8d6b07d2395409881e903ae170c08080f714dd04c61c18e9d164217042df88a31b2e04c426d84e709da04ac7428e911d2e49ec95d84c10a96388c2ef922f00320fd410883a71ad639ac69a8e7906fa0174042846b0f731ee443c840491473a740f485c103ae533474284d3099a3a5c748854b2a260fd46b581011cd634d407b86a308d653e473c46a38b8216fc2e18a71094629ca1f4ce9d29fa1a8c1f494d91c750fa61f48e9110971ddc3c2830729950fa635180451b96010c6cb8e9d0c120fa41c6886311b2536471d87070d921a7c1648e228d472c8435186fd257a150c74846a39d3a1a8c34e8609072a51ec43146a3aa163a74304839510c6236442e882910ce2c8467f85c10b7e3a141c4927b1c46541c34f87e50c120dec45481090d961b240f781710d460aa415385970ad2051445188a7106a212c3fc93e900be4d4aa85ce9d0c120e5443188d910ce1f942e085bf2a2a3a141c4927b1c461a7ca858e97299a365c45485a30d95542e74e886311b2219c3f286092a161d242e085bf071249ec71194cd0b6e365c0c788a8aa173a742e085bf071249ec711869f0d8a1bf466a854d2a15545674e8609072a2174444869d096a042c6cb84af1b56388c3bb87852a164af415f8720a9fb13bc26b94fd1b2d544e2df845b2a2306f42da550f8aae1d5467047bd8f7a218aa86c0f708d629caa85c5bf0eee1e14748871f0a56337aa84c37106a5541ea668d96a94f) (q (ReplayFast.packedGroup 6 0xe3243ec5c10b7e1a7434f8d8d298635f243dc1310faa366c2fe82bf0dfe19c443d843108b636141f187e71a0d21ee2df951090eb1b24a6786388fab19c437f81b90b7e16d417081310dfe19c412387d507c61e243bb86990f0a1c8495e87770f0a1c8437f867108b604c407884010fdb1a5464b47e791ba4e0ca5a47d58f121ddc34c845b08b204c42fd94cd0f0a170c4628e2b1c96391c34a83810c8e0b843908e590e0a1a744f58cd11006121c46186368f771e243bb85c10b8631dc34c8d348e670f6c1e88e4e8dff004469e8247026207943bb87851aa209041818d4505c21c846b786ff0e0a1ccc6ad47539a9254146af473385c235bca668d61009a1ccc5fc82e705923532399c4d7099a35546b286130e030fd48fa46ff9aa204c4a668d610eee1e143908d6f0e0a1c0427a86fe8e0353346b085c119b2133437fd2bd1ac91a8e10785fb1ab919c616d8d9305ba366c3aa877f0eee1d9409887850ce2162c1238d810e421c146734671848e366c09887770f0a16fc6c087210e0a33c22e3c5c71709193608886a510010f9e0138017027900461f380112a0a09946bd464b8d2a12be07b84ae87cf099c00883e72a0a175e1328da287cf0044a8285d70ce204c400885d70c9a192c132950505c2383c2fd803f08a60f9c1c8885f0f6e1c0ca19464ba99a5414351864b04ca3802325d5050d3a192a351d5050ce254141328e05297e17ec35182e11c1d1b369c192a88d475334700837b0b7e135c47b886311b21b143a494c08c9b175c09885fb2a0a19341328e091bf20deca668e0109a223dc431885f11b21edc351869d0d7d1a8ea8281310d464aa4a1283cd29e237f235fc7550d891a8e098861f0c3a0b84742464d82620b84326467184ca37e2326d50504ca383c382864c8c970b84325464d848e37d22ebc2e1299a541409887890efe1ddca7c87650d32192c13285d68c97099470745d79c0238243aa84d30d2a33922e3c59119dd157e14b8245051112be2e085bf095d157623583e88ab717eca5a44fb87d6237227cc18f29c112be53e8a8709462a12030c3eb29090046030826700220b6c6dd401184ce1104323801100c204c425781310d2a17ec2e085bf0b860b6c6db81bb25da16dc6cf8d0b0e92187c1f8866b269218ea257c5fb08d610146908876895b0f5c90044518c3e18ea21fc3cd0a9510ee30f861d05ab367c9768db6832708043d1836b24ba4baa030c1311b1201840c98d850bfe00fc21d83d1072221743d9846b11d2341a0c9c37f02620afc3c487770b8216fc2e1843708d60f5c0c986990bf6191c34a840518f6272c6668ccb10ee481c43e83970f6e233c3ff8cc30c6e19ac34d84a90d7e1bf43a492bb0db641520c9cd07014207a40eb85c301ee040453040619b1204c46c380610b8617049768d771a0e016c01988a71b1a0834042837f057e17ec3238193118652d20c9c7b1095a200a0a4c6950cd503d61f58d0681a70b4c39340619a0e0284098878903d21ddc0eb85bf02021a6407b8695150d004605081310b82075c0ef85c31ad600446c98d8919ea06fc6cd837f010a10fc2fe80d31b0a00fc27494eb10ba219c42f91ef240e1f443ea87b70326147c15f80610826175c325864d05aa361c9768d771a0e016c1f580f50f624aa403d822f02921bfc38287010fce059a16acd9b1b26361427485fd007e53ac42e9207087e021405081d703be06fc28f806108d6103a030c2bf09d217f401f94eb10c6236442e87b306fe33d42e085bf0aae15746c6838924f635f4108869f28261bfc38088030c96101c45f889b05aa13ec27f83d100c20ec216ac5c10b8616445b742bf8b82170c30f861d1aee4bb46c341939b36364c6c284e902621ddc3c285bf1b221c7c38181918322337a069cd9b02621ddc3c280d31b221c7c38184df1cd606462c88b7681a7034c6c68557014207a40eb85bf0322341c08083f10325064605081e903ae16fc2e183f51b0e341c080950c81a70e0c042837f0b8216fc93d8d7d2576130410885e7020600849418d071b0e00cc235805d0f6a21ac47440119ad602840f481d70b7e170c6578011299a034c0c882bf08e20fd408082d51cc234ac23580f714de162c53942d59ad632bc00880d303220afc23882d509a61142238c5c10a95114605081e903ae0fd473681011a7211ac07b86a285ab35ac65780d30aae028471d42bfa99a1ddc3c2871f0b8a16fc74a8e7f09a639e20c8ccaf1ad6034ca6694bf0321064e07b8a58832317042df81911d2a3a242648e968323028409887031cfe134c72a40f181e21c143818e3481e33a543858e3e81a753347378e7b09a602843bf877708961d942318755195900466578d6b02621b34a66801106f617fc01f845101a603c47378e7b09a21a741ca885d0322200c10582111b760b2470b41918b82170c30f861d1bc64bb472e40f188a200fc09885ff06f653342e085c3010a0afc67e8e89032613a41f588f101e22174433885f0f6647bc90387d10faa1edc209841101ea15740c88e6125da379430f805b02ba08b48fb863d0c761b8c33781450e02157a0c8c61d00ba11c40c842bf88a200fc268944510ea0e520c9d4cd1a55043e37e942481a732bc6b586cd002204c4a6685cf01a639bc74480850c96193469594cd01ee043a0c8c3b30c7a01ec37f87011be6) (ReplayFast.packedGroup 6 0x152630984a580a21c0221fc5c1087d101e66780cb080e18f41e683f30a923a72203c5c3198a16fc66f89db199e032c46188cb1192200c43288d9080e23c43628de30fce163ca7c8dea85ab17042e182d4857f0afc07a84a5299a33a2252c2bf00222a1466780370c02082c0658381094a3a1434e88bd1bc2332440187289993190c4708cff1cb922f62e085c325da1294742869d07020afc0088a850c02082c0658cc91006230c45e4cc98c86191c4708de2894b0e0415f84a501ea004454280470b82170c66487e70c1e1bfc91691f519ea34d497683f51bd6171474e4d358b7e34d472e85570d2a3372664c2bf094a333c478885f0f6e22f66678601019652d23f3c5c10b8622f2252c011150a03d43008ccf019617042df85c3299a33a46ae92ed094a390c1f584d10fce399a252c011150a03d4a668ce90b8617043008d5d25da35dc1c08ccf0416032c1c586ff1a6a397467a85570c8e3324a5a84a5271535de74284d309ae399ca898e429abb03d4a668ce91bc2357474284cd09ae3a746ee8d6b87ea11c26aec0f5299a33a40088a85008e333c06585bf1aba37741f584d11bd61f9e0dc85b508621f9a6aecde10c1e48b48fa8deb07ea132474e42bf8b82170c6ae8e9d057e35ac67484db09b213547428d3525da37741fa860f29260f1269ace431cce2e2469a4d6b8b8216fca6484c125763a1401085e709da13bc9418e671c8648bc69ac26715090afe15f8d5d1d3a333ca1f8d6b048a2bea15fc10b021234d467486b7057d35ae6f08385199e00dc3009245100e1edc40588d9101a21942e0943f15f635ac1e685510dfa1c6c7428d070d9135ae06585c1072618f46ee86fd07ea15426aecccf006e18040b08cfb285e0afca798ce9021650a26adc601287e0034a3a4cfb89ce133c67d4d3da6aa491269ac5c10b7e040c08584c719d1348e0db938e9a0f17042df869d0d3e33a493d82be99ff193c42d8dfc9637010492248f3879a47d2462c10b099e524221dc4db0d910afe2e085c31635032e30e861f0c2e0afc74e843b118a23cc6f08245019523ce2e085c307ea0f0a21dc61d0c3e10ec47984ef09b233ee67d8e8491e7187430f82bf1d3a032c4798e850e3633f695e8e9c91e7187430f88f307d6333a479c43b0086187430f82bf1d3a172c2e892f28c67010c1c9885d1052042415393e9259510ee30e861f057e3a7406585cb0ce203d421d94cd111a01146748e8509ae51c42e585d10c664fe215fccfd0c3a187c15f8e850e06147c3c287770e3e23cc58a4cfd8f0a147c3bb82bf0e3e23cc67f42bf8c3a187c15f8cfba99233a267cc04102690afe47980cb0c3a187c2e582d705b210ec15f8041021650a40b08cce99eb1e243bb869899df2184657c8d30cd523ce30e861f195e3a14a6488f319d2132c4624caf8c3a187c26684e7195e33a2479c61d0c3e532467484cf099200447118b891509032e30e861f01963a744798011150a33bc6748cf50992132c2668e23118a2e247424cf58c3e187457d80cb1d3a1c2c3c287770e4e33d267bc1b90b6933d667f8b1499df23cc657d4cd01e92c6e70a92ed1ba923ce065861d0c3e3a7457d81630f0a1ddc393870b0b822c6c2908b148197187c30e8afb0b96170406594f3199e2f6c6578ce90216152c47988c519de50fc165843a99df0fd467748f3821613644794ce98b82170c6f292ed1cc132be65780f48197187c30e8afb195e0afc67480cb006a348a065c0cb08761ddc3c292bd05ba1c82677c61d2992398430f8ccf0f1207a43bb81d709b213544628e231712356c325c1010d32192a674c61f0b96185c2e085bf0b864bb41e192831baa34441e683f5004204240af88c5259613642608de4819732bc15f861f0c3a2bec2e586170b82170c922880d0f9e032c9768d1102be33a2065c61f0c3a2bec2e59245100e1edc405883d101a1f3c3f18805105232bc15f85d10b8233e470a810905520a9c1748ccf02be04cc95e854b02de1bf41e68641062e01fca3a87a103e6032c48391e099d317042e183c325060f3402a807a999f17042e18d2325da3442657c61d024e1f5421d85c1257a152c37e8caf008a00dc46283f51a4532be1e685cb248a201c3db943297b71ddc2e0878516ef1c842a64afb8b82170c71692ed1bb12a1ea668de4950b17042e194ba93d747bc3e3422d80b618f4408822c887717042e1843a93970b346d348bf8122096a45cc2cd01e9223638d92bc90fb1f44439487b9982166c667443d806e016ca0440f58ce235cc07a8d892a0a098c6bd40f590f6366c43e88bf026219c46b9860104160afc0088d3d06fe22e4469888d01ea3614a898d930eaa10f40a4488d8ce235cc105887b026218040088d3d117e0afc6cd887d06fe22e446988b70f6e10d434a86370cd622343aa8d852a26364a43dc6711ae6004469e813110f6272c10f80371a0d272e34a8601057e4d5243dc0f510f6183c6c248e18b7e170c049842e917f191c3248d892a0a35ea43dc3cd01ea36143ffc04b23e91bfe2df85c308ae49ca338c1310ce21bfc3ea82bf10f653245c48d8d1b0a17fc07a88bf086211646c486470ffd22fe3ea81310ce21bfc43d8b891b0a03d42ff94c91b1a0afc2df85c324e6362432384390fff0e041658d7d04221a943ff886511ba341a446c8b90ffe234c432866b0d86))) (q (ReplayFast.packedGroup 6 0x43c2fd82bf1a1e230c46687b3101e23a4235843f1a82357ca8282631a9110fe2fd86ff1b76102e01b92448813183ca6482bf0b7e170c69584090022340c91686ff19ea34c4693869508d6155c6664409857e04ac67a869503d2075c2e18cc308d6122c6938a7d0dfe0402087c241021d090e204824305ba102c15f85ff007210fc00894691a8110fe01c82bf07a217fc0958e4528cd102e15f83d10bfe340c68580110076491409593648813090c204888d04ce3542204c243057e0f442ff84091a8219c409580430815102615f801102560f4406585ff002200ec21f4243857e0f442ff94c9021e090c204812b00860e4c433880f048249146df44098bfe170433880f5299a10246df440b8726217c3db80cb081512963cd93ea85ab330c2458a7c8487043c12082bf07a217fc12182d501ea010c25242d587a217fc25584a905a912ae1e885ff094b12941c944a9889e0e34252cd2110bd10fe1c9885f0f6e102ea5f863c84870afc09584d101ea090c16ac5bf008a371c95e81b90daa16da121c4d107a217fc1be80cb05aa102c1218803041608444e542438bfe1a9416682431b4d102e2df880510ba49141c88dc7086233da16ac5ff0c86191c4708dbb048752fca39410f821e19c41218de901ea00446a294cd1bca10fc2058df109ae134c16a8ddc887f090c6f4810f01ea00446a286711b3e53346f28601057e10fc6f8869d094a37741e884af25e512966f894cd1bca1dfc3bb85bf0dfe544c6f18deb0eca543a21fc10f0ce2090c6f4840b911a0922087c12b057e102c6ee83d1095e17fc1c9885f0f6e090c6f4810f2579102e21f8de50fce04ac15f8d11006a12946f185fb08151296688812703d2075c0ef94f90dfe37ac0df8d4502020654a80440b80ba0df406585c10b7e170c23589c5197e330447484a910e621ac009840b116d10fe09582431bd20afc0f285c10f0a16fc2e18389094249ec18294c9257613045ed85ed004e0c1c2178de308d632fc5f786e7029a4bdc27f4243857e0f6c12184a51bba12ac095843f1a2112ae2e085c3002203d46a294cd0dfe37946f184f508d631da252c2bf07b6032c2ff84af094a19c407a8d9f04162a1c1be84f509960e4c42e87b3111212ac401869d0d4a37c41668dd4894b12bc2ff8243057e0f6c2e0812b0726218c46c84a51bca13d464044a58b8216fc25247e78b8216fc08581091bca530c6ea44af808601143388d9e894b0e2493d94c91baa51346f8424384860afc1d4851f07ed090e1218d450b8a0b56a898dea8487004409582d51bc60afc2e082432992379467a84f50d2a335a121c2bf0a3e1ddc3c285c30e3e090c2358cc485ab0afc28f83a905aa53e41fb42d58b8a37aa121cdf10e0637a2095c2d52992090c30082bf0b8204ac27284d9081239fa095c2d52992090c020860102560afc72584cf1c9e4914a5f88070f6e180406583d70c790b56121804102560afc06585c10b7e170c2528e5909b6392c26092bb0206009c34d85ed085e391c16a8d1e894b090c30082bf0b8213bc2728e9508135314a3942d58c02082c1be805d248a20143d987b110061024474424382560b541218db109de373a121c4a5095e13bc1218df0895f090c6ee44a5894a39642738bdb1c9d129627784e517b63a5216ac4a502560afca648e4b1b7e37942ff804309ca39fc1218e3105aa34aa252c12b057e13642678e4f075217041fd854a85ab4af40af86fd121504ae09585df0c1e184c95d82d51b9e136c6df42d58256177c95d860f117a544c16a84db04ce35ba16ac2671ac104ae09382bf03d2075c2e182d5095e48b4a7c91cd19ea04043f3812b1a8212946dd47e79a161ca61338d02825701741ef837d0c0204aca0394768257180410580cb02c204ac9228805100e1ec43db863d0dfa4af473980851ac912be25787e7117a1ca426a8dbf1a56180401b83df00ba276c03d815f111a38c2394c4af117a371c698860107be1ca44edc7d1119a343a394c88d0e5122f645e8e9909b63a0245ec4ed09aa3a223f3c5c10b7e170ca6484c12576009c2f6842f117a13b46e78d390fce39ea45ecdc71a6239d43f3c46b28c623a4438880c895f12bca6487e71d32139c74647e789da138474a44af895e138426a8e7e895f3a042678e8c85ab0b5467a94c903d2075c1208d111bca135434a8deb171204042578d448e5338dc6988407806a519a16ac2bf05aa1ca427384071bd63a341218bda880f01448fa82bf075248b4a7c83ff17b6090c0f481d7020234446a28de3057e03dc3c487770d32170c20347298f1207a43bb81d70b8634e474c922d29f235bc0808e7b0c231a64252c0f7080f11ac34a8a7485ab1ddc2e0878509da13846f88e9504862dda15fc5fb080e378415f824105a910fe0b08ae8880f0afc16a8671199e17042e188a719d20e042038e850c2210fc252801500a20f143f383cd0e51129615f82d50ce2101c7428611087e229c6748381199e12943f383eb0e5323c442f87b70e524af466783eb01961bf49544729999e3a740b0840115d1129666787890eee47d41fa8e9d02c253fa21fc8a719d233ec26c8e9d094a1f9a203c8a719d20afc16a867109b6229c6748381080e1bf43818cfc880f0e1468386bb0b86170497682bf05aa333c06587770f0a101c38f843f0c7a232c43288f10fce) (q (ReplayFast.packedGroup 6 0x174a1693cf90fa01e29d2c7750f060c94390539d8f2a166c2e44c03861e0c246014a8584062a129c9c5a303254e2e0a884c4a6ff02ac2d093689a8f05146a347b58f921ed29b4c1f526194d962c2857f030a4ad2668ccd1090632e29aac6e10a014d4e0a28166a69b4bb41fd50a187d60f7c85053498a5a335a990c04507294bde02e8e17293d4bce9088158a5a70cfc0f552c18dc60c3438752bb876a1a2a959c11f03d54a8e0c5818309894a762628518a507055c181527b9142214293cd3dd098935e634f8d78833f0ccc171419d833a07040cf527382de4b6a92ec1c70331494e41a8d46a403161c2db51f995ca30c41878c70a3ef0ccc1a944a59696129462f51e5868a03128d2c45b074139160478e44a30b06f422e4fb98cc631227a7c6630cca31ca79dc5ab0ec93a5e7368e91964a14dc6714e89988a120c6274ae195c214dc62c4e8783160d02742d27900fd37a66f4823e9cf7016c7024e798c3e16ec408c8110c75296e3ce81f914b529d653a848314d139ce2458c4e9cdf064c62b4bfd828e05145fe4e6d8a8614d45894e6b9e863d741e88f389cd315042a18c969b97372c9ea4e618f8e01e272ec5430949396e8228b2120c13966371814524a5395638d86149c970054a6d4e45834e02f2721c08f034e031252dd3e914b60daa71fc7750f061b5c3904e27806a3b6a711c33904b938760de80c29c2f4abc03c4e1580ba3812709c0270179383e371870e9c0b00e403c8e01a4f22372142c2850d1537f604880c0906720cc4764dfb80b616ec4f580789bf30f8c9444df58d3e04241544df1a95e0e426f5c109025523b6476870c9bd3007c12d464d870219326f2d4c92951378e0fe93fc856f17cc15b4d778de235da6c5c5fd1b151afe30186be9a931e446a44de183ea4fd26eec795272525160fa89448dff164437f4dd98c3e396a687c5fb1a1d37561ae944e9b97150c9eb4dab8b2a4aca664c1531991368e0228e868d6b1bc435a4d9f8436523a6cdc5ad279d36360f9932a9b1316ac9904d878b5a4d3247bc37b11ed23c61bd88f08fab049c3ea4d818b7e47920bfc17f068113ee2ff84fa9afb012c22b930a9af715b42164d778bea17cc8f4802f077a146a6afc58b26fd357620c80e508f5353637c939c9a9314d49694d478dc60bca539ca7314b2122c63c4a5599fa29526a2c1810b0529ce24d848714e534e63c1877d0d724b5269acd3507e20f5c79d4d35a34a0f647a74d038e7a340a690c06d078934469518f3d079e3cca683c1d903a206fa681c181096e16b42c14cff8ca210ba67ec49b0932121c53a4cfb8b5a1312674c627078d337e03481ea999f123c24d848714c1332e24d8499091e29a2664c237060511ce06c867508e531de10180dd03d52c8627484ef20b92a1e5908c77150e0f5c79b4c7798ee2c861f28b2098ef2a1c7964b7787b242ca5b7c10908112c861f883d923092a1e1f183cf1e812a162e180e103d5278e0fc8166928b16442e44943928625142fb44f58a5613d24edc52d13c5272e29b859d20ad27165a584891689238634085f6917b07d43d193688d5b1ab436d48b981220972439c7750efa1d92435c7a50e3d1eee5b7848916f51bfe0b886fe8e6707d40cc46ff83ea066a27ac79b27bd12ae26085df1a8d10fe30992c087ef17f4382943482571a7c153410f857e075c0ef810f07ee10fc2558d650022049c09584f5037e004474681950f121ddc2e18b6d0d3212245ba44f58f121ddc2e194f909ea39ca255c43f07ee532415f87890eee170c2e284ab1ac23a0400894f9025639bc27ac69908d61a5466144ab8b8a0afc21f83f709ea12ac09380111ace33d4a7c8d5f1642537a255c2bf021e0f6c27a83a90b8203d409583ff190110fe1fb94c9087e0afc5c484aa895f183c6eb44ab8dfe1e243bb85c10b861a642e28e811cea1a5423584f5199510fe1fb8b890dfe532408782bf0b7e170c7398e8d1cfe155c67a869508d633321fbc10f057e0df406585bf0b861ccc1fb85ff087e004433880f5299a12ac2578d651b8639fc70e820b008a1a943dd880310ba0e443f3c431087249cc73947bb8c86191c4708e72895f12ac21f80f5299a19c400883f70bfe043c15f8733095e35346b08d4129a61a9408884f5008a526a257c4ab087e03d4a66810f057e0fdc1d483fd0ce221ac15f873306fa12bc6d38dbf0fce13d4352811109964a72257c0f50bfe0114257885d10ce217c44487d10f6e50943dd94771a56345c27a941c8f7714943dd44af8b7e0e441c9843119ee12ba435c5ff057e1ccc1be8543284a232c43287e7008a14dc1c947e79a1636fc26588f0895f132c26e8e80895710fc45c44a98b2229ea21fc3f70256043c15f87330bfe010c1c9885f0f6e219c3e8885d075217041fe843f095214b464044a98f66010c2ff810f057e37ec697443f821e0afc1d483fd02561ccc57443f787ee532472543f7887e0afc0878e4f09ea04ac39985c119020afc1d483f6887f043c72782bf0ce203d46d894cd1c9613d43008e4f057e1ccc1d485c11a3e0ff401b8c810a6e14d44854409808239a2121c1b72585043e121810f081236c415f843f095a391ca8282631bf110fe3008d0f28d62332204c2bf0f121ddc2e1840907be017421f812b006a17ec34c8d0f0d2a232c66187cf091601e221fc0110812) (ReplayFast.packedGroup 6 0x2d7c2ce8c9cab9f32a42ce8b66ab9b16842cc849316e93a469d888571162550c96395cf1d22554c24989c111c1567e1a88347052a0a44ae693d795c24f5c623849318c54f5eacf93d70926310c5a18c0b02de4b6aae6c7750efa1d942c482950522550c9d88857116256f4ae78e9109265732ae7ce6d11fe150c2498af699db33b46169313177d566e999824d2a77211c412935895c32b842a1959aa7af54ec3cd93d6ab9b32ac29b8afeab972d8429b8a9a927f150c49f55c98f161e24ae3d3dd09812a4e1878a92ab8b0c2c1878ac4ab87006c01480c4ab8309349ac55bf8f06189ca439538ab7b162496352798f161e2493c55bb83f207cc54c55b9a0a2135c821553795be54dc5a555b782e2164439955b38c1a39ea550c369109e210496395b309322a84adac591135956ce4af859113c953463be878329a156c63d0836aab5f12246344abd86160c3c55e55ad97be12245ec55ab8eea1e0c1919598ab530f4c7f055a7842a084c12455a58c5217daad1cb4b181e49cc62b55a187ca44aaaced59d09321224619559d9876121c627559b8a6a2b629ebcc45169656749eb8c0eaacb566c24c9564939704bc4e5559f95be124c56a559d988a16845a5559b988a123c61d55998daa1c8266cccd90a5a2c52acbc61f26ad565636a8722ab27105423d559187f6100495d854cab1f150c29a9518ab1b52eca7681d103c20404ac5c0b1016e479aa76c319297653b2a74c3192976055c941947129d131e663c8489192156267f7958787e23acaab8c78b0f121e0c8f493f103d6146431381210d1655c40174b3d83a207840804b2b860207440804aa196ae2cf49998b2a952b150c5724a9195422a549998a90ab0b150c54c4c2b870a0e0c1fc4b398efa060cab18340954b2ce41848aa4979330ac0cd4ad195a20c245e45553aaa63342abbc51f2aed301e5948309180d4aee31392baab0719442fb55818d8614d42cd928aa7c34f84688557f891630caabec063045d47ee3c8854323f54b2696485f6aaf71f9446655779cba323217ac13f05e930363978c0caa9755dc52652f58f161e24aa592f5047d55e60d88206aaef124c521557582461312ab9d3ab199e294a519c49d092a31124f8ca3313e20c3c1868a289467293c5018309146555c607491e92adf0f04038556d890e29e2ab5c3b900e155a615786b895272a5c1858a92aacf2b241858ab6a9af1264a6b5565892630c2ab1c78b0f12046c959425f8132097aab0c5532425557e2f585f10d1553161c294c4aabb124c4aa859d1375556e28183faaab3189c1e55557876a1532a62c387298a5556070847aaaa7124c2448ca2aaa30374038554f8c4a469a6a1cac506162b7a601cc031a85553630394749c2b45a48aa91611e4a181421c8e14aa9701aca90554980ba016c87b5547aa8e0fc41eb8f3caa8f3d541ec91a6aa8b30ec64b830f15dd550e10081f503f62a5aaa0ccc92789097e329825eaa7f1684635553d8b2216746414d4d9a9a3232a57c79f295d54ee0fd8adeaa73189c1e155338bb654caa9bc12f18ad54d60378ce8a89f332415b4e5da90a513a4cfc93712a2267c72e89989d133a242448493188154ce2ee868a985705c40b78c2aaa6318147025367a6ce065a9f8c78b0f121e0c038851d07124fc2a62c5e9298954863c5877d0f121dd4a90552f8ca210aaa96c08f011a07aaa95c04b017948f63c5878929c250cc91e5529802a005c076552780d20f1aa92c65304b5548e04c81eaaa434ae411f551f89b223c2a8ec2dd0ec9546e1618340aa3314ac5875517802a007c0625515808e0314013813caa1f04f408c8586a9b30c34a6c550d8e0a4702a85c217043226647438974aa0f0c3c2a195018b42064a92ec53d0f3a0c3c92e54ff825e16a43ca8537295d53f63988ddca9a71df43c184b729a553763ce830f29b953c6187853d11c953ae00f83c6a85f16440b89226a7af50bc2e44de18b464f5c6f054e18ca609629bec65326f9497609785a724b9537e44d8856a9bb04bc2ca925ca9b71b4443954d98f2207bc29e812f0d86487aa60d4c10551535e2448ae6a603012490e41c7a602071c96d54d385621ae2a68c6d10d714b6e09792daa99f008c1e354cb8bce17b4345525d83de49741b548e5825e07e42d488e524bb214c42b87e90fea497290fc1450dc6487a929c24b06811f1692987c4a98b17bc345464d84221932a61c1fb1a91530603c87cf105d52ee10a821905fd52d632988bea95f07bc2e488af115a1fa43f8925da4ba059a9cfd3fb02de4e7a470c68511c152a63c886c30e19526e3c58789242204f2a49c18b06a5114e8aa84531f8d5246023813ca91f1dd43c183230d9e1c82a43c5190a2a05541e3548587120e1428a548184320e2435b85f6a8e706a40625471855e0c02a35c30b1c1d4c0629b81fb025e4c0496854698e6a05e42b45467a1660f4c854544fa3d2146aa22c6c30ead50fe07681eaa86b16ac2c2538b8a364e2c28a5433812a096aa17c8ad01561fc49b4542982de1fc4399542590861fea196c731065950660858408a82704bc0ce4e3f864638faa04c31927f1501e0c085ad0b0916be2d79328943b120c50e521fa43e1c32a02c33304b12e9e2458495174d4ff6013802101d94fe61559236860b055c18253f5829a13fa9efc31d0e414f5e93385c8a7ab))))) (q (q (q (ReplayFast.packedGroup 6 0x48542448aaf159a4ccc5834ced82ca4a6a4eed54313ba4a7c6768eb693bb2b84aa193b110ae213c3fa884113b93a96130814907ee0a3414a8bc901de3a9255fc30b157d3a961e68a911d2e493c752826704ca1a548424ea5a0f2098c77d8ea4a0f31a547c64efba672098c7c84e8580b633a2130ce9102920fdc1468295167a16c41488a910f06098412382db0606493c1a38b1196223bec132911d204244dc0af8e849df73fbc7e3929f1d0b1a54aea953684c305241fb828d179203bc1e68260818f0fe40638460979305245488dcb224e090431482451d2216ac14a828d07ee05240778efb08aa2cf45e490792aaa1a2c3298b1121023a14133805d1fbd41e63c1806f264e548428c947120f13bee89383f71d220524ae98efb1a224df27d6c2631f594df61208b2b048a0a54146843101de1e0ca6284610ca24df4ac68b112a4201547428e0521493bee77d9534a24f3a4414a828d07ee05245489387044608848fa8dcb086203bc23080c726fa2a1c58893f11faa0994893538782922a446e5828d07ee05240778bc904c3493c588826121033e24132908084c34ce41304b1196223aca99cc05b1d09098686b82611f392f26ac482651792493e329834704b12f2613390809657181c2fd90c69623099478240c78c4e3bec0634a918eea1e0c191959493bb2a445e486ff0a6a2c424cfd1db2a322c521fbce91016e02c405c8149086203bc3c18291051a0a5407e80ff296a53144cf924f07ee085412095412a42526c02a806f07fe3974abb8b2b27c22772927c7750f0656521fbc0ef1d22052405c80b1016e0a44146829501fa03fca62899f07ed3a163038ce89c2b401c0af909899d300dc927924493bb33a44ee95312082057c8aa49dd9c2a181c30290a4927f24fc4ee4e1599d24e1c550c8dd00723a121fbc4310492088ca8e82db0b56116c22c84011b964ce4a658aa12a8e38543b19547080254cc9f890412302465c8ca803507ed54ce7aa8f570e0a31f29f8d5492a614ce610982c32671267ea5a84310646091412394e50b56116cae984011b964fc44cf94cb1541267ea72845b080216ac05083471b960c1c15e899f26714fc6aa38ce92bae4e1e8938263214933a678282631dc52a8667495bf004213124cfd5431542267a99cc6812ae22384ae494d0a0f34afcaba81ec9f53010c277923e829356ac0a44f038d6e55d277dc47508c12f460208ec49673181c9224b2b88ae47d423d95328af715ec132826720f115ee7d482631f0107b63b182e282933a442a9857b167a0a3414a94c50a9a13cc1e6829108621d24077878316720e641cb83f50a3a07b406d80dd01c20d1ca92955f27fe12e408c812319fe118c2d8954302925504a908efb267105261228247239a05220f6c28d052a53141488e9101de1e0c08081ed040650dc5e893f108f6118c9c394cb0b5655d42628b2b068e0084a7095211df7558cac88ced04ca3bec7758f031dfa0b9c34a846b17e133b66768ea8ab233ab41328f00aac7558caf2942caac7558c1328ced2231558e7e08ced8d2a54dcae28ceca7e31df43ba8651074e1d94a8e86d104920854ad25387852a0a34077878308f6118ca6585ab098a55d4013802116565494a909339a6723c241328eb6a6734e1c02e9339006601e43e387b324a20ebc23590fea6733dd47dd8fcb1f424ce47f35387a25e09947f0533982be0b9c2358abe97a310c43a48245048e53948e685ab08aa11eca6584c5004e54940a4cbd1029249e693c826704ca3b5293ccea504c63a820a4d3d524f2099c83e906900b6052293ccfab04c63e0a5e8d27917a23c2477382611d6d49e6859912f04c23f825e8c05d2ac52ce6ac8865108c115ee14682951d22154ca62854d052203bc05c80b101fa03fc05b95dd0f161e242a6955f23d207aca65949b296a13cc2a983cd08621d243be878316724fc428e83fb048a18a41209279097215ec22d95410d16155499c82bb005e190c02a8bd1270e577c30e83b32bcb1ecc4618d0eabbf3c041318edca70f4e1c9ea942d000600dc01a886d200621e42095387829200dc01a9000829317ec03c87cb11a605225e8d3871e823c2478c8ecf1e923b9c1be8bd0a70f4e1cab18037006a402aab1c0790f8e1f243d9880707660ebc2e5924508d642ea9c3d0b322ca55348254bd18116104c105810900824e1a59cc54d2abe526c2a983cd0a3e10c43c18627077a0fd428180c7005e117459c95630b121d8c96395372bbe5504a90869517a257948ce90452bce45625e8cf291e323b3c77b82e717a24b747ae55e5aa62016c80c90e9202a5792af3d2dd2bcb057c56c55df848a091c34a95dea4fb181493e55dfabbe578e85482632255577eaef95e19e12098c77355dfaa62016c838826321b1577674880fd051a0a5434083b508f6115cac855db9dfa098c76c55d9a22e098c84955d78c0a00e446e953110ce017402d880f248a41a2aead5c51649574e11195d18db21852ae6c5030a9554763be87752a3953963be877529c93a46ad58e90ab471644653559f842608840174e91852a0a34a628e90aa6f318ca9b95a2aabb124c2418b70979f0c345e753d78aa6551a90fc2672139453e1f183d7229d2a96186921e95272a4c5524e91852a0a441a8959f0db21b447488351068e4f5a748ce912b9a573caae848911c2) (ReplayFast.packedGroup 6 0x183c1338d670096590c73382df1b2634c43c4877723ea0fd434c8e8d02c2133ca7a56439c3e181cb2182df1b25590e698805d28ea0b4c71b4e1f9c3e38261318e08a8b710cc9a183e51a613a66305945b160d387e74c81312a0a39d41bf8e1f0c16082c06586471006230c2ad8d309c3f1a7c34e8e1f29e63a02b20c10b09b658fe34e84b49143168c0fa928a912f228444b531183ea4c42b11c2c7246d06260c49622ac7b013c09e536d8ee24db299ad3350ead58ee3d487a70db558e6281854cac3b154c2a683b52c3958de30786daac6b48dc7819228ac670fd4b12451788f2145c905561dac3a11fab18c3b507f514561da8514ac5f1aa43558d449207240c42c91e0ac5b1bb42a39214ac570f8c9a156298bc617d436d56278522282ab12c60f073d57163ba87732b89588e0c2802e8a2f076c23b85868a2b145c28a81e10f0611fab10c3b70d0a11fab0fc47908f61e0cb0ec1e10a394e3623c847b0efa4e3299fc18b267d1cf639e87410bed586e33e920aac33038423f5617809e47d2b0ac01b005a04f2b09c049017958460279436ac1f0ffc1cf4885910a21b2b06c1bd1af9582e4079462ac1319ac2e7855aac0f19f4b02c7a90d31580e010813cac0311dca9355ff81260302afec1b9271d57ee34f82a4abf3008495a55f781ee20eaafac5fb163557ce0468093241557c602788f2a5930e0c1cb92c8aae71a9415353ab8c8e104a41dc03300f1018630f805b10ba01848f793a280ef20ec3e487b70c3e17f4382815f00ee18e418b80ef0d1a0d9c14b47c5820e041408487c498d355cc9d5848b18d157bea7095ed9bfe482aaf5c3630dde1e321eec09d07b9519e03795eaa7431bb439051d1a3a208fa892d12522560f7c77f50a1a7424284a3355eb8c5e0f1a9d0cee71db60f4476e52ad86764e82902c6b30d5e1e3271ad205293d38ce44288608d4f1aa4353878c8fbf07c4052819a8d43036495646939c6a38cc0f545598f4608041b5885311de1b8438795af028e57ac31a830f0dc21e8c100835709121a4c0c9836b10a6213c3f488991176278c9aa93f30d421564085805d0fbd57ae18787eaabd3214c44c93550916527c90288b2abcf1bac37485f682cf1e8c0ff937b02cd57766da8720abaf1b84298870eabab1bb4ae2c3b5242a56fe0f0847e8fd705a43f59304ab5f051c370879d06d6214c3f4889911de278c9f984db0e194d560a3853126a9560e14b938b81d61a24ac147378fd656c2369c73b0e6e1dec2a3886b0da64e2c1dd9264ab571e943b255a5876a4efaad0c30f2609159633a835d10a6215c42788991baa22ec2b284feab2b144403683c880ff1bb428d407d80fe000403e54878bb6177ca43938b098a00841e35539878654e4ac8c62b0f19563630991f4ab130854144558388fa55de9558288aaeb07f48f054cf84c6407a912c041248a4894099518fa33213548c751bda37a46729ddc5eb299d070639881c09047013c1d044278caa109a0e0c24d0f4219bc0e08273038a07249dd41c190462084421884f0662070498a5571821e04c2ab1c79f0f2a31925a4c59d0b162d228a7c59d0b162df21e7d14f22b20f3c8b24077806a01da142c653050951660dc9458a8e31bcca384d47861a351a2d7c73b0b5d4a0e37c92828d6b054435a4d9b8e82366a44ac38511290eb61be83ac90030844400488f8216223a9b0c14526c1557e22684351f853f46222844d086a3f42a8cc445089a3efa91dc26720ed476e3cd85c8a2a319ac91d838c99b310d48a849dba3b6546466c4949aabe276c4a4555f8a8614ac4a155198a865462985c459261554de24c848f090e328262ac489198a150c5814b47968e164462a53438c1a01149a14fd389b63f4a8ded1bd09b2418263dd53718f64032a9bc4d709de4012a9ac53516154d269a48b130a422c629a4c53726910a163148284aa6742741319120aa3b191c324911aa9cb41dc1328f7ea98b14d497250818c020f7c02e8ce89f5b3eb4840549b889a10d47f15441828e13f29f8cf2507e245e29f0d4d715dd4e1e75683d11d6d4df61f583d323554c4ead78c6ea597022ca2051bb899e13848dd505189ce137c2669050a47f018c92b517593b212244e35127a17e402426d90cca14732a42448c9ca0f340b481d84d720653cc622d87649e27042c26c92ca9df700e491f4ea59d4a13bc26c91749d4b456c26d91529d231a7434f8f1299db33b47628ec909ae3b42676cced09de13647a84ced9e72136c7984c7b89b2430a5e4c69f0d952c462229530960f1a743654aeda1463ffc26d90aa959b32142448c74927f2b4c5658aad26262bb249cc93f134e14dc49c4aaf8db21b4496a4a95891e12644df4a918d02497caaa49dd890631ea4cfca9518e124fe4d3898b25ca254a1fbd04507ca3b3a0a4c1491dfe0f8c784414987e25682063c3f71d220524548877d0eea0a441468295018e1d94a72951d068e0d4416f86d90da20b1c12482150c5224fc615958308c524fea7087831b962cf41808b1084c3476c49f40c7852a0a341fb8e9102921e0c5e48c2b264a031c1cc845504c2085412283ff249e01bca9093c501b6027a130ce9102920fdc146829517922cf42d585b10b120a44548878304c23a9412382db06062b8474b924f068e277413293b1109e21044cf929b19da058c75f499f933e)) (q (ReplayFast.packedGroup 6 0x52f427d48b385ba0b6c4594df3818237ca48fcc2b123e26c4332891f070a0904aa4856525ce54c2692c06109f5247e61582470aca0e143468293052a13fc490891f12760c248bc9161136f17fc27d9383293d247e015801d070e10c405380c11fc522ce48f89a88acb0e0c7998385230201741c4918b1c9a30ac4db9155048e0c641918321048a42944b789b309fe24ec8ca90ef006e0514371879d03f2420410f836b100a214c3d991ef11121fa447788b3285a16ec4f1870d019e1594ad787c52c7d26de61589b709fe0a4c14889b1093a24824dbc30718563494184830f12de26dc4d94d25985624ea4dbc6ef2c8e34944db866313614b9e615905b893a26c27f1c4391fc53806700807a933b1dec3b8872293271894abe491f87060e24973919720b613648db44ff89fe2674a42899309160a5448f44ffa6d60e141c3848909fd4dae24e891e9b57168c0fa87950a4236ac9b585c8a90b0e141c3966089ff55544c944a78dda52120a5c14b094e13fab31d1b909b241728c1c3df2305598633e847893bf150c296966113be1bb44e956618a3e14b4a4289d2890303ac240565f855620b2b2ec51f0325596e147825aacb34d1c41181be89fb051c3f4889913c6135427e565786364fe2b2ac7170f5d594e00c801703560632b28c78d0af212ca719ce33093d593e0fd820115bd593636b8724ac9705bc2d080ab26213f562ce931096e716342d0859916e5110e221844b1fa905a62a18145061a05a2a1fd52d287d284624e8a10a5a70bdc969564996ea315c9c98ce4ac8f1e94393540fa81e401ab22c6d70c29590e0919228abdf1aac26255e98f061dd4393442381ca108aac6c6070c0a17ec854431d8f560c72ac4c543032555ce82384df20854d76223803f072146262229188a47f11342228fd8a31310d48c451718dda146274cc04307213a4e07080db08553a2e1c283bb02a23a2a50ecba714393a3e34f82a89d17146425d85f69cfb00fc738c5ff0c3e37c270dd09d0e06427a6f9c4331be5380e70182dd05b6416a701d0c905be401a6f9c4471fc52b668b88ad8911f133c44744238846482a6f3c48b1611374633e955882b70e840ad839e9acf1a7c6b343058df20c12366c3eb0d9a13ea6e0c3b52c31363e91f8fcc9ac71d0c1a04d2d80b6374247bc575031921f63178245246e08fa370d2af0c79188632a85730859158604e865904b512ce90284c4882721f4a3b41a58aea06942da43ad8ada13121aac67d078211fa167c25701ca57ba0eac30926b901de03b8e1b1bce07547458e7d05860b1c1628dc11d26363c305804109a6042c74c85a30811075603b8e1b1bce39f40f181e703aa07741678e930d3a0b0c16282bd1b82363c349860b0082136c922880b11b2362c74742cf80ee386c1aa808317120b2c2098d6280ef0b3c6b1807708250b3e6e98e03075a01de65881e303ce07540ee82dd05b60b3c7498d8f0d260424173812b105632c41b28d2d00ee3a3a209c2671b810d561aa8e93082612cc1318e0289670d547498dd31ac6099c209c2dd1b810d561aa8dc10826380c6e982671ac5104e1aa83ad84c637021aac35509de0b6c6c743558c0a0dec1b083652ae6380c6ff8e710c8e10e46e98d63007e23dc042885d10ce218c90387e511b2104c20295891b1e22243238cb1041a0d541158e1b1bce39f434e810b09662c1c2b083ad10061b2409a86e126aa1d443108df2845720a4106869f0212200c3d8822b02555626658820d04ce37041648e1b0d3e5622ab9c4452ae6386c34f86052b1a0e5401c8d2cab1b1924302837b1962083442e95899006187c747557387160994160535b8b824d6a9d7d3af0fdd1ac635882ba865705bc19555238a260f2aa7bc335057553d60709319076a2cf41fc84572aa92c966018b24a9cf0d6c0a287f8a8b753dca73540fa81e13b427090c8a81f433427390c4a7131e5c0b885971c0d4dee3b5832ea5e74cfc3a284c306814ace1da9554a47f09948915171a2e20a444fd517185261274589507984ae0254a914e8d8daa1c9218ec31d0dde1c9a740c56f097d395e7529078931f3c0c9f2498d931e26340174e5383f24dea724c1112ae538de41888cc9c534bcc0f54e11888e00fc1c893890159371e8aa917109b240d26d7c6650cd233926cbc6650cd233ca6c1c2172b1134963d4831f0e4d34761b1814f256620b63778300902b0ab417e42a180a2184c1d14083810636bc692808304ce36ba041ccb1010638441238e531a3a38a430f805b05ce08bc40a882d05420a8c15281090d3e360c1708e56854332c4729861f010638441238e2905ce347402d822f102a20b415082dd0256395a150ccb11ca6020c70882471c52347415081091b060b8472b87050bfa0fc46b340838106091c714408399620d841b18ddf05820b2c1648e490106395c6c183810216136c01d8d1d041a016c0af940e89eb150c24d885311de22643f4830f093a1e6c9aa81472bae13d40b485fd00ba57a26c9cb610b4632b26b3c61f05ce18f446191ef105208bc00682a69a6334c46b38dc70ce200d46cb81310196364c1238e3702be39d603d8e678fa223342ad4e5180a2563270fc20d247d382623588b29b2f17042e1805b00ba365a6b3ce091cea359ca2d8e509c1354147044d679ace364e09883f11a61359e70f94c91d02) (q (ReplayFast.packedGroup 6 0x579e0bd81bea50f080c943525780ba495aadac0e9005d56060ff9580a4c7498c2ee91c6800300040068134ab23042c25a4da592a6262cada8e06912f1e0c3ba87208c8302c4080463f8c82172c31f473d806a3692313c6272b210e2644b8388803b007439e4189803a06229b1c01d26c505ee00e817a8da7007436955d5803a579a9a0c01d26812abe00e8aaeab170074ac554ed803a53b2a74c01d29d1567e00e959eaa830074aa048e1803a238269cc01d1a714ffe00e93fea78b00749e2525b803a496a953c01d254d4b5600e92d4a50b0074942526f803a49ba932c01d24c9479e00e91e6a3d300748f4402f803a00ba2fbc01d0bed0bce429884f106a21041795599926e25440978994aafb2ddc7734f9184c6099c7c8556b9ef2099483155638b2222f2aa7c1090d3e2002a72c213042e5392a42d48508c155263768547296554c649a898b277226b24bfd3b512fd26ce0ee89b2999f15341ff402583ea009243ec06f10f931a66678c68aa47151caea523d84f648f2a27c5f5289d0ade2fa82b6aa170c6cb2f54f78c56548a740c6b31d010d560748354a987047ca7b54358e7650d240ac14f102952f63d1956288471a0421140e7803a09ac49a80e69cb30d6c72c536184224d82548ca912c312a4e1b38a92a47b194c91e544f8de6513a0e3c79b038d4f561ef93d49bcb1aac6f242b78de60ada8ddc4e7237547ee0f791faa5eb18a497a549781d255aa52dc30914b551ae3ce946aa90b119c2d6842ea76b24d44ea93b913294e7e070920a84eb4ec49358274a70724d41358296a6f724742458990a6d70a544df53378b46163c4ae52e98e561cbc398950aa5cf1e5caba8d8d122d4b6610c8215063e247a796c8792595253e4c4858f130524ce499854312c125262fa82190bc617c410a85eb060a253c18d8948929f086410a83050bea178c2f885eb123e252249ac935051a3cb44a7848b051e24b28d6c31905f9253e4a7828f1399249e49391a78a6a4e728c0c7972ae93d463d386989e5b24d44a78e4d893a3932748c59d138d3936244892482ff086410b817e9b07360c4ae858b12b1360e2c8859d13a927966c1895f13da4e244f24d838f42198c4b189e902e2381a069c0d30e3d25ae4ea8959132a259c4f049698036178c8fa4967814a4e224b2c1e10511253e07586891b05225e44b92d8926b25ac4a7896912ca24d49728966926b393449a496b86a225ac4b4896512ce4f1c49a4e4d8a6e259a4b4c969069a25aa4b4c2930cc625a2179d37b05e513fe0c584fe9c3f031c6e04cd18d060a22615c1ef27f6168c424939f1162058c82d48139946122466845cd80b600dc6158805248a17342e582a510264e8a615d1ef105208bc2e882a49363195c45f49a5803a1ea497445ef8a5a17ba4a5c7110e2e1e321c6c63b071a250e2e78cee928313ac26c917292771e0c3ba871e92431bac31843d59a220f841ea47379d223c6c3528f508a47189470f43d587de0f5479644ff8432085c3a28340894f161c2c0873b0b790f3eae29220870f07e439b89e2803b250c00e43858c120e4a1c1d09904c6447200ec523003a0e1c4a0401d98560c8c4a1801d07060e141e789b1290a2694253848b1241129e4a1801d070a0e0c6158323079e39321c4c6e7129500762918943127646044a191a71286129c00e8385071213fc9f2854a92e31ea439044ffa30246b427f830912e146b61489180a34f12641c3519fa74246362a58724a303250c8c0518b8f4a56628c0c523128144d61f5912ea20b1eac3d4829692e30a544b850f78dde0c0a82dc7950b913d1e06693370fbd3cf637787209857250c6154e0180723802726c295136130ae25385530039274e37189d293bf1b8c185870c93a70c34a6149ab8e620804ac047b58f6a01ea4d4c1f92b6125be89a82632189252e25193f492870e0c1c283fa92832484245896e8be71e6c4a245ef828e278a2f4c6e31a8e3a3c38645e1899e4632297c4c9207d0e1e1c28387091255544d2452387060e1454344a7894e1784297893b0a462502297c5270a5e26a22f0c51f1855129e25389d30a3e17cc2f085ef0bd2250c29d8c2b1355129e726851f094e252c29b89de9c9b150c29a89409c131cbc3cb87569be74ed49fd4de1814a381a4d9c1df0f19247e37782fe91670b9c724882b23e6264a438c10b24490c461ad835706211596222915480571e54a1740258f2a378200ec383070a34441c283870aca0094172891f10e24d0c00e8433233d00763069343086200ac00e838700ba33a40778df290e315940128c2b070e21c44598433216d21c6172891f06320e1c4389169216e09048d68d2521f921c661582e5123e0e1443890af00ba11aca98896f934a521482d487180720904aa48871102e25bc8828e4d21ed21c6438886511ba13ec2e59497234d25be0ae954f2745247e1c283871e7a3d1c48f93431dc609047aa8ef50c3a018c117881710e2382248fc38708663d1a012c56518560e1c4b789b3004a3c947a3891f1dc63f8e2199342923f30ac1c1838904823bd41738f1505920b2c67689a8804b30ac4b7891f0aca26cc012802b0bd200747f18431049208fc146827701823eb24d9c30706460c844d984ff12761b8c0fc879d028a0dac42987e911de278c38684ef13513f8e01c83852686431c8578e4d8bfe) (ReplayFast.packedGroup 6 0x155c3a948019b76155c6df46e790021b9a413d425269d20061a88800902f0a546344801889216fc3eb47f3a4ee2be429b8ca48fb332d42c58ca88faf1f5c2cd858b196d1da63b48b6b0b1e2d923ebccad0b1e329a3b4c5910b4632da373c4490b7e1936326859d2b4519365b2858b16c117365af848916cd16563e7873c857f016c02e82be860b1ae42fb42f3802a5272177c53525a10a763c187750d0a1a040bf872285370b4cb1142618dce4fd2104c6d50f4a490a0e5c51f039612245898e970a4245c458c41cb8a3e2c0c2908535160a45c4585417f8dae1b3c2fb417382e62ac42a18bb682e714d429b8ab4829b116470e4029926a05340b98931069a0d1c1a8891d1236245c0f9816f0052212442b92d7269d00a649a826101a203540b9814d12620d4448b8347123605bc126834d123a07cc014801b017a244410c82130412085410b87f51136072c14e817f0536044448c830525b224a448a93f3125d0a760b9814d126224d41a3891b049a0864109821704ce41d20bfc20902e605344988351122e085c1098219122200a400d80bd069a24740f98935068e246c126816f04c20354068817f039602a43df882f102e084c10a821704ce418ca7282e70ad608ba0e5cf7b1f4a065c02081090fe505fe49a826101a203540e58173029a24c41a68351122e0d1c48d816f049a24740f98029003602f448882130412085c18382d306320da448c82f305360a740bf8f7b0336065c7d98041252e23f20bfc173029a24c41a3891b06a2245c49a834d123a07cc1838369109e2104999892b04c203240bf826b0156248c8f1829684c305cc0a68931069a0d4448b8347123605bc49a891d03e60d742e682610632245448c8145039909860b9814d12620d4448b8347123605bc1a685cd126a093448e81f306ba086410a821704c2246417790d1221e0bb40e642ef926a0d7410a8217039a0bbc17490d284c305cc0a6893106a2245c1a3891b02de0d342e6891d03e624d41ae8219042a0bf409f81cc82e705cc1a6893502fe09ac9ba829682e705340b981fd03e226841a5896282e705340b9898909fe0d141a189e912c605c405289a10b2a215c3fa82608b2b084c10a8369060e0922130c19b0b2a25aa0b9c14d126a03340bf824d04c205bc0bb817902e6258c4f4834b134219343eb87d91042215413987692ae919361a589a1126a093448980cd04124ec442788511042206c137864d01f609a401b805b0fe5193605080a7138613de20a84f684c324d406685cd126a0d7410c8215039a04fc13091ad12e5173649a824d104e2124295c2730eda4d3a130c145129905360a682610cc624b227bc5ad08c50986149891d02fe0db442b88b104c2581c49742618402249a0a6c14d06960a4c4008261068624d4331895f130a02949fb939526d10986014801b017a05fc2c49337082a118a0a6c8010e9205fc0a6826106a613fc99b4261868a126c13087490b3613dc9da894e89ef16242fa802d082a06046c384f70b0109862cd89a6829b4e0c400817f029a09842d69399244205fa27bd2912569098633e8935019a0d74130864d25d226641a2897502f24d3c42488b1109a073482d9331251e126c20184f7131611e41da899684c314ac1a292c70936260c28f89ad0b9a57143d482608a5707f43cb91e1109e210433e8935068a126c47c96052666261c963852b0a3e0f3c4c048f9aa6225da0a6c17f0cfa05344a892c70936147c4a99605079e2584295895a829b1d241a984ff03fe24d41ae80a511f226643ca93eb02e2126c28f89491b4a3d1c4b6814d079e265a47cc219042e1e5c6f0816b06821dc49104801892a1d2449a880105260d0c1a589bf12f62554398816f251920060bf893504d600b4011802900360a5c4c6867d03fa1e5c8f0885711621a643d489c1234e26ea3f9c7bf101a2ce2336c3c9150d19360fb89368c471cec79d4593a0ae473c821425186e20a5a0bfc925270624940bf8251068e0d442c98957132225f40b780a51d2222f2128c92502fe09441a2862309162742311c593132225f431187a9139e26ac4e3462382fe26442e6c935049a033433691808b27122c0bf4251924a24d41ae85f5043200b41098029003617344ab895112c619d43cb92e7109e21441a980bd1042236c4ac832709fe1a849ac895d098a094439785931176477c13282630c463df43268f868b9b24940bf89350bea086401682130052085410b801b0b9a244c1a980bd129a278409e832709fe029409784c51ec63dbc7b08f651ebe3dd412881110d4a187c30088008b9b05fc492896706a60c9c27f8947104e215c9738029003602f40bf81f1124a24d4066835d043200b41098999014a165c0b886a10fbe3d1c49b9599027a1fcc0a28f651ebe1f642e688f8928f07c43fa8947133202942cb930e928f084c10a80a5271209244a3832312d653c44f3496782fe0d4c27f895713a226444b389c8924b05fc726848b052627320bfc17f1c9a0a4c496417f93da24749bd8931124a3934496817f03f224520bfc91d0f2e4ecc48d936d02fd27b648e937b1262249449a891706a613fc973892b109e27b49c4537b869a24949bd963f068e246ab1fc2010f464ece49a824d27664782a9dc24d2a764fda4f6c82104ca4d624dfc9bf0cd227b2943c5ad03024a1a66fc06d19bd)))) (q (q (ReplayFast.packedGroup 6 0x4444a467180224ef2325c01127a11896008925a8c2300449ee45c38022243a2e0c0110e7116fe00892b88ab30044942449780224962238c011242110ce008878c83d700440f542ed8f22511216bc12f0a7a2a9215fc01119be0f1a0f4d3db0ed1077e2b0931c83af173c20841318baa1744208800b0761043e187855881eb02149af40d194ee328c2458a6a81971894401401180221ca4068401183be032c008884a8197034416b8d31019610c407a94d52686393ca8986e081eb1e140ef83070eee004448e40cb8f0a077c183877700221c8c06882d71a6217042df89db0b6a3a54a6a818f0c16032c0878d912816003491240cb85ae06ec698401181a2077c0eb80f50196049c0988497002207a42228d54826310c406881df03ae03d40658131120e1dfa0f4c90700223552065c2d71a6200dc0278b890c1e47d41e686e10262032c3ea40f583ae034416b8d31057e07a45c486e101a24af409880f50dfa032c37342bf8b820f342a594d483d30b5c69880d10b7e07a49a184310ec616ca0f4c0d103be36140af867083af0fbc06881df02ca19c2068c1df060e03443bb85c10f0a075c1768dc283af034468581df05ae34c40f481d70b860afc0af84331ad6544ca7c8db71a820404a718dba886710cc09842bf81a235cc09880d11a16077c06582d71a62049c0088d412a26125c6d884310d9a241c3828dce83bf034416b8d310f1207a43bb81d70b86192c15f84711a1635040ef8db11ad653e40988db71b76040430841df857e03442388d411a16192c0ef87c90dfa1c6c09880111b9e0fac48a84ef1df51f2695e864a88e31ca401b864b0262032c95e87c908e11ca615f87288fab52fc9ab47c9879a1bf49ab449785ae34c42df8cf6886736c42ff83eb1e2636fca6494f31b9e0b2c6d342bf8f920b5c698951301a210cc6938e471b760f94306813101960afca31934319d2201c24b946e8f930b5c69885bf0b86228a219c2d71a62544c09880d10f92342c6d8803907ca10cc2ff839110be1edc0688d0b0196156a3e4c77f086658aa3bfc0cb1a3e1c26a3188070d271edc2ad464b8c9603446e186930dc3099c6b246938d261b8472782d72a2634c2370d4d51a5e03446e1838b0c1a0fe41d48e9d1d0a4d0c07b86e11ac91a4e0688dc31a5e535434981308dc316fc2e187e68d27170c06582bf28c61804674880701de1edc31d868d14a9192e0ef83231119175e01b93568993148429b8aea862332042968ae883cb116c91141df83d207943bb85c103ae077c3c28311079a11c4349872719190c460eb81e50622346c0688dad03d2077c2eb84c90d26192c715812702621b845ed464b85ae34c46b59513026238b46a880f72101175e32587c9100e175a325c037124651dc57d431181a236b468d81e903ca17040eb81df06221a4c325854c8ce304c4ab8892728c5192e37e803705ae34c40988011019635449ab951307d638aa188c7770b821e1428f82ed8e4e276a165c6092201043e0b2877e81e31a7c1738deb2406362a068c0d1048e170408787d50a9a276c6c8877f1d2a34bc01a81310bfa03c44858b151cca136c4538e7e821f03443c282470eee1c82068c131048e19c43ea86e105ae34c4a64878903d21ddc0eb88f101a238c47158b890c963542068c2470faa19c437082ed021e23c415f80352992057c03d87c723de057417380d105963862068c67102be0afc01a807b0f9a1f8446285fb01a10bb62e083cd1ca2152c48d40d182160e040af810f057e00d410680cb05ae01ec3e387cd0fa247bc3d887e1107a23340ae85bb01a204cc188863d05da05b4384922691e3091c33887d50dc2043c10680cb05ae34c4a648d1f1a5653e472883811a4e0f342fd86950c8e18ec16588c3288e345a370c10f019653242e080430bfe1b84695892909b2152c2a683cd12491b862ff80430196170415f83eb0dc224ac2a686fd2552232c3e7886500f623c40af84d91c6124ae0f481e503ae077c3498e7f00c2547a494c0431a3634ac6978dd92af62312493d24d1245249637e9385072518de34a86368dc304c41f982bf0196170407a873d2b1e1b82491c0371b312476391888c922348c442e882902121a7c6f5860924622444431830d28f51dfe0f481e503ae077c3bf491b9c9e0fcc68f49198216010c09b9295071d245e3058bc8922b1a7434f8dbf29e6369a489c5ff00860e52488d2310086529a446c5c113b51dfe3498d2f02be364216bc77f05ae55c2264c16102c6346a16bc917122a03d40f2891303ae13243bf81e903be22346978dc302be0b5c349488d8efe22342e086d513b5132648884c9153d245e113821b04920b4c3bf491585be1dfa489d2bd0efe1b544464911899216fc0988cf50d2a453a483c1311a4a55c23bfc88d0b121dfc3bb8764911b1324483888d16f1241e2c585bf0b3a166c5c0488d899216fc2d193ee90f7122c62546e780824d5a2ebd463026113261a886e70b12077c0eb84c9037e02e443d44c98faa53340db84c90bae38ea264d4cd024e00446b084c909a635946b79571111a51b247cccbf0912335a067c357019e46040fe8906913719d413a487b8b8621ec2c5858f198e122c540487b8b7e170c3a9848b10f520062cd8cc08ea729ec2cd8a888baf1d4c400950504ce175a400c26710011d4e6a08d6104c6) (q (ReplayFast.packedGroup 6 0x99477e433f86c60cfa77dcee304ce3aca19fc157067e48da763cec704ca48ea763cf7f04c63e9a731d24721310e8e12c82570bba0e8a5f0c25904ae1794a754abb97c22bc455d830b15a5397e376815897c35224184830f17c1344e689807c957b398c1978abd15a90cbe1978e5e9d3b2e649ac8c4a9d2b058c0b28ebe99ef1bdc1804bcd99ee2f32748d51b06a5388e04c8e229d0f057c2778e7f89da3cd2732c15f1eb613ac79c4e2b8cb617da6bbce2b06a51d0e6bb8e8b0d691cfe1a0873f0e85393e5e4905e8747005c1d14e4d85560d4a724c77d068235ca723c09123ca50c25bec2bd05a204922e3c5c70b46163c5be4e3b8df22252719d643246d38c69fc94429c5b1cfc1a04e198ef6386255ac1090d3e23f49018e8e89633b0c79387371e463c8479588fd0aae12c446f4577956a1e1219ec33d0aee594a715c2bd068118b631687210dde08fa714c0af26c536de32b8db69c33196c37b4e158e8a3a1a6f8c46108ce106c2db4de18c3e1874871418785860d040c381832b3d22363d5888c9bb31da40624dcfa43a370e0488dbf868a095a575c01f15d536ee0d387690faa00540604db7867609626d8c739256936b61a083529b4f10649054da58a1215322b4c56908ee07aa6ccc3251455229e3d588a69b2300441e44d8b840606fa63bc75d18ed35d6a1e81d31ae936169b284be9aeb50cc2f28722866f1dec19b83009ae7031c1a94d619ac24e1c1f595a89adf0ccc91b4d679ace0fea6b5c5e72569359e20085472ab13596377831b231512962528c629a9b147c6a64d619f9e3f641ef8eaa9aab425423590969aa313ac4834d49920e13bc9674d43948e27ec1848a2e9a834d6c37a85f698cf57742a949c19382319a698c3bb0c6134be24a8c4189163102695c1ff2b021dac6a449eb93d601ea693c3df1fbd347e25d854c98c3162c2cd8c608ea71d4c2c5858f150134760fd89f29a3751e432d42b985720d043a1c7430bed345e12e8af98bca2be2685c48914dd33de94f8e9f02c63aca67ac4d909de3faa66fc739196f184495a4c819ed23ddc26b8f6e98ef1d842194bcda53e3aa2197c32f061a2f3260ac1b5040d300e0de921c97ef19a49ec4bf38672069c1a94bf198ae2c4c1848bf697d72fac27584ed22b52fae8ab84ef22f92f6e274903697b313bc27691929793139427384e123350f4e31383c687a30f448228ecf07a6412a1e8cbc907d60f447634bc99d8a0f7c81e4b95a06e45f426d91728def1bdc37985f6971f187c7cc4b79803a2d960c4858496af14249764a75a4da29d2592c655086529d624a8a74960b14f4a544afb82fe0b8a57cc5ed0df51c4e389871908652bae01381589313429480384eb218919c633881af0346262255ac33903d51c5638a871d086515a60368568853b0a749cf4aa5812a03b254fcb8f06122ad209bd2ef026d2a268f48d2094ef449453b91351e0129de1e883d31e1128c665788c69457575439049ed8156029c50449e9a416519c54349e78e0a17f46b349d187f6142c20049cf87f658e420049cda03e057c88b49c9a4323f424e3ca31061229324e1c08f017927066ba8bd492333d9c7df8fc51cae24624dfcf0502be40824d9c08f28e526b6622830917d126ae1138cb103d6479c39149998c0a111471988dc932f121c52249918ef61dc4390498d931a3b6c1f890a8931b0f8c1f28ee6931706cc0d481ea8b9700e402d85ca910b13cc2a645c38122170c9c7465d87be4bda2e5c0791c0a1f1c2e5865c8c4b221424f45c38122170c0d6806b0c4926260ac81ea8ab357542ac49878bfe37c24c2c05b0c3e51724c1cb95155a0c3c5d249818ed203024bec117005d25ee07f80fd03d51cbe0b8872f266925de30385fb1f1925d6932876492e72a4c5a2496da3ee0b8a4aec49912b925ae00e857e9213058c4844967823605624b1cc031a862c924b0cc5106122fca4aec48717e1256e19a818c92ab182c58d44b1a40e22249d5800f0961254e058802e928f251c13182671f5515f62be89b292a328dc2458c14929f28ac2458bd8929b55fc520494b893655b2484c2e712112526311818c928f3e0c132907a9263420c1328f8a925f098c84a492d8b46163c5ab4735830e060c01745698a264dda197c309061e2faa096d3ff0201017e39a81f50a86476c455889f24c20dfc0b88569115a1fc442088af106a0d643cd86ff0e660cc41979461010a04b40949361283a489c448805f10624fa4724492ba58a1182494c081015918363069320924f039c144492584ee1582491c06b00ce07aa48ec1db24e24764340847e922b01741ef8914923717f48f6491582be00d403d433f867e07aa487c60925f522a627788a9252a0e120d0c1a103d5241e483890f20aa13a481f490f89a2134c8234907ab72417a478c1e90325231604c81ea914f1bbc9ef48a18e622282451cf4f18de19a464c489586325502214c42b085219542c1488d8dda151c393484b909622340b281611ff9223676c81631d75212e70a8ee28023004466f46278022189a3f3c01112951f56008943e8f930044b2844b3802212ca3c6c01125a51e260088e288f0b004483c46b180221ac23bfc0111a391dde00895c68ed30044a96473980224812353c0110d4d1ca600895388e4700448e846e7802257aa370c01118ed176600885d88d9b) (ReplayFast.packedGroup 6 0x55daa89c431018153762be81ea92a702dc4a9515ba9ba40b4273915aaa0b1a5431f54ff836e030a690d283078634843158302a9e31a24a7854f982120a8a73ece7d1eaa0f8c7994e7d87e20f948ca44539e4a45e48aa83eb08a643948bc8fc71cfa4552a7bcee307be42ba693cd271d6553ce1f88ee2a9e303ac14454eb803e063449154e9802a580aa72c6f705fd421e7c78265210d538e01c80431d85537627184e52075535e57e94918cc62c029c7c2651ecd045688782651f69044ea4883e7022a044c4bd938e9f733ee462251dd86ee0dd46db8e4129c2477421982fb0aed535608f82baa99b063400854c981220312a5fc2c305fd529e1cc80b700a55276049845ca92b0ed44ed548b8122522613d9524a8f723849cf46ff814a1bfa8e7c7551e4d2e0647084788bc32d1c2c9c59d0b362e02297d1cf0b2613842974593a39e17842c95041a082413c268905689bb13745e44fd99fb2099c85447478e8e0f226f8cdf1207d31ee2228c7a9faf12542418a4498f711242268fd695db31ec57654778c0234f630f8d3ca8e74a9c1444ba7974e286a43dc87b148d502ea058a798912127453c46d38dda031c3d286d3086551be7c585c51f1151b66e886988e8f1d1c31354618d12556293bd27708c1159e0b88566a8bb0edc20b85f6a88f27cc2458ad6836b11f497641ab836a06ac0f54de78312161a4fcc9f9093a379aa22c1b72c290ae60c182b8a87f00742c1543d8cb605faa12c1b1034e07aa70cc7831c31502e546848b19a54be602192f8823f046c08f52cf9a6249928c8c67b0c61241e967890709da46429fac69f0d450eb66bd85ed075915f62be92faa70b19442164e5b8f4a1c82590ce5b16424e129f9cad709122b7a592d4cb0d4d19463288b24a7df12e48b853e1893231aa9efd3e129ae121c584526d91c25862650c56d098129a69368a6909163282989d537262527e6500848913f11c4e32b86530e254f764fb849d15f94f6e22684351fc94f669df842aa7a34f442b04b219cb62c8427591c4a7a71e94515491189de24429b4c6ef26d124ae2f285dd0bda24aa8e4c54123914f469df92189c9b39341714b5d8b3a166c5ae53c58efa031c6bb471f8ef61dc438f53bd868a081a9ddc7830efa1ae44704af995f210ca9daca63093a32a29d9c193148d2dc65b8848b14254e56470847ea70f1df423f5385a33a13b48cc538396ce31149c98cba8b8750f42e142d783de0b5a292c1f90a4941e61ef907897b3139c5ec4d75850635d2544d3bb151122a602188a893bf1e744ef464181b619029bdc6f929d1469602591a4a41b07d4906532f829e4cba177c79b05dd4dde03694f6a6eb0a5401445bf8ada11542ee842d004e177c2624527844e16fa27ec52709f9149629295ae8f8b0d6c3e2478d86c61e32087c531021d4da6a5d93c4a6c7524c8b9536189162bd2651d3610916328c2a18af4a6c327dc2a18a6a988331045214c47988e31243618c42a6bf187c8714e4fa81a03b24e4c4311391192ea1885610c9606cc22e44dd89ba393a8c9cc9d0916298a5e4d193179255ca8cbc043294e0e3a8c9d193232e13b482044cb899640b42679152a66311249984e2b852a00a47154e4f89c6393a819c4492325132e26584e5206540fe81f84608a6714cc264535b860252ec8f34cf799ee085417e519189aa35448c85341a9764d0299bcc9b15e60c3c61f5335861e0c2c5635331888a455a08fc11f03d547262998af68887110c8e45321a3d21462715d2d51c554c3e6c98192a5bf07ec56a4e8b805a3a2a967d2cf1a924b7c4834d93a7a6364a985d1e90a0601c297dc6110965364e6c9859b0b3a2daa02fc59100bd35066a0843285eb1b8c17a52f7808e522a977c2e3068e0aea974c2ad005d4b9e05780b5005d4b5e09c813b005d3d0e1eb8f42a5a7080c05c8100a58b1e741b752bd8096116c4d952b9872e0fea94fd20306054a5e985865aa52b25ec39ac17b0e694a4633c867b02fe225a947d401098638522dfccb10b7d4a360d3897aa50b189c6c852778d32488467f45738ae616ca938d32508c649ae2b08340a4c317f44c2525b87760ef45bc525983121602923c1d9013e479a921c2df1a7548ee2d18b54a46316449c98ce0a45702e4913d3251b15484655c8bd529fe2cca5cac4ed17292dce238813c8c9b2dcc3265205987e326c5798c89192a53745ae4d4d8a3e0ffc6a65203ab162cf28a8c353066e45428fbc9d10a9947b62a684008deb1bd43184d318dea34c28f2c5b708cd418e0db9062a3bf24b4a9e8b5ca3b31de43c586989703162c5c048118c3e20440ae519ba3360fc41f29158a3a300d44c251ad8ee648aa4ccc3e51331466e78e83e31e513a0e7418caaa30317941e5517386a645461558340a26b10d47f35125806626127d8c26304ce3ec283cc60120f144062389490a1a3069c19a8352a0f300dc97b5063858a36b239ac73506a541562ed85e70db5411e9ac926b06d940fe217857508cd40f61f88edca0430f5c1ec8ee6a03f0f94ad94fdf816e00ba7e7cfab0b6d18962ae846b0c493dbe3278f6e9f570d4c15e8e149f4b1814274875522a13dbe045846b292a15727b4c65704b13d6e7df8265222d148e1be85229e9f3aa47a3c2671db13c4e7c6826521091ca64c893a10e5135866b0826514ed3c161618e149e03))) (q (ReplayFast.packedGroup 6 0x5498547438bbe1d0a4f4c3cd13d121d62fe88748e53506c3944d999d0e39926a8c7ab1b311cbe2cb872e935708544d542098b5608226a4c44f1f492c461f28b109a170e2c6a445698f0e15a25c3c38b1aa1164e2c994b885ab0b5424e8d0a96ff453c6d34965ab522e1c2c78b7e8def1bdca764303855e1bdc18192a712c9571e8b59163223e3dbc8734bcf861e2f3a54fca9f1739453e1dc951296e355648ed4a27978e127451346f596e2127437a8b709423453c2ce858b142157164f8849d12c556e611a8288ab6b0914a788296ab67522421955afac621532ad4c5a30b2233c2ad1d2370a991f7e3ef8300aa97144c0f54a339466552aaacc1fb2ab150ce1188296850f0a1ca195599924e0a5aacbc231250553b63ef94ec8a431dcc290558b846e054ca4b557f8dee17dc4708239076e18c2abdc23f049155e637b94eca2fb45f48bb870322f555de11c8248aae70feca21824882fb0edc3428478813f05f404f556fa71e55b6470920aaa8311e423d80672a4154f621b8f6ea3a7332c8e9505fa376414482f51b5a0ae470426d91b4a9bb141c28294dcaa274e3c23f453f8a7e150457f54d987ce50dc9904da7805e4e3c6d34a45948a29321b9c3730f5d3ce679c83e307ca3d72989c09523ab01a40764c23893a122c61151d3a3aa124c8e94ebb8f361c320dac1b507f539f601c80431d752776989849313b929d628192ec94d329d453443e187c239f279ccf3907e24672522c489093a2912a66cc99091231fa679c79b0f2a1e7c679538f81ca56d29bec06708fd475666591d518dd283608f86b08deb122450643bf877e1bd21f0c3ef07c20fb479b52dd9ef603dc76a52cf91b2245a958c7032b2d2f2e5698b41187a53645e54add8efa4b3a56dc739256d2b261f3842c95732ae45648add07122b6a904c1810b0146f63818f8ca30f48244c949fd9f0a36747bd45218ef61e0c3c38d4083671274290853713f906a61138cb1036606a44918fd29fb7030c09d81ad13013f4e0d981a90fa9135e8de92dd20a6135c8224e6b9cd64df48c383df233933d600e85869903320467a8fd31fb52d4e2458b52a54b016c30f92b097cb03dc4c247478e8e007c01094cc945b2f942458a2c9a07366c68185f6a48f166c2c58cf0a47b377c3a28f028d9719a4365523586a60b1470a51f78b3a064a462c095118932be65788089c27006470951179c2a158499f49ed93da4a925e1c30d1785434e19a82fc97f32fe41848c58a143135c83f4a7794ee098c850503f835616f2624c2dd04912fb66248bed06122c025f1cc3f15e60c245f1503389fa214a727cc7f0916297a08ac1151be30a540148c03a52258125edc15517b52fae0ff905a97b703a4ab74b4d97d640b45ed903a8873297418789f4822b04542a9843896670294549ca9316662a5c1868b4c8873300c08a843905262aec1248dd1a35a52fa601d53d1cf9114e6438ae9061e30d221cc1152a7a1a3421c855308a510e608a953d0872154c91a4439822a54f412480490aa60a543468f2521ca45548bc84390072187c0499513130d2e5e222903292e727c424d8aba8fbf078492345758772108cacf41158aea0a4c08a8401052a25ca2bac11518065462258cb97049a302a08ac293180610048d683fb096204542ba828f0492555c200829508ce30542c483fb235a4db48ec953d207e1e3c3d38df10fbe3a4208ac4b107f610041498c031ba2555c08a4187830e0d4a08acf5b1d8e1a3472783cd031e3d6c76382c305ba0b6c08a8d8f21a622a49c74e4f852a31041e6953d0d1a393c3a482db29c6434c3248cee9c9f0d4c1618e1511e137461fd84012aae0a3c2008293052a300c2338c1509620fec9b691d9207e09243d38dd11be315344e883bd1c9e06aa6e8c4611d22026c6f844b1a35a0a4c60184b10aea118448cc28f0ac115d655e94bf049112c61fd84012aae47641498c032a7a0a542ba9219051e092488b87a723ee063c90c83fb08020f341a282c305ba0b6c12b8259003e02542f283cb09e6274428181ab1cae12c46e88918a3ef16f48fb8352a22f476414a8699222e4ef4a704dd181ee298a2bac40108ce118460a85612a0615d413c8dd0a22f1a6433c8e23247a2744ab64973a22e4a0c2a647dfaa8605ac0ec830313e2172445687f109161f7c4b9503f8d3219e42309541013640faaa0c3fb23b20a54ab6801113a2393c0f551f7a63a23c46204dd1a3ee07aa601c2950492012472282932af20a3c8ec936d07f6300c6e880110ed207ac3ea80c108ee11726e8d1f70801300e14a9579009239141fd8011037a300cb099541004e27440ac8dd11ea245caab8cabd222f12544f850d3a242445c86994e31ce110e68bc8f2521ca45548b480390c3e10e44c35541840e5502ab6c69907f600446e849438722250c4c3555983fe07d44f75361a6c227da944d1572686426a677c60519de4a22a9ec51f049254f46e582dd0e4955063b49612aa7b147c2004e839d0614dc29a8afea5634ac431d4c419fae3102264ca57091631d2188c4c9062133662228cd8aa7303b423854eb804253aaa98d5310156029c507553196c20294531521fa43e3f2a690d4671a4154b63078dec9fdb43141338fecaa4b0ddc6db8432aa3f0ef4038507fa0fe09947c3499d933a56aa129c2530511546e344848101d6) (q (ReplayFast.packedGroup 6 0x109c1a880c718ee1d742a685b509e6143428285a7239a4c942c393d11b2d169e02589b312f5109e07785bd0a9a080c0de834509e6473459e87851b2d0e8e146824706420c8c18384270fd60e8c2d38401052a556c2a68907076a204e85184838cca120a2d3c351018e0d1c2d39325167a0fd496688131826158412c8257059e54e498485ed004e4a72609c3f51f5a0a544ed83b50885204e9929543052a11246098561059e4c24a2d8e8910260da442b88b10a8632d434a91ea982717147d649898d2a3c4a2d3c29501fa012c6be8e432612482c32684439966516a1d1c7eb068e0d4419083230b4e0e8c7f883e11b96110c6098c6b15ca30c49718b508747169c3f58247068e0a3419183a31fe2372c7d645a7848e1fac1a8832106460c1c14a93471fe20f846e595652b52064ca9f8bc91312169c9a147eb884e0a34123832106460c6414a87eb194e39bc63d84012ab6153448383b5214539be913830707ea0a546c98bf719660ed44ed8fec9967554cac48e88994f0a5418380a101fa03fc65984010a3e556c2a6890713a24a342bb8fab194e1994b244cbb80da0562659c0ff01fa0c1c0258e4312f6012c1fa8e43002221a42f183a9052a42bc05783451c521b344ed8cb30892124c8da8e6e9967276c14a8cbb1f7232cc8da50af852a52646be81592636516c74495530a864c3a65dccad188632a45d481c11839329e6568c43194e4e245b047eb86421fac913829506460c1cab28dcb261d1fae14a93471fe219861f088a2884f0914146824706420c8c18380ef084e0d441a380c72c3232ec1fd83ff0cc2473499287eb27a215346ecc4f31b2d349e34a89848fd70a5428f93091d1219340c9466187fe147c1e6829501de028407f9431009635f47218dd9261204fc32684a528b63a2433286610fd532ee063961911e30a544ee4427848a0a34123832106460c641838d2707f60ffc28f8cbb264a489c1a988f127a2109c9e2961891e30a54aaa931d11e23a2265dc3ff0a3e0f340258e431c8e25ec09f8cbb24c65864548877d0b06141c2a64cbb852a5554a2d8e890fd607e41b4885311de0a5407781932aa611243308be919761d544ef46618cc21a5485790b320e242147b790baa15f098c74290d89a4f0a546939325244e2774b0c955527a24f12693d347052a2a1c4514b2b9e260fcc93c43db965647ac1ed82671a4d077e0ef8e14965747347d68b2b0ac2535c133906f211a432480390af216e1a7c08480850c8e148aa6bcf9d1d663a147c445c7852a171a6cbc9471e264f5493c4cbd9b2e32f43318cb897ef0a545fb829529ad2be66db857715d6522457c825a90d71bb44355181a3d25542749c0dd01c24604749555b8a9a556c2a955ed8b6e153425c933ea373141c65b51a3852a124c5774da58eba31dc38a8da4845f187c1175081889a3a9a37dc50f0c561abc37d4e17aaa2147425c802e8c7b385c31e4f4d8ac23eb26e3d1a31e9a46e484090be8907120c66144cb8996371a12fc1db04be57b2b29c2951145594634a90c6ac8f431c837869524c1189e31383c8ac8716d463d515fa05e459c26d915ea62302149d5498f931e48da687c5fb0d2a28c4687504989b6134c804905d1d9a42048245129a14e098c8944cf399e64b1c98889c4842b0854037802eac7f0a34ab9509ba23e098c84d4f0784c63c1a89dd0cb04c644ea9edcd7d27b538fea478e3f11c14d9e3079616a3c356749f681f326ce47827efcd831fbe1932628cc510912318ab1ccc4b0912315a694cd291c79455e8ab8941206d2a962c3877d154958ae7518ea713ce3ae2b11d2790af60fac7895603858e1cfa9b2c73b26c957ae323954eabbb148428e55a996b2124c5a855418c0a17ec301919c894b4b1c2524f0faa823c641f18f0eaa830fc41f29146aa6f0a54a9b553984ae096400f91808f7b18243de5537a4fe2772a86c0710e6953de385950c87bf3c4c93c83df128d3ec699382488d8b17f43624ccd8bf6180c867457fa8024aac12e87410afd31e62f98c790932121c6664f139f623c4a1edd4f707e60f6c76e44279aee3eac21346c58e061b12a01c435259532d65b385f3196946f644c940326a934761008d1c958b2b141308b189f67098c7d950338326290a739c0cd14c1339e33d8d3099b7185c1e54cd5a37a3e3a522ca45093a39ca613cbb1184e4ccc66a48018b1e2002659c59b0b324c14659903316012c5e6738b1726aa336a8c9d36b23252bb693e8aec9a3b07fc68e44298852160269ec08d01d92bb657684d71a7a4052a76cfab0b712b5e00a8021229d2afe55f8ad6a2a713548a9542da8161b0c16a4413882650b2a5cc1e128e14fbe293823ea7b70fd423d47dba0aa37b467a40fb83fa1f6c07d5373855e08fa9b5c483092a29ba552c4330c620072141c28315494da61db939488131804204530b8f9e003403d413d87ce54e409e4bcf8b1a167c67049c7938e28024b0cbcf12c1137628f84dc93bb54dc4ee4fa589025502297c51f0a5d342e22493da86370c6c9b44b87970e342a15cc02d05712e1e2c48b868817182c2054525861e14921dfc0e926e5094e34283be81c7038c129415182a24fba6bac1db1ae90a1e329828692fb08644be495f80520a544af4e87a6d600a24d7c029052a26ba4ecc029052a27622f4c30d0bd10e362ff838c9ccb) (ReplayFast.packedGroup 6 0xf6eac28b5a874702e4089433b8cae096a031c2d100c509562ce94ae83bf3d34a4d41cb89322d9a0c8c15b1a690636048937880c70af40314183877a4602031c32106460c641238307052a0a3412283a303060d441a380c700c606340c881df1d2e072c2b089888397276ca7a83ff018e0a5474b8b3d08c631dc37d8c550a6e072a0efc3cd239a03bc8f585fb067506466e58f4d1b96031c1a380ef273e3eb45f083da831b0a5405080fd01fe02c405b818d07fe100422b845b259a4e7c0c88ae113b60ef40ef86110a2200bc4bd816b0b8a22f449941dfa6423fec8ba8d8320bd06469cf92cd075202dc05880ff01fa028414a8191077a077c3088511005e25ec8ba816b0afa1e3c12a41dfa6423fec6c191b512fd0646aa182950322128430887771b6250d43c7816b03be227442c83692c723f544e241df852a077c562848916063f5454e41dfa8821eec4e588f883230a547fd81912c722d248da4191aa860a541b4885310ae213c44c88b11082064c0ef933b03222aa455b93331585064644c935509fa06420efc7a3184e4b443dd418d886203bc6e5818d24fa0f84259418d81420a5422b845b0ffe4b349cf818d290e188ca1a878f02d64fb49ef91e1025e2b3424c8487198506363ff85df273e372caa1829526ca077a031c3a30306031c122828d048e0c841918307031a018c289846680c7153427980c70aa637041e691cd0a3e0d44aa183470e9210c414a80ef07ea12942c48c770dba365c12c864300c6064c628879b23b622bc477870f0e1a17f41338d0f0d2a3b744c2906880c723944bb80631a1e2e3a252c55307ea153427991cd01de118c2b08d9683bf4fb4ace8c7d03be0da20c6c51f03060d4419083a32a86031c1a3828d06460c1c14a80b7031a556c2a9854d0a26241c1fd83bd076a13cc4e883a912f61174201963922ea0da40c488571102064c0c884a5091211cc5da44a598422db4660805f160506361238183068e0a34a1883a3016e02c4050851f06a20c84063824506460a5422b845b273e4b342a9854d07ea063431194350f1e05ac0ec8e1722ea09567ea89570912257a0c6c0a1052a063489d8695094906366c191e912f61474090818c83bf215c4588c7883070e8c122828d048e0c8419183190306077c59e825504060d143c282951f5a262474b4255886203bc12a927d08020f846e584b389664d0c8778e851e6512ce852906f1cf63b8a12ac353167a0a543d784b313b613fc6e58fcf0b6e0e641ff83bd042e445c25c84b7005e095496444ff93b62cf423192710caa1dec3be851b0a32372c3e483971d1512ce8e680ef23d617ec221833b8676099ca6b4443ab0e099ca79433ba192591c77141df860e0a5407e80ff016202dc05c8353067610041f087af03be24e47e788f715f1077e0ef8dcb23be1daa19dc0b906a602dc05880ff01fa115c22d931d0676372c4ed8ae107fe0e5c1dd83bd12b2028414a82b91fbe2794017433b81fe116c05c835308ae4c7405b80b101fa12cc19d83ff072e0eec1de895905723f7c4b7433b86a64c7405087ff0886177445f833a89670a5407f87af01fa0c1c57c896f0b2616749188b4688870a548ef85a70d2a46fa19dc44312ca171cb2882630b8e18d489b418387460914146824706420c8c18c8183167a4c9419d80532ab6154c2a68b7d07f60ed42598203025a19042f8948489670d4c88b91e486772cf48e680ef0676080c1a287850aa615341fa8dd886774c948e6851f060e0a540778353064e0cec27f8e15222e1d1412585610b0a16243d795430aa61534af683cd07320e5c1fa84f3096e1414ab792550ca61a2c30b84b311ca265434a8295032648446328c6313a62b7a4cac267199a42cc80590cf2176423c1be95ea91cb25dc03187eb043e3a849ea8f828fd7201c3db923880c73f847c68fa11d6e018c67444b3a97a17240c988ab10423a7219dc353167a0a543d785b70aa615341cb83f524e21dec3be833b0a3a34c415c84b28ed748143f58bcb2b760da4429885111de236c47282ed0ed652a2472caf111ca2d6a3f5c2950cc632120c1c3a3048a0a341238321064602e41a981830fd6556c88b47eb848e0c8c19082450746060c05c80b7014216dcaad85530a9a241c1fd89d10fd60ef494a49378c3e553a0c1c0b906a602dc05880fd0142147c14a845708b64c742a9854d07ea4f6c49b897b2aa205ac0c18fdf19e524de14a80ef03b247a428382171b061fac1a08dc70e56279482489371bba26824acc21711ef47a42bb48f191e20fc47a148f1a3560f647ae47eb93c227544ac9389132916d65ad8c3d19264e2464d45a798762d6464893891931110e89d83f1084f3c1c77243a3851a091c1908323060e0e8c213844307c21004b298351068e031c2da8dcb0b4d16d61f084012ca631dc07f94990b6a5864af9939f11ee15a22dac40111e1110e21383a30886031c289cc771b6a36941fd450d8bda497a221c51f074616241908307052a48cc2de938103263a22213c3a3051a091c190832306320c1c213850d06a20d1c0638c770a26169c2219619292a372a221c589052a110a2d3c589052a3eb416784428a270a5407e960d2a2e52642d3920b02b2144c1ff89dc8a1b162418382950a1a16f49c084428a1b012c0de8e4729d9109e1d1828d048e0c8c0778ff107ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23bc0e688c10c664b0406b86190d1e191413686769bb7139c0b080351cc133e646987b72c1133ce1f58e70997309346fa4c518eaa04da47ad4e711ea4b025eccc51237613b426a91b68f7b2f245ec84dd09d647021c2c7bd07092c1e1f88b2287ef0fdc1f88cf295930f9446e40cb86fa032a452c5990fad1b2e19187248d8b017445245bf8e061b142e88638899f1c0c65c44cd88b63872088c44d0862044421f8f8c8223223c21884491fe604447f483ad8b7e21a400b8019075904460888f75086213347fa86cb1fde133c75b804115922ce2365ceb70c0e58cc7f0805d156e1b2a564c10b101a1f8c67c815f0d970b4c7e544cd82223dd410d888f08621b2c2aa83dd1e2504462248ff3111e10c498193071fea176c2ee85bf1fd20b147dd8111037613347f082d11d6e3f2c01b8ddb11660b947d083e729d24f6411f44cd88923fcc218888f10464c0c7fa93070b7e3fa416281bb1f76044434e85dd07ea3fbc2668b07096a15545644b078c0e222446f8b069ceb24947894e6f8122492a732c04112aa50ac985880c960f19a45834e6182121a7ca77488f886a398422491af037a398422491af1cca223a365c6030d3a136cb20888911be1b2a447c4310b7910ee40588d9101a010434e888f0875399621a8449235e462495e8e650862031c9cf80ef171246cc3018e7712f631dc7a49377234239bc21f90ba9cdf01741ec8ce89ccb10d422491af08623872730c44d2269386e00f8e1a8e8717b43a14dc7a5b2371a0eec1db03b9385e0388fda979f1bccab440238046385a2ccc599179d397e19d936e9b63166c6d8428380ce0a0a071c68301c5068602380bd035a01c40d0430384320c0a4a1c5fb12851f7ea5d87de9c8f5854a6c4e2986be5492712c2031c51386e0118e648e8717d43a14e17802a453a089c071022514be29790409be72b84a2343e9a30e0fa26eec415273d37662fb841b1c55371e37788948637089c658872312460c6a6dec323252136c60fd853720b53696462825a9b2f55f4810903c9b07360c8b283d91e51360e1eb83f11e3d354e2698ec89a83449c6a0900d09aa430a6a0c4d309da401269acc7d2b3a0c3c9ef4d298522474a67fd4cd090e126466941e98b12118c0f44cf39d9e0f8c7624cf193ea12745774cefa94218fa66ac79b0f4630f2660c49d187532d6a6f89a899670fbc1f68f28994f1ea4a364c7984c6448a631c2632049316e16a859b281531468dd91b498274a64af4865a8e131c2476848a5810a00cc07b81d71cc11c2683085fb0e123ddc01983f101ee1a544c2901b04ce304a384d0610e1240ec62882412036187c2ad88c323de057417388a498a34184384900d04c6409c5c7819f28611c2612382450e124032613c2e708791c2680d861f0e113086b0588cc982709048064c0181ee39ea5fdd147233a37d48224be1a07200ec7e54bcb8bfa18fc31d949f0e0a4d7a591c0f724c1183610f8601100e1edc31d949f0c3e43ea2dac1db03a606fa1d8c4c70b69075e90387b300ba11ac0eb83b08a3b47a4aee451b8efa351467f4329a7f24c9c17f41e7a5da0bfa0dccbcb1645054e0a982fc80ef2fec1848c5a80e301dc0dc82d105b62f84038927d01420ca404194591aa6203443294232a2a01143c5836306be10c422c860d07224e7c69483cd09fd078e168824880ef2f843c087790eca36f2038cc0100ee51148ec8cb1044e078c0f38787008e154c2a683f500e2147408c8c21286d01de6098077180247640f18787008e51144ed851929b2146c08c83bd18434b9ca104c1380ee372c600c3231962089c16d824897c30b8416c947c979733c41868c00850f11e4143847a971f09dc1244b7da30a11820eec1d903ba15da5a4d54b08652d1e14a945b1d120c3caa94af999aa3e220c4c18909892bae34a909c95c30a549f94acd8ec6396a4f2caeb118910ee34e843a93c31b541918e5a890b295c635848518e901ce00680732449243e277890e938b21f49934833abea057c926807c8d2f0a5c1b88248887b2714848843d04ce3ef221ec43d13c240aa21ec9c5212245344f290df1e360fc402d860128ea187ca31843d0bae2014403816123de1edc9d1863b1a8e1b8c34b8832958b080c0964ac3888e03dc80f4ab787b251d2554c24505c527964f28fbd138a099c84849e5848a271417189e1836e389408949d581ee349a4e2c9c51149273630f85bb23de230c2ad49c5848e451478d803502be271227ec24709f92716120914d21be0fc430f805b1ce926861238241132b10fc08a497f879a39424b2c4572445257e28f963513b525762a98dcb213240d48aa844f22ed25662228cee92af126c53149399b965582497c92f223108ce11982969267098c86a48f9852e23de13e824891cb084c14b824128e522f68dc81ea913b26443b248279c361c2c38390ce8f93273477f47bb85a206fa3b5c3f11cf11c3e95695aa8e1b1b9c72f456f8ade4bea09bc69f021204da27ac4f52b411bee1cc840088bf105422f939702fa0e5c00e468b832630ea32bd1c918d5195684982671f7d194e95695b28c6b11842f8c5611d8d171e7b182631ebd15f66f98d8c8a27080496f44ff852a4f7cace830912ba56b21acc359019a209a227c4eb089e50ea27ec2410229131e52e80a516b512ce39c8d41098d1296a21937d047d) (ReplayFast.packedGroup 6 0x2eca6e2c295176a151ca7a8489175917ce6d28295176a1e8455881f9176e0c3c6e28dc906d6215c4588173021e12245d88bad01c24d2c1da9593165a17cc5d94dc997520a542498bb49b8b2e8c6ddc29509322ed26d2c291051a2e626cfc8e900ba4f3a6cac27f052d36463628fc897b345bc36291668a9f153c5ec90510e1135fe7518eb91d3e3adc75380f11d5135c67da8f671f96514c7e64b33966627c22e3c5c704ca099c7fc41e385b6078a6b6d2cd13c135a610f9463007a3aa26acc2971aa71a1cadc4d4fa23e448c276901c9a974a4c3848d531d99153e5ec91b50e12134c82745098a12153a038c07129a92a160388a84969301c45a44b7380e22dca4f2c07113c9231603888c49a7f01c46dd456f80e215ba69dc07123b90e8e03883a28ca701c432944b380e212ca313c0710c4d34de0389100954b01c45524d3380e246e209ec0710279349e03894dc95b701c456d4d1980e240fa506c07114191d1e03887469a2b01c47e9498b80e2262a4c0c0711301342603894ea9a0b01c49c2411f80e2047a0d5c07103551b4e03886d29a0301c4712471380e21c4a65bc071196d33a603894248ca301c43284b2580e22c922bbc0710aed3386038928499bf01c49464c7780e231da658c0711b2119c6038867087a701c41e9471580e21c522acc0710ab1248e038892292f701c44bd42bf80e20afa008c07100211f9e03887e68fab01c43ea478980e21e223c2c0710f091ac603886b08eef01c43bb476980e21da239cc0710e711a9e03886a68e4701c439146e180e21b82613c0711bc9176603885d88d9b01c4366461180e218422e0c0710b812fe6038926e88e301c4238443380e210ca0f5c07103d52c2e0388cde95b305c4ab14ac394ae02945aa48bd80e222f24cbcac3132e2532561c49b12992afe55f82dd171e1de412449b187fe1ffa3bcc8bf0bca024412b89b129120ce41a2852f0dce542c88281d103c21de2297c071047e1c8c07f8e4a899714bc265815f1e952b0610b825b046a05fa55fc0911b72096c16e8b8e93bb33746728c5727122dd24cfc3f508b9164e2c985910b3a168c67049619b7209723c3c4eb0f0d246e03894cb0e7107560fc81d4902f205c4ee490f83de4d4a482c1f315a923d614c8e1491834efc53442b380320acc9ad453f8a7e267a454c5f12abd2126a2e956c89c7138c27287088fd7510c91492ec8f73580c1a9466d879a19b2143d3bf0ac20a1a3c5c4572bfd16fe26f85be8f0f13a4384406380e2018a3c0c92504911de6038829503d6040442d8091031a17944d58723009602dc0ab934d13b91d960388da48ebf013c02384668c9f1a7426d810b29610f6e0ec90d286cb0d94a2f8ac106162b621b2cbf916290d868f88400810738cc10a4071810601c2165c7050e11020e1658e5101050b060428647272101c603880830596183c3ff82c080e30d841b283db00e2099c1318d6d28623832038c3db00e20d841b2826704c635a4a188e0a80e30f6c038864f04ce3402327c3f10c9d18ceb0b85df283d0fae72989e280e30f6c1f5863300e2193e658805b07b60faca318ce9100e03bc3db84510d1a5082038c071196234144aa88070f6e18f634a84508c670f6c1b0836507e250c4a2b43db9b9234241ed83f10596020c0388d711b9a1e043bc91a50eca37143aa84ed19110f6e69f8dcd1b9232c4684803307b50fae300944a87b71a5458343ad8c9e18ca1b1d3e707b50d7e1bf80850f710b2ea1182c106be091c1658d091962372430f80711ab2016c1e680ef1cce01e21afc2c101061e2c1b1835f075a0fac8ec942312c618f42448457273e1a5e4b08abf161518f61b1835f0bff2af4ab88493052a258a1f5cd19058201c46bf80351c720f34658942301de17ec69343ad81060b0465882270f161de43c3872728360fd43078631238e506c3c0878b2b4e374ca1e42cb858201c41e68cb1284603bc6cf82cb1962187c30087eb043d0b2e99c8d32858349a4a11415d88aa0eb2041c15d1a660b04041815d04ce3422160c08302ba34ec0388d008107057404182471a320b6c6828cb105ba0b0c69b8d1509de03c20aec63d09fa0574a1080a124d1057631e84fd2842091c04182c102ba35a47108e3900e20b746ca8e9b02be0b2a0aec0ef048e32c402d803907d617fc03c87c70fa247bc433815d19620b7416d8697184e38f234bc90f0e0a35fa31ec083196218f416092431a7601c46b48d6d1a960fac4f382d11a9d18f6a418cb100b6020c01c82270c7a0fac34b80ef00f21f44433824905a20b4c6748d71121e373234bc083290618f43af8cb1044e0d9434b475f99620fac01c868d19e6029c4c2463d8ebe32c22ffc05b007217fc30f83eb0c791d7e5618dc88eb3042409945278eb21d7c293402d805a008409c95e690871c14a5b46c98a8e0ffa347c7a90cfd19de9c7847a8c8b016c33b87030c8919de1f9873c8c8b4abc48d42cb87ca0b2a1c2c3e5010f180c34f8035070a243c7d487510e962174433885f0fca021a319c37f01164e421c9c04309de0e12198c049299109b61c9885f0f6e218c46c86c90ba24aa2043c8a9059607bc4148df502de37ac34f8109042213bc021837b120a09b419886491006021c47a86191cb1021e02b80870f6109b6371835b028a0424108804306f621144248843106a)) (q (ReplayFast.packedGroup 6 0x22f21c0d3950851083e7729009006a42fc86690cb2172420c83e90b10702042c34e861d0116083c92b498199be06c44c043ad841e0eb22bfc67d26da17621eec09d0afe0f722c0c0630491097ea008dff04be16025a8c2952446178c2ed804b05e6528c3c583c7271e586a0adc3f5054258cc9a3839f0742056c41191cd0bb600541e4850316be2d447c38ee12182113407b869518de0a545294b5196c22d4434a82671fd6518c40394770f6e3e6c31f8705048a3f125afc3f50542056c1d08015073e176c1e4850316c64d1c5af4b639dc20fc48604b5f96be2d861338fe896bf0fc45a8c2671d612cd66b88fc68a1f4bb428787ea9537123466341e9aa0607a2505ca9b141523468118263201114f616a853d278121e670c82fe8f17012c3c5486d9c26487449347ff8f8e15ae8f788290ad64e8a2cad42b101a00342ca45bf90f23d9c436902d0b7e112459a90368b7f2d7c7fe90390bf61a5443c8f6710da40b42df85dd0c1e1c245a8845708b640c481b86470eaa19ac46887b70ffe216c131901c8fff40e42fd869516c2403a2dfc8791ece21b48168dd710da40b481c88791ece115c22d85bf0ffd2d865b0845096bf40e42fd869510f23d9c436902d04823b0c80783f108a2231c4698b510862115c22d9031206e191c3358755242d2d464368b5f205921e6761903907e203dc019869504ce17ec7fe898510f121b61c5886d207121e6120900e90db21b481684450d2a09048078ec329c633ca436d02d088a0f8c5a845bfa06e1a5421883cd0bf640c422e846310da40bc1fa903516c6235446888d90f6e21e45b385bf0e112d9e2fd869508a2403c31f8e6d2b1e0a3c163887c96c7191c34a85fb0cd621e63a487550e122afc16e901d04c63ff2436c6950bf611ac43c886d10de3b0a43cc64710f2234c206858f0cd52d8681c83f11d852d7e21f8ec320721a547fe82671ece012c5af902f0492569c0378263203a37f45c794c91352510a5afd07904c603bc6fe901c96a33ff49a1902c9687084c6014b35886a58348184ad190de11ac796886c807f00fc01c80451d412aae8b9824112d92a7e00f965a83cf48dc1e5862b03cd2a6eab3830f1785282e5688c1086b3122c34b417982f20d624efd2c71d11054e11b81529353337c0a792e68af3258c2498abc8a572a7c7178aaa870f166c57b426182de093429541cba6e21fea0b3c1cb16862a6c130816716c614945b041cbac4e12741c3416782ce2d4424d81cb052a282a1c3c29316cd059e1308387141626a45a18a9b061e150c24e819309162d9c5af83b52cc215e40b38b348af30ed433e86f927ca19346c985790f4e10ca0b3c387141626a45a182611536568442988ef061e150c0c9814513be059c2768b6093530a4c5b38e3d070f098414a8b670f322a6c2e68dc105222d0c0638e3284c3572c54d8261060e38e45b38b691ca62d0c4d4849910a62d442e68899070e0c7c59a83ff07520ed473043879cb2282c1308b690e36018a130ce3916ce572c24e8a0b1ca62d0c54d8e3916ce2dac59a8309135212645a88853113205145b48193070e173413095e907fe37041d48e61a6762d8a130c54716c22d8c26a82609cb338e424e8b6696d72dac729ce3916ce0a4471ec49d14152dae5a18b6915362d846b293c716d538e671c8b5f2c0e2da271cc2950916282a719c1f9061e56c442b88b10a86364c2e4489b819a226a712c725162938862fe8e649c3b1c0c020895526ae202c2e888d9282935fe30187550c72232446388d911a619ac2ea86c6966f0a5459b8aa306122d2a38ac0bb016635fa373c6e70e2a2ac69f78248932b265412443fd87fa183c558406780ce34f26bfc2b3005d35c66b88d7e995f181c4aa8755195d383614a80291b4d382e0ec81d103c2586c15f4bd1806e2f4228bc67d082a145c28196609bd70b8c1a286b09bcb03dc7e446c587b21b1217dc2fb03d525ae20d896a8b9b55742e64b5396a628226e9c27904ad3736ac18a549b930a5401492d49b8b47c400c948c9b770ffc9b34b91ac322e4249ac26b126a4a9a6d2c27b29c1345eaad961c9a034dec2a64bc992fa4d6a44ec7a511391ef634a917a89bb13745e487bd0f0e415a615c51f0e4a372a4abc48f12ad303662080d1061e4d825aecb5d247632225dcc32304912ede6748352976b0fd49a84633836e044a304c3f50c6515c62b888bc84db1824136443b8c1610ea5d9c03f0c0a509a5d8c0e11a024e025d6c73118192c3e3f995491d0525162d689448a5315042948b0e922f1d5426f89169753113475444ab895612fa5ccd36d24912e469df8296832306445434b8dab924ff42604b2d9a2e194a50fc67d2a4505ce0b985ef143e12742458bb52c0e2eb2558c9b107f905ce5c88b2d17222e340b98ab117322edc2f78a1f092a122c5d48bad0cfa3d4427a819317722ec42c783b517662e8e20a966097332e445db8ab1061e2cb25c8cbb50bde127450f4b8d974617bc24d8a1e965b0a4c5cc4945931e152a2f7c28d0bdd17ce10d82688bdf17cc14a8bb50bde124c5d445ef9b762e8c14a8bb51562369449a85ef060e0c245c686ef1aca480c1808bb92a160a645c88c2b09122cb49a58bac8bdf369414a8bb50f422ac40fc836b10a6215c3f488b11b8a2ec429685ef0326049c2c4922b165a4e4c4a28bb90412) (q (ReplayFast.packedGroup 6 0x3adc7568601241d000e001803700663e3437e869506aa000c2079607006e00cc7c686950abe11a43d988e91f060fd41da93491f11103e01b80330abe11a48e686fd104610c47c683f10d2a0d543d9920711d200247c18f8508ea115420a96051f1632442c58c8486ab0fc420740038abe11a48e686fd00060d5401e8eb51d72182c22588232c2e10c422a8eb70bba11f475786950c8e486c25683c1240e3ab41f688cf1d6619ac30492790e92388c6db81bb2401112e01e84690dfa0f34b038eb70d2a112c3d991fd1d5a0fd41da93491d65112e1e6840f918618fa1e0c69519de486a1aac0030abe47347508ee506aa3b9c34a9607089a099476a81bb014602a4143816714260fd422a893b273d0d562af91cd00063b9475088232c2e11542ee82651daa4bc490582d1112d000e2af8469239a1bf42c4840f007a3ba422584b50eaa0d54770800304ca3b7c76a809d1dce1a54a44870f2c0a33921aad1cd0abe103c01e844b0dfa3ba425a85890062134c08c8ee70d2a27642c18419082a00bca6383c106aa365c3648c848b07581c65444d388c6134c1d04569aaaa00a433b44d389a618241da893b0e3e4e5ca6344d38d924e34a6344b588d2137c2698ee31dc218247738edd1b2e17f4907440f8abe11a48e686fd1d423ae4305840f09be134c7598eb10c123adc756861d07ae1f02207c40f1d6e581c34a84491951103e75c8ea10b12157c8e6840f08c5000e34e8002881f10c401886fd083210542078eb1257e531c2ef85f523d258b48fa440f8d3a3adc35f88e311a61d5430586950cd6173c43a4003800a000c2ab84b51116103a2afc03f1b463b6c0198f8089971e943114485832630fa0ffc821108209820a7c3432779034e0de81b1034e053c6949659037a06c40d381b7029e132cb00801119620f1c2b48ce908ea14441ee80d307c207fa069c4850abe018c38c80d2890b121433044cb837a06dc0a783d503fe0c8c45184858daa26720ffcabb03fe0914169834500c61374ac1848483ff4cc429f8382829f07fc14a814d0f160f848d6936d0126348c16e82930f5a0b4c14982dd052a1e2c0a680931a460924a59828f1b963474492838315760b1c180829b029e0764a4683410996160c49f47ad852a0f8452b8c35091631d491087a905a6321c574830f12b907fe14a814d0f16024c69184dd17861e3c3d687a70f520f846448a57190e30d40ff9575092a215c63588b1091631d420a8c830b1e372c8ed4bc3852a1e2c0498d23029a13741f0922109912d861c1821b2bb630ac7618b611e3a2f0c272943a96c3012c5b085c51e4d30ae10d8c03abb6090e048824307464bda5e1c4451e39026ea06809b03d52e9e1e3854707952dae377934081074a0c0418e5c9237246c2624b69a7fa18425b3d1d32cc231a234bc6970912258a5b0c45b1cdd2d7e106826522423bf4887911b02121a7c1bf82c0943b1d547e449d58aa60e0a4d9c9e11b6a3a32481c797120638223efce190fbd260637a812f13f1250620b8b80845f20a48f782e70256003411748ed82c2139c1f98e208c8b0fcc32242c1806617ec160400782ca1c1c1738315107220fc41487cf000e34b241bc70504d909ce3fe882504e51f1624e8b588f1b0fec0da94428e5b127464b471d8aa6372c1c146e598560e0a349cbd709262f7a2b2d1a315c90e0e7928107a2f2159408390e5048242641338fc7070645a4131911d012209dc12b8333138a4584af2886e870724941c145658f1a041c87284010482426473182630096447413b8dce820f041c8b4861f0ab60a7c4658fc710ca1a4c8aa856509f51a4e909878b0f1a2592083c647020d0a7e01985fb07e22752083c61f00b64fc42ad88cb0f9e041cafb8fc6820f089c124871d044e092421a861f0d26156c46585fb0d2a1f3c3b5826b11864fc4408805b041a261403d80ef01f2051416d85bf020e020404596131b864472083d2070dca0dfc3d88411053e041c6ea88368dbf1f143d8469386fe17ec30f820d0d2622da35ec6df0e5a1af43c888bb917623b23c6c3ff1282092484c828d00de510c1338fc701fe03f4131911d0122063412b878d03cd25068bc8f25079a03bc12090e50bf61a544c2871d806a183616d85be8bf31d8c55f45e3a2ae25048a9448d891a2c0a0d7c1bb0b79068e0d181af03d516060228e7c8087010c0208e268aff3c340b18f148957505c4aa44a7a5ae06fa214c3cd085215fc6654429879a205a15dca1d174d083e05791e719d1048638e8372817f0aec02591f100c60aec2149347009602fc4c081e1037a06c40db843f031e47c40ad878b08f6375c2fc85df06a234cc6fe83cd048a29a434688a52276234410780410242129c30642bb887e02fc02581b7036226040f08dd723e2177c1a282e3023e0aec17182f7049102fe21f80c30852056c54880ff01fa0a5402594c909b61734a2d91f1017e193469b88131a8204bc13190228243098c89940bf9bae177c25584c50a0e02fc090897a89b710a4a8844a789b65062214c429037a030c0258429136610a4025922d293203fc07e85e3245e22f42c08923005e024c2534581809647c421f858088532d7c0ad8dd70bbe10a43c5938d26524db45344429830203f407f80af117a35149c3842896bf012cae180c3018a545c6be80fd01fe023c5b292590d66) (ReplayFast.packedGroup 6 0x184c120828f235a370c4b888950d0a03b44ed83830a56282c4f8849b049a44dc889913913ce435a076ce45005247a472e8bb7002203b490a91f48d0b19dc0de829509fa1e2c9b69329005202cc02491ad112a091c16e897106960b6c1478dc304820d441a281b11c8a10c4050821b0a3e1a1401780112cc239441e683592cc20a5468e86bf0de2571c630887a8de3064c248875310a2122c40d880104d22ebc1268c248d7f1afc0c9924727991afe5ce8c59182209346a7468585ba13f433b828f1b860a54120878b0c260b0c0d8854926da46b414a966123224ff471586110d7119de1498049052a270c90e867726da3a4233bc2dd052a030c27e845b1731136e22d84da8cc319f4706415582aa547a016c019005918de01c8cf28c5317f442140cb841a032a2b7c7710add182e13b8d3a8a4f176c29345eb8de21d0a225c017089508f62f5823c8a1f2d5c2874095812a374a022c04517a118260f789048567009c15941dd839e0772011c021004517d616d82dd0e11173e59285f68b5f4dd46ec45a5836234fa2c6c4312c8504f6a74813c8b071c342194183802a060a2bfd6290fb50f660198b0683af0f640eb432985560ca22b7c77d0add149e2f393688a27349c58544e585560bf225ac72d14b9104e209905d208a13448294413a31e13acb3143f9a4161df499440d388260a541fc88170b1213940c0851301a6586425a8a95136a269c2d289a2896b080c00885892cb20a545d8854b0cc1034e2c485c507f2104c27285130302080cb2c8817150a1df43428d452652565406984b70a962e5c68884b481a7080c40b80e101a62a12289c181102e2a1410180e11b02184428985af2c321dd4342852701a734cc65b815701a654da293c5df0bea58bc4ba45138a2235acaca44e588260a5427285a1091e56a2272c413052a059cae7859d27c1104e40b91d30cfa3d44209849b092a12d6639859b18d5104e209859f091e297a209ca6d0b36298a1fcc413052a0fe424784990fb1104e1fc848f0936299c2c58a6287f30fe4636858b18d50fe624a84930b1a296414a8c90870f03841da931b26320fe46be8b3c86770aec57e949106762b9415d849915f90cee19d8aff05762bf41c38ad506a2059c98b885711620bbc57b438785760a449ee433b86a2059c57b859d05762bf449e849d13ee1b4c1a687f3258e2b5215dc29306760c1c15d8ad515ee2c3c1c392fd16010e1e19d830705762c3c57b8ad506a24b940b3433b852a27dc2458af50cfa3d4456a83870676064a1c3ce830fe60aec14a89f70916287c57a433b870e2c0215dc29513ee126c572419f83223a0c15d83830526067c0c883ff2a8e47e215dc43f0526144c147819f052a064405f84290a9a265427982270676104c1258287181a0aec6208369109e20843508e7304dd104e8e684d31e26251c2099278867706444ca854d017e10fc149828f058a0cec91b847f957a3b1a19dd307058a176c2ee92371bd10c6e0278b72833f0a3c4ca94430482056c0c8819f102e14fc5a8932727f20b3c7d6419f86361e9c3ba91ad051e2654a2182410526056c3468e87052a06447418383181a067c1cd88952be6039493a8fac833f4c1c4348dd7002e3eb4167825b1b72067a18dc29302b60a540c89221181a3a0c1c1419183221c94981964d1bae57a4b02843f06362e3c14684d327b90c6e0c8964d2c1e10fc12495e92c0a510c18e943303225934b07843f0492510c3928dd7167a097e163882c8323064421f80bf02b60924ad3825f112e581425a833b0bb617741cd84e508fe29a4992831b004e2b141f3431b9b8e0c6c11f820329d111fe23f8479094a025c6e344e5912e581425a95a704920b8c2728a69220a2b5c31644e5ac325014272433b9322225c21f824902b602fc4349307002a005c17186e7220a0cec2f393728677569c936945b09a6067c12b425f8322569c21f82490a8e056c05f860f26061b548f886cf1b8a005400b89a5096a097c3be8e3f050a18a4a978a6905223db499292270f71097ead386cf134a1c5c38886d50fce097c936833b09cb516c269d2791d8e057c2e3425fa76a4f74534847f08f2076c0e98d050c42097c25381671b2604bc46844b5851a23021d0c5e50ca233d21cfc28b047d064625a9625112e056c1cf83a10bbe006427281910f52134c40b4191a7424ad40c844e598d6147c63387a50f5631cc97e8c3089a758648e944b5ac4a1c92256c3711f5511d6048952a8897009c0488926881f0a541acc35913e10f061c184e50b7d041e2bf83c102c2041a1e0c15f0afd0d5637585271cb508f62ed85e5047a539216cc77b058a0c0201ed15b070500260378ba68007473401886fd08d2157c001860f26ce0b64019803d06aa3b8c77380091dbe0e9c2e28ee4801300c48f8843126ce0f3434a800910ee220c051849e86ab00f401983cd0abe11a41fa8ee71dba18748fe87b3118617ec31b42d9800647342af936708d21bf41aa8ea105b20fd47c68f8311d21ecc4618977296d0b662af91cd000600c41aa860f05b20e9ca3742d9a39a000c16c855f239a000c9b3803108fa0f041dc83b72bd2482c0f080e512fa20b4abd43c1a39a157c6dd800286ab00dc75b803708d20d549b38031079a183c37e840f07823aba207ceb3074e171475a4355806e4d9c1e686fd07ea)))) (q (q (ReplayFast.packedGroup 6 0x329434a95d687730a54654810f02ce1d2c635829118864c5c42788210bde0ee4656871f26b2387c64e471f8bde09341a38c1c87730a54654810f02ce0a44621931710ae22c419d836123f632aa087c36119560a44621833b052a32a43a58c6b1376204c0879381194a02bc05a91e90e3d0d863a58c6b052a204c3b79381016a0ee4031871b06c10ee63a58c6b2702080c070829118860cec14a8ca91376064420083fb0a3e151c1d483b9194a4b9c3bf8be7061232d499d476f8522310c14a874b18d632a40b3931710a62264191819108020fec28f854707524b1c652933b17ce35946c9474b8e961264654474b852a255a348c6910e961dba3e0cf0506a51c363d5870c8ad70b9c2b591fe8b2b181c0b0859516711eb622b84788d8b499c2c5c5a9014a504a27ec1f1241a499c27e45358b1e2faa27bc30f189512e653f89fb061e291a242c28f02e5084637486b881d3084452f8291187e0c3c2a180e88423150c1088c3f061e03a637e80e909090846149821081d332245ae84b914be326c5798c3f2b42150c4298857113222c40748d5f192912e664d8c8915e612e445a88592b420a4461f44b9852a07ec3cd85350b92034c67f858b017213dc64a40e98f3607ec2e4858901a626d424e848b193231fc8f1841501d203949c6920909ee0ea405d9355005e12e46474437886e1b123a8c44718011d0e24d849914011cde84382671f651cb63d593a08af3095c6b794428a7311347e644a98c3e187487d43c587da1fb20c4c1eb0c2206221e1c641094d0ebe2a387248713276c1c143159cb636d439242e187860f142f395f885932aec24c8962854f0a542bc41318952283a003c00705b63dd2003c2471f96049c1618fbb02623fbc00382c91fe904c675b82c31f760b747fa82471f96057c72883cd07ea04c402e8fe0826300d428f81090c26014403d87cd0fc204d427688690a923fcc2188fe1074e3f9c323846b02121f1c3e687b31052481c3f083af0262103409a82a907120a9a164cf750212058c28f82411d6e3e8401a805b05ce15ac3e387dd10720b8409a85390629001e7e587070a3e1aec0038f7509ce058c712400785923eec7e5861304823adc7d095f1000d0b867f782e10e7a3dd2393c84927291c7e9a592b3076a2474542430d861a243a38cc375052d1c3e58c866316391c36aea87268de32da448d46c79402198c50246bf82de072a342cd8d24f64c8a31cc415256513f62d180a5261911b6025847513860d02207c0bf07f50ba62fd92a485833f345ec8f2a85471d54478422f9262098c1338fae8423127464c412b87c6111473840d7922a4abca4f406581da1a3412084fd081e019406b82db05ba0b0c72883cd2c5617ec09582110e0a279c7b0815f006a514c4858f9d0a923e62108cf931eca057c01a92a482573e8c21e82e71021035e111822101da3adc7d0805b05b60b0c7ba8fbb02be00d408482e70ad61f1c479807a80cb103c16082230442091c14784fd04820a4c8d68df100ca035c30f868d05b60b7416182ff025608442fa8ec10e0a17f411788c30c710846076868d042210f408482e70bf611340cf82a311e61142151c43d118620a415382a304ca1a6c39b83271e160d4c12b932d004e33ea108c61f041a1a3438285fd0c72230c463822f11a642046bf8f17074e394478883cd06fe191ca2a866b0d820d92095c03300b603dc1ec83f10e1210f403c810905ce1ffa06bc293048213f414782470582103c03280d705b60b741618ecf1eba3c6401d81090d3e24241738f55054e20ac8f989930a923d0206bc247052609042078df1052a03dc6e889f080cb46b403294bf1dee03dc6f880d680cb37c48d682230442019414a82dd1df203dca5f89f081af0a544f84065a35a1aec4b888f30bfa1c14346863f1186232c4648829240e1f3c46c82650d0a3bac68682db0586158475e8eed1de600ec10881090d3e04ac1bf8085080a1b1c17582e90f62035c236846b0ea21d2c032876e8d0b0a5407b8a8f149e01f43aa8165258d103e12081e30d1a0904123840f09fa16fc01d82dd0a56180c161868521d23bbc86d80f728a619741c1854921c51a163468241048e103c27e8293051e0b04728843f0b7e00ec16e852b0c060b0c21883cd041a1a141938353031e099435f8f291e1a3c0430f84510d3e158412c87b71e42190c1bf88b68d7f016c07b829f00f244843e582570fa624a2342c03b0d0a3ca48a1805b01ee042434f94c08a5714ac875468587b2114478681090d3e38dc154467781ee1972295cf2b053e45fa207c0ed051e091c2078fcb0bf63aa41208f950582088c27e868d1ca210fc1e68b430862114446188c711a619ac2958fc308aa287416e8fcc8a571ecc076820d0c3e17ec1bf886f10063f0434d85490db60e0c7e686450d3e16fc1648fb4881f191c3248fc30ac23e9a160c2230442091c27e8241052603b414a80290e921e9c4ca8431168648847a891ad155e21cc6e482db05860d1c1d3869b05fe3694160851f081e16fc6c792ff09ce2d7c59a42c185860b6c72883cd01da14ac2df83830a92547433b868522ba450478f90e322ca0dfc108810905811a16a8e8d0f21d245b4a9e91208cef3f2c6878fc08a5746b416182ff1686103a076c9a10cee02cc123834b00920a5401482dd03620d14161835109fa) (q (ReplayFast.packedGroup 6 0x4db449f8d8708a6372c9728a9890470a3421c849d051e55120e0c30f052a2bbc14681c113052006910894c8fff0a3ca2146e58aa61b923f9cc5317ea0c2458647e18fc23c9a3f6ca3514a20c24502446b88d63c7a3f0d1631b2245aa3eec74319e11a161fa86848fb721f497647d98a9a0e22235c46b1e41143e1ff850f04911f364a58e4e8f8742cc8428f6f20e11efe63b81ab0b6d157685a855d21791ed606992c68f4732342a883828f332ecc46e8ea880c70b4c031476f913e51a2345c5370d15194e4f286528ea313142a744df89c2137c384474b852a2fdc2a18cbc8ae315c4262474587be251c93c8d9f1e251c7e12082fe8e273e44ab546d3964e14dc672468584921a1431792ed08fa08fa054c29101511a1603783fe8cb336e43898abe8c73225c9d08ada8bf3519c23e89c48bdf415411f45e98bf639e22f1c0a101ee49e22d6c44d08923f222d1c04128ed167e19189b28b2f0c2459d4005800a087a27ad467049107f61fa81fc89b30a34a2144cb8cb23342248c1090f69121e0ec81db2a19107602580c0881f3a544df43f9a4f23eb40b28ec687a30b9c45983e908d63d121bcced704ce3a9a1b6d5dd0a990cb6049961283e74d0c26c907e83930b4c2fc413b8bc616fa021c0431ffd02a6054834d1502198c01640a9893a00b60548ce501aa2dd40168a7d014a04ec62b8ad919ba1e8caba88570fea072436a834718524dfc2658074827702a41a68ce48153072406a8b75005a29f40528749093602a46428c57027600940b783431851072606a8b75005a29f40e48e970b4613f49638c290686315a0e4cce51626338c0168a7d093632141a68c5709ea0a5c16a95a519ad066698f807482a3152c1c1413b9d2e0b849a440d5827603520a1c6d5113904ee589834b005a315c0a88a7d0936321424a807505aa0db420788530b12163c44c8cdd090a10549c68cd707f2051c9e440a999ca1e540168a7d0152215caba40a98b4622c4975802d14fa126c64282d513b20de49a4402d8522072462b80a9005a03561a88ce4805b02a401680751626167c0a88192815303540544129849a592c9bf816f0ece4eba054c12916ea00b403a80a926925402054cb75005a01d42d0965d005a02a41c3881281ab0354094c29118ad03561b381c881533214016848f00e900b614880d506a2035410180b9015216b494385ef1626315c0fc89d919ca4cac4278821068a30a4ae0802d0276330c9c7841507f103560548b1318ae07e45ba812919ca4cac42b88b101aa4832094cc57015217bc39d85ab083a4ec4427882107a2330cae08487185232140f9832c81ab2c4c9a4854103e63212054cc571626276466e849116ea02a42c892c726923a5c2a086d3190902a666e8b7502e2315c2f78b1303f20d744eb8ce513ba4cac34285970152215c42787f5104209940cc935902520d7c0a180d50399124605c820319ba17bc93f83451986566c614440f82a24b1a196c5ef04d60cb472f928e865b315c2c49349258d07ce148832d081e07cc22c8b3d092207260e48bf0892316b42d5856d2c92147c8b88e96865b2c4c1488c5703f217bc31c8cc301b219d419685890b5a16ac5ba8ce52a764cac96382751852213c74b82270e8a062c410935904963a445dc432d8522315c2f78639198603644ec8491263a2dd461493b103fe213a0f9c9d909220a442f48c5716ea2c4c97581f311563394b248841065917a6589851f1d2e1bb438f85e90ebe391a38fc16302c20c8c79345e99d9a059419185be881f27642e284910522103a248c20325a64a1c32080dd25ad103e5ba85a319ca07ce62b8b1313b21b4c671830f03e60d1c61441f398ae1e8c0f984f32a0e017c1b5819300ea337442785891042103c642848519860b54ae085ee890b0ed420a938c881f126c2438a7d19860f460638ddc865b0c1c62b830f17e2338c91b965705324fec61442e1864a22320a8c51f03f63a5c9a48541190a0cb435d82e119ca27642e2837905aa204c148840125a6315c1cc93ff02a2240c66e43799c7e548a196c7251276018ca9182d485c31b5443541c996260c1c2f7829118ae0c3c67181c9065a0b845ba432d96260c3c67181f9060e0d141a88c2919ca0934995884f10422104137832d044e0a6448f41c996260a4462b830f19c607e42f7830703920b845ba834506a230a4672824d0e624edc99542e18522315c58981f90bde3594672932b10ae213c458884127ee30a49fc9349241909867f78f8928ee3e72114d06f1dc6431c59190c883fb140c170416987ca1d42087cb211cd60f4427784ed230639ac73f83d0821b0de41034075821e4ed41498c43021e464c03a819f0e9631ac08696311949043603a810d1be232aa086c10d061e0cea086c10f14c607f403a819f0e9631ac2488853237a0cea03ac48506760c8c655831917ce0c846218307021e298c0fb849110a620d46a393e9109e210441088ef028a1e741ab89b9137a033411487c3021a05a40b382611bc605b403a87bf105e0b4416985e91d1e05843844169831e0cec1918cab06322f9c1908c43060e043c53181f70922214c41a8d47028a215c45888ef0fd21b8c3ce854302d23aec2e48e0f13c601d42fe8c5087730ed41b0c40f07fd043e0878167052a32a41b08cab0f320cec1488c43061e4c5c42988ef0772) (ReplayFast.packedGroup 6 0x15241c140f5807a0a4459e82dd04820b6c161828d0b7e071c2b082c106a60c9c29580f50d5e394207ac5bf000e3ca48a18be121d245b4106805b02123a3c1bf80f48d5f0f3414a80ef0bf61a5431883f51796230c4148df51e1a3ed489290da8c630e0c273802c8a5714ac7e642c184060d143c241c7807a014416182db05ba4c9459e8291052a084c0e383530406489c0968589024a10fc0ae8431250e0b041c187250ae33a5c34a856e858339441e68241052a147c1fa82c10c0654742b78de10d2a0f145e584f325fe230c25f820d0d36200c963899a8adf001c1329120878b1a545e592ff11861ecc9288fc104ca44620e3c03d00a2184c161824105ba4c9410983450e7e38546b18e2d06821dec3be89910c6216dc59e82950e020e0c3a589db0b264b248bd917d078900f6148803d010f466c12081c71f7e3c74870829f22b100f616180fd052203fc14682db0482021c2df82dd169a3a9401e81bd0c2215bc2b885ed117e1f040c38e1b0981021e16d85bf052a0b748cd80868c7b395c043c02d0d2a3ca48a1917f010e4562302c37718cd13c62d485371b6222b43f894130142018414a866315be16a409782951b6222bc45688930fe213c4adb84a10cc6317c14691168aeb1fcc26b8575052a122401686d325c915d614a848918c9135e59b84890fe62d1454e93c716d912f671f939e8573135c16482950d2e0384109822312c6124c55e87270bda4e045498241167a525c110828d05b60b0c15c959f16fe357406392bb13b60d94972866313810ae616482950d2e0384109896309262af439393811526149c1469325167a009c09293791a3e1abc35984bd09760ae41b289db1d2235cc2ce92e518ee272c55c456d84822054acf44d7860e111e59e824105860bf2030c291048201841f283e31d6e111c1c582db05ba0b0c4464061848e0e2c59e84d700c243dc8f681c080c30e2c12384d700c20b2416e918c80c30e2c12384d7080201842a68b3d292e4e04146838b07f6091c26b932504260b7444b8991273e15840c3889d05b610bc11182c327a604942ba40618716100428f856d05ba01822b6c295102658e4ade846689af0a5494184d708020fec1da85470d2d135e992821309fe0b249c0828d0dda38fc16e82c31cb64e7c4c8926b06a50cbe14a8abb2c621a5a030c38b2a82091c26b82db065e018494184e3139e2aea271c3af112e1c9427f85032c31135e1c5846718f60cec6cc82db07161e1c59090171a4a3b32197c38b2a820a341238b3d052a162416d84e300c2130c17e842f1fa2118419d832f112e4e7c4ef442f89863a049928b3d0ac251e42b68ca1068217b435780271af610bc9a580e11ae61efa030c38b1902405467684d700c24d720e3c38b0c0a54643cc885f0f6e071c794863d1ddd071e1c595190c0a1e6442f87b7052a03bc01c8b111cf62a8400590e91f2a384434a8999128618fc0e3854308d24e4cb1c42bf840602e49a59325057d223678783f712223ce2445c41728f5220e1a880b917ed15ae084856a90d746641f88f348bab12ac2ea8cae82571a5409545738ae61f9a164c295059117c62f8846290b30a5456f8ab31612411c593484980de18bc5d3484784ce365a422c0b5041d139640a80b9016202dc901934103d60bf42728773129243423e2c7c51411210e98e8e5f1ed24e6a417c1110f16223a415c00d1c012096629848b14a1208e7ad80ed2bb11ff63d48295005236f434c466fa796293a315d08f04ce3eea299c53304b115f63d68a868a6717041a9452980ca3b1a188c5330a520c422b2c7a92442205a082c059020a1ec2298c4ef010d114e14a8d23293a53fa21cc02916ca4ca472543e987e6058495243c989ce1652195d351068a005c4b0432983560d4a17fc2771c8109c627789552876202c33492ce838307fc55d830713060f6c337832908724cdc1a8845303820b945698b4103de3024126816f05fe0a641958845108e2264412827126b2089c1f4928326aa30da17fc24d246e054c61b814701b230cc13980cd1482031cb0c9327079218ac17f427386ba09ca06cc35d01b2570441287fc88a710e41a393368873198c1edc1792a890ca60e08c3c847b567c161815283ff2aec1188179051a07fc1a28dcc83ff2aec1468207060e565c11881ff05560f6c11e82ff19621e0c0bc81c11722265a0ffc1790382560c4cb417983820a545208179092a47e20bcc1ff052a2aec18381c1187a29045698c3703ee14c40a38cd5091630cc147867d13064db48d68f5106ba033461f83291682361c1a28c39175a05e46044329852a290427e942f181230e41948ba283ff070414a894d0cfa2aeca048c09052a290461e8f51187e1cc4ac0845283832aec18381c105561594187857d087233c424581ff15cd15f62b281c1061e0a545778663068e2bca2b2cabb060e07042b28295192e0d1c3318c9a8acb0aac25a93ad03ff19f48d683292b7e0c020e0c8231306335455d830703820c3c60d8565087212d49d68495019a19f48fc936d1ea255d49dc8c9b109e324c9e381ff1b0e2d522b2c295192e31f49d485652772324a2b2c0e12b2637743c187750efa031c66486271b0e326c91b8b5b053215f20e0c82304022bc4565882b052a15940e093df15e6031c6ee893e9057208c100843919e2125424591f915ce))) (q (ReplayFast.packedGroup 6 0x1c16d824700920b7403b803d052a084c16180c7068e0d441119431012a01846be939f0d2e1f6400382db042600f416e8049018e0d44111828d068e50c403b80ff01fa0b0c0308d7d0482021c058845b259a3944698818315ba00bc32d86110609021e01e8077000e0b7416d82c3068e0d441118dd700c3084c0248247018e088c1469431012a018420080870a9902564c8889d252e4f4a043c3fb08020f3414882950a8e0cbc281863d0b7d018614882470b3e0b2437240078482091c01e834705860b7416d8095040a01dc109828d0442088c00382b900c21bf436587a5231628ac44e93a10a3e1b7437486430b12031406e86fd040a080c3a482950d2a2cdc9638c0f173604a404383cd0b3d037679b9045228e43cc0af856a818b162428f820503a6084c21f83a71ca208243938549079a12fc0b180c50d2a03740af8f191dee0f447a040dda03240a482988b3209503161028203052a2cdc01692c7025e303c62f81c318b9021e34a863f0bf628c2003c22304420b7416d8095040a00f43a482950426021c06286cb0f4a462c515889d274210fc3748643074e10c41048549097e001a062c2dd05b6025410280870a5616fc1118221058600f43a48295018a0e0c2738b3501ba3a5c01d86030f7a1a540ca8137228503761c180c7052a0e9c74b939f18a9031604a8205010e088c110803d018e0b7416d8749052a084c21f8431018a31dc1d385490a9a14842828643000f0374794916d000e10dc8b240dd8d2a343c8af802c818b02541028087087e0a3401e8347018a37fc23140c585ba025410280870a5639442a480f4812b4c9459e803d042649fc08080dd01b60a4412382db05ba0b0c06383472b3e088c04a8125018a0ae4043852b01be39440fe80f58a9a0f3427983c50add037e14a8571070503163d28a2b113a26449d087391a3501de14882470482111c07e82130092083c07f82dd05861394a6480c50126088c43c403d8522091c03b8b3d264a0b6c16e82c301be04041018353007a0cdc55582fc807b0a3407a80770522037c080820306a60b0c16e9325007a091c15c889713221b2c748824b0ac24e7c0a940f580ee037c080820305ba4c9401e8247052203d414682b9112e26449cf85611d2103d601e8291052a1a5c146807701be040410182dd05b64c9401e824705220a5403089911d221584231843f28b6364c4098d992085037e16182dd00ee2cf401e82470522074c06e80db01be03842b682b90d96264407a8353030e092c3b285610bca2e9c0a98463087e0fec27f41538b12147c2ba84d70cc60a5442c802d258e13c207ac29100ee037c16e803d05721b2c28f82471322225c59e82db05864c9406d80dd2b3e049425082230ada038414a8213068a0b04913858901ea10fc22a92870cb628ac3c781532c9e172496388ab181e1dbc62f4163a58e2b820a9c4890cc61fca07ac29100ee037c16e803d05722cf416d82c3264a036c06e959f024a489c160834500c2091c2b680e101ea1184271842e81eb03d46d08fd081eb0a5419d8bed0f9212c4184866317d101de16180fd009200f41488295042601dc19383530172083c0a9833b135a0a4403b832706a603fc0de804901fa084c107803d05ba0b6c0d381e50cc603d20a9c213052200f416e804901fa03fc16d8077064e0d4c0de81a7041e079433480f5815e02e45f680f50d9a2a1c1b08be281eb0a544838dae80ef03f4024803d05220a54109807701720d1410780f5183e124c61740f58172054c14a80f51105054e14a8c0f0926302a07ac3090cc62f1a03bc2dd014200f41238291052a086c1a980f503b2058c03b815303163a444c8866312c5062e05082910436092c134818b103a2a5c42a95432655062e12580a1052a09a440e88551b1a198c56f4153852a2b8c5938aa7158e4c5c18588511652206c4c8925304d101de07a816303b203f4050803d05220a5410d815305420a340f780770496063413487f310322074410885526b213b45cf4077852200f415082db05ba028412387c11d2201dc4c8859702e206e20b1c1d90092091c148821324065324748877b0e3d054e16e80a1007a091c14881530f82092c198948b1bba135c10d8663052a258c1348725103e147c458920c82a700f4148829502a6198c59b817118be0c245ff415385220b6c16e80a1007a091c0b181970be903d6148835305b6012416e80a1007a091c109897b02d6062c39a80f502a6058c2fa8597032f071c14a81ef032e1fc44288d8d05d6198c5e942eb83de065c3f7889f0fee1fc414a835b028a1fec175896318be225c991840308de4e7c62742eb8f260d6c348869505d640a22cbc29504820a840f781970fe221442768c6517aa1a5481482e7203113b618493151809058e0b180770543165c5a74077825e01da0b1c163004a071e3318b3681eb0a5407a8adf164e2a8c9c48b1e81eb198c5718aa70f424f8c703403d848e00f407a82db0b7e0b74077824103ca35f40e38f2b22fe43ac2fd869507e247420f2c6130172375a0e3c0f5007a184c0e382c305b60a441a98327245a09042df85a70d2a10fc21883cd052a03bc318802d07ea13b48b190e70c4a45aa0e3c03d0c2603d416d85bf0586028414882a112ca079405c8353064e4c740e385a7a2862ad48bd41c7852a1a542d38cb31b06) (q (ReplayFast.packedGroup 6 0x41543568db91bda47c400b8015087e056c7b6842b277e0b4cad1957a83030cec0c180ab0b7a0d146dc91f1002e10fc05f930305a6097426940ab8156060c0c0816700ea10fc05f9303032e04bc19d41979b26062e0c58f7283071c6c0c841818c1e4c0c05f82c71a0e47c400b843f1b720b4c1a2834b19ee097423f40ab81560b4c0c040ab817e06e438d81970156060a0dcd1f10036005c05f860f02b637b46dc90551a1610b4a1f81d9032906063079303017e0b1c68385b5244e47c400d8017002a056cb1281950e221c5c2a3882d1b8a060421f8d0508f629a4347936d1561065e8f8801b002e02fc307815b2c4a4c0c0628d930b6a341c0ca85471b8a16640c0c1812c5e0e020cac60f1bda36e41b6418b84ce40220c1c183052a12544f740ab831610fc055418b8b420642062c44d018902ae0c885bd086a02ac11787811fc9060e2498aa280d301a41ff4179821a2eda0b8c66302db03a406e408982e205b404481ca82e3191c9d5841102e211bc0e541538d2a202467c8806826f0a4407f81c107fe085426c82f70ed104360a981370f4e0a540618e4b08b60434910936d07a62a1c074410d826e0a540a980c308b6392c3d392211ea2359c0a98137052a030c2d5845b1ea21e9c33f922126da100414a8e4b1a7a53ec07680c308b6185470980290a9a05e41b8810d2ab6274469c812512b607aa0bcc2950186116c07686151b92556c5e7957282a706f409bc29500523d445578b98825335349eb41258166081c3b440e980ca037e06f8245051e04a409b87fd024a0d9c0bc868d068a0b448e680e91e2649e438985c70bf6016c1069477254a1dac228898510224b740fb824f049a03344618c1b12f21b7a074c2950ac2096412b82cf0bca177400b801f078e2d9c8fa846081bf04a409b828f01d21ff4092836702f214a42b083452abe096412b80df0bba0e944954129826e0a3c07487fd024a0d9c0bc8345037a06dca1886690252054c10e8037008216fc0c18ebe825303a409b8669051e0d14a1881bd01421ff4092836702f21e5c1b7885110360a5434682690cce060c124909b2bb642743aa909f058e2714497812915a2424c3c5909683071ff4092836702f21e5c1b788571162214c47787e9051e0a54346831901be060c0c5824d146e306c4a88543244214d49cc8c1683172e945c5854314b607543b5946a83072ab41268aca81bf049434680df0575054e09b81bd051e0d14a1881b1036e069c0c787fd024a0d9c0bc80e90f2e0dbc42988ef235a4db434689af052a4d0c0a98249213616fc4118923033e012c3c580b3112a2d9401781830206166c2044153a68604dc0de828f068a50c40d387fd024a0d9c0bc80e90f2e0dbc42988ef26da0a543468319048a0b4c59c88070f6e054ca3b913b030616142a9878b1b9646520c1c58f0b8a2f74a358c9282a704dc0de8295024a0804147834528621ff41b3817901d21e5c1b78853106a213c9b6893300961e2c21c893f02a644243aa910c82a71a342fd863b0c7e186c30c93e928222f1209bc7fd024a0d9c0bc80e90f2e0dbc428881b051e0a543468137048a060c12581530142030c961921d286211d4134843100620c9cac69343248a201441482d3057a2feca3b901121ba37d487a41538ffa04941b3817901d21e5c1b7885711620a3c0c1856102a604dc16891cd048a1a340c5855304c1062e3fe8dca82a70a5426389ed08c616240c580a502a5062e4fa854316e1060e09b8245052a049410087fd06ce05e4074879706de215c3fa88b126da1d24346818b1e2649e438982d1030617ec8e68be4831704dc14a812504021ff41b3817901d21e5c1b788570fea22c49b687490142060e2568d770762477c0b5819b02a70d8c5b841378ffa04941b3817901d21e5c1b78853106a0a3c3a482950f46092411381371d8e028472580c306a610c4a0494432a42054c7d287ad08b21054496928882a72d4c9d6894f27121b8c17888f514e504de12487fd024a0d9c0bc87a3052a081c074879706de214c41a828f0e921584113835306720ccca0485f91aea0a1c0f593ad05ea253a074c7fd026e03a43d387fd024a0d9c0bc8295260a215c4589221275a2d4c17784c8826f0d443fe80e9993603a45794129a6863b644db9094824b04941498295148230fc3fe8c3d02f234ac61a412585260a543d3880081bf03742b280df0cd203741b3817903f24cac42988ef18e22f5c3718b0518d5037e0fc80df0cd2045e29f87b481eb019412440df81ba4cac42888db109e2084147831f0dde25c4b128115044e1aec06e8797052a19a45298ba111d61db4069875681bb00b4577853701ea2d6406e92e51875037606f80dd0f56045c64c86d5233d045e577802d01ea2d64097859d03f636c445687f125c20d0c60c40f5869600b41a88c990b362bbc29b92c71875037e64b80f518761e7406f8b5901ba00b457783db1cd204bc29283eb0b7e322c0a28bdf058a48da07ac0df16b2325c0168aef025e0d0c9398c1881bf325c0168aef06a2326436180df07b60d0ca7e8c1881bf03745778e6913a9037606e8b59060e0dc461d930510ae22c4016835115de36c464c40dd860e0dc4016859d0d162bba062cf731f92057c75a40958942159a043c6951e5101de1f3825680c338fcb0c403d822e58f2003c28d0522) (ReplayFast.packedGroup 6 0x510c7d28287074e08ba058c00900fe0a54148802500c21a5c9a580e10592001c05893db1afa0e1c342955481630094148807f00c20b24003963e80c30a44012800900fe01843c180dd017258649cf84570162070428483e0816302e405881cf001203740308783273e115cb0c80e1016e0a341488b7f2b16079c40a40dda64a02e4058c0610f061dec004828d0522001c9a580b1273e15848b986d9259a1154ae840b980c201fc012829101721be414680070a9a143a05cc2951a6901860049203051a0a44003829519920c0415682c50556254c030820306a635cc63b846708c6158405c88951b4e107cabc84d3072e4f7a05cc28d001233249018301055a254c155829100c2080c1a98d7318ee118c2b08467058a0094003807f073a529c05881c11a420f7a030c0091992480c18082ad12a60b141488025000e01fc0f7927f038234840944025822e0a44004800700fe0374ad3828d04920184ab99443072e0ffc28f80b901de028407e81130ef203fc916811f15521b541a9857509ae04e4395834102d6009209cc0dd001202e4003828d049203bc0898291022e55cc1cb80fd01fe48b408f8aa90daa510c36483ff184e065c2c995a700c201fc2ba86bb2a86147c94540ef817203bc06e8117000e0a3412494430d920ffc004957307320e5cad3806105220a549928463027236dc17f8285068e1f9c2db950f12d904e6ad3829102720d4c6b986d527a6264432d4139868e4bcc2db40b981de037408b8007051a0924a2183ff0a3e0024ab983990522569c030820301724b4c09684631aea04e42c484d302c503be06e8117000e0a34004957307320e5cad38457074e2cf499280ef04061b841e140ef81ba045c003828d2ae6002422b85610522569c030824928860e641cb83a7264a089c0778151239a134c3a281c315c1054616f82c5132222746d640ddab4e0a4408b807f09fe045c00380dc822f002400386ef25b2332494f9203047220b408b820301724b4c99280db055a0b1416384a703de1c9415f8944822f002496c920302030a44a858d6506a5002619d81170322054403a810125b21004003957704920fec004818302ce04bc377828d0522359471f939f0ac207dc6c985bd05be23420c1c0e1108a4e020a8c2910676072c29b8656822f0a4414a8151022e55920a8c07f05222d1c14681010676001c0a8818d058a0aac0c1418d80fe0a445a38151167a0a34080833b000e48dc1808783273e15842a683f882a3001c12495a7020201fc1488b472b160f34070828d031a26a4a4c81510802012c6be8e43026e39249cf415180fe0a445a381012aae05420c1c2cf09a50546070828d031a0a44b0c8a910f061df406394bb03064d8a080c2910676001c03f8abd032258fc14a95650f6a0c242a0869281bb0a34030c24928860182058d20328e2222cabc407f800e037408080b1032a06441468291052a01fc28f85f10b1211540a881932b3905464b484bc80ff0a340a88b3d00fe25a42f88455053a13d20cac1010e3902c608080dd009602c449c91f4816303740808191032a0864058804b052205449a891e9062a43444bd419580964d441d182e282030a3406e82910202012c07f80fd032a06441cb864125a6116c22b95a704920e8c0fc93db0a8e047c17187110e2e06e4613935b0ca64fbc92c909b0eb6164a0dcd5a705c6092414a80210476248c0ee909b291a173c4b586d50b25047e12495a7023e0b1c0f7889d21a2248a0cac10101fe0374025828d032a0e0c4ed83ff07760ef41da95a7049208fc287887d05ee1da4041419581fa03fc025828d01de02fc1fa864103a6569c1d184f323d216fc2bb95db125e00d49ea953282030f3414680dd05220a5459e932503f63b1c2b08db7049206e41fa82870a9a0a1410082ff1aea040410181950be2161432687e0832b085c1a381950b6e25b4b08933e84031be44c784330b0a1d843d741b9851a3b1c2b081fb0706276c959829503723a5a0fdcb3d051a037412481fb07ea510c12f872483f703740c8828d0be2115490f86fd079a03bca82869511962334443880f093e35a46aa41f984920ffc6e3944283ab0cfc3c240dd83f2001c07e829101fe0a34124958d2336569c14a80ef03f6576caec8ac91542381442f805500ba1edc49784d901ba2114200851f03ce059c9a181d5213a2bac1c687492705079ead3862f016e02c401789ab289e047c39a81e72ba61c9a06ec29501ba4d0c57541fb81fa03fc14682492b4e077442d8577031a50c449185e503f608fc901881683f70a341249573067e4d320fcc00723360a34148829501de563412482270c6a19547a7921f09f6381442f80570f6e1a542ad8c451756186413a41f79c9a53a41f38bc9008e2cf4a85835283df1904a53802e83cb31e484f41d5825e34dc2df41d3999e15420e5c2950f6a55920e3c725112e0fd4b0c41c3852a4ec4427882109121a8455941b98912315429b953482a30c440a84197a22e0d4a0c1c0fd108902ae66284f71605006e3328074802b065c055962523e2006c00b843f017e183c0ad93030b663dc400a87110e2e151c38d8dc507421b3c0c18aa51582134a0cbc0150e221c5c30796250a8e37140558f7123e2006c2d983a10e36005c0ad86cf1be2060c5c0945a830710ac4708572802b02ac30786db0d52))))) (q (q (q (ReplayFast.packedGroup 6 0x165e00389c68263001c098458f800e1bc20c4c0290311163600386c68aef00a42e74575800e2b0a2b9c0070e31094600382508ae3001c5b3456f80521f7a041c029010515b601489408ad700a471f4475800e11d20a7c007029d1596003878a8853001c214453d800e14f22acc00710d9154601488788a9300a438a4541800e373a29fc0071a79019e00380668a6b001c4b94529800e2e32293c007166514960038d948a43001c9e6451d800e4c4a287c0290f7114260148afa8a0b00a496b44ff800e265a0d0c0070341133600384cc89ef001ca1944f5800e316a278c007206513b6003952a89cb00a428e44e3800e169226cc00711f108ce003823288bf00a422f44d7800e2392259c0290965132601493ba898f001cada44c3805225d225ec007285912c60038d1c894f001c70b44a1800e464a09ec0070279127e0038a26891f001c522448380522d9223fc02916fd111e01494e4885f00a4abc442d8052379a215c02924b1108e003936a8507001c1414411800e28ca204c0072b890fae00391d287b700a4a8941a9800e06a21e9c00713f106ce00381b287a3001c70943c5800e55621e1c0291a050eee014945c8763001c68a42f3800e0bca1d2c0291701034600380d08747001ca9843a1800e392a1cec00714f10e1e003887a8703001c7eb436f800e502a1b6c00714d10d8e00386f485ab001c16a435b800e4eca1aac00719450d060149320867f001c62043398052386219bc02924b50cc60038c14865f00a45bc431f800e350a18ac0071a450c4600396128617001c980430580523542180c02914550bfe014855885eb001c2e142f1800e270a177c0070ea505fe014817e85d7001c6fe414d800e0532164c0070fa90b0601492c8803b00a400e42bf800e57f215dc00729450ae60039582855b00a455742a7800e27c2150c0072a510a760148894852f00a44704295800e3912148c00719f90a360038a5484eb001c9d3425f800e4f0212ec0072541096e0148bf8849f00a4932423b800e487210ec02923cd086601491e88183001c06040bd800e02f2061c0070185085e0038296840f001c1034213800e27ea107c007140108260038a16805f00a40174205800e28ea101c007147908060038a3e83f700a42fb41f9800e28820fbc007144907be0038a1a83cf001c50c41d3800e29c20e7c0071409072e0038a56838f001c52041c3800e297a0dcc00714b1065e0038a6e832b001c507418d800e2a020c1c007145d05ee0038a7e82c7001c53d4151800e291a09cc007147104de0038a4c825b001c5304129800e29aa08fc00714c9045e0038a828203001c50140ff800e2a3a07ec007145103be0038a0681c3001c50940dd800e27ba06dc0071411031e0038a8a818b001c54640b9800e288a05bc00713e502d60038a488163001c52740af800e285203fc0071485018e0038a5080c3001c4ff4053800e292a014c00700510096085911104ca3eda004c5930b6e08ba003c063004a00240038015891e05b2003c007002900962498008802b0024218801506c20024012843100c20ed42a689db0706014c00a951529320f341248401009647c409b8aa880c300242188053004a0a4414a8e8928b61734aa9925d0905014e00a800908620d84101828d002a02bc05a95a7049203f4317806f02f626aa012c015001210c41b08025040602d4057828d000e092407e94430efe0852012c007001210c400a8361051a0924a2186ef0c5e545cad38291052a3594a8a8e4d0dae05fc3678dd708022e9cb2a865128f50056ad38b3d004a005c013812d0406001c029801502020182029c0072b4e009400b8027025a080c1469325167a002421882910172108c03f8fd12a321584153805322a2574cabf407f804a005c004843123e20a4401295a7002e009c0968203000e02e414680db0a4e007c124823f07ce108c7268aa9018e50146e0807e80a70024218829128e20a9a012c28d264a569c00484310522001c0128015017203849c0937901623f4463d951900a6188415391732b164ba40f640b1804a005400380b927020a34070937901620e1c4ed8fac8163001c012801501722cf4004843102b602dc05840b9851a00242188291168e22a205bc00908620384b0c80c71a3102c601280150a9a0024218815b167a569c14885ad168e0a9c71d9471073649b200ac007051a2cf412480b1016e20b4a2183ff002a02e44f080c4802b001c124828d167a02dc416944307fe02c40f68007001210c400a8aa8816f02dc1638724816f02c42a384c3016e0314163889c818b4c946c5800908620a546c98015018a071ca2d40b9a64a362c004800708620a4438892cd1b2625b411740b7800e092414680b70f4a0d5456687631e7a08fc374802125dd02de0048431052a16f400a85b3270226446fb945b2432134a058c007167a0024218963f1fa231ec20083fb0dde2b342a38e931a310096162800700c22cf4ad3800908620a44180882d0de602c40128cf7168e060ca3d8421260e1632058cb3d000e01844169237051a177412d807f93b615347d64061851a4c9459e800908620924ab9804f10d2176c11f86e129d100960048431260e5462004d5a705220094003807f00c20b24b1f80b1051a009403f80610522002414a869726962a4c1648007072e0e641b2859d0492) (ReplayFast.packedGroup 6 0x27242308df700fe188406888a50dc601344734271822602cc2824097812e169a0c8cb950b7d021e2209310807709c478e8191010e00ec0258f4e810f021c0c882431e9d00ee04381911db209c478e803b0b7e0ad43a491cf1e56099c75484750cb20d1445c42b5832209c478e82b50c8e3c842b28f4e856b064476c82711e3a3ca434a85fb071619ac46b880f04ce25546878ea916c23cac5da8f1e83233ca434a85fb010e00ec793838b05b60b0c16e85bf1e1a3cac34f8109239e23f446f88e31052234c747866b064e191c15a4087abb63bf4306803b010e473c21f408784e23c740438f2104ca159475440878322021c21fc2dd1e55021e324838b0c06021c3354191880600ec793838b04e23c7446788d5240e2364a018d9d08d211ac2ab8f2303fa0e0c16e82c31e563ca4a268f0c807709c478e803b17123aa47a382dd00770e2c1388f1d1e5600ec22d80bf033e06441c18f290d2a133a01dcf4f05b609c478e843f1d5200ec4bf8f46887f09c42668f1c807716fc1388f1d1e563aa401d8f47087e1154790837f0c8e02141618f0d0c0609047778f290456187ca32443f84e210fc78e438b84e23c7421a8ba90aca3c8215ad2ab1e4109c613882b505b6300a15ac38b1e9e090415a427187160ad412085bf1e3a3b647a795db056a09dca1883331e1a09c42278f2b1e4e0ad41208763157e576a15aceef1e523c7412482db29c604aa118c6810cb5089639b822f09d215ea075c19f022901fe03f80eb00fe126c61840eb9a5e008c208409dab161a240758231278611f4b1082b909960274997802f056a08945c742b583f60ad4223463581de126c245849d16822d140118b4a8beb1b543d28f3a8b5f131c2bd459f8b3e0eee3fe83230a8e16bc1a68351040e1b543d28d650e421ba410b85f505b653a431a95d3034b092447b83fb0f1a4d343c483bb034918d647b831a8beb1e941a686d5112e35942d7858906a2081c1a3851f0bea0b8c26c8a0c8beb090415c92c7091d16be36a8d6c8b4713642fa40b5816a014a054c2930151103e207929a8a271774289438589de0e122b6c01d0b5d0c0e18184468acf090c83144e389c6030a28bc05d156d020e37c80828a2717b42b644f18356118a263c5c709de1cda252c7732441128e631900a86b70bbc1ad44a186860ddc1ba874688ff2cfc05282048273127409c4449859641148268fe3201502d625180b488572e3c10b43e5a2fa53dc8e28707237d0f7612f830f07a50f6e2b38052879f12742c881b8838f33040e342f58ac2210a06ac7250a8e1eac44b85bf01aa3a942818b910519035606a8499093a072a165c2cb0b7d0ba6197842b0bce22f2167c35d019a1fe20eac3fb059e1ffc0ab92370526008c10382e902ae0a3c0328ec70a3a0752174c293040e01bc14790d105910b3e011811508020fec4e8851f14ea0454149936d051e0b3c0ed85a700ce025c2c382e8859f0194147811526da0b3c4928df705d206a417a864b02761282174ccd908c21f5c2d984f11bca3c9a167cce91d8d0ace67483a082331a3493c8f1305d21c4a026c193188d008e08c84010cfa008cb038119079e0ffc1db804d051e019412489db094a4db48d683db07ba067c1cb8661004e0acc15b82cf077638aa1eec43103be57cc20e43db8732012c0ef819e809b04641e7960713b604642008247009a0f34122828f0cfa11a434682292be6012c20e856509da10c422d818f057a150416983b91d963b8c7aa85a31de90ee61dc900721923334862908d281e00d462843b98d1a00dc59c8805240e0ee4a3b91c3237e175482c43b9a1ae4b2c87e4229a39a09841698267045104661dc8119235a581c33e83f52cc20574b0e43b9ac0e56ba08cd607023256bc02683f5248259842b285b482334db433e8f512c0e04642c9854d0a2e364a08cc065235a581c33e854d2c3a0ed4aad9661050e1594117404d809a19f4011922105a21dccb03828f00ca092408c83cf08020ffca218bc9004e57cc23f819f13b6077a08cc04d24421dccb03867d2b5e0fd41ed81192c39013691096070cfa008c026804f008e005c3d387730cfa141494085bd1b2631ec7418d171fd909460d581eb292616da012d2f902120092022c2651ef9010e2c08045008504961f583b906d904860698245018604841a4837105720db2090c12501a60484069825106e2030c0de81b106da1a2426380eb08fa144c1ee4125824a1004069837100960bac263836c824b0fac069c32326da030c0de81b701a602fc20e8565011a586c169804b0aca037e21c82bb1bae12842ef875081a7034c06181bd036e100416980df088a01d4aad8b8681bf091c06181bd024a037c853412581a60f343468245018606f40db804501be43c4a3b919881bf034c20082d3018606f40db844900ea556c48340d3818606f412381b701be205c33e95f3083a0fdc4c6812501a621aa092c3e307ca113c7ac4007800e0492236c00708d918c600387c48c4b001c4174621800e28b2308c007104917e60038c0c8bef001c33745f5800e35622f8c0070fb9173e00387ec8873001c21c45cd800e1f322e1c007130100a601486f6890f00a424344b5800e12d22d6c00714210cb6003832c883b001c20e45a7800e47522d2c0290e1912e600384b88b43001cacc4359800e0d622ccc0070e85)) (q (ReplayFast.packedGroup 6 0x6a410382508117005403f9605010601dc0078065213a0a4c01183591ea23b9c07a936d051e100486387eb08b605740b2895f2a5a3e34a03882704b9020e03f8023001e03d49768015051e1f6c03b8065213a0a4c1ac82390116100486387eb07320e5c4af94810106109419b408b80ee01fc03290cb001e4274149802301ea0a3c11383f514ea42a486084d102e60e1c055889b097101fe03b868d02da01fc33e960500ca3b9c1f78553218d01fe00780f528ce1a340b6807700ca365a03cd36d08da117203bc00f002a181c131807700f2063c05980bb036e069c0d880f5051e248c0178103011601fc890408b924602ec059885b2862179411f89ab0a921294033407f9e1240940af922480f301dc0868263001e086c14980790116448203cc00f00ee043414980cf04c601e403f8243058a445203fc00f00ee043414980cf00f20d4c14780f504c6181c03f9115204a0aaca218517225d01fe10d807e819f086caf0808b848601fe55f896c80f30a6403b810d001e0a4c1a983271be20a3c07a83a104c600dc59c8805105201e4089821b204a2afc17140798532086c09394f905c60b942f74077802a10c434680790c8e003c1338607043604a47e58293051e01dc7ba8b1b100a202441488d30cd61d2403f896d06a60b1c193862b29f20b941738fa128863adc28b8fe080ff181c00a807904ce003c7e580771eea2c6c40687e3008204a41478db70806063ca038eb702be21c43ac8fe91e063eea03bc01500f2100c03b81bb08c501de03c864704ce003c094821b1f960a3c03b8293058a18ac16f8ff50d3e181c1bf820b06a60c9c03f88051052200cafd861705ca0b9c7d094e9047d01fe13382df1fea086c20594a480ef0d441a3807680f3005403c891900fe022c094845908a5022e48c808b002901fe48c801500fe022e22b812880ff246400a807f08b204a203fc21b04c644ec812844f225501e6303800f22da099c1318fe722620a4c147810d2862090c5f988bf064e0ccc82685e522922c6c402882929f20b9417390ff0a5e06c4391400f802a033c03c8457051e091c00790bb00fe098c898400f819e005403c8293048a003c123828f01d23b9c31982472196402c01a824720e2016c106837f26da012c0868431052a01fc8428d77011602cc0d880eb002200bc081801310fe500c9d584690aae0b2408e90c081d72ddc3e140e9819e01e4123828f0096003c0748541227503a632380cf002a01e414784310d1a0b4403f82d304c64094657913e80ff012c2a04079801e0054147807f08c5003e067801508b611540328245001e3e3485d90711dce10dc019837f010a191c106805b21660af431582d3199a433c03c83cd07de431c168900b021208ac1af801311be11a4448864f03fa2d8a03cc00f019e0054032845b1f1a3b9c22a90bb048a41c402d82d3199a0a3c21b90b3006603a40b4943900f1003e067801500ca116ca528607019e00541228065051e115422d80370252099c15e8fe71f4218ac1bf8647001e0b4c7fa9451100a08ac15a400f801e020412b832703020b4c7fa40cf81d6033c07681111dce03b416882d3057a402c8678385211d0446075801508620b4408883f726850446075801508620b4c9a1943b09de3ce2075c0cf01da42a4131912b051e090ca188f37208a0c9c199914702120604169919c819f0054230828f00ff15840944015802a04840758111022a0f3400a82472b1a157c7ec807f26863e3203fc0eb079a0e4443088d310ba481c1bd829300fe00541238245004604a490c868d04ce3b9c83890bb041a39ec02d80850c8e021c2028e010f6219ac0ba8141019d04460888129051e04b40408dbe830335e4205412d802a091c0f78eb71f1a03ac011812924323f9c1478115022246b415e862b061e04b40c083f51fea3f8420581d7100904b600a8eb7048a3e8402d80eb004604a490c8fe706fe3e3409691ea861f0d242e08258825b03ac01b820b079a005409682b585a23dd20f7c115002a091c094824501d6008c90c8111031e0f3413394a5217641c4042805b01ee0676019874c825b0584248411581d6008c0949219111d044608a829302ce182403f8015048e09148d6828f01d6008c1e683071e26092c2b0853306d2215c42787f5104204440528eb71fce3e84323805b014a122c37f8c9f081a4c7443f85890fa2064c39e819c822b189491f411183de4d6409640eb802a091c346816d01d6044419d81150a7601d208ac12123d50446075868d02da18941f040eb8d1a10a40b64015822203ac3468014822304540758111022a03ac2b2888e822b03ac91f830f022a008c0758401056a29d414792ed00ce274421184a71316104a187c0eb018648fa094c0651e2503ae14980eb079a067c40b867d2336581419d807f061e126c09440eb86aa03a401180eb033e10041fd8065052621242fc921e86ab03a401180eb033e0434200829306c24d3442485f903a90ad6346836102da0ad4447856507a90ad6346836102da02fc5434079a18e3b9c7c68023079a1a3422680f704ca01e484287c70f96158490387d311a642ec3238087010a0d543358555015a13e4231416987ea05a4854404d8d1a1c4c789894724a217ec71a4025860e147c2588247031e5634aad804d0af60b4416982bd098e00942e3404d8ac2) (q (ReplayFast.packedGroup 6 0xef429f824528864fe40bc403f8ffa00e4011833f070e00543088005079a0a3c007868d0bee1b0c3cd803f064e014c03485fb0e6e1584199843d068a18d403b803716722014406880710521f3c3db863b0ba20aa4152800d05ae01ea03bcf8f217a0a7c21b90730fb642d2034c2c72a5a0d1488b85e129f6118c2b0822e80a7005401c8023067e0e1c9b685650732116c21c80a10bee1e6c30886c3068a550c31a872f00a6122c626403f802a00e40118611067e0e1c2fb86c307324db48d6828f0022159422d9431087231841a98295016606c414e803f227a098c866403fa0aa0b4c39180f4802300541a980150072008c30883870bee1b0c00283cd26da0a3c00780110e6e0b4c16f84d31be500462fb83870c220cfc346824b0ac24cb4a03858903762eb42fd91cd05da240447d88b11042469cac081c5130a09bc0f340058072008c00a828f000a00fc3fe83450022184493c838704b236e402686c30bed004600280150072004401f87fd068a008c147800f24f2096412b85dd002e21a49968db90b1206ec02692c70756139c3818520809b52ac75c403f800a0a3c6e180390ffa00442b2800526da06f49948015034e159c02580a1004646b4147800f007e0c1c06982d3016617ec02680c90a7e01a428f8077084e0bbc63080fb0f3a491a03bc3870a421e7407d835a809b0af40de81b1031e33a410c877713b615346a58ecb1dc62dbc78a403f837a012c01d803f017e034445284af07c900fe059829d06b100160088039002a4db414787fd007e01dc1cc8397000a013493c963b0aca0f4422d82f10ace16146bb9173098a00ec6a58364800b00e4008828f26da00541e6807708ea158423185b70aaa0e5c3fe800f0d1a07741a983330afe0c9c1bc85fb000a3a8476f8ee9010e21fc43b88310f6e37d431f83ab0e0a0b4401d4005801e1a341338eb90d3e0014466863f08a21c14751824500750016418880f000a0aa203bc0c324f215840ee8076807f00549b6828f0d3200fc06192790ac2522404c8077a67a164c2dc8eb504ce3b9201fc699007200543fe8011072e372401f804da4f2159422d8353056201e201fc6991b920a3c2b094e1296a522404c8463003e16dc2bf94d328da333a008c7fd009a00e41fd8023079a0054147800f0d1a111403b807f007e04ac76982450fb600eca028011125617e201fc03f0486160203fc03900460054147800f0d1a49e4008c44507f600440898353008604ac76982451c624d32008c3fb079a069c0db81b100860044164898713a2336a03bc4452685013601c83fb00460a3c76d82671d56098c77f88bf0bca013417983cb13a2138a026c28f0ac23b6c0078039079a099c755809128620fec200868d133e0afc021833303922aa4a3b8ef08073013401c867d001e1a340b683f107da4db42ec8efa809b00e433e96050d1a05b4af9804d00ee10c403f845b00960c54007868d02da0fc41f691ad051e0a74a2180f505a6154c7a98f571dc61754765407f807201dc346816d0cfa0134af9800f0d1a05b41f1898d07e25634147831507ee01fc1318efe80ff158445f9431066611747978643064e271478781c906fe3bc449b8f3880ef1a340b6867d009a57cc147841d131a098c069814901ea15e47d8404dabe62a1c2be841c8073003c346816d07ae0fc400a80390f52205c2e6804d00ee2a1caef845b08ea0cac1518f3e80ef0134007868d02da0fc400a881707c64db4147946701ea01dc03f8353057a11b477f8263131901fe05980bb034e06c42d38a8903d501de2b088bf0a3a17941e38e0b0565013627f8817001e1a340b683f107da0a3c93c85612b7a118a01cc6990cf6003c346816d07ae0fc401c948b2bbe0f1ca93806d056500e633c800f0d1a05b41eb83f10072211c7564015a35a0a3c007868d021a1e9c7a885c1244200540b683f107ae00e49278946807319ec1e38a9f24f100561e68f51021a003c34682ad068e17ec6d28015048a0af416891cd0e6e1c4c93c85c708a21daca3b83d911863dec7be88291971005600a8f51055a0d1c6d291ad13c21e9c910810d001e3b1c39b870501a100a62fd8ec70e6e49e44a38705121500563fe8015235a3d441e687a724421704086828f001e1a341a882ad040e0d1c5cc85fb0c4614cc014803907320e5c09e8dc91d8e171c12282bd23961c4c93c94d107d214a47d684f307ea013201cc7a71ea20ab4311810d08c249dc00f8027013627440ac4029863200a44af95d11a020e0a00ad1ad1ea21e9c91085c1021a0c1c1a88359068e0ab46d28b990c4600a400a9277055e0f9c0f6402987320e5c22a8028802b3d44ae88dc8801f003c07a801500fe0a3c011808b0cf619e406787db25da00e42819481072e100201cc0cf00fe003c01180f525da55240418015051e510c3ed82f7011619e403280771dce0a4c1e6868d0fd60fd48548039210a246442d8460807300e4324826512b23e343a480aa819f022c00a807f00ca01dc007909d0526008c1fd83971b921ff41ac8ccf27ca12dc4c7408b801e03d403b801500fe019484e8293004658141ac8239046e022c1fd8ccf07320e5c9f29237131e055c09186b7078600bc2b682071189022e03b800f002a01fc032909d0526008cb0283591ea203d414787db05ee020c04583f5015639d423040ab80ce) (ReplayFast.packedGroup 6 0x4fc122830706ae019401c8005079a0da442b884f10a2208440d802b05a20062015c269089a00aa00bc013235a002428c813f00ca00e41ff83bd004a091418384b100220d5c2008005079a00549b6828f08620e641a08081002e092c2b0809108c610b42db818f03760da442b884f10a2208440d801904d200ae07b819d00ae016c0e6826f20d641b42b181f88033099c0078065239a091401c8013079a1a3430082d328ee49141308f9b1f4610ec7b04017802600248d68065007210041cc8341072e14640ec8025002a4db46bb81e103a20764059809f074e1eea004c0650072004c1ff8025048a339c200800500460f349b6828f0a22002400b8397003200fc01e84551c561aac0f1800f0d1a00aa01ed36d00ca00e40098401004a09146738009002e0a3c01183ff0a22006401f8463012e00f201fc399072e159405985eb1c5500f6012824500ca00140098039079a003c3468ce903460b4c015c2290e6e1c4c32285c68033158428e8ce909e1005e00480650072004c1ff8511077a100400a80190bda177c25b8dd710d216cc45280172cb608ba00cc0650072008c147801307fe100400a800f007a0064025839b05421ff426286db01a200ac0d582f4807b01949b6828f001e21a48f885dd2872034401e802b0ac21474b2d8027098a3464241403da3e215941d884a701bd00ae39b87031f590026032803900260ffc2888023002a0a3c1038009018616f46c9822f0a3a1d943c281eb0bda4a8a004c20700ca00e400983ff0a220ef4012824519ce10040118015051e0e5c1cc80090b4e17ac0c44009840e009c00388c5005612dc004402b8ada1312012c0650072004c1ff8401004600548d6828f296609243f587db25da510c288952d004a00f41cc802b1c8e393201ec383235a52cc032800f033e0344381853903ca00ce048841c80571adc015402580ca003c8d68013296600e4200801507fe0a3c01182490fd654b43ed86b725da1444a218025006600ae0158f028067138c0cf80d10e16077a015cd9b0581009601e8e4c8027009400980650072008c14780f500ce00ac1fd934d2ae61f6c4e882ab02f100ae012828f00ca00e4011801301ea019c1fa804b017e00ac059829519d206c410c821d199e4bd4b02402ba6da00942b2804b09b610e4032803907ea00ac00a84750b2642c4131912c80570094009806500720f34007868d075200141fd836100561804019402b88621594007861d00ca00fc02988c30f6621bc0db802a80a7003c34685fb0c7500fe2b28065001e13b423a8113010200ac0eb8ad10f8e41dc48a8ff88057003c3469097200617ec06b402580ca00140328039079a003c346802b0c020094019cc21293d0096019800f005618040328039004a0fec00980f500460f341478fc11aae00fc2b082831fba10d40cf846300a616247b595f52a9a20cc402805901f201cc903808880a7013c034403f80ca251a019c2670057019401c802507f6004c07a851f00460f34147800f0d1a00fc01980f700a642546d985fb089a067c1cc826520f615841418463215a0dfc323808500d240040af8d1300fa174c3e387cb020a481c3e988d3010e1014056866b08de00aa034c1bb06622dca029c28f00ca00e41e68013004a00fc07b8033001e1a342fd865c807f003c34689771efe3e0c1be949f0c3a017406b88c31ebe1ecc43783b31f0a13cc2b08f7b0d461a6c95b8f870d3a1a947c782cd1ef90096032803907ea0092009c06500720f34007868d048a001401f82bd05a20b4c8e685fb00a6083430f876b1022114402d92a5130a51dc46188cd028a03e407980f71efa3e3c4148f5f0256042434f8df51f020fd47c1837d0196004c351867302ee09ca029c00f0bf61a340348f790cee014a034c3cd001e1a34a31880d100e21943db949f04ce37e47cc83f51f2d00fe0328005048a00e41e6800f0d1a0af416882d301a617ec218803f0e1200d4034807f20e618ec9a1807680d30f34228863728ee230c85587b307ea15942ae403f81a610c40328039001e17ec16882bd0ffa00141e68015051e1a3401f84510c6e230c46688c90f6620a440788d928c601a41fa85650096150403c888524a101e68459001215a042434f8035075a41ea034cfff211237d434f832711fa54240de90a6807f034c21882d300ca003c2fd82d1057a09141e6868d007e01fc31d949f0ba2014ca319343100a202c44488d900f20fec034854c80ff17ec1e688c3119623343d98865101e2374a31906700a61594437906a80f30fd426d901311fa43e203bd0f507ea12a2034c4f3079a0fd42818aed21ba50748764053879a41cc832906905a20fd47fb853120cd00fe01a803700663de43198ff6804b00e420080250ffa1532012c0390802008c1e6801526da0a3c2a3803f00a6119c2308561004a12b42db4053807e0c1c01c84010a8e147c0088023079a00549b6828f261e009618c8024807f00e4200854713a20fec0118015051e55cc07a81d527f200fc2fc8c7b1fa2025c68c403f88ce118404b8328802300e401183cd002a0a3c007868d067e0e0401f840107f6014c2af846708c2158404b857b1ce21c4c9a6884913a200440a7825080a700e401f83fb0802008c19f83cd0d1a0e1c3fe854d2ab627441de82710086014c07a82d315d9014e01c8023051e)))) (q (q (ReplayFast.packedGroup 6 0x1840e780dd019604240df93b1258e215c28f81b3109a085c04a8514820304040b480b7039e0374a628212843b086403081cf0b2203720b4c34d02d10866065821902d21cec10981cf01ba17d41a68101298a02da0c2c5ab02124e640c241cf844e02dc1a881cf019e08741094227869e05a210ec0cb0b364b1c08481bf2b4a06ca10cc493067502562018094830b10546c486230b563fec0c284852919085eb1681e12635083e1a582df29d218b2106c5bb00b627aa105cf03246e1ddca5c84be840b3c0caf782e283fb270499a8c06833b1a5401641758b7e1c24165870720b1055e1618223102a08f420f8446826f0d2495540bf874251842ac4027848a033c14a823b1aee1df42ac4019804e006405f845701ae024623e80ce804f0064025935106e2181200cc02700320fd41a68156804f00641fa820506e207f200cc0bf08b6012c12382410032009c04882dd026e0fd40ba413790e60d340ce4019803202fc1cb83f508ae012c16e82c3026e1eb42b483a50ad6347c2644137826e07561a6834b0287075407c4137817e012c16e82950482116c0678137061615643be88731d2104de1a88136803302fc28f83110482091c1e6845b00960d2c1618345019e03cc00c826b028600ec873917b0f7a17a20bac20505b602fc1cb82410862116c2b2804b003e009c048808f011a02cc6ae80fb01f204142d482dd0416033c0ae83770ed20ba40ba8d4b041a048c06893a51322160a106d13d238a46a456891b08417024400f828b08961df40c34205817e0e5c2b2804b02fa064405f80f908b6081404880b3022607540d588d0840b0d2c276417d82fa35749df83a5077e0adcabd41fd848e055e0c88323019e06441fd82d309b6012c12281fd0eea15641a8819107f6136c169815703fb09140fe836107f60e5c26180cf277e046408480f9278e04120fec0cf0d0e24846988cce8323033c9df819104920fec5c7823504fe012c2b2860f03fa0bc40fcc50f00471b44011414386b2050c0fc41fd8a3e0d440fc41918c66064406793bf0a3e07e609b81efa58e0462012c0250059064606793bf07f6012c2b280bf09b622740968249171e333c1cb8873278608d409480230d6a00bc0038507022207940c880f883db16c40d580f883d31a7c25540258cc600920f3c0970cc602ba0e1c169014a070a0f1c12301a1070e5538663011105c60b881c28037006c01641c9839204620efc3192505070e0e181d7893a05b2012c0250059075607d85a902090016002847e83a3001421540d5800a03520e6c0050b45071e00281c6839300141ee4125800a049204ec005013907160028630837f00142f841ab800a170a0d4c0050969067e00285ac805b0014016419d800a16820c5c0050e1d06260028cbc830300142cc4179800a165a0bac0050b1d05a6002858c82cb00142bb415d800a15ca0abc00506e5053e002853c82830014292413f800a308a09ec00509ed04de00284f4825b001426c4129800a08ca093c00509ad048e00284bc823b001424f4119800a123a08ac005082104460028408821b00141f54109800a0f4a082c00506dd040e002836c81f700141b140f9800a0b5207ac00512c503ce00282b881db001474b40eb800a0a12074c005269103860028bfc81bf001414840d7800a0a32069c00504e90346002825e819f001410b40cb800a083a064c0050409031e0028b3e818b001456740b9800a30b2056c005156502ae0028c4e813f00145dd409b800a04da04bc00501c1022e0028b4a811300145514087800a2efa042c005018d020e00280c48103001405c407f800a2e4a03cc005165d01de0028b1e80db001456f4069800a2dea032c005170901660028b8280af00145934053800a319201fc00519d500f60028cd2807300146024033800a30ba015c0051781009654d818c8047093c32d81fa8033087417e40178b3e3a3200ac7031629004e35396368023588c1ef8b2b02b63eb2007c0c3024233a42858fb0800b0a4c00240098506248c17d93ee800b0194008803900260ffc1e68015096200941228009000a003c00b89db0d1a0b441144017ac0a329c00f9488801f008c14783ff2a7215841258307075210049b691ad117e52d412180330bda125cb02865908b6276c6c2878f0a9e0dac0b98853109e22644109359063232fc99d8bee800b002401280650072004c1ff840100460a3c007804b000a0e8410383d105e20b2418c8cba801f002403280131f5a1ff44ed4005851e019401c801307fe008c01280090802012c06980b30b4e4db42b2940708b610c40db818f048a0c1c258801106ae0ea400283cd002a003c3468ce903620da4036821d0eee214c42b884f194e0f2c4b388991102208416989db0c2e17ec2a783b90c7605cc58b852126b211cc33a88c30d7a0dfc3514009804a004c8d680090a3207640e880170032034c9b68065002a35dc1228013007200141e68fad0f7606ec8e685c702c2046200cc0650072008c00b8013235a002428c81e103a207642008005002a4db414785610b0e00cc00c81e90b723fb401581610636062a015cd0b067500661478561002e004c8d680090a3207840e881d900ca00e41ff83bd080200549b6801904b6013c7b681be8033063c0328009004a12c40088081002646b428c81d926da0a3c2b085870496) (q (ReplayFast.packedGroup 6 0xc45be80228063006c0008b7d019e09dc00182c71c2a006c00094fb08b9008e1a986d90045007600e801b080100761208245003a09dc0e883432861007612280030482000400e8c132c9a05fc2d281cc803b091400d80030482000416f801d006216fc0e08a770122519a018c2410006091400e812d02820b7c00d958d000227a40e095db2bb20e0c1e08161012a20ac8cb401d80060b1c00d824105160d344e28a7702e1006e1228003095e012c14a80030c1e00645c482410002006c1a183750c16248c00e803104720c7419c832f058e48dc9ad89db016625bc1a685928063183c00c944313610076145801b8096000c1208001019e0504094813d11ee08d413b935100960a54307801907fa07e434281b10166096a00ac47d06b1000e12282410002000c0678141025204f4096823504ee00740db81bd19d20b8c08d8deb0ee2005400c803105c6196c30a9481120e006a018c0bb016600ba00ac03109ba0052018c04b005e02cc05b884b04c6103a00ec633003a00641208245000604f4067800108fa00c408888490322035a018c00108fa09dc2df81e52bb213bc07c401d8006033c13b8241048a04f4000801d099a11f420080d6803b0f44171801509ba153c0258205247a10e200ac72506ca576c2df81e52a660e0c0b0801480070914120828b01120ddc1ba82e30006076c0f08067011a00c400e8681069613b430a842e803b0d2c120824501120b8c145837706ea000c0ed803105f210cc11c808d0002030c276834d0c2a00742db845c80630d0c97a834b07a21ac2001c241048a0224171837506ee0d0c145800303d60bdc97a8a0c80070904122808905c60ddc145800103b2023c0d382b309da18b4018800327de185417c842f08661a0407c81ab01a2037c2244031834e030c04784ed00021172001c33d052900061208003008e115c01889250002010ca678ffe8087000c0238457000201acac6800308ae2494af189250006115c22c912908621a540218b1b04c6052477f8d5b28ea20cc0a985a900e5010e22b80bd1db500060358003008e115cac6845908622494000804309d644ec1f18e9910ce203c58d8ee50d2a02f60af805680870004001804708ae00c40218459086224941fb88d109461a542cd8942800300c44928001033a128a000c003008e115cac6806b033a000c22b8431287626340188043072a219c3f28ee702be0004700406b8006011c22b82450062010c22c8431124a00ec2df95d92136466c275838f10be1edca99806b1b5241dc57586490ab654141c68d490c32186c3c8874f0b8a22ea035c925048a00c4001804708ae010c8cd85bf08b2426caec84eb08620e3cac69344808f249401880e9060e134c4c48056806303040018419017a00c40d1806b0a0900c600180c10832011c0188375017a11c420a8343069a3424017804f250102f649280c1000610640238f1301d211a423b894724f223a43d988c30c520b7c39b4031924a03040018419008e03a418380cf025223dc2828031040e11c2018c003018210644928047025203a406785051e2649e41f893bf0282105c20a8431042a00c4027875f0af656341c8886710c6217c40788d90f6e15ec78994fb0b6e1cdc30a87490eba1d84382840b0966428448640478112011c05e80cf048a04a401781ad11ee11c2060c0d701820b7c49280dd019e0914200934d11ee0fec28583af01da024c0d040ed827a0d6407440dd81820b7c001808908ce249404481bb0e6e000c1a685b70246106c06896450609030616f8003124a115422b822f03aa249407483070e6e08bc0678129027a23dc789870501a2005c1d786710285000e120892501ba030c001824501810376120824501ba0d2c09640dd81ba33a41a5813d05e60aec092815881bb09041228003124a030605b82df09a501c626980b6800709040014029812601240604003848a000c04980c1008e030c15d814d036200a40a0813d025a37ac3b8834505c6377c0388d450a1900a600180118696030a001c9250e6e03a40148f130e0a004493c82c50006251c1be805d0c3a18a4069c5d71186232c3e780d30bc620ea069cf7b27ea3df2001c92501d21cdc789870501a62494074802901ba04a409e80cf046a03b41628011060e23dc39b8f130e0a1c9431c93a113222e9c0ad82110ce2189c001857b0c2a081c13681a5044903b600887371e261c1418385ff0f4a1c945d3815b000615ec13681af04490376492834d0e6e03a4789870503122494014828b01d20c1c1bb820e8053249478980e9060e49e48e684d301ba00a40ad8fad0e4a02548eb40e9848a3b1a06ed1cd124a39d439b80110af616bc41b40cb821a105406b40c5829a0fec1d280d6816f025419d40898696044a03bc0ed0a9901b624e806080cb12740324057816e015c065808900c20294016809506761e5408481bf00da037403b80ed01d23f540b78343018903b620a83b52c3e11e425b92b9052d037601680b700ae032c0448061037e01b43ca80a51b564fac0c582e101d901b603080b700ae032c0448109014a025419d80cf00da4c7c9c480768197032c1a580cf00da4b1c08481bf01d203b43449522819702dc02b859b005902de05b8351011102de04a833b037e061403b8061014a2b641a6806c812b1254030c213020205a405b821d0432) (ReplayFast.packedGroup 6 0x157c1e6826b0002002c7ec8dfb04ce419a005c0cf04d6006c1e680a10abe00c4ac6851f0b9638140058e11019e006c1e6800104ce41c434a89432726026a018c001060e09240678025060e000411180170586007429340298d2a39e2012c223048e0004161801d004a00b402b817900520c249e380388053014c04586c51b610096331849d0b9d0086010827b0d061a241238001044624d4181948f06b1008601280210446006c123827b000e0b6c2df89350d361a243b18d8f0e920f3411083931eb607b4434402184f60a043be87830036000474887c1030e0d4c00f802102aa0cd4111893509821ae2012c27b05021df4123801b000200943098051126a523ca6d80291d22061c243815507ea0e22014c0250c2624d4a47800104f6091c34183030d120d62012c689000e119c081401f8002007a003c049004a030c188801b002a00641fd803113a20a2c0034025805211f414581bd0052009400a82470092006400d800107f6117415d82eb05e601140738d53174e4a0c2ff404b8036072404e811080530cb40008029008f53c41a292aa80530cb41a88109020a03e414593c702310096012804708b200a2023c015004a11f42c4851f0516064c08c4025802a006412380250f061dd434486870d06011caad824726620b6c09d807508ba024c28d832c808f05fc3904025802a006412382db009200042ac8351004a2afc5a6802d0cc612740c64025848e000416d8015003253c416e8b4d0049011600082bb05d60bcca3089268063000405f40158036100412382db002a0e0c01d85bf02c202dc03080570aca116c23e87bd09c2123200ac01b08020b74123828b0002184c2b282c3003a1c9400a401b8002000c00d828b0dfa00240188247008a0e0c02386130586007429a404780120f8400d40318012006c0188047088647aa023c0310036011c1f794a4808f0fb400d40318012006c01883e0808b15140c0404381ea0d4433181fc8063159423e80d680470b4416d8b8e803f0b4c624401d902a08f4071844680370a2c0b881c700360434000801d069203cc06b401d8142000c37e81ff258a215c458801d08c6550c00f816d01960f3c0e2401f82da000c24e88ff0395007600185890b62550c47f85748037043406b81c702e20004a78847d263e04dc0eb81b915b2036a004cdef000700747288009003e000c16d82dd048e006c39280cf0092000444b8559037a008c2258b6b18ce152c06a849b063d008e08795cd120d000e011801f000203cc1a383450005008e06f8008803f007c16d8022803f007c7288022803f007c011c371001d007e16e837506e2006c3d5800913221cb439088a70dd2007c17194c319c22a1a00fc28b00360dc43d587210dd61cb40048223060219b400d834b06860d341b8872d1322225c3d58009003e0e8412b8d610cb612842108728803b000412483230037002424c849b0109004e0008f13001a1c4a007c001049100260d48009048e26cc0b8400d819e09ac30f822c801306a40008bb880070434728928080030904021800d0dfa003c00180e9003a0d341bb83710012000478987050e6e006c022827f0025006e001800f01d2003478987050e6e00c400d85c7001210c42bd962303e6008a022c60f0aa641546dc83f5073205f40b24043801a003c00180e91f5a1c2c7894031801a1bf4007800301d200741a680312a5a1cdc3828f128063000c004800108c100360188003001e006c2e380e9003a0dd41b88367001210c4000927909a6473418b8839107e20f490387e30f9e202c021840700f601f44a3800d00aa18bc099839f014a082c2aa89fd043e3c4a021c3cd001e000c1ef8b2b264e140c7d640318086000c007801b0b8e03a400e836700620c5c41f883d0fc6202c8e5813502162ce483f4023801e000c78982c70036171c00e834b001210c400084650af6244ca1d885d004641fc44486a52b221554a7d40438006003c789801b0b8e03a400e834b069a0d9c0048431000200c418b8839107e20f490387cf101657d483f84d5045e16dc2aa927913fa0fc42f1807c806300741b8801b001e000c2694023808a41d200ec00f048a090400d800309a6033c13e81410002482c084401b8036003c00e81bb004648d42db40238036003c00182db01d204f416880170221007600480030002118a00dc01b05ca0d9c00182db001e0b7c39b80e9058a0b44004843100020a2c78992790e0a0c4c41f883d10ca232427d86290af6251c02789c5072e15ba00dc00305b6003c16f873701d20b141458f1324f2510c38285fb128e0f7ca5b837d0c3a0174069401180da015a004c009001f09dc06783430c150026000810304820914004800308fa01c40678377288604341da806f016e0fe4007854d05be225a007c47d2416078416c86e70a99002600180010012040c2b88fa508f611e41df8245048203943c1807107f6013c5e4400984ee0a1c6db81dd019e05740758377001238a2001c00f0022003c1458003003600045be82c708ba0e8400e829b10fa08fc2ed85e70189007600194fb003600742ed85e70c5e031200ec003001e0d0c163860b06e20074319801b048200042a6854b0a124d343a08230801f033c13e801d003609040008023018633a400789d10369003e0078481102d008e00d80cf046a09dc0a080030002))) (q (ReplayFast.packedGroup 6 0x54a00fc01f28fe0b44169821b239a2ce440588d9003e0094133800d1d723a7c753944d1d65007e01282d305a2086c8e68b39100a47bc1228321019e0084133826b079a007ca5691eb0792512200fc5bb1f3a3e8c70e8f60802b002c0104013a20e16ec7ab400d857a086c00740038002000c124818f005e004c001801500160f34052800106e2033c1358977003e0b448e6832300623acc8f58f9d007a003200ac00f06e2030c00584010732009a001c02f0016063c1ff824700060ed401180150096033a001c02f031e008c0058247002a0b6c1858003019e00441a1840f049a04fa011c02f00160294123801105b62f32009c34d019e007c017800b014a004c123801505b6002c39283cd179a00e40194013869a007c3a4802f00160f340528035007625dc00980010492033c01182bd008a51247c691eb0c5652946ed94ac808b473400080451d423acc02692b11d4501164bb80cf04d6000401e800d1f3a3d847bc8f9f007f137c2ca403d95f22ce440291ef0b763e743818fa2807700d41a6801f005e002c1e680a5000209244bb803b007a004e93c87371f5a3c4c3818012807b0d34067827b04f20c1c3b0875d0b1200bc00580a503e2063c1a383190646081c01e8b2d07fe2d240b5819b0fe221441b48118807b02644f28b4907fd00ee00082490ec2033c0c794f1068e0c6419182072a360ed44f28b2c806b007c017800b031e030c01a87750efa3cc42004035805e002c0c780c3069a033c00086fb0ab100c61ff89db076a053c084402f805e0d34010402f893605c2015c02f005900a61c181610075000e0678343000600d40304003805200c401e83250dfa00ac36a800300161c9201ec031007a00c437e8002807b0c9400b82e100522ef4296834b02e6013c5984029807a198c01483250dfa000c170800b0e4a027c35d852d11420d2c03c403d8412127403f4031819e0d340148031093a00aa01ac49d015900c601481f7069a033a014c0290cc60202014c0cf069600a424e80788053033c1a18029093a02b403f854309f900a624e8086804b002c7f840218036033a005c00100160924191802080170014067826b000e091c01a801f0062009401d800b00020f347e58f951f9a17f40144031848e005c010c005004200c40244035800a033c003803d000a033c2c4851f068a01140f74033800200ec7e68fcb1f2a180c067826b001a083401a82ca800b0d0c0238004805f031c02c80970e625602002c02f0696147c2a680a9078a000414583250492086c00280510b3a013c0158083007e015c019835d019a02940a386be80a30194057404f8f3e1674968849d002222b4100812f28510016192828b078a4e74456881b0fe222ac41088af113222d42cd87ab0cc6199c32f8057009e4a2c35d86c10e42229c36e80e1000a079c063806900f20b3c126850102960334137817704d2028c2914005a82604bc9708004809f198c39880c70b160322023c59f008d012e1ba828b00020e841e8834328620c4419687690586088c2a88158808f1534017c34b008e03ec0258097000200bc24a816680970d2c02380fb0002124c0b3802f876a35742898bdb04a60fec1cb839903f6139425d802e808f011c0084049893a015a023c51f0a8e07d4145800106424a0c0248343008d01260fa854709e6147c0b780490f364b6cb25802d02e6017c03a849d0306058c0a280d900ee065a024c04b025e1674024404b805a12740bd404982de1ccc3f787f1108222b42e487670f3e4d3c0434047809204bc02380b9093a080a024c1390059011e2ce88ff115e1fa4186811c80430084030403d8696011c067801b06a2118c01e82db05ba091c11180cf000216d40ab83452556049c144948f06b200040f1852a808f0d2c067804702050116000938a8063008424e8030807b4efc1fa8466806300c401080cf00361534ad2848b015500c601080cf0062153201cc3070096033a018c51f005a4f1c972801b0916569407d835100790086067801b0a3e008404d80390a9a00c4ad293c725ca03ec1a88082807300b49e383bb01050086067801b004200e402293c70092153402795a50739013e067801b2b4a0d4407d4049819e006c1dd80cf007201149e38021015e0e74023c47d019e00040234045804201141a88194808b00e4067851f258e124c07c819905dd00e601c854d0b3e198c0314039804203bc067801b0002151c058815103be03f44e9835100c500863cf80cf0036147c010815125a222ac44f859d0232045423e95a5263e100c05a83da8043063c067801b0a3e4b94010800b09262b642448323110a00c40e9811f263e045a018d5a501f100860c7931700162144244881b032e033c00094f1049617cc5c7400b8042002c05280608043002c05280310a3e008404d8151025e0952010c0a5019e47dc0c983a301f24c7c098400b819e002c01080310142006c28f8039012e03bc07d81950326124c2c4819f08be059a01cc0310016091c07b803a8017002c05380a502ce00e407d80cf00360004344847d2b4a4efc1db8417049215341fa8e5505fd00e600580a7014a059c05080cf003603ec9df83f52501002e067801b00160fd49df80310a3e03ec07c80cf277e47dc08c400b889a02842af800b294a00e4000826702563b4a01cc2671db5002e05080cf0036) (q (ReplayFast.packedGroup 4 0x3fc33180848013001c365834b01521aec0f3812f0019000e0048007069a000a007c1071eaa3bd40788f568007001c24e800306960d0c01580508013001c00180050d96005c1a580a90d760044032849d29fa0d0c0634005800e00140044007800e0082006c00d1c05002e00690c6800f002c00980071d1a003c12080cf06a2088c161801d00320a9c0018a928033004c74680310705001e005800f05b6004c16e8725019e09041618223003a001c00d80110086006200dc2dd05b60f3400d8111038600ca00dcbcd0a4e006601485be801f004c0074015801a5942009c321002a0c840068247019e0914135801320de431c4e68ee28027033c009801a801b086c007800d06420094200802080270c8c018400d848a0c8400682d105a6007c00c84cd0242033c218826b0026008c7678f191eba07a47ac402380463be43848f5700821a541f694768047008c01383ed1c39009e0068f1503d23d4a011c00d1d823af47658ecd0d3e187c34a870309be21d2009c0371672203440587cf11b2004c011910d23861c2402d83ef0e79008e01b8023004e139c1f78594804f00348a581e9237d008e006902920b2245c82e4013806e2ce4303880523de16ec01b80230e12004c88583f3007d008e40291ef0b76009c47680232205009e80b80238eaa) (ReplayFast.packedGroup 2 0xe0c84000834d000d00060018001002214dc0168663031900060018061000e001400180090706002c000834b03cd002e003800b0e0a0d2c1a181e7002a020c45080c8800300041c182dd05860b6c0ba815f025e003a004c0110012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38034 : (runProg 6 (evenMask 217) (s38034,get4 s38034 0) p38034).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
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
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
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
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 18] [30] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6197 := (m.poolC false [17, 34] [30] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h40 h48 h54 h68 h76 h84 h86 h88 h90 h94 h104 h106 h112 h116 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s38034 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,Z7044,(R u1 Z3 1)⟩,⟨(R u48 (R u15 Z768 15) 48),(R Z4748 u76 76),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z5646,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2545 49),Z6328,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z194,Z3686,Z7197,Z194⟩,⟨(R u88 Z1165 88),(R Z4888 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2029,(R Z5768 u106 106),Z2029,Z2029⟩,⟨(R u127 Z2846 127),Z6660,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3878,Z7387,(R (R Z401 u68 68) u104 104)⟩,⟨Z1390,(R Z5028 u76 76),Z1390,Z1390⟩,⟨(R Z2214 u47 47),(R Z5954 u68 68),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3082,(R Z6784 u68 68),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z648 79),Z4490,Z7736,(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5186,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2343,Z6124,Z2343,Z2343⟩,⟨(R u127 Z3256 127),Z6907,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3536,Z7077,(R u65 Z25 65)⟩,⟨(R u90 (R u84 Z904 84) 90),Z4808,(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z1911,(R Z5680 u106 106),Z1911,Z1911⟩,⟨(R u49 Z2607 49),(R Z6438 u116 116),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z247,Z3735,Z7248,Z247⟩,⟨Z1254,(R Z4916 u76 76),Z1254,Z1254⟩,⟨Z2083,Z5793,Z2083,Z2083⟩,⟨(R u49 Z2929 49),(R Z6714 u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z450 65),Z4012,(R Z7431 u116 116),(R u65 Z450 65)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R Z5049 u76 76),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u48 Z2243 48),(R Z5994 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3119 u116 116),(R Z6821 u68 68),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z702,Z4550,(R Z7773 u116 116),Z702⟩,⟨(R Z1760 u106 106),Z5464,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u48 Z2363 48),Z6174,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 Z3273 63),(R Z6929 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,Z7132,(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z997 84) 88),Z4849,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u54 Z1934 54),Z5717,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R Z2673 u20 20),Z6534,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R Z296 u86 86),Z3774,(R Z7280 u116 116),(R Z296 u86 86)⟩,⟨(R u90 Z1318 90),(R (R Z4984 u76 76) u106 106),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2131 u106 106),(R Z5818 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2971,(R Z6735 u68 68),Z2971,Z2971⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4096 u76 76) u106 106),Z7569,(R u15 Z513 15)⟩,⟨Z1499,Z5138,Z1499,Z1499⟩,⟨(R u48 Z2260 48),Z6036,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u127 Z3164 127),(R (R Z6853 u68 68) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4614,Z7845,(R u15 Z726 15)⟩,⟨Z1809,Z5507,Z1809,Z1809⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6214,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3326,Z6973,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3635,(R Z7171 u116 116),(R u1 Z103 1)⟩,⟨(R u22 Z1082 22),Z4868,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5746,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u54 (R u22 Z2766 22) 54),Z6580,(R u54 (R u22 Z2766 22) 54),(R u54 (R u22 Z2766 22) 54)⟩⟩,⟨⟨(R u79 Z335 79),Z3843,Z7333,(R u79 Z335 79)⟩,⟨(R u90 Z1334 90),(R Z5010 u76 76),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2149,(R Z5846 u106 106),Z2149,Z2149⟩,⟨(R u63 Z3024 63),(R Z6758 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z580,Z4182,Z7655,Z580⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5158 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2312,Z6080,Z2312,Z2312⟩,⟨(R u94 Z3219 94),Z6885,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4670 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1829 40),Z5615,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2528 113),Z6260,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3417,(R Z7006 u116 116),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3491,Z7049,(R u1 Z7 1)⟩,⟨Z811,Z4758,Z811,Z811⟩,⟨Z1887,Z5653,Z1887,Z1887⟩,⟨(R u49 Z2549 49),Z6336,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3697,Z7217,(R u1 Z207 1)⟩,⟨Z1181,Z4897,Z1181,Z1181⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z5773 u106 106),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u127 Z2852 127),Z6672,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3882,(R Z7392 u116 116),(R u1 Z414 1)⟩,⟨Z1400,(R Z5033 u76 76),Z1400,Z1400⟩,⟨Z2223,(R Z5962 u68 68),Z2223,Z2223⟩,⟨Z3089,(R (R Z6790 u68 68) u116 116),Z3089,Z3089⟩⟩,⟨⟨(R u79 Z659 79),Z4510,(R Z7745 u116 116),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5432,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2348,Z6140,Z2348,Z2348⟩,⟨(R u127 Z3260 127),Z6912,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3553,(R Z7104 u116 116),(R u65 Z29 65)⟩,⟨Z934,Z4827,Z934,Z934⟩,⟨Z1919,(R Z5690 u106 106),Z1919,Z1919⟩,⟨(R u113 Z2633 113),Z6454,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u22 Z264 22),Z3756,(R Z7254 u116 116),(R u22 Z264 22)⟩,⟨(R Z1260 u26 26),(R Z4953 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2095,(R Z5799 u106 106),Z2095,Z2095⟩,⟨(R u113 Z2943 113),(R Z6719 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z460,Z4026,Z7449,Z460⟩,⟨Z1464,(R Z5056 u76 76),Z1464,Z1464⟩,⟨(R u48 Z2247 48),(R Z6006 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3123 u116 116),(R (R Z6826 u68 68) u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z706,(R Z4564 u106 106),Z7793,Z706⟩,⟨Z1765,(R Z5474 u106 106),Z1765,Z1765⟩,⟨Z2367,Z6185,Z2367,Z2367⟩,⟨(R u127 Z3295 127),Z6936,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3595,Z7141,(R u65 Z67 65)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z4853,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R u54 (R u40 Z1938 40) 54),Z5724,(R u54 (R u40 Z1938 40) 54),(R u54 (R u40 Z1938 40) 54)⟩,⟨(R u54 (R u49 Z2707 49) 54),Z6546,(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩⟩,⟨⟨Z300,Z3797,Z7286,Z300⟩,⟨(R u90 Z1322 90),(R Z4991 u76 76),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2137,Z5823,Z2137,Z2137⟩,⟨(R Z2989 u26 26),(R Z6742 u68 68),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4114 u76 76),(R Z7609 u116 116),(R u15 Z524 15)⟩,⟨(R u94 Z1536 94),Z5143,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R (R Z2289 u106 106) u112 112),Z6044,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3177,(R (R Z6860 u68 68) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z732 15),Z4630,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1815,Z5596,Z1815,Z1815⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6222 u116 116),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3352,Z6978,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3642,Z7179,(R u65 Z127 65)⟩,⟨(R (R (R u22 Z1097 22) u24 24) u30 30),Z4873,(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,⟨Z1977,Z5753,Z1977,Z1977⟩,⟨(R u54 (R u22 Z2773 22) 54),(R Z6590 u116 116),(R u54 (R u22 Z2773 22) 54),(R u54 (R u22 Z2773 22) 54)⟩⟩,⟨⟨(R u79 Z344 79),Z3849,(R Z7340 u116 116),(R u79 Z344 79)⟩,⟨Z1344,(R (R Z5014 u76 76) u106 106),Z1344,Z1344⟩,⟨Z2153,Z5854,Z2153,Z2153⟩,⟨(R u127 Z3045 127),(R Z6763 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z590,Z4358,Z7662,Z590⟩,⟨(R (R Z1627 u24 24) u30 30),Z5163,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R Z2318 u47 47),(R Z6090 u116 116),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3234 63),Z6891,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4706,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1833,Z5622,Z1833,Z1833⟩,⟨(R u113 Z2532 113),Z6276,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3434,(R Z7024 u116 116),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3498,Z7058,(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4763,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1894,Z5661,Z1894,Z1894⟩,⟨(R u113 Z2576 113),Z6410,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3706,Z7226,(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z4906 u76 76),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u40 Z2043 40),Z5780,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u54 (R u40 Z2862 40) 54),(R Z6680 u116 116),(R u54 (R u40 Z2862 40) 54),(R u54 (R u40 Z2862 40) 54)⟩⟩,⟨⟨(R u1 Z426 1),Z3895,Z7417,(R u1 Z426 1)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z5037 u76 76) u106 106),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2230,(R Z5968 u68 68),Z2230,Z2230⟩,⟨Z3100,(R Z6810 u68 68),Z3100,Z3100⟩⟩,⟨⟨Z680,Z4522,Z7758,Z680⟩,⟨Z1735,(R Z5447 u106 106),Z1735,Z1735⟩,⟨(R u48 Z2352 48),Z6152,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 Z3265 63),Z6917,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z35,Z3561,Z7110,Z35⟩,⟨(R u84 Z948 84),Z4835,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1924,Z5708,Z1924,Z1924⟩,⟨(R Z2645 u116 116),Z6472,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z277,Z3762,Z7261,Z277⟩,⟨(R u90 Z1268 90),(R (R Z4959 u76 76) u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2105,Z5805,Z2105,Z2105⟩,⟨(R u113 Z2953 113),(R Z6725 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z474,Z4046,(R Z7465 u116 116),Z474⟩,⟨(R Z1471 u30 30),Z5101,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2252,(R Z6016 u68 68),Z2252,Z2252⟩,⟨(R u63 Z3128 63),(R Z6842 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u94 Z711 94),Z4580,Z7814,(R u94 Z711 94)⟩,⟨Z1788,(R Z5488 u106 106),Z1788,Z1788⟩,⟨Z2394,Z6196,Z2394,Z2394⟩,⟨Z3317,(R Z6943 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3615,Z7159,(R u65 Z71 65)⟩,⟨(R u22 Z1027 22),Z4858,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1942,Z5730,Z1942,Z1942⟩,⟨(R u113 Z2738 113),Z6556,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3811,Z7294,(R u15 Z314 15)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5000 u76 76),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2141,Z5835,Z2141,Z2141⟩,⟨(R u90 Z2998 90),(R Z6747 u68 68),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z551 79),Z4146,Z7644,(R u79 Z551 79)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5148,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6056,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u54 Z3188 54),(R Z6873 u68 68),(R u54 Z3188 54),(R u54 Z3188 54)⟩⟩,⟨⟨(R u79 Z743 79),Z4646,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1821,(R Z5601 u106 106),Z1821,Z1821⟩,⟨(R u49 Z2515 49),Z6234,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3359,Z6993,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3649,(R Z7185 u116 116),(R Z139 u68 68)⟩,⟨(R Z1151 u24 24),Z4877,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1989,Z5759,Z1989,Z1989⟩,⟨(R u63 Z2820 63),Z6610,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z354,Z3861,Z7358,Z354⟩,⟨Z1363,(R Z5019 u76 76),Z1363,Z1363⟩,⟨Z2158,Z5868,Z2158,Z2158⟩,⟨(R u127 Z3056 127),(R Z6769 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4460,Z7673,(R u15 Z622 15)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5169,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2328,Z6102,Z2328,Z2328⟩,⟨(R u127 Z3248 127),Z6896,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4738 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z1837 40),Z5629,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2536 113),Z6292,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3452,Z7030,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R Z7065 u116 116),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4802,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1901,Z5669,Z1901,Z1901⟩,⟨(R u49 Z2595 49),Z6428,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3719,Z7233,(R u65 Z237 65)⟩,⟨Z1235,(R Z4911 u76 76),Z1235,Z1235⟩,⟨(R u48 (R u40 Z2047 40) 48),Z5787,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),Z6700,(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z441 65),Z3998,Z7425,(R u65 Z441 65)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5044 u76 76),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2238,(R Z5982 u68 68),Z2238,Z2238⟩,⟨Z3110,(R (R Z6815 u68 68) u116 116),Z3110,Z3110⟩⟩,⟨⟨(R Z694 u30 30),Z4534,(R Z7763 u116 116),(R Z694 u30 30)⟩,⟨Z1751,(R Z5457 u106 106),Z1751,Z1751⟩,⟨(R u48 Z2359 48),Z6166,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 Z3269 63),Z6923,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3581,(R Z7115 u116 116),(R u1 Z39 1)⟩,⟨(R u84 Z952 84),(R Z4842 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u54 Z1930 54),Z5712,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R Z2669 u20 20),(R Z6482 u116 116),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨Z288,Z3767,Z7268,Z288⟩,⟨Z1280,(R Z4980 u76 76),Z1280,Z1280⟩,⟨Z2122,Z5814,Z2122,Z2122⟩,⟨Z2961,(R Z6730 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u90 Z491 90),(R Z4082 u76 76),Z7482,(R u90 Z491 90)⟩,⟨(R u94 Z1481 94),Z5125,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2256,(R Z6028 u68 68),Z2256,Z2256⟩,⟨(R u127 Z3152 127),(R Z6847 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z715,(R Z4593 u106 106),(R Z7837 u116 116),Z715⟩,⟨Z1798,(R Z5493 u106 106),Z1798,Z1798⟩,⟨(R Z2398 u112 112),Z6202,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3321,Z6966,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3619,(R Z7164 u116 116),(R u1 Z90 1)⟩,⟨(R Z1071 u86 86),Z4863,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1959,(R Z5736 u106 106),Z1959,Z1959⟩,⟨(R u113 Z2745 113),Z6568,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3820,(R Z7304 u116 116),(R u15 Z320 15)⟩,⟨(R u90 Z1330 90),(R (R Z5005 u76 76) u106 106),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2145,(R Z5841 u106 106),Z2145,Z2145⟩,⟨(R u90 Z3009 90),(R Z6752 u68 68),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4162 u106 106),(R Z7649 u116 116),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5154,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2301,Z6066,Z2301,Z2301⟩,⟨Z3209,(R (R Z6878 u68 68) u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z747 79),(R Z4662 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z1825 40),Z5609,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2524 49),Z6248,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3395,(R Z6998 u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3665,Z7192,(R Z164 u20 20)⟩,⟨(R u88 Z1158 88),Z4882,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2024 u104 104),Z5763,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2834 127),(R Z6620 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u40 Z371 40),Z3868,Z7366,(R u40 Z371 40)⟩,⟨Z1382,(R Z5023 u76 76),Z1382,Z1382⟩,⟨Z2204,Z5918,Z2204,Z2204⟩,⟨(R u127 Z3063 127),(R Z6778 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4475,(R Z7679 u116 116),(R u15 Z634 15)⟩,⟨(R u88 Z1649 88),(R Z5177 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2338,Z6110,Z2338,Z2338⟩,⟨(R u127 Z3252 127),Z6901,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4743 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5636 u106 106),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2541,Z6312,Z2541,Z2541⟩,⟨Z3460,Z7038,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3467,Z7045,(R u1 Z4 1)⟩,⟨(R u79 Z786 79),(R Z4749 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1871,Z5650,Z1871,Z1871⟩,⟨(R u54 (R u49 Z2546 49) 54),Z6330,(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩⟩,⟨⟨(R u1 Z200 1),Z3690,Z7198,(R u1 Z200 1)⟩,⟨Z1167,Z4889,Z1167,Z1167⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z5769 u106 106),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u127 Z2847 127),(R Z6662 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z406,Z3879,Z7388,Z406⟩,⟨Z1392,(R (R Z5029 u76 76) u106 106),Z1392,Z1392⟩,⟨Z2217,(R Z5956 u68 68),Z2217,Z2217⟩,⟨Z3085,(R Z6785 u68 68),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z656 79),Z4494,Z7737,(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5190,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2344,Z6130,Z2344,Z2344⟩,⟨(R u127 Z3257 127),Z6908,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3538,Z7078,(R u65 Z26 65)⟩,⟨(R u90 (R u84 Z905 84) 90),Z4810,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z1913,Z5684,Z1913,Z1913⟩,⟨(R u49 Z2609 49),(R Z6440 u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u22 Z259 22),Z3737,Z7251,(R u22 Z259 22)⟩,⟨(R Z1256 u26 26),(R Z4918 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2084,Z5794,Z2084,Z2084⟩,⟨(R u49 Z2930 49),(R Z6715 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4014,Z7433,(R u65 Z452 65)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5050 u76 76),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2244,(R Z5996 u68 68),Z2244,Z2244⟩,⟨Z3120,(R Z6823 u68 68),Z3120,Z3120⟩⟩,⟨⟨(R u94 Z703 94),Z4554,Z7783,(R u94 Z703 94)⟩,⟨Z1761,(R Z5466 u106 106),Z1761,Z1761⟩,⟨(R u48 Z2364 48),Z6176,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z6931,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,Z7133,(R u1 Z44 1)⟩,⟨(R u84 Z998 84),Z4850,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u40 Z1935 40),(R Z5718 u106 106),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2700,Z6536,Z2700,Z2700⟩⟩,⟨⟨(R Z297 u86 86),Z3793,Z7282,(R Z297 u86 86)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z4986 u76 76),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R Z2133 u106 106),(R Z5820 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2977,(R Z6736 u68 68),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z517 15),(R Z4098 u76 76),(R Z7575 u116 116),(R u15 Z517 15)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5139,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u48 Z2261 48),Z6038,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3165 127),(R Z6855 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4618,(R Z7847 u116 116),(R u15 Z727 15)⟩,⟨Z1812,Z5587,Z1812,Z1812⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6216,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3327,Z6974,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3637,Z7173,(R u1 Z104 1)⟩,⟨(R u54 (R u22 Z1083 22) 54),(R Z4869 u106 106),(R u54 (R u22 Z1083 22) 54),(R u54 (R u22 Z1083 22) 54)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5750,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u54 (R u22 Z2768 22) 54),Z6582,(R u54 (R u22 Z2768 22) 54),(R u54 (R u22 Z2768 22) 54)⟩⟩,⟨⟨(R u79 Z340 79),Z3845,Z7334,(R u79 Z340 79)⟩,⟨(R u90 Z1338 90),(R Z5011 u76 76),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2150,(R Z5850 u106 106),Z2150,Z2150⟩,⟨(R u63 Z3025 63),(R Z6759 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z581,Z4186,Z7656,Z581⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5159,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2313,Z6082,Z2313,Z2313⟩,⟨(R u94 Z3222 94),Z6886,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z752 79),Z4686,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z1830 40),Z5616,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2529 113),Z6264,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3418,Z7011,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3493,(R Z7050 u116 116),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4759,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1891,Z5654,Z1891,Z1891⟩,⟨(R u49 Z2550 49),(R Z6338 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3701,Z7218,(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4901,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u48 (R u40 Z2039 40) 48),Z5776,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨Z2855,Z6674,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z415 1),Z3883,Z7394,(R u1 Z415 1)⟩,⟨Z1401,(R Z5034 u76 76),Z1401,Z1401⟩,⟨Z2224,(R Z5964 u68 68),Z2224,Z2224⟩,⟨Z3091,(R Z6792 u68 68),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z660 79),Z4514,Z7754,(R u79 Z660 79)⟩,⟨Z1712,Z5433,Z1712,Z1712⟩,⟨(R u48 Z2349 48),Z6146,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3261 127),Z6913,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3555,Z7106,(R u65 Z30 65)⟩,⟨Z937,Z4828,Z937,Z937⟩,⟨Z1920,Z5700,Z1920,Z1920⟩,⟨(R u113 Z2634 113),Z6456,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3758,Z7256,(R u22 Z267 22)⟩,⟨(R u90 Z1262 90),(R Z4955 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2096,(R Z5800 u106 106),Z2096,Z2096⟩,⟨(R u113 Z2946 113),(R Z6721 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z463,Z4030,(R Z7450 u116 116),Z463⟩,⟨(R Z1468 u30 30),Z5092,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u48 Z2248 48),(R Z6008 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3124,(R Z6828 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u94 Z707 94),Z4568,(R Z7795 u116 116),(R u94 Z707 94)⟩,⟨Z1774,Z5478,Z1774,Z1774⟩,⟨Z2382,Z6186,Z2382,Z2382⟩,⟨(R u127 Z3297 127),Z6937,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3596,(R Z7142 u116 116),(R u65 Z68 65)⟩,⟨Z1023,Z4854,Z1023,Z1023⟩,⟨(R u40 Z1939 40),(R Z5725 u106 106),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u49 Z2712 49),Z6548,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3799,(R Z7287 u116 116),(R u15 Z305 15)⟩,⟨(R u90 Z1323 90),(R Z4992 u76 76),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2138,Z5825,Z2138,Z2138⟩,⟨(R Z2990 u26 26),(R Z6743 u68 68),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4116 u76 76),(R Z7624 u116 116),(R u15 Z525 15)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5145,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6050,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u54 Z3182 54),(R Z6869 u68 68),(R u54 Z3182 54),(R u54 Z3182 54)⟩⟩,⟨⟨(R u15 Z735 15),Z4637,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1817,Z5598,Z1817,Z1817⟩,⟨(R u49 Z2509 49),(R Z6224 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3353,(R Z6979 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3644,Z7180,(R u65 Z128 65)⟩,⟨Z1129,Z4874,Z1129,Z1129⟩,⟨(R u40 Z1978 40),(R Z5754 u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u54 Z2774 54),(R Z6592 u116 116),(R u54 Z2774 54),(R u54 Z2774 54)⟩⟩,⟨⟨(R u79 Z346 79),Z3854,Z7342,(R u79 Z346 79)⟩,⟨Z1345,(R Z5015 u76 76),Z1345,Z1345⟩,⟨Z2154,Z5861,Z2154,Z2154⟩,⟨(R u127 Z3049 127),(R Z6764 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z618,Z4366,Z7663,Z618⟩,⟨(R Z1629 u30 30),Z5164,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2319 u47 47),(R Z6092 u116 116),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3237 63),Z6892,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4721,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1834,Z5623,Z1834,Z1834⟩,⟨(R u113 Z2533 113),Z6280,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3437,Z7026,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,Z7059,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4765,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1896,Z5663,Z1896,Z1896⟩,⟨(R u113 Z2577 113),Z6412,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3710,Z7228,(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z4908 u76 76),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u48 (R u40 Z2044 40) 48),Z5781,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u40 Z2865 40),Z6686,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u65 Z434 65),Z3971,Z7418,(R u65 Z434 65)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5039 u76 76) u106 106),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2235,(R Z5970 u68 68),Z2235,Z2235⟩,⟨Z3101,(R Z6812 u68 68),Z3101,Z3101⟩⟩,⟨⟨Z686,Z4524,Z7759,Z686⟩,⟨Z1736,Z5451,Z1736,Z1736⟩,⟨Z2354,Z6156,Z2354,Z2354⟩,⟨(R u63 Z3266 63),Z6919,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,Z7112,(R u1 Z36 1)⟩,⟨(R u84 Z949 84),Z4836,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u40 Z1925 40),Z5709,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2655,Z6474,Z2655,Z2655⟩⟩,⟨⟨Z282,Z3763,(R Z7262 u116 116),Z282⟩,⟨Z1273,(R Z4963 u76 76),Z1273,Z1273⟩,⟨Z2107,Z5806,Z2107,Z2107⟩,⟨(R u113 Z2955 113),(R Z6726 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4050 u76 76),Z7475,(R Z480 u26 26)⟩,⟨(R u94 Z1478 94),Z5116,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u48 Z2253 48),(R (R Z6018 u68 68) u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u63 Z3138 63),(R Z6843 u68 68),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z712,Z4584,(R Z7816 u116 116),Z712⟩,⟨Z1789,(R Z5489 u106 106),Z1789,Z1789⟩,⟨(R (R Z2395 u106 106) u112 112),Z6197,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3318,Z6945,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3616,(R Z7160 u116 116),(R Z87 u68 68)⟩,⟨Z1065,Z4859,Z1065,Z1065⟩,⟨(R u54 Z1943 54),Z5731,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u113 Z2739 113),(R Z6558 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3813,Z7295,(R u15 Z315 15)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R Z5002 u76 76),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨Z2142,Z5836,Z2142,Z2142⟩,⟨Z3002,(R Z6748 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z555 79),Z4150,Z7646,(R u79 Z555 79)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5149,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6062,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3189,(R Z6874 u68 68),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z744 79),(R Z4652 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1822,Z5605,Z1822,Z1822⟩,⟨(R u49 Z2517 49),Z6242,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3375,Z6995,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z146,Z3651,Z7187,Z146⟩,⟨(R Z1153 u24 24),Z4878,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2003 u47 47),Z5760,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u63 Z2821 63),Z6612,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u40 Z360 40),Z3863,(R Z7359 u116 116),(R u40 Z360 40)⟩,⟨Z1364,(R Z5020 u76 76),Z1364,Z1364⟩,⟨Z2189,Z5872,Z2189,Z2189⟩,⟨(R u127 Z3057 127),(R Z6771 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4466,Z7674,(R u15 Z630 15)⟩,⟨(R u94 Z1645 94),(R Z5173 u106 106),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2329,Z6104,Z2329,Z2329⟩,⟨(R u127 Z3249 127),Z6897,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4740 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1838,Z5630,Z1838,Z1838⟩,⟨(R u113 Z2537 113),Z6298,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3455,(R Z7031 u116 116),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,Z7067,(R u65 Z22 65)⟩,⟨Z864,Z4804,Z864,Z864⟩,⟨Z1905,Z5670,Z1905,Z1905⟩,⟨(R u49 Z2596 49),Z6430,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3722,Z7234,(R u65 Z238 65)⟩,⟨Z1247,(R Z4912 u76 76),Z1247,Z1247⟩,⟨(R u48 (R u40 Z2048 40) 48),Z5788,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨Z2912,(R Z6706 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z446 65),Z4002,Z7426,(R u65 Z446 65)⟩,⟨(R u90 Z1424 90),(R Z5045 u76 76),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2240,(R Z5984 u68 68),Z2240,Z2240⟩,⟨Z3113,(R Z6817 u68 68),Z3113,Z3113⟩⟩,⟨⟨(R Z695 u30 30),Z4543,Z7765,(R Z695 u30 30)⟩,⟨Z1754,Z5461,Z1754,Z1754⟩,⟨(R u48 Z2360 48),Z6168,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z6926,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3582,Z7117,(R u1 Z40 1)⟩,⟨(R u84 Z953 84),Z4846,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1931,Z5714,Z1931,Z1931⟩,⟨(R Z2670 u20 20),(R Z6484 u116 116),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨Z291,Z3769,(R Z7269 u116 116),Z291⟩,⟨Z1287,(R Z4981 u76 76),Z1287,Z1287⟩,⟨Z2125,Z5815,Z2125,Z2125⟩,⟨Z2965,(R Z6731 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u90 Z502 90),(R Z4084 u76 76),(R Z7483 u116 116),(R u90 Z502 90)⟩,⟨(R u94 Z1482 94),Z5126,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2257,Z6030,Z2257,Z2257⟩,⟨(R u127 Z3153 127),(R Z6850 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4594 u106 106),Z7839,(R u94 Z716 94)⟩,⟨Z1799,Z5496,Z1799,Z1799⟩,⟨(R Z2399 u106 106),Z6204,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3323,(R Z6968 u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,Z7166,(R u1 Z91 1)⟩,⟨(R Z1072 u86 86),Z4865,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1968,(R Z5737 u106 106),Z1968,Z1968⟩,⟨(R Z2750 u118 118),Z6570,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z328 79),Z3823,Z7320,(R u79 Z328 79)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z5006 u76 76),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2146,(R Z5842 u106 106),Z2146,Z2146⟩,⟨(R Z3012 u106 106),(R Z6754 u68 68),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z567,Z4166,Z7651,Z567⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5155,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2302,Z6068,Z2302,Z2302⟩,⟨(R u94 Z3210 94),(R Z6880 u68 68),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4665 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1826,(R Z5610 u106 106),Z1826,Z1826⟩,⟨(R u113 Z2525 113),Z6254,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3397,Z7000,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3666,Z7193,(R Z165 u20 20)⟩,⟨(R u88 Z1159 88),(R Z4884 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2025 u104 104),Z5765,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2837 127),Z6628,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3873,Z7369,(R Z374 u24 24)⟩,⟨Z1387,(R Z5024 u76 76),Z1387,Z1387⟩,⟨(R Z2210 u47 47),Z5922,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3068,(R Z6780 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z645 79),Z4478,(R Z7682 u116 116),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5180,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2339,Z6112,Z2339,Z2339⟩,⟨(R u127 Z3253 127),Z6902,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R (R Z4744 u76 76) u106 106),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5637 u106 106),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u54 (R u49 Z2542 49) 54),Z6314,(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩,⟨Z3462,Z7040,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,Z7047,(R u1 Z5 1)⟩,⟨(R u79 Z792 79),(R Z4750 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1880,Z5651,Z1880,Z1880⟩,⟨(R u54 (R u49 Z2547 49) 54),Z6332,(R u54 (R u49 Z2547 49) 54),(R u54 (R u49 Z2547 49) 54)⟩⟩,⟨⟨(R u1 Z201 1),Z3691,(R Z7199 u116 116),(R u1 Z201 1)⟩,⟨Z1168,Z4891,Z1168,Z1168⟩,⟨(R u40 Z2034 40),(R Z5771 u106 106),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u127 Z2849 127),(R Z6664 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3880,(R Z7389 u116 116),(R u1 Z408 1)⟩,⟨Z1393,(R Z5030 u76 76),Z1393,Z1393⟩,⟨Z2218,(R Z5958 u68 68),Z2218,Z2218⟩,⟨Z3086,(R Z6788 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z657 79),Z4502,(R Z7738 u116 116),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5191,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2345,Z6132,Z2345,Z2345⟩,⟨(R u127 Z3258 127),Z6909,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3540,(R Z7079 u116 116),(R u65 Z27 65)⟩,⟨(R u84 Z906 84),Z4812,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1917,Z5686,Z1917,Z1917⟩,⟨(R u49 Z2610 49),Z6446,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3739,Z7252,(R u22 Z261 22)⟩,⟨(R Z1257 u26 26),(R Z4919 u76 76),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2086,(R Z5796 u106 106),Z2086,Z2086⟩,⟨(R u49 Z2932 49),(R Z6716 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z455,Z4018,Z7444,Z455⟩,⟨(R u84 Z1438 84),(R Z5054 u76 76),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2245,(R Z5998 u68 68),Z2245,Z2245⟩,⟨(R Z3121 u116 116),(R Z6824 u68 68),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z704,Z4560,(R Z7784 u116 116),Z704⟩,⟨(R Z1762 u106 106),Z5471,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2365,Z6182,Z2365,Z2365⟩,⟨(R u127 Z3291 127),Z6933,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3593,(R Z7134 u116 116),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4851,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u54 (R u40 Z1936 40) 54),Z5722,(R u54 (R u40 Z1936 40) 54),(R u54 (R u40 Z1936 40) 54)⟩,⟨(R u54 (R u49 Z2701 49) 54),Z6538,(R u54 (R u49 Z2701 49) 54),(R u54 (R u49 Z2701 49) 54)⟩⟩,⟨⟨(R Z298 u86 86),Z3794,Z7283,(R Z298 u86 86)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z4988 u76 76),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R Z2134 u106 106),(R Z5821 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2986,(R Z6738 u68 68),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z518 15),(R Z4100 u76 76),Z7577,(R u15 Z518 15)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5140,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨Z2262,Z6040,Z2262,Z2262⟩,⟨(R u127 Z3166 127),(R Z6857 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4621 u106 106),(R Z7850 u116 116),(R u15 Z728 15)⟩,⟨Z1813,Z5588,Z1813,Z1813⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6218,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3349,Z6976,Z3349,Z3349⟩⟩⟩,⟨⟨⟨Z113,Z3639,Z7175,Z113⟩,⟨(R u54 (R u22 Z1086 22) 54),Z4870,(R u54 (R u22 Z1086 22) 54),(R u54 (R u22 Z1086 22) 54)⟩,⟨(R Z1975 u118 118),Z5751,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u54 (R u22 Z2769 22) 54),Z6584,(R u54 (R u22 Z2769 22) 54),(R u54 (R u22 Z2769 22) 54)⟩⟩,⟨⟨(R u79 Z341 79),Z3847,Z7338,(R u79 Z341 79)⟩,⟨Z1341,(R Z5012 u76 76),Z1341,Z1341⟩,⟨Z2151,(R Z5851 u106 106),Z2151,Z2151⟩,⟨(R u63 Z3031 63),(R Z6760 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z585,Z4326,(R Z7657 u116 116),Z585⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5160,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2314,Z6084,Z2314,Z2314⟩,⟨(R Z3224 u118 118),Z6888,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z753 79),Z4698,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z1831 40),Z5617,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2530 113),Z6272,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3420,Z7012,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3495,Z7052,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4760,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1892,Z5658,Z1892,Z1892⟩,⟨(R u49 Z2551 49),Z6346,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3703,Z7222,(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4902,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u40 Z2040 40),Z5777,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2859,Z6676,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z423 1),Z3885,(R Z7396 u116 116),(R u1 Z423 1)⟩,⟨Z1404,(R Z5035 u76 76),Z1404,Z1404⟩,⟨Z2225,(R Z5965 u68 68),Z2225,Z2225⟩,⟨Z3094,(R Z6806 u68 68),Z3094,Z3094⟩⟩,⟨⟨Z669,Z4518,Z7755,Z669⟩,⟨Z1733,(R Z5436 u106 106),Z1733,Z1733⟩,⟨(R u48 Z2350 48),Z6148,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3263 127),(R Z6914 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3559,Z7108,(R u65 Z31 65)⟩,⟨(R Z940 u20 20),Z4829,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1922,Z5705,Z1922,Z1922⟩,⟨(R u113 Z2635 113),Z6460,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z269,Z3759,Z7257,Z269⟩,⟨(R u90 Z1264 90),(R Z4956 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2102,(R Z5801 u106 106),Z2102,Z2102⟩,⟨(R u113 Z2947 113),(R Z6722 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z470,Z4038,Z7457,Z470⟩,⟨(R Z1469 u30 30),(R Z5095 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u48 Z2249 48),(R Z6010 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u63 Z3125 63),(R Z6839 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z708,Z4570,(R Z7809 u116 116),Z708⟩,⟨Z1783,(R Z5481 u106 106),Z1783,Z1783⟩,⟨Z2383,Z6188,Z2383,Z2383⟩,⟨(R u127 Z3299 127),Z6941,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,(R Z7149 u116 116),(R u65 Z69 65)⟩,⟨(R u22 Z1025 22),Z4856,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u54 (R u40 Z1940 40) 54),Z5727,(R u54 (R u40 Z1940 40) 54),(R u54 (R u40 Z1940 40) 54)⟩,⟨(R u49 Z2717 49),Z6549,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3800,Z7289,(R u15 Z308 15)⟩,⟨(R u90 Z1324 90),(R Z4994 u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2139,Z5829,Z2139,Z2139⟩,⟨(R Z2991 u26 26),(R Z6744 u68 68),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4118 u76 76),(R Z7631 u116 116),(R u15 Z531 15)⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5146,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6052,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3183,(R Z6870 u68 68),Z3183,Z3183⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4638,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1818,Z5599,Z1818,Z1818⟩,⟨(R u49 Z2511 49),Z6230,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3355,Z6981,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3645,Z7182,(R u65 Z129 65)⟩,⟨Z1148,Z4875,Z1148,Z1148⟩,⟨(R u40 Z1980 40),Z5756,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2806,Z6600,Z2806,Z2806⟩⟩,⟨⟨Z349,Z3858,Z7356,Z349⟩,⟨Z1349,(R Z5016 u76 76),Z1349,Z1349⟩,⟨Z2155,Z5866,Z2155,Z2155⟩,⟨(R u127 Z3050 127),(R Z6766 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4426,(R Z7664 u116 116),(R u15 Z620 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5165 u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2326,Z6098,Z2326,Z2326⟩,⟨(R u63 Z3238 63),Z6893,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z758,Z4726,Z758,Z758⟩,⟨(R u40 Z1835 40),Z5624,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2534 113),(R Z6282 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3439,Z7027,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,Z7062,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4767,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1899,Z5664,Z1899,Z1899⟩,⟨(R (R Z2593 u116 116) u118 118),Z6416,(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z232 65),Z3716,Z7229,(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4909 u76 76),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u48 (R u40 Z2045 40) 48),Z5782,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u54 (R u40 Z2871 40) 54),Z6688,(R u54 (R u40 Z2871 40) 54),(R u54 (R u40 Z2871 40) 54)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3974 u76 76),(R Z7420 u116 116),(R u65 Z437 65)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5040 u76 76) u106 106),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2236,(R Z5978 u68 68),Z2236,Z2236⟩,⟨Z3107,(R Z6813 u68 68),Z3107,Z3107⟩⟩,⟨⟨Z689,(R Z4526 u106 106),(R Z7760 u116 116),Z689⟩,⟨Z1737,Z5454,Z1737,Z1737⟩,⟨Z2355,(R Z6158 u116 116),Z2355,Z2355⟩,⟨(R u63 (R u48 Z3267 48) 63),Z6920,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,Z7113,(R u1 Z37 1)⟩,⟨(R u84 Z950 84),Z4837,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u54 (R u40 Z1927 40) 54),(R Z5710 u106 106),(R u54 (R u40 Z1927 40) 54),(R u54 (R u40 Z1927 40) 54)⟩,⟨Z2664,Z6476,Z2664,Z2664⟩⟩,⟨⟨Z284,Z3764,Z7264,Z284⟩,⟨Z1274,(R Z4964 u76 76),Z1274,Z1274⟩,⟨Z2108,Z5808,Z2108,Z2108⟩,⟨(R u113 Z2956 113),(R Z6727 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4062 u76 76),Z7479,(R Z483 u26 26)⟩,⟨(R u94 Z1479 94),Z5118,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u48 Z2254 48),(R (R Z6020 u68 68) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u63 Z3140 63),(R Z6844 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u94 Z713 94),Z4586,Z7833,(R u94 Z713 94)⟩,⟨Z1796,(R Z5491 u106 106),Z1796,Z1796⟩,⟨(R (R Z2396 u106 106) u112 112),Z6198,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3319,Z6959,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3617,Z7162,Z88⟩,⟨Z1069,Z4860,Z1069,Z1069⟩,⟨Z1955,(R Z5733 u106 106),Z1955,Z1955⟩,⟨(R u113 Z2743 113),(R Z6560 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3814,Z7297,(R u15 Z317 15)⟩,⟨(R u90 Z1328 90),(R Z5003 u76 76),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2143,(R Z5838 u106 106),Z2143,Z2143⟩,⟨(R u90 Z3004 90),(R Z6749 u68 68),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z556 79),Z4154,Z7647,(R u79 Z556 79)⟩,⟨Z1553,(R Z5150 u106 106),Z1553,Z1553⟩,⟨Z2295,Z6064,Z2295,Z2295⟩,⟨(R u54 Z3194 54),(R (R Z6875 u68 68) u116 116),(R u54 Z3194 54),(R u54 Z3194 54)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4654 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 Z1823 40),Z5607,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2518 49),Z6244,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3380,Z6996,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z152,Z3661,Z7189,Z152⟩,⟨(R Z1154 u24 24),Z4880,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2015,(R Z5761 u106 106),Z2015,Z2015⟩,⟨(R u63 Z2826 63),Z6616,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z364,Z3864,Z7361,Z364⟩,⟨Z1366,(R Z5021 u76 76),Z1366,Z1366⟩,⟨Z2191,Z5882,Z2191,Z2191⟩,⟨(R u127 Z3061 127),(R Z6774 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4470,Z7677,(R u15 Z631 15)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5175 u106 106),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2330,Z6106,Z2330,Z2330⟩,⟨(R u127 Z3250 127),(R Z6898 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4741 u76 76),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1846,Z5631,Z1846,Z1846⟩,⟨(R u113 Z2538 113),Z6304,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3456,(R Z7035 u116 116),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,Z7070,(R u65 Z23 65)⟩,⟨(R u22 Z883 22),Z4805,(R u22 Z883 22),(R u22 Z883 22)⟩,⟨Z1906,(R Z5673 u106 106),Z1906,Z1906⟩,⟨(R u49 Z2597 49),Z6432,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3724,(R Z7235 u116 116),(R u65 Z239 65)⟩,⟨Z1248,(R Z4913 u76 76),Z1248,Z1248⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z5789 u106 106),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u49 Z2920 49),(R Z6708 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4006,Z7429,(R u65 Z447 65)⟩,⟨Z1427,(R Z5046 u76 76),Z1427,Z1427⟩,⟨Z2241,(R Z5990 u68 68),Z2241,Z2241⟩,⟨Z3116,(R Z6819 u68 68),Z3116,Z3116⟩⟩,⟨⟨(R Z696 u30 30),Z4544,(R Z7767 u116 116),(R Z696 u30 30)⟩,⟨Z1757,Z5462,Z1757,Z1757⟩,⟨(R u48 Z2361 48),Z6170,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3271 63),Z6927,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3585,Z7128,(R u1 Z41 1)⟩,⟨Z961,Z4847,Z961,Z961⟩,⟨(R u54 Z1932 54),Z5715,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R Z2671 u20 20),Z6490,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R Z294 u86 86),Z3771,Z7271,(R Z294 u86 86)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z4982 u76 76),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2128,Z5816,Z2128,Z2128⟩,⟨Z2966,(R Z6732 u68 68),Z2966,Z2966⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4086 u76 76),Z7485,(R (R Z507 u76 76) u106 106)⟩,⟨(R u94 Z1483 94),Z5128,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2258,Z6032,Z2258,Z2258⟩,⟨(R u127 Z3162 127),(R Z6851 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u94 Z717 94),(R Z4595 u106 106),(R Z7841 u116 116),(R u94 Z717 94)⟩,⟨Z1800,Z5498,Z1800,Z1800⟩,⟨(R (R Z2400 u106 106) u112 112),Z6210,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3324,Z6970,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3632,(R Z7167 u116 116),(R u1 Z92 1)⟩,⟨(R Z1074 u86 86),Z4866,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5740,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u54 Z2756 54),Z6572,(R u54 Z2756 54),(R u54 Z2756 54)⟩⟩,⟨⟨(R u79 Z331 79),Z3830,Z7322,(R u79 Z331 79)⟩,⟨(R u94 (R u90 Z1332 90) 94),(R Z5007 u76 76),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨Z2147,(R Z5844 u106 106),Z2147,Z2147⟩,⟨Z3018,(R Z6755 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z576,Z4170,Z7652,Z576⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5156,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2303,Z6070,Z2303,Z2303⟩,⟨(R u94 Z3213 94),(R (R Z6882 u68 68) u116 116),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4666 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1827,Z5612,Z1827,Z1827⟩,⟨(R u113 Z2526 113),Z6256,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3412,Z7001,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3668,Z7194,(R Z166 u20 20)⟩,⟨(R u88 Z1161 88),(R Z4886 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2027 u104 104),Z5766,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2840 127),Z6654,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u88 Z382 88),Z3874,Z7372,(R u88 Z382 88)⟩,⟨Z1388,(R Z5026 u76 76),Z1388,Z1388⟩,⟨(R Z2211 u47 47),Z5930,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3071,(R Z6781 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z646 79),Z4482,Z7684,(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5184,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2340,Z6120,Z2340,Z2340⟩,⟨(R u127 Z3254 127),Z6904,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4745 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1868 u68 68) u116 116),Z5640,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u49 Z2543 49),Z6316,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3463,Z7041,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,Z7048,(R u1 Z6 1)⟩,⟨(R (R Z810 u76 76) u112 112),Z4757,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1885,Z5652,Z1885,Z1885⟩,⟨(R u54 (R u49 Z2548 49) 54),Z6334,(R u54 (R u49 Z2548 49) 54),(R u54 (R u49 Z2548 49) 54)⟩⟩,⟨⟨(R u1 Z206 1),Z3694,Z7201,(R u1 Z206 1)⟩,⟨Z1171,Z4895,Z1171,Z1171⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z5772 u106 106),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u127 Z2850 127),Z6670,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3881,Z7391,(R u1 Z411 1)⟩,⟨Z1394,(R Z5031 u76 76),Z1394,Z1394⟩,⟨Z2219,(R Z5960 u68 68),Z2219,Z2219⟩,⟨Z3087,(R Z6789 u68 68),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z658 79),Z4506,Z7740,(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5192,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2347,Z6136,Z2347,Z2347⟩,⟨(R u127 Z3259 127),Z6911,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3542,Z7081,(R u65 Z28 65)⟩,⟨Z917,Z4826,Z917,Z917⟩,⟨Z1918,(R Z5687 u106 106),Z1918,Z1918⟩,⟨(R u113 Z2632 113),Z6448,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3741,Z7253,(R u22 Z263 22)⟩,⟨(R Z1259 u26 26),(R Z4920 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2087,(R Z5797 u106 106),Z2087,Z2087⟩,⟨(R u113 Z2940 113),(R Z6718 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z459,(R Z4022 u106 106),Z7448,Z459⟩,⟨Z1447,(R Z5055 u76 76),Z1447,Z1447⟩,⟨Z2246,(R Z6000 u68 68),Z2246,Z2246⟩,⟨(R Z3122 u116 116),(R Z6825 u68 68),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4562 u106 106),(R Z7788 u116 116),(R u94 Z705 94)⟩,⟨(R Z1763 u106 106),Z5473,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2366,Z6184,Z2366,Z2366⟩,⟨(R u127 Z3292 127),Z6934,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3594,Z7136,(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z4852 u106 106),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u40 Z1937 40),Z5723,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u54 (R u49 Z2706 49) 54),Z6540,(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩⟩,⟨⟨(R Z299 u86 86),Z3795,(R Z7284 u116 116),(R Z299 u86 86)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z4990 u76 76),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2135,(R Z5822 u106 106),Z2135,Z2135⟩,⟨(R Z2987 u26 26),(R Z6739 u68 68),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4102 u76 76),(R Z7594 u116 116),(R u15 Z519 15)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R Z5141 u106 106),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨Z2276,Z6042,Z2276,Z2276⟩,⟨Z3175,(R Z6858 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z731 15),(R Z4622 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1814,Z5595,Z1814,Z1814⟩,⟨(R u48 (R u40 Z2469 40) 48),Z6220,(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨Z3351,Z6977,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,Z7178,(R u65 Z126 65)⟩,⟨(R u54 (R u22 Z1095 22) 54),Z4871,(R u54 (R u22 Z1095 22) 54),(R u54 (R u22 Z1095 22) 54)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5752,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u54 (R u22 Z2771 22) 54),Z6588,(R u54 (R u22 Z2771 22) 54),(R u54 (R u22 Z2771 22) 54)⟩⟩,⟨⟨(R u79 Z343 79),Z3848,Z7339,(R u79 Z343 79)⟩,⟨Z1343,(R Z5013 u76 76),Z1343,Z1343⟩,⟨Z2152,(R Z5852 u106 106),Z2152,Z2152⟩,⟨(R u63 Z3037 63),(R (R Z6761 u68 68) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z588,(R Z4342 u106 106),Z7659,Z588⟩,⟨Z1606,Z5162,Z1606,Z1606⟩,⟨(R Z2317 u47 47),Z6088,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u63 Z3232 63),Z6889,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4702,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1832,(R Z5618 u106 106),Z1832,Z1832⟩,⟨(R u113 Z2531 113),Z6274,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3432,(R Z7013 u116 116),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3496,Z7056,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4761 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1893,Z5660,Z1893,Z1893⟩,⟨(R u113 Z2575 113),Z6348,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3704,(R Z7224 u116 116),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4903,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u48 (R u40 Z2041 40) 48),Z5778,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u54 Z2860 54),(R Z6678 u116 116),(R u54 Z2860 54),(R u54 Z2860 54)⟩⟩,⟨⟨(R u1 Z424 1),Z3886,Z7411,(R u1 Z424 1)⟩,⟨Z1413,(R (R Z5036 u76 76) u106 106),Z1413,Z1413⟩,⟨Z2229,(R Z5966 u68 68),Z2229,Z2229⟩,⟨Z3096,(R Z6808 u68 68),Z3096,Z3096⟩⟩,⟨⟨Z671,Z4520,(R Z7756 u116 116),Z671⟩,⟨Z1734,Z5441,Z1734,Z1734⟩,⟨(R u48 Z2351 48),Z6150,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3264,Z6916,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3560,Z7109,(R u65 Z34 65)⟩,⟨(R Z941 u20 20),(R Z4831 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1923,Z5706,Z1923,Z1923⟩,⟨(R u113 Z2636 113),Z6470,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z275,Z3760,Z7260,Z275⟩,⟨(R u90 Z1265 90),(R Z4958 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2104,Z5804,Z2104,Z2104⟩,⟨(R u113 Z2952 113),(R Z6723 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z472,Z4042,(R Z7458 u116 116),Z472⟩,⟨(R Z1470 u30 30),Z5099,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2251,(R Z6012 u68 68),Z2251,Z2251⟩,⟨(R u63 Z3127 63),(R Z6840 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u94 Z709 94),Z4578,(R Z7812 u116 116),(R u94 Z709 94)⟩,⟨Z1787,Z5487,Z1787,Z1787⟩,⟨Z2384,Z6194,Z2384,Z2384⟩,⟨(R Z3316 u112 112),Z6942,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,Z7158,(R u65 Z70 65)⟩,⟨(R u22 Z1026 22),Z4857,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R u54 Z1941 54),Z5729,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u49 Z2719 49),Z6552,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3810,(R Z7291 u116 116),(R u15 Z309 15)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z4999 u76 76),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2140,Z5831,Z2140,Z2140⟩,⟨(R u90 Z2995 90),(R (R Z6745 u68 68) u116 116),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z550 79),Z4130,Z7643,(R u79 Z550 79)⟩,⟨(R u94 Z1542 94),Z5147,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6054,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u54 Z3185 54),(R (R Z6871 u68 68) u116 116),(R u54 Z3185 54),(R u54 Z3185 54)⟩⟩,⟨⟨(R u79 Z742 79),Z4642,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 Z1819 40),Z5600,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2514 49),Z6232,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3357,Z6992,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3647,Z7183,(R u65 Z130 65)⟩,⟨(R Z1150 u24 24),(R Z4876 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u40 Z1981 40),Z5758,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u63 Z2815 63),Z6608,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z353,Z3860,Z7357,Z353⟩,⟨Z1355,(R Z5018 u76 76),Z1355,Z1355⟩,⟨Z2156,Z5867,Z2156,Z2156⟩,⟨(R u127 Z3051 127),(R Z6767 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4432,Z7666,(R u15 Z621 15)⟩,⟨(R Z1631 u24 24),Z5166,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2327,Z6100,Z2327,Z2327⟩,⟨(R u63 (R Z3247 u47 47) 63),Z6895,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4733 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z1836 40),(R Z5625 u106 106),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2535 113),Z6290,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3451,(R Z7028 u116 116),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,Z7064,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4801,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1900,Z5667,Z1900,Z1900⟩,⟨Z2594,Z6420,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z233 65),Z3718,Z7230,(R u65 Z233 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4910 u76 76),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u40 Z2046 40),Z5786,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u40 Z2876 40),(R Z6692 u116 116),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u65 Z440 65),Z3978,Z7424,(R u65 Z440 65)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5041 u76 76) u106 106),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2237,(R Z5980 u68 68),Z2237,Z2237⟩,⟨Z3109,(R Z6814 u68 68),Z3109,Z3109⟩⟩,⟨⟨(R Z692 u30 30),Z4530,Z7762,(R Z692 u30 30)⟩,⟨Z1750,Z5455,Z1750,Z1750⟩,⟨Z2358,(R Z6160 u116 116),Z2358,Z2358⟩,⟨(R u63 Z3268 63),Z6922,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3578,Z7114,(R u1 Z38 1)⟩,⟨(R u84 Z951 84),Z4839,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u40 Z1928 40),Z5711,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2668,Z6480,Z2668,Z2668⟩⟩,⟨⟨Z286,Z3765,Z7267,Z286⟩,⟨Z1277,(R Z4979 u76 76),Z1277,Z1277⟩,⟨Z2121,Z5810,Z2121,Z2121⟩,⟨(R u113 Z2958 113),(R (R Z6728 u68 68) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4078 u76 76),(R Z7480 u116 116),(R Z484 u26 26)⟩,⟨(R u94 Z1480 94),Z5124,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u48 Z2255 48),(R Z6026 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u127 Z3151 127),(R (R Z6845 u68 68) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u94 Z714 94),Z4588,Z7836,(R u94 Z714 94)⟩,⟨Z1797,(R Z5492 u106 106),Z1797,Z1797⟩,⟨(R (R Z2397 u106 106) u112 112),Z6200,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3320,Z6965,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3618,Z7163,(R u1 Z89 1)⟩,⟨(R Z1070 u86 86),(R Z4861 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1957,(R Z5735 u106 106),Z1957,Z1957⟩,⟨(R u113 Z2744 113),Z6566,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3817,Z7302,(R u15 Z318 15)⟩,⟨(R u90 Z1329 90),(R Z5004 u76 76),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2144,(R Z5840 u106 106),Z2144,Z2144⟩,⟨(R u90 Z3006 90),(R Z6751 u68 68),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z557 79),Z4158,Z7648,(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5152,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2300,Z6065,Z2300,Z2300⟩,⟨(R Z3200 u30 30),(R Z6877 u68 68),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4661 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 Z1824 40),Z5608,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2520 49),Z6246,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3392,Z6997,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3663,Z7190,(R Z162 u20 20)⟩,⟨(R u88 Z1156 88),Z4881,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2016,Z5762,Z2016,Z2016⟩,⟨Z2829,(R Z6618 u116 116),Z2829,Z2829⟩⟩,⟨⟨(R u40 Z366 40),Z3866,Z7365,(R u40 Z366 40)⟩,⟨Z1381,(R (R Z5022 u76 76) u106 106),Z1381,Z1381⟩,⟨Z2193,Z5914,Z2193,Z2193⟩,⟨(R u127 Z3062 127),(R (R Z6776 u68 68) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4474,Z7678,(R u15 Z632 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5176 u106 106),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2331,Z6108,Z2331,Z2331⟩,⟨(R u127 Z3251 127),Z6900,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4742 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5635 u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2540 113),Z6310,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3458,Z7037,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3533,Z7072,(R u65 Z24 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4806 u106 106),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1907,Z5679,Z1907,Z1907⟩,⟨(R u49 Z2598 49),Z6436,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z244,Z3733,Z7237,Z244⟩,⟨Z1251,(R (R Z4914 u76 76) u106 106),Z1251,Z1251⟩,⟨(R u40 Z2053 40),Z5791,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u49 Z2921 49),(R Z6713 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4008,Z7430,(R u65 Z449 65)⟩,⟨(R u84 Z1429 84),(R Z5048 u76 76),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2242,(R Z5992 u68 68),Z2242,Z2242⟩,⟨(R Z3118 u116 116),(R Z6820 u68 68),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z697 u30 30),Z4546,Z7771,(R Z697 u30 30)⟩,⟨(R Z1759 u106 106),Z5463,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u48 Z2362 48),Z6172,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z6928,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3586,Z7131,(R u1 Z42 1)⟩,⟨Z969,Z4848,Z969,Z969⟩,⟨Z1933,Z5716,Z1933,Z1933⟩,⟨(R Z2672 u20 20),Z6492,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨Z295,Z3773,Z7279,Z295⟩,⟨(R u90 Z1317 90),(R Z4983 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2130 u106 106),(R Z5817 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2968,(R Z6733 u68 68),Z2968,Z2968⟩⟩,⟨⟨Z512,(R (R Z4094 u76 76) u106 106),(R Z7487 u116 116),Z512⟩,⟨Z1490,Z5135,Z1490,Z1490⟩,⟨(R u48 Z2259 48),Z6034,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 Z3163 127),(R Z6852 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z719,Z4610,(R Z7843 u116 116),Z719⟩,⟨Z1808,Z5506,Z1808,Z1808⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6212,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3325,Z6972,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,Z7169,(R u1 Z100 1)⟩,⟨Z1075,Z4867,Z1075,Z1075⟩,⟨(R Z1972 u104 104),Z5744,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u54 (R u22 Z2762 22) 54),Z6578,(R u54 (R u22 Z2762 22) 54),(R u54 (R u22 Z2762 22) 54)⟩⟩,⟨⟨(R u79 Z334 79),Z3842,Z7331,(R u79 Z334 79)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z5009 u76 76),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2148,(R Z5845 u106 106),Z2148,Z2148⟩,⟨(R u63 Z3019 63),(R Z6756 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z579,Z4178,Z7654,Z579⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5157,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2304,Z6072,Z2304,Z2304⟩,⟨Z3215,Z6884,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z750 79),(R Z4668 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1828,Z5614,Z1828,Z1828⟩,⟨(R u113 Z2527 113),Z6258,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3413,Z7004,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3670,Z7196,(R Z167 u20 20)⟩,⟨(R u88 Z1162 88),(R Z4887 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2028 u104 104),Z5767,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2841 127),Z6656,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u88 Z393 88),Z3875,(R Z7374 u116 116),(R u88 Z393 88)⟩,⟨Z1389,(R Z5027 u76 76),Z1389,Z1389⟩,⟨(R Z2212 u47 47),(R Z5942 u116 116),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3073,(R Z6783 u68 68),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z647 79),(R Z4486 u106 106),(R Z7686 u116 116),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5185,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2342,Z6122,Z2342,Z2342⟩,⟨(R u127 Z3255 127),Z6905,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4746 u76 76),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z5644,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2544 49),Z6318,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3464,Z7043,Z3464,Z3464⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38034 ok38034)
