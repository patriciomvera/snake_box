import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s33403 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 12348784696) (lf 57349)) (node (lf 12953329821) (lf 13087211616) (lf 12953329821) (lf 12953329821)) (node (lf 15772246155) (lf 131949449314400) (lf 15772246155) (lf 15772246155)) (node (lf 16846250155) (lf 7231754255613330292744) (lf 16846250155) (lf 16846250155))) (node (node (lf 1188963496369373188) (lf 3285391) (lf 9002893911361545863218) (lf 1188963496369373188)) (node (lf 11142328850567594852366) (lf 100062001020952) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 46734814781461) (lf 1044916484390510612) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880243) (lf 118756651761676) (lf 16577880243) (lf 16577880243))) (node (node (lf 87970662170760) (lf 13087014936) (lf 972886377069412422) (lf 87970662170760)) (node (lf 9076653868811560468630) (lf 1135007173199233078) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 1062972119015325738) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419804) (lf 7748515297854340235284) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537361555) (lf 864793393975787578) (lf 10537361555) (lf 10537361555)) (node (lf 1581247) (lf 105565599039546) (lf 1581247) (lf 1581247)) (node (lf 1925283) (lf 1004418178241675324) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 108857020432420) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335431) (lf 3293515) (lf 118760409858116) (lf 1335431)) (node (lf 10847144912192639614982) (lf 702640713149677584) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 43435743043599) (lf 1004410478170505224) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175177957) (lf 1062924286098178056) (lf 16175177957) (lf 16175177957))) (node (node (lf 11476885643) (lf 3219847) (lf 7969876246530466807864) (lf 11476885643)) (node (lf 837769598262853778) (lf 113256140750872) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 117112149942421) (lf 107764957872164) (lf 117112149942421) (lf 117112149942421)) (node (lf 138554908754148) (lf 765693303332306964) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14161436819) (lf 954870333855924252) (lf 14161436819) (lf 14161436819)) (node (lf 32439015923739) (lf 1135012670757371968) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555817045) (lf 655423) (lf 53332555817045) (lf 53332555817045)) (node (lf 1139548161054703804) (lf 11408850980) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 85837127663781805736280084) (lf 12886237248) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1153027620231119008) (lf 13825212494) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443580645) (lf 108864469598278) (lf 16443580645) (lf 16443580645)) (node (lf 3490073) (lf 1098997064119549988) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3211609) (lf 753744) (lf 2483200005)) (node (lf 15570763912) (lf 864770301345923088) (lf 15570763912) (lf 15570763912)) (node (lf 1513262256791076880) (lf 14966423564) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16175194287) (lf 7969822176946659196936) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731940485) (lf 138549404860483) (lf 1098979471933538360) (lf 9731940485)) (node (lf 4094107669) (lf 981879287236476956) (lf 4094107669) (lf 4094107669)) (node (lf 103366625961301253300994070) (lf 129755190755364) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528440393817) (lf 93468420816916) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 116558232961156) (lf 105564660326464) (lf 116558232961156) (lf 116558232961156)) (node (lf 9224227824150619963546) (lf 117659287683158) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778331) (lf 15839256684) (lf 778331) (lf 778331)) (node (lf 2023647) (lf 828760191729549348) (lf 2023647) (lf 2023647))) (node (node (lf 270363) (lf 16107462768) (lf 270363) (lf 270363)) (node (lf 15369674949) (lf 131956025983066) (lf 15369674949) (lf 15369674949)) (node (lf 16040911047) (lf 1062960569982378058) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 972868784883367974) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764917767) (lf 3539297) (lf 129757942218856) (lf 4764917767)) (node (lf 8633913990596238000266) (lf 1080949679992307736) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410953375891) (lf 12819005460) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153054011731837160) (lf 7969660049559096819724) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892706443) (lf 89620666875928) (lf 8707836083671761879100) (lf 13892706443)) (node (lf 65424633159703) (lf 138548935098396) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603545) (lf 122606687322150) (lf 48934106603545) (lf 48934106603545)) (node (lf 16980599019) (lf 7231925398996240449556) (lf 16980599019) (lf 16980599019))) (node (node (lf 18143619751945) (lf 138550009159804) (lf 18143619751945) (lf 18143619751945)) (node (lf 103916399599773) (lf 105564793733166) (lf 103916399599773) (lf 103916399599773)) (node (lf 942183) (lf 122607492628530) (lf 942183) (lf 942183)) (node (lf 8657838145) (lf 101161244229668) (lf 8657838145) (lf 8657838145))) (node (node (lf 1237135) (lf 981901273039798307) (lf 1237135) (lf 1237135)) (node (lf 963883583311200390) (lf 1135020364117311566) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175145189) (lf 1098993770618060882) (lf 16175145189) (lf 16175145189)) (node (lf 3424567) (lf 107764085456946) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155655) (lf 3293509) (lf 107764756545596) (lf 155655)) (node (lf 303139) (lf 1135039058432458864) (lf 303139) (lf 303139)) (node (lf 13624713357) (lf 122608700391487) (lf 13624713357) (lf 13624713357)) (node (lf 13429788193594314408036) (lf 6567707497755597504520) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 79174032212100) (lf 3506545) (lf 97862709542962) (lf 79174032212100)) (node (lf 131403384971407) (lf 102261024309272) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133264076821) (lf 122606686879780) (lf 51133264076821) (lf 51133264076821)) (node (lf 9224480056519836713138) (lf 134149814779916) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570207763) (lf 138551552344088) (lf 1044953867785797712) (lf 5570207763)) (node (lf 8120639543) (lf 954865387127341114) (lf 8120639543) (lf 8120639543)) (node (lf 67626206978123) (lf 12819300408) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792886373586534460) (lf 9002920916466635718676) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12550627475) (lf 927848738104918074) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 138550948364346) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 909834883244310596) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 972888576092618788) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3490127) (lf 134153572876356) (lf 1597579)) (node (lf 12282290311) (lf 927836090902626320) (lf 12282290311) (lf 12282290311)) (node (lf 131405532717199) (lf 1004421473286946824) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175177901) (lf 103363220307976) (lf 16175177901) (lf 16175177901))) (node (node (lf 9887580933094851559428) (lf 3506557) (lf 909828285167910968) (lf 9887580933094851559428)) (node (lf 8929061901273685835922) (lf 1135024762163740696) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704738771093) (lf 111063492804644) (lf 134704738771093) (lf 134704738771093)) (node (lf 138554908639444) (lf 846758097832935444) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 46731190509587) (lf 981891931620196380) (lf 46731190509587) (lf 46731190509587)) (node (lf 94905178124558541550600218) (lf 14631141466) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398294557) (lf 14093639762) (lf 51133398294557) (lf 51133398294557)) (node (lf 974959) (lf 12348489764) (lf 974959) (lf 974959))) (node (node (lf 103914386186389) (lf 105564055797824) (lf 103914386186389) (lf 103914386186389)) (node (lf 614467) (lf 117661971955796) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 108858027245638) (lf 16443547845) (lf 16443547845)) (node (lf 3473693) (lf 1099005860212703268) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000343173) (lf 3178845) (lf 118761349382226) (lf 10000343173)) (node (lf 10994736881380117200906) (lf 9664462864) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 50033618214931) (lf 945832893937762316) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040911023) (lf 9002893888271801679880) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537246853) (lf 819744752043212816) (lf 882808887232200764) (lf 10537246853)) (node (lf 7852204053) (lf 100066027552796) (lf 7852204053) (lf 7852204053)) (node (lf 135804250415315) (lf 1004396186532397094) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528305946681) (lf 107762072190996) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3691192343) (lf 113262785298510) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026781) (lf 1080983768879988826) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827031) (lf 16376389748) (lf 1827031) (lf 1827031)) (node (lf 1827007) (lf 97861903990820) (lf 1827007) (lf 1827007))) (node (node (lf 778267) (lf 16912449571) (lf 778267) (lf 778267)) (node (lf 1630279) (lf 983136) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 122609640030288) (lf 15503777959) (lf 15503777959)) (node (lf 3227943) (lf 107763548586026) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208302727) (lf 3260771) (lf 7231952437086679138354) (lf 11208302727)) (node (lf 130303739125901) (lf 1409048) (lf 130303739125901) (lf 130303739125901)) (node (lf 8929188018558074372242) (lf 1004400583371014164) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140753663525096) (lf 972854491231846412) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 7600842263877932630150) (lf 107214597963800) (lf 972885277557784644) (lf 7600842263877932630150)) (node (lf 101717107957927) (lf 8855392004271011168284) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 14966669354) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846315707) (lf 7969795161945964691476) (lf 16846315707) (lf 16846315707))) (node (node (lf 48932092846089) (lf 878304194132918326) (lf 48932092846089) (lf 48932092846089)) (node (lf 139101174472877) (lf 138550143057966) (lf 139101174472877) (lf 139101174472877)) (node (lf 106994141370981130044981282) (lf 882810542673657912) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304157569216) (lf 103359462211620) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 8191210140627507527822) (lf 116561319755860) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 9298122900026426048596) (lf 1663051) (lf 1663051)) (node (lf 8255283307) (lf 1044953867785855064) (lf 8255283307) (lf 8255283307)) (node (lf 3391803) (lf 118759201898546) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 118759872987196) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 819734300642705424) (lf 1368227) (lf 1368227)) (node (lf 13557596300) (lf 1004384089891045384) (lf 13557596300) (lf 13557596300)) (node (lf 1639378441399517284) (lf 666607517815701512) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 2885804043) (lf 3342709) (lf 9002956961756329164850) (lf 2885804043)) (node (lf 1071961176664260750) (lf 13825064984) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672045637) (lf 778276) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389599349) (lf 828739303424589836) (lf 8389599349) (lf 8389599349))) (node (node (lf 10134659219) (lf 878301993364799516) (lf 9002984000946279481426) (lf 10134659219)) (node (lf 4362543129) (lf 1135009372222488634) (lf 4362543129) (lf 4362543129)) (node (lf 104576584825608357357895706) (lf 13154115652) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719085) (lf 7969939277134040809492) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698373275) (lf 981886984287633466) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705568800) (lf 12885884992) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047258149) (lf 972885278027612228) (lf 7047258149) (lf 7047258149)) (node (lf 3457297) (lf 6174670884) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1089541) (lf 3244369) (lf 129755660517446) (lf 1089541)) (node (lf 8486322024707295297670) (lf 1080958478233501712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998050958) (lf 1098983321566609416) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9298240007368016167084) (lf 9127559176) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1206980094371930116) (lf 3441023) (lf 972878680488017976) (lf 1206980094371930116)) (node (lf 7852204083) (lf 131948912312344) (lf 7852204083) (lf 7852204083)) (node (lf 1098997070630109332) (lf 115455096930340) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7986896951) (lf 81369229459476) (lf 7986896951) (lf 7986896951))) (node (node (lf 1946329093) (lf 89620667629596) (lf 1946329093) (lf 1946329093)) (node (lf 103916399583387) (lf 16912842876) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057693) (lf 14967046232) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105583) (lf 13556596772) (lf 2105583) (lf 2105583))) (node (node (lf 103914654638221) (lf 13825761358) (lf 103914654638221) (lf 103914654638221)) (node (lf 1663171) (lf 14228062292) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 1062972120894373958) (lf 7047274567) (lf 7047274567)) (node (lf 3440927) (lf 107763280150566) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221666949) (lf 3342685) (lf 134154512400466) (lf 13221666949)) (node (lf 102815948431499) (lf 981863890047156240) (lf 102815948431499) (lf 102815948431499)) (node (lf 102158438020455122562727954) (lf 1044912086343999500) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129856946281) (lf 9002956938666584981512) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3154255887) (lf 13087408144) (lf 9002920938456868274236) (lf 3154255887)) (node (lf 7852040213) (lf 864776896805077020) (lf 7852040213) (lf 7852040213)) (node (lf 135804116164807) (lf 1004403883113906214) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643491687329514818043960) (lf 115458653700116) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12282159251) (lf 119858311487578) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860061) (lf 11543707744) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555800609) (lf 1004406082942500914) (lf 53332555800609) (lf 53332555800609)) (node (lf 8658067569) (lf 1062947375842476068) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319063) (lf 963883580894396494) (lf 1319063) (lf 1319063)) (node (lf 12027664488512300269574) (lf 16912449656) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66528037642341) (lf 129757338239056) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309867) (lf 134151828045866) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208417415) (lf 3211625) (lf 7231970451485188653106) (lf 11208417415)) (node (lf 129753983303820) (lf 11543511064) (lf 129753983303820) (lf 129753983303820)) (node (lf 51133264076883) (lf 1004411578487455764) (lf 51133264076883) (lf 51133264076883)) (node (lf 7852679219) (lf 93467883945996) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035389081661512728588) (lf 1335320) (lf 945863680062013508) (lf 10035389081661512728588)) (node (lf 135802102669479) (lf 981870487116922908) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691900407449987498068) (lf 1004410480452206634) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 9298289549712696230074) (lf 828743700665794580) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84628054252200188107210760) (lf 954870335600754742) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1135012671898730668) (lf 113261912113206) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1876163) (lf 1004418177973239864) (lf 1876163) (lf 1876163)) (node (lf 3227907) (lf 1062952873400696868) (lf 3227907) (lf 3227907))) (node (node (lf 6509830173) (lf 1135024766928781398) (lf 6509830173) (lf 6509830173)) (node (lf 12175256455500754599946) (lf 116556286394452) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7181262891) (lf 127550328922204) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 134152364916786) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 134153036005436) (lf 1335429)) (node (lf 1368103) (lf 79172890460176) (lf 1368103) (lf 1368103)) (node (lf 15839297676) (lf 860280996443275272) (lf 15839297676) (lf 15839297676)) (node (lf 132507057873069) (lf 828737101985251336) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10403029131) (lf 3449251) (lf 846777890384609336) (lf 10403029131)) (node (lf 102816619585683) (lf 786456) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311307530437) (lf 105015708942372) (lf 119311307530437) (lf 119311307530437)) (node (lf 112434676557187077582389332) (lf 972854491232206860) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12013723795) (lf 10940022812) (lf 1099008059235991644) (lf 12013723795)) (node (lf 12953526455) (lf 981890283426496576) (lf 12953526455) (lf 12953526455)) (node (lf 999919527894007962) (lf 14966898758) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1153060609606975724) (lf 9002983966861419020308) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 51129237020685) (lf 102265521111098) (lf 51129237020685) (lf 51129237020685)) (node (lf 869299194305118368) (lf 105561170116672) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852564549) (lf 1098986074036666436) (lf 7852564549) (lf 7852564549)) (node (lf 3293461) (lf 1062964968028782628) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630585349) (lf 3293523) (lf 13556744266) (lf 4630585349)) (node (lf 15637880969) (lf 100065222246416) (lf 15637880969) (lf 15637880969)) (node (lf 53331750412305) (lf 1004393985764278284) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449731119) (lf 7231925392399170682888) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537246859) (lf 13087637539) (lf 945857082992246840) (lf 10537246859)) (node (lf 3422855189) (lf 837764099160358940) (lf 3422855189) (lf 3422855189)) (node (lf 1761367) (lf 12818546724) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 1044916484390027284) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670533) (lf 100067102187574) (lf 117108525670533) (lf 117108525670533)) (node (lf 138001260109979) (lf 116559776055380) (lf 138001260109979) (lf 138001260109979)) (node (lf 12839492374438441861148) (lf 15570108479) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056431) (lf 753700) (lf 2056431) (lf 2056431))) (node (node (lf 846764701413228692) (lf 14362894422) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1459212463387459588) (lf 131955757547606) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040927463) (lf 1004418179181199434) (lf 16040927463) (lf 16040927463)) (node (lf 3178789) (lf 129753513033766) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543577607) (lf 3440993) (lf 134154915053656) (lf 1543577607)) (node (lf 129205167055019) (lf 864776894657298456) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605361361107) (lf 81370236092436) (lf 133605361361107) (lf 133605361361107)) (node (lf 13577380161132323209296) (lf 666609713080860684) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9731956871) (lf 981874338628845584) (lf 1098981670956695612) (lf 9731956871)) (node (lf 1499191) (lf 119857237147676) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 1004413778718703654) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615707) (lf 129752305074196) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429905047) (lf 131952939393136) (lf 14429905047) (lf 14429905047)) (node (lf 8389107741) (lf 138550008840312) (lf 8389107741) (lf 8389107741)) (node (lf 106390194929471083827036192) (lf 1004413779524010034) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658034785) (lf 909828284765110308) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269911) (lf 113262784872526) (lf 1269911) (lf 1269911)) (node (lf 118211393151111) (lf 963883576398102606) (lf 118211393151111) (lf 118211393151111)) (node (lf 1621361843598311524) (lf 122609640112210) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3375413) (lf 972870983906623530) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122313) (lf 3195245) (lf 8560136024794692288562) (lf 1122313)) (node (lf 1433647) (lf 864786790262095896) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 1004418175557320724) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846332147) (lf 107761535320076) (lf 16846332147) (lf 16846332147))) (node (node (lf 720655664502898824) (lf 116561319460888) (lf 1098986069003305028) (lf 720655664502898824)) (node (lf 7010591510958326464662) (lf 9298239962830412316700) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564376788) (lf 105014769614890) (lf 14564376788) (lf 14564376788)) (node (lf 68727329366109) (lf 846758099175309332) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107144219) (lf 1080963977066709046) (lf 6107144219) (lf 6107144219)) (node (lf 532543) (lf 138550679928886) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 1099000916973879352) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 972885277557686308) (lf 3318163) (lf 3318163))) (node (node (lf 4362346513) (lf 1135026963804553306) (lf 4362346513) (lf 4362346513)) (node (lf 15772278987) (lf 981902374564741206) (lf 15772278987) (lf 15772278987)) (node (lf 15906726059) (lf 1062977062656868447) (lf 15906726059) (lf 15906726059)) (node (lf 3473729) (lf 111063023042616) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 127555697705016) (lf 90117)) (node (lf 12953329809) (lf 138549404860512) (lf 12953329809) (lf 12953329809)) (node (lf 129207314800843) (lf 1135039055815114848) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772246187) (lf 9002641686692668473352) (lf 15772246187) (lf 15772246187))) (node (node (lf 1188963496839159812) (lf 3375473) (lf 9002902918560800620594) (lf 1188963496839159812)) (node (lf 11142328850567594819598) (lf 1080963973643681816) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327135158293) (lf 1062930883168428052) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315731) (lf 9395994636) (lf 16846315731) (lf 16846315731))) (node (node (lf 87970662154376) (lf 10939727896) (lf 1098987168514932806) (lf 87970662154376)) (node (lf 1515577) (lf 864793394579767354) (lf 1515577) (lf 1515577)) (node (lf 51133398278219) (lf 1099000916034355242) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419772) (lf 7969876226739257507860) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361547) (lf 12483584058) (lf 10537361547) (lf 10537361547)) (node (lf 1564859) (lf 12483035194) (lf 1564859) (lf 1564859)) (node (lf 1990851) (lf 122608163717180) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 972886377069330468) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597575) (lf 3342667) (lf 13154091076) (lf 1597575)) (node (lf 12282355879) (lf 9297861653864642740240) (lf 12282355879) (lf 12282355879)) (node (lf 100949364644900102929465358) (lf 1004411577682149384) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823917) (lf 1098953083654012936) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13624500363) (lf 3375485) (lf 882806688208945208) (lf 13624500363)) (node (lf 1089973376620322978) (lf 113257751363608) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134704470319253) (lf 122608700391460) (lf 134704470319253) (lf 134704470319253)) (node (lf 138554908754132) (lf 9932406804) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 7748434236364146507923) (lf 963859940924637212) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 67623924949035) (lf 13825835086) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057755) (lf 1564752) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609204256956) (lf 93463857414180) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 85837127663781805736280076) (lf 13087801408) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1597507) (lf 131955220676686) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 122608834707526) (lf 15638241477) (lf 15638241477)) (node (lf 3244315) (lf 129749620588580) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630683653) (lf 3277145) (lf 15570108496) (lf 4630683653)) (node (lf 1400875) (lf 113259361976336) (lf 1400875) (lf 1400875)) (node (lf 1513271052884099088) (lf 891789698409218060) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16040943823) (lf 9002839845076273135624) (lf 16040943823) (lf 16040943823))) (node (node (lf 95118293082253) (lf 107212047581200) (lf 882808886426894396) (lf 95118293082253)) (node (lf 7852236857) (lf 94568469757980) (lf 7852236857) (lf 7852236857)) (node (lf 103367511432038939215151126) (lf 129749620613156) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926621122649) (lf 97866467393556) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 954848892909928580) (lf 1409187) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227823600260169882) (lf 1080981569856733270) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778327) (lf 15838576735) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 846774590507466788) (lf 2023615) (lf 2023615))) (node (node (lf 270359) (lf 16107724912) (lf 270359) (lf 270359)) (node (lf 14295801989) (lf 14630715482) (lf 14295801989) (lf 14295801989)) (node (lf 16040911015) (lf 1062972121162809418) (lf 16040911015) (lf 16040911015)) (node (lf 3326245) (lf 97867943788586) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4765048839) (lf 3162467) (lf 134155988795496) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 1134992876326060056) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605092909203) (lf 9932890132) (lf 133605092909203) (lf 133605092909203)) (node (lf 132507124990184) (lf 9395535884) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11745222791) (lf 107212852920344) (lf 9002983988851651575868) (lf 11745222791)) (node (lf 93696104730989123407855654) (lf 8043708243428550230044) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769431) (lf 1062972118746890278) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980599003) (lf 7305712375291212873748) (lf 16980599003) (lf 16980599003))) (node (node (lf 48930482233365) (lf 11678277678) (lf 48930482233365) (lf 48930482233365)) (node (lf 139100906021037) (lf 864786794020339758) (lf 139100906021037) (lf 139100906021037)) (node (lf 843843) (lf 1062972119552196658) (lf 843843) (lf 843843)) (node (lf 17249050865) (lf 1062950674377408548) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564823) (lf 981901280086278228) (lf 1564823) (lf 1564823)) (node (lf 1035941177349128326) (lf 8043744303011894837332) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131957033582820) (lf 1099000918718709842) (lf 131957033582820) (lf 131957033582820)) (node (lf 3506487) (lf 111062620389426) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 155659) (lf 3342661) (lf 108864268189756) (lf 155659)) (node (lf 319523) (lf 1135039060579942512) (lf 319523) (lf 319523)) (node (lf 15906463885) (lf 122608834625599) (lf 15906463885) (lf 15906463885)) (node (lf 13429788193594314408036) (lf 6789068426640514777096) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1138699) (lf 3539313) (lf 1098976173398556722) (lf 1138699)) (node (lf 131403384938639) (lf 12885426200) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610181) (lf 105014769303588) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007157) (lf 6936804511016068513804) (lf 2007157) (lf 2007157))) (node (node (lf 5570224147) (lf 94568940011548) (lf 1098997064119550032) (lf 5570224147)) (node (lf 35737953558553) (lf 981886984891613242) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398212635) (lf 12819333180) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067245805) (lf 972858889278717972) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698111123) (lf 954865386523361338) (lf 14698111123) (lf 14698111123)) (node (lf 11806208975238779568160) (lf 113262583201856) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315726437) (lf 1004413780731969604) (lf 7315726437) (lf 7315726437)) (node (lf 3326221) (lf 1098989367538040868) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3539279) (lf 13288210502) (lf 1335443)) (node (lf 15503646887) (lf 954857688666898448) (lf 15503646887) (lf 15503646887)) (node (lf 131405532684431) (lf 74773166784520) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484325) (lf 107761266884616) (lf 16980484325) (lf 16980484325))) (node (node (lf 1206973497100812292) (lf 3539325) (lf 7969903268128231079992) (lf 1206973497100812292)) (node (lf 4094107699) (lf 119853210615832) (lf 4094107699) (lf 4094107699)) (node (lf 134704470204565) (lf 111057050353700) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 882786895388770324) (lf 2023543) (lf 2023543))) (node (node (lf 1946361877) (lf 89620667432988) (lf 1946361877) (lf 1946361877)) (node (lf 103916399648939) (lf 1409120) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605853) (lf 14966997074) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 12616957988) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 103914386186381) (lf 105564055994432) (lf 103914386186381) (lf 103914386186381)) (node (lf 680003) (lf 119860995244116) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 122608834805830) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 1099008059235991588) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3244381) (lf 14093615186) (lf 13221568645)) (node (lf 102816082665643) (lf 131951059927056) (lf 102816082665643) (lf 102816082665643)) (node (lf 102158438020456222141603906) (lf 1004418175020449804) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040714415) (lf 9002920909869565952008) (lf 16040714415) (lf 16040714415))) (node (node (lf 11610988677) (lf 837759150552727568) (lf 9002893916859104002108) (lf 11610988677)) (node (lf 4093943829) (lf 102265050841116) (lf 4093943829) (lf 4093943829)) (node (lf 135804250415303) (lf 14966636582) (lf 135804250415303) (lf 135804250415303)) (node (lf 66527500640313) (lf 108861583835156) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5838675991) (lf 116561320181844) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311931) (lf 119858311135322) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827023) (lf 860288695843356722) (lf 1827023) (lf 1827023)) (node (lf 9445859000902036996286) (lf 972875381952888868) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 778263) (lf 16912769148) (lf 778263) (lf 778263)) (node (lf 56630687948871) (lf 16912449632) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266164902) (lf 122610042732624) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309863) (lf 11409162282) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355786375) (lf 3309923) (lf 828760193340211250) (lf 13355786375)) (node (lf 130304812884109) (lf 116559775957016) (lf 130304812884109) (lf 130304812884109)) (node (lf 8929206032956583854226) (lf 860288693830090772) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1990771) (lf 1044912086343516172) (lf 1990771) (lf 1990771))) (node (node (lf 1187857) (lf 102265520603160) (lf 107758314192964) (lf 1187857)) (node (lf 101717107957911) (lf 954848890963263516) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332377) (lf 1004400584847409194) (lf 53332287332377) (lf 53332287332377)) (node (lf 16846250203) (lf 8560090972305744085012) (lf 16846250203) (lf 16846250203))) (node (node (lf 84626873552489231146975240) (lf 12215148598) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 139101174472861) (lf 102266795671606) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892581) (lf 1004410481391730744) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 972880879511109668) (lf 3162371) (lf 3162371))) (node (node (lf 2214830105) (lf 1135023667417153620) (lf 2214830105) (lf 2214830105)) (node (lf 58829979639883) (lf 981901273442500692) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742795) (lf 1062968266563772504) (lf 7315742795) (lf 7315742795)) (node (lf 3440955) (lf 11946131506) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 12617220156) (lf 1106053)) (node (lf 1400995) (lf 864770297587499024) (lf 1400995) (lf 1400995)) (node (lf 129755929673868) (lf 74773166325768) (lf 129755929673868) (lf 129755929673868)) (node (lf 1639378441600868452) (lf 8707529810309797806088) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 5033385995) (lf 3252619) (lf 972875382221635634) (lf 5033385995)) (node (lf 1071961176664227982) (lf 14227767320) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995510293) (lf 1826852) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131093) (lf 9002839847275296391180) (lf 8121131093) (lf 8121131093))) (node (node (lf 10403094675) (lf 837759151358033948) (lf 1098993765584699474) (lf 10403094675)) (node (lf 8120705081) (lf 12886310976) (lf 8120705081) (lf 8120705081)) (node (lf 138003407855819) (lf 14966882372) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719037) (lf 8707809040083765051412) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8043618171440365453450) (lf 102265520914490) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557171361) (lf 138551351017536) (lf 106115557171361) (lf 106115557171361)) (node (lf 7852630117) (lf 1004421477313478724) (lf 7852630117) (lf 7852630117)) (node (lf 3490065) (lf 134148203872292) (lf 3490065) (lf 3490065)))) (node (node (node (lf 872488965) (lf 3162451) (lf 134153707094086) (lf 872488965)) (node (lf 12416508041) (lf 94567664648208) (lf 12416508041) (lf 12416508041)) (node (lf 1071978770998018190) (lf 1099000913752653832) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1957999) (lf 127552476479496) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720907) (lf 3506559) (lf 101161244426296) (lf 86321394720907)) (node (lf 4094058533) (lf 8053850136) (lf 4094058533) (lf 4094058533)) (node (lf 9002984002601856041108) (lf 122609640030244) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986667575) (lf 945837291111481364) (lf 7986667575) (lf 7986667575))) (node (node (lf 5704491029) (lf 107212853674012) (lf 5704491029) (lf 5704491029)) (node (lf 138001394393259) (lf 113261241172046) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718556701) (lf 1564764) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105567) (lf 655396) (lf 2105567) (lf 2105567))) (node (node (lf 103914386137229) (lf 13826023502) (lf 103914386137229) (lf 103914386137229)) (node (lf 1728707) (lf 138552693194836) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 1099000917913403462) (lf 7047274535) (lf 7047274535)) (node (lf 3473695) (lf 11140726822) (lf 3473695) (lf 3473695)))) (node (node (node (lf 882786900221427845) (lf 3318163) (lf 14496268376) (lf 882786900221427845)) (node (lf 129205167038635) (lf 9298140877041540218896) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410953392339) (lf 1062926485121916940) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129856913489) (lf 9002983960264349253640) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5301739535) (lf 927831143100301328) (lf 972880879511273532) (lf 5301739535)) (node (lf 11363464596172407341076) (lf 113260167282716) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 9076798002144061571270) (lf 1004406082137194534) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445145505848) (lf 118757188632596) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14429642899) (lf 119859855065178) (lf 14429642899) (lf 14429642899)) (node (lf 4362575901) (lf 138550008840288) (lf 4362575901) (lf 4362575901)) (node (lf 106390194929471084095537232) (lf 882810542271004722) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8658067553) (lf 1098976173398310948) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319055) (lf 113260637192270) (lf 1319055) (lf 1319055)) (node (lf 12027736546106338197510) (lf 7896161339924160348238) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196226605860044900) (lf 134153237332048) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326251) (lf 7453313361573549899818) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355901063) (lf 3309929) (lf 846774591849726002) (lf 13355901063)) (node (lf 1062952877763674252) (lf 11543707672) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48933972369477) (lf 1004413777510744084) (lf 48933972369477) (lf 48933972369477)) (node (lf 8255332435) (lf 97865930522636) (lf 8255332435) (lf 8255332435))) (node (node (lf 10035389081661512728584) (lf 1597464) (lf 9002956971651933814852) (lf 10035389081661512728584)) (node (lf 135802102669463) (lf 981870488727535644) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691900403601495457816) (lf 891817740988891178) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 2072701) (lf 828743701471100948) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107194376) (lf 981891933365026870) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1135012671898730652) (lf 12214599734) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876131) (lf 1004421476508172344) (lf 1876131) (lf 1876131)) (node (lf 3260675) (lf 1098981670956531748) (lf 3260675) (lf 3260675))) (node (node (lf 2214797329) (lf 119857706958938) (lf 2214797329) (lf 2214797329)) (node (lf 12175328513094792527882) (lf 1135023662652194900) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040960235) (lf 129749620613212) (lf 16040960235) (lf 16040960235)) (node (lf 3375425) (lf 103366441533496) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 108864805060676) (lf 1597573)) (node (lf 10846928735012479320070) (lf 85771570872336) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1695823) (lf 12818907144) (lf 1695823) (lf 1695823)) (node (lf 16980484331) (lf 882780298319003656) (lf 16980484331) (lf 16980484331))) (node (node (lf 11476770955) (lf 3506553) (lf 7969840217733447778360) (lf 11476770955)) (node (lf 133603213631667) (lf 16107044888) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704738771155) (lf 122607894986788) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664576213) (lf 76971988615180) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161207443) (lf 13087506460) (lf 9003074085033454960744) (lf 14161207443)) (node (lf 12886417590) (lf 105564659777600) (lf 12886417590) (lf 12886417590)) (node (lf 1126021967331868826) (lf 13557555274) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9445872513900345131196) (lf 1062930883168403476) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 51131384569877) (lf 107214866939962) (lf 51131384569877) (lf 51131384569877)) (node (lf 1153027620231151800) (lf 116562057658446) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564517) (lf 1099000917779185732) (lf 7852564517) (lf 7852564517)) (node (lf 3326229) (lf 1098993765584617508) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409392645) (lf 3342675) (lf 134153975529546) (lf 1409392645)) (node (lf 12349390984) (lf 819734305072136208) (lf 12349390984) (lf 12349390984)) (node (lf 62127843434513) (lf 860280996711710732) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194347) (lf 7453286321284087955464) (lf 16175194347) (lf 16175194347))) (node (node (lf 11610988683) (lf 11544059971) (lf 9002956965054864048184) (lf 11610988683)) (node (lf 7852154917) (lf 11544002588) (lf 7852154917) (lf 7852154917)) (node (lf 48934106587207) (lf 6376095780) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781943) (lf 1062930883167944724) (lf 16577781943) (lf 16577781943))) (node (node (lf 85771907383428) (lf 107214598930486) (lf 85771907383428) (lf 85771907383428)) (node (lf 7010609527555859234970) (lf 1080980470345105492) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12839492372788973043740) (lf 15570821224) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056415) (lf 15570108452) (lf 2056415) (lf 2056415))) (node (node (lf 846764701413228684) (lf 14631329882) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1459221259480481796) (lf 14362280022) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577798375) (lf 1004421477716131914) (lf 16577798375) (lf 16577798375)) (node (lf 3195173) (lf 134151559610406) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3473761) (lf 15570108508) (lf 2617319431)) (node (lf 6862972516324592599178) (lf 10469212184) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410819158163) (lf 122605478903828) (lf 120410819158163) (lf 120410819158163)) (node (lf 132507192107241) (lf 81373255860236) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745239183) (lf 89619862126608) (lf 7969939299124273365052) (lf 11745239183)) (node (lf 31339772796967) (lf 10469769244) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 122606687223846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615675) (lf 134150351650836) (lf 8389615675) (lf 8389615675))) (node (node (lf 963870385950048390) (lf 131954482970736) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115557187757) (lf 7084369475098456277038) (lf 106115557187757) (lf 106115557187757)) (node (lf 843877) (lf 1004418177570586674) (lf 843877) (lf 843877)) (node (lf 8658034753) (lf 101160438923300) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269903) (lf 1135020366734786638) (lf 1269903) (lf 1269903)) (node (lf 127007486173319) (lf 8855401038958056620110) (lf 127007486173319) (lf 127007486173319)) (node (lf 1621361844068098150) (lf 1044950569250971730) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3391797) (lf 9002983978956046925866) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13745036271623) (lf 3244397) (lf 9002857882564526833714) (lf 13745036271623)) (node (lf 25841409253391) (lf 95665565057048) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327672045651) (lf 1004421474092253204) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662547) (lf 111060070252556) (lf 16443662547) (lf 16443662547))) (node (node (lf 720655664502898824) (lf 117658683621400) (lf 8707908145663846449220) (lf 720655664502898824)) (node (lf 9076653869361651925158) (lf 864791195556511798) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564376788) (lf 1004418177033715754) (lf 14564376788) (lf 14564376788)) (node (lf 68727329366077) (lf 7969840197942238478356) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107127827) (lf 107214598504502) (lf 6107127827) (lf 6107127827)) (node (lf 516155) (lf 954863184614424630) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 1004410481660166204) (lf 1892515) (lf 1892515)) (node (lf 3326211) (lf 1044942872669356068) (lf 3326211) (lf 3326211))) (node (node (lf 6509830161) (lf 1135026965952036954) (lf 6509830161) (lf 6509830161)) (node (lf 13893197963) (lf 1080983764853325914) (lf 13893197963) (lf 13893197963)) (node (lf 16040943819) (lf 5460866824533992112136) (lf 16040943819) (lf 16040943819)) (node (lf 3506497) (lf 12348686392) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 129754720993336) (lf 155653)) (node (lf 105563922071696) (lf 138551552344160) (lf 105563922071696) (lf 105563922071696)) (node (lf 8634058124478159274122) (lf 122606687084582) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224444023324234301610) (lf 666607514057605128) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731907719) (lf 3457393) (lf 7969903264829696196658) (lf 9731907719)) (node (lf 96218744414351) (lf 100063611633688) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133264076869) (lf 1098959680724262932) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846315699) (lf 127552744914956) (lf 16846315699) (lf 16846315699))) (node (node (lf 1204243) (lf 13087211544) (lf 9002983996548232970314) (lf 1204243)) (node (lf 4362543159) (lf 12483657786) (lf 4362543159) (lf 4362543159)) (node (lf 67626206978131) (lf 12819251250) (lf 67626206978131) (lf 67626206978131)) (node (lf 114852675792889672658288700) (lf 9002893894868871446548) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550643867) (lf 13087752250) (lf 12550643867) (lf 12550643867)) (node (lf 1564855) (lf 131953878499386) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 1098983325056270396) (lf 1990819) (lf 1990819)) (node (lf 3178765) (lf 1098987168514752548) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204363) (lf 3359055) (lf 127556503011396) (lf 1204363)) (node (lf 11745419399) (lf 864785696119324688) (lf 11745419399) (lf 11745419399)) (node (lf 100949364644900102929432590) (lf 122604673957896) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980517101) (lf 97865662087176) (lf 16980517101) (lf 16980517101))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 9002893914660080746552) (lf 7453250302387237781643)) (node (lf 1089971177395601554) (lf 116556286296088) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704738771141) (lf 108858027065380) (lf 134704738771141) (lf 134704738771141)) (node (lf 134706416615636) (lf 801722100888141844) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1220629) (lf 963877533110681628) (lf 1220629) (lf 1220629)) (node (lf 94902964506261946789871642) (lf 14228488276) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 53332555816989) (lf 778320) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056887) (lf 972870983906312228) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736230924) (lf 927847087293972544) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 565315) (lf 13825409102) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 1004418178912763974) (lf 16443613413) (lf 16443613413)) (node (lf 3375389) (lf 134148203970596) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 15838576720) (lf 4630814725)) (node (lf 32438747488267) (lf 116557896908816) (lf 32438747488267) (lf 32438747488267)) (node (lf 1728595) (lf 1004411577950584844) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 7748515291257270468616) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537279629) (lf 734172510832263184) (lf 7748515319844572790844) (lf 10537279629)) (node (lf 3825508373) (lf 1080958479038808092) (lf 3825508373) (lf 3825508373)) (node (lf 103367511432038939215052822) (lf 129757338239012) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528306077785) (lf 101165002326036) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 116558702747780) (lf 1597612) (lf 116558702747780) (lf 116558702747780)) (node (lf 1548349) (lf 117659287879766) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 16376127604) (lf 778319) (lf 778319)) (node (lf 1958111) (lf 882803388063301668) (lf 1958111) (lf 1958111))) (node (node (lf 778273) (lf 1335416) (lf 778273) (lf 778273)) (node (lf 15369543813) (lf 138553095848026) (lf 15369543813) (lf 15369543813)) (node (lf 16577781959) (lf 1099000918181838922) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 101166478721066) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597689991) (lf 3195235) (lf 134156257230956) (lf 9597689991)) (node (lf 103915460059277) (lf 95669054717976) (lf 103915460059277) (lf 103915460059277)) (node (lf 8929206034056162730178) (lf 14966489108) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140753663541484) (lf 828739301008506892) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13892706439) (lf 13087637528) (lf 1098981670956793916) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 8043735265026314502172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348761) (lf 1099000915765919782) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980598971) (lf 801722102901522452) (lf 16980598971) (lf 16980598971))) (node (node (lf 48929945329673) (lf 13087653934) (lf 48929945329673) (lf 48929945329673)) (node (lf 139100906021021) (lf 117659421818926) (lf 139100906021021) (lf 139100906021021)) (node (lf 843811) (lf 1099000916571226162) (lf 843811) (lf 843811)) (node (lf 17249050817) (lf 1098979471933243428) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564815) (lf 116561319559252) (lf 1564815) (lf 1564815)) (node (lf 1035945575395639430) (lf 963886874932985940) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 118753631895640) (lf 1925227) (lf 1925227)) (node (lf 3522871) (lf 11946033202) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548875) (lf 3162439) (lf 12617121852) (lf 548875)) (node (lf 352291) (lf 138549404860536) (lf 352291) (lf 352291)) (node (lf 15906414733) (lf 127556167467103) (lf 15906414733) (lf 15906414733)) (node (lf 1639371844329750628) (lf 7231790284410349322248) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 2885787659) (lf 3195253) (lf 7969939293626715226162) (lf 2885787659)) (node (lf 855780147877691534) (lf 105559559241752) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48933972254741) (lf 122606955348004) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566579) (lf 828739302619283468) (lf 8389566579) (lf 8389566579))) (node (node (lf 5570256915) (lf 107213927710748) (lf 134148203970640) (lf 5570256915)) (node (lf 66524816023607) (lf 102266124894266) (lf 66524816023607) (lf 66524816023607)) (node (lf 67626072629275) (lf 12617244732) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067245757) (lf 81370035126292) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12550627467) (lf 954870335869190202) (lf 12550627467) (lf 12550627467)) (node (lf 96718788228421268288241696) (lf 12885688384) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852597349) (lf 122608700489796) (lf 7852597349) (lf 7852597349)) (node (lf 3375377) (lf 115454224498724) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597587) (lf 3178833) (lf 118760544075846) (lf 1597587)) (node (lf 15503515783) (lf 981879286431170576) (lf 15503515783) (lf 15503515783)) (node (lf 1071978770998051014) (lf 122604674056200) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 15906676909) (lf 9127460872) (lf 15906676909) (lf 15906676909))) (node (node (lf 1206980094371930122) (lf 3359103) (lf 9002920936257845018680) (lf 1206980094371930122)) (node (lf 3825623077) (lf 119854821228568) (lf 3825623077) (lf 3825623077)) (node (lf 1098997070630109380) (lf 122609103093796) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8121147479) (lf 891794094777729044) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677893637) (lf 107212853477404) (lf 1677893637) (lf 1677893637)) (node (lf 103916399648923) (lf 16107536496) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057749) (lf 14497079384) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105595) (lf 13153894436) (lf 2105595) (lf 2105595))) (node (node (lf 88521223348365) (lf 107215269593152) (lf 88521223348365) (lf 88521223348365)) (node (lf 1614019) (lf 14227865684) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 1062958376529264710) (lf 7449944167) (lf 7449944167)) (node (lf 3522845) (lf 101166210285606) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3277149) (lf 127557442535506) (lf 10000375941)) (node (lf 96218878664843) (lf 9664659472) (lf 96218878664843) (lf 96218878664843)) (node (lf 102157552558725185994768402) (lf 972854491702034444) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8855513644349823500462) (lf 972852292208951304) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11611119757) (lf 864780748316999696) (lf 891816085681651772) (lf 11611119757)) (node (lf 7852236837) (lf 9297996768450533867548) (lf 7852236837) (lf 7852236837)) (node (lf 119311441649815) (lf 1004400584578973734) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955258445950943288) (lf 111060607123476) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3691175955) (lf 117659288232022) (lf 3691175955) (lf 3691175955)) (node (lf 4094124061) (lf 1135026964408533082) (lf 4094124061) (lf 4094124061)) (node (lf 53332555800657) (lf 1004403883919212594) (lf 53332555800657) (lf 53332555800657)) (node (lf 2105473) (lf 97862709297188) (lf 2105473) (lf 2105473))) (node (node (lf 86441664369572614215221262) (lf 16912449603) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 47834057990151) (lf 16107110512) (lf 47834057990151) (lf 47834057990151)) (node (lf 1908841) (lf 12818546768) (lf 1908841) (lf 1908841)) (node (lf 3162411) (lf 118758665027626) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208351879) (lf 3342691) (lf 7969822200036403380274) (lf 11208351879)) (node (lf 103365704237196) (lf 117659287601176) (lf 103365704237196) (lf 103365704237196)) (node (lf 8929206034056095482002) (lf 882810540257738772) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255348851) (lf 1062926485121433612) (lf 8255348851) (lf 8255348851))) (node (node (lf 44531361882121) (lf 107214866432024) (lf 1098986069003206724) (lf 44531361882121)) (node (lf 135802102669491) (lf 9298113862040845713436) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526426865689) (lf 846770194809847850) (lf 66526426865689) (lf 66526426865689)) (node (lf 16846250171) (lf 9002812830075578630164) (lf 16846250171) (lf 16846250171))) (node (node (lf 84628054252200188107210772) (lf 13087719478) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 139100905906333) (lf 7822284278442500816950) (lf 139100905906333) (lf 139100905906333)) (node (lf 1925349) (lf 1004411580903374904) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 103360267517988) (lf 3187075) (lf 3187075))) (node (node (lf 2214830097) (lf 981902379597906006) (lf 2214830097) (lf 2214830097)) (node (lf 50033081278475) (lf 981901275053113428) (lf 50033081278475) (lf 50033081278475)) (node (lf 7315742763) (lf 1062972122102333528) (lf 7315742763) (lf 7315742763)) (node (lf 3506491) (lf 127555295051826) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 127555966140476) (lf 1138821)) (node (lf 1466531) (lf 9663873040) (lf 1466531) (lf 1466531)) (node (lf 15839346828) (lf 122604673597448) (lf 15839346828) (lf 15839346828)) (node (lf 139104396091627) (lf 765686706262540296) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5033517067) (lf 3375481) (lf 9002983983354093436978) (lf 5033517067)) (node (lf 1466419) (lf 14362001432) (lf 1466419) (lf 1466419)) (node (lf 64327672045589) (lf 105015306240036) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389566565) (lf 846753701128798220) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013707411) (lf 878304192388087836) (lf 9003074072938827055186) (lf 12013707411)) (node (lf 8120639513) (lf 927847087897952320) (lf 8120639513) (lf 8120639513)) (node (lf 120410684874907) (lf 13289119814) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224653501) (lf 9002956945263654748180) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1286173) (lf 107214866743354) (lf 1286173) (lf 1286173)) (node (lf 141300197728441) (lf 954868682172563520) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693637) (lf 122608700588100) (lf 7315693637) (lf 7315693637)) (node (lf 3522833) (lf 972892974139195428) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409359877) (lf 3227987) (lf 13556645962) (lf 1409359877)) (node (lf 15637880999) (lf 1135001673762045968) (lf 15637880999) (lf 15637880999)) (node (lf 8781650092016033906830) (lf 666609717040283660) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 129751499767816) (lf 7584211023) (lf 7584211023))) (node (node (lf 95117487743115) (lf 3539327) (lf 1062950674377605176) (lf 95117487743115)) (node (lf 4094058517) (lf 138546787385368) (lf 4094058517) (lf 4094058517)) (node (lf 1098995421161226388) (lf 118753631862820) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880279) (lf 972858889278357524) (lf 16577880279) (lf 16577880279))) (node (node (lf 83418980732527781374738436) (lf 1134996726765027356) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 102816351084699) (lf 1080977171810222158) (lf 102816351084699) (lf 102816351084699)) (node (lf 12839492374438441861204) (lf 778332) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105535) (lf 14093533220) (lf 2105535) (lf 2105535))) (node (node (lf 6936696433977169445004) (lf 14228676692) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1613893) (lf 119861129461846) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 111063492853834) (lf 7986798663) (lf 7986798663)) (node (lf 3490079) (lf 118758396592166) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3375457) (lf 127557845188696) (lf 1105927)) (node (lf 129204227498123) (lf 1134986279256850448) (lf 129204227498123) (lf 129204227498123)) (node (lf 133605092925651) (lf 1099000914021089292) (lf 133605092925651) (lf 133605092925651)) (node (lf 62129722695761) (lf 1098953083654471688) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301985295) (lf 954852740864573456) (lf 103360267681852) (lf 5301985295)) (node (lf 11363716799950966112292) (lf 116558702215196) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 8191327264458147414166) (lf 1004410480183771174) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955257345633878072) (lf 9932865556) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12282159239) (lf 11544060000) (lf 12282159239) (lf 12282159239)) (node (lf 8389140541) (lf 131952939040880) (lf 8389140541) (lf 8389140541)) (node (lf 106390194929471084095537184) (lf 1004410480989077554) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067521) (lf 846777889042399268) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564833) (lf 113262784675918) (lf 1564833) (lf 1564833)) (node (lf 12027736550504384708614) (lf 8043735292514105196622) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196226605860044900) (lf 1004421478253002834) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359023) (lf 7969822195638356869162) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13356032135) (lf 3342697) (lf 7969840214434912895026) (lf 13356032135)) (node (lf 1062952877763674252) (lf 138550008840216) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327403610195) (lf 105013293219860) (lf 64327403610195) (lf 64327403610195)) (node (lf 7718199347) (lf 101164465455116) (lf 7718199347) (lf 7718199347))) (node (node (lf 79724190736521) (lf 113260637044760) (lf 972885277826285636) (lf 79724190736521)) (node (lf 100617327796375) (lf 9298140883638609985564) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564376788) (lf 1004411579963850794) (lf 14564376788) (lf 14564376788)) (node (lf 68727732084829) (lf 9002839851673342902292) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1269787) (lf 100066497658934) (lf 1269787) (lf 1269787)) (node (lf 1135011022429847708) (lf 131953610063926) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1925351) (lf 1062972119954849848) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 107757508788260) (lf 3285391) (lf 3285391))) (node (node (lf 4362346521) (lf 119859854442586) (lf 4362346521) (lf 4362346521)) (node (lf 12175328519691862294538) (lf 1135023662652391508) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846266603) (lf 129757338239068) (lf 16846266603) (lf 16846266603)) (node (lf 3408193) (lf 107764488110136) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3244363) (lf 13153992772) (lf 1138823)) (node (lf 10847144912193109418018) (lf 7822122127965194256400) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535523139655) (lf 1004400582565707784) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906726061) (lf 909801896485879816) (lf 15906726061) (lf 15906726061))) (node (node (lf 13624254603) (lf 3539321) (lf 846777891189915704) (lf 13624254603)) (node (lf 133602945163411) (lf 983064) (lf 133602945163411) (lf 133602945163411)) (node (lf 119311307530389) (lf 105015977410596) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664461525) (lf 972854491500707852) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12013756563) (lf 927831143905607708) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 1080969475228827712) (lf 1531963) (lf 1531963)) (node (lf 1126021967331803290) (lf 13556768842) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1153060609606975676) (lf 11140382756) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 51131384569869) (lf 1135009371618508858) (lf 51131384569869) (lf 51131384569869)) (node (lf 9445602264933595545760) (lf 117661569302606) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6778560549) (lf 909835989198389318) (lf 6778560549) (lf 6778560549)) (node (lf 3408153) (lf 118753430536228) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 14093533264) (lf 2483134469)) (node (lf 15570763942) (lf 105562780467216) (lf 15570763942) (lf 15570763942)) (node (lf 62128917192721) (lf 1004396184787566604) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194343) (lf 801715505831755784) (lf 16175194343) (lf 16175194343))) (node (node (lf 86321394720901) (lf 105564055560256) (lf 8707836081472738623544) (lf 86321394720901)) (node (lf 7852154901) (lf 927836091707932700) (lf 7852154901) (lf 7852154901)) (node (lf 65426915254343) (lf 14966030372) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577650871) (lf 1098959680723779604) (lf 16577650871) (lf 16577650871))) (node (node (lf 954848892909928580) (lf 102266125443130) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150620029098) (lf 116559776251988) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826911) (lf 15570108511) (lf 1826911) (lf 1826911)) (node (lf 2056383) (lf 15838576676) (lf 2056383) (lf 2056383))) (node (node (lf 846763051944411276) (lf 1335392) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11953940565910645915652) (lf 138552827412566) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257863) (lf 122609103241290) (lf 15638257863) (lf 15638257863)) (node (lf 3227941) (lf 828753596270444582) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764803079) (lf 3490145) (lf 15838576732) (lf 4764803079)) (node (lf 8633913991695816810658) (lf 981870486713761816) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 133604958691475) (lf 1004393986301149204) (lf 133604958691475) (lf 133604958691475)) (node (lf 141303419347177) (lf 6789068428839538032652) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13892722831) (lf 107212048367632) (lf 9002956967253887303740) (lf 13892722831)) (node (lf 30239992635415) (lf 131951865233436) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 1004418176765280294) (lf 1777753) (lf 1777753)) (node (lf 8255135803) (lf 6789203541226405904404) (lf 8255135803) (lf 8255135803))) (node (node (lf 13745439023113) (lf 11544060024) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115557187741) (lf 100067235512366) (lf 106115557187741) (lf 106115557187741)) (node (lf 876645) (lf 1004421476105519154) (lf 876645) (lf 876645)) (node (lf 8657969249) (lf 945857082320945188) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564827) (lf 1135020368882270286) (lf 1564827) (lf 1564827)) (node (lf 127008023044231) (lf 963883578008715342) (lf 127008023044231) (lf 127008023044231)) (node (lf 1621361844068098148) (lf 1062964968028889170) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3359031) (lf 101167015591986) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9739988966106397196292) (lf 3309933) (lf 882803388868755506) (lf 9739988966106397196292)) (node (lf 61026049810471) (lf 864791188308672536) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995624981) (lf 81370236551188) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662515) (lf 9395896332) (lf 16443662515) (lf 16443662515))) (node (node (lf 79724123619464) (lf 117660831105048) (lf 9003056050843736145988) (lf 79724123619464)) (node (lf 9076653869361651925142) (lf 12215222326) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777878) (lf 122606955757610) (lf 1777878) (lf 1777878)) (node (lf 68727329235005) (lf 8560136008302017871892) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107389979) (lf 1135007172595253302) (lf 6107389979) (lf 6107389979)) (node (lf 516151) (lf 100063611977782) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 1004411581171810364) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 1062957271447273508) (lf 3178761) (lf 3178761))) (node (node (lf 6510092321) (lf 131954482479200) (lf 6510092321) (lf 6510092321)) (node (lf 15772377291) (lf 119854821277786) (lf 15772377291) (lf 15772377291)) (node (lf 16040943787) (lf 630578717038575624) (lf 16040943787) (lf 16040943787)) (node (lf 3522881) (lf 115461069619256) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90119) (lf 3260741) (lf 134152767569976) (lf 90119)) (node (lf 1335331) (lf 131954482544752) (lf 1335331) (lf 1335331)) (node (lf 15906463941) (lf 122607492390962) (lf 15906463941) (lf 15906463941)) (node (lf 1941613) (lf 81372987424776) (lf 1941613) (lf 1941613))) (node (node (lf 9731907717) (lf 3482023) (lf 972875381953134642) (lf 9731907717)) (node (lf 131403384971431) (lf 12482723864) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672078421) (lf 1099000914557960212) (lf 64327672078421) (lf 64327672078421)) (node (lf 16309182643) (lf 129751768203276) (lf 16309182643) (lf 16309182643))) (node (node (lf 1812111379) (lf 138549404860440) (lf 118753430536272) (lf 1812111379)) (node (lf 3825655833) (lf 927843789363068986) (lf 3825655833) (lf 3825655833)) (node (lf 51133398278171) (lf 14966734898) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792889672121417788) (lf 9002902902068126203924) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698127515) (lf 927843788759089210) (lf 14698127515) (lf 14698127515)) (node (lf 1564847) (lf 12483231802) (lf 1564847) (lf 1564847)) (node (lf 8929278100447367282850) (lf 1004411581708681284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244301) (lf 111056043720740) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3457359) (lf 129755526299716) (lf 1335435)) (node (lf 15503581351) (lf 11543904272) (lf 15503581351) (lf 15503581351)) (node (lf 131405532717255) (lf 1004418174752014344) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104396091565) (lf 101164197019656) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1155085) (lf 3416479) (lf 891813886658396216) (lf 1155085)) (node (lf 1089973376418857106) (lf 1135023662652096536) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 119311307415701) (lf 122608834625572) (lf 119311307415701) (lf 119311307415701)) (node (lf 1135041812513980628) (lf 828743699055018004) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1946329107) (lf 981874339434151964) (lf 1946329107) (lf 1946329107)) (node (lf 94905178124558541550665754) (lf 14362706006) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605909) (lf 1826896) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007735) (lf 11945787428) (lf 1007735) (lf 1007735))) (node (node (lf 86322065875085) (lf 981890282822516800) (lf 86322065875085) (lf 86322065875085)) (node (lf 581699) (lf 138552290541646) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 1004421477447696454) (lf 15906676933) (lf 15906676933)) (node (lf 3391773) (lf 1062977062656868388) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3490139) (lf 16375513168) (lf 9463472261)) (node (lf 10994736874783047434250) (lf 119856431841296) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 63228026216531) (lf 122604942393356) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040911055) (lf 7969876220142187741192) (lf 16040911055) (lf 16040911055))) (node (node (lf 11611021453) (lf 94568939913232) (lf 7969876248729490063420) (lf 11611021453)) (node (lf 7852204069) (lf 1135001674567352348) (lf 7852204069) (lf 7852204069)) (node (lf 119311441748167) (lf 134153237332004) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528306077753) (lf 103364025614356) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1237015) (lf 113261241720910) (lf 1237015) (lf 1237015)) (node (lf 4362575931) (lf 119858310938714) (lf 4362575931) (lf 4362575931)) (node (lf 1827035) (lf 16375513183) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 891810587452260388) (lf 1958079) (lf 1958079))) (node (node (lf 221207) (lf 1597560) (lf 221207) (lf 221207)) (node (lf 1026937276495052932) (lf 16107044960) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781927) (lf 115461539381328) (lf 16577781927) (lf 16577781927)) (node (lf 3211559) (lf 103365502009386) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134560903) (lf 3228003) (lf 6936804531906789441586) (lf 10134560903)) (node (lf 130304812884139) (lf 100067101294616) (lf 130304812884139) (lf 130304812884139)) (node (lf 8043744303020015894674) (lf 860285395295158292) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140753663541480) (lf 76971182948364) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13892968591) (lf 107214061027352) (lf 7969903274725300846660) (lf 13892968591)) (node (lf 93696104730989123407757334) (lf 954848889352650780) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426882073) (lf 12819185706) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846315739) (lf 7748434233061047418900) (lf 16846315739) (lf 16846315739))) (node (node (lf 48932092846101) (lf 107214061633582) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115557073053) (lf 11677728814) (lf 106115557073053) (lf 106115557073053)) (node (lf 942187) (lf 860290895269298232) (lf 942187) (lf 942187)) (node (lf 17248952513) (lf 882808885621522468) (lf 17248952513) (lf 17248952513))) (node (node (lf 1826959) (lf 116556286296099) (lf 1826959) (lf 1826959)) (node (lf 8486466157489704943750) (lf 963886876543598676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449976939) (lf 122610042765400) (lf 7449976939) (lf 7449976939)) (node (lf 3359035) (lf 115460666966066) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 115461338054716) (lf 286739)) (node (lf 417827) (lf 138551552344184) (lf 417827) (lf 417827)) (node (lf 15839346884) (lf 860268901815189512) (lf 15839346884) (lf 15839346884)) (node (lf 1639378441600868458) (lf 666607517010395144) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 5033271307) (lf 3277173) (lf 8707809056576439468082) (lf 5033271307)) (node (lf 1071961176664260774) (lf 105561169854488) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327403610133) (lf 1564708) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727597867093) (lf 7969822179145682452492) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5570453523) (lf 819744752848519196) (lf 972892974407680082) (lf 5570453523)) (node (lf 66524279136281) (lf 1080966176693944378) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357961242) (lf 13154902084) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067180221) (lf 1098959680724140052) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14698111115) (lf 963877535123947578) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705601568) (lf 131954281152576) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047258181) (lf 1004418178778546244) (lf 7047258181) (lf 7047258181)) (node (lf 3408145) (lf 118753162035236) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7158066364012550996100) (lf 3211601) (lf 13288308806) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 94567664451600) (lf 100617059360903) (lf 100617059360903)) (node (lf 999912930287337614) (lf 1062924286098661384) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980484269) (lf 118756383326216) (lf 16980484269) (lf 16980484269))) (node (node (lf 1206980094170578948) (lf 3383707) (lf 945857082321141816) (lf 1206980094170578948)) (node (lf 3825623061) (lf 1135026961187029016) (lf 3825623061) (lf 3825623061)) (node (lf 972894631594852500) (lf 115461539381284) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147447) (lf 909808493555646484) (lf 8121147447) (lf 8121147447))) (node (node (lf 5704458261) (lf 1080971123422527516) (lf 5704458261) (lf 5704458261)) (node (lf 138001394393267) (lf 1409144) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555767837) (lf 14496292952) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105591) (lf 13288128548) (lf 2105591) (lf 2105591))) (node (node (lf 103914654638229) (lf 1135012670153392192) (lf 103914654638229) (lf 103914654638229)) (node (lf 1630403) (lf 131955623329876) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 1062958370959122502) (lf 7986815079) (lf 7986815079)) (node (lf 3359007) (lf 103365233573926) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221601413) (lf 3293533) (lf 129756465823826) (lf 13221601413)) (node (lf 129204361732267) (lf 138548129792016) (lf 129204361732267) (lf 129204361732267)) (node (lf 102158438002440724053245970) (lf 1004421473555382284) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1974385) (lf 7969939270536971042824) (lf 1974385) (lf 1974385))) (node (node (lf 6346382602072256233604) (lf 10939924496) (lf 7969903270327254335548) (lf 6346382602072256233604)) (node (lf 7852236821) (lf 105563585773596) (lf 7852236821) (lf 7852236821)) (node (lf 135804250415255) (lf 860288695038050342) (lf 135804250415255) (lf 135804250415255)) (node (lf 113643749955258445950812216) (lf 9932767252) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5838921751) (lf 117660831809622) (lf 5838921751) (lf 5838921751)) (node (lf 8389107771) (lf 131952938975328) (lf 8389107771) (lf 8389107771)) (node (lf 70925010313305) (lf 860290894866645042) (lf 70925010313305) (lf 70925010313305)) (node (lf 8658067577) (lf 1044932977064558628) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319067) (lf 16913031292) (lf 1319067) (lf 1319067)) (node (lf 12027736550504854511682) (lf 138554572243056) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 66528037642343) (lf 14966030416) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244331) (lf 11409260586) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355835527) (lf 3178857) (lf 9002839868166017318962) (lf 13355835527)) (node (lf 129754989961386) (lf 119858310889496) (lf 129754989961386) (lf 129754989961386)) (node (lf 1744981) (lf 1004410478975811604) (lf 1744981) (lf 1744981)) (node (lf 7852679251) (lf 1098955282677268492) (lf 7852679251) (lf 7852679251))) (node (node (lf 44532435656717) (lf 107215269134360) (lf 7969939303522319876164) (lf 44532435656717)) (node (lf 101717107859607) (lf 8043744272225569259548) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769369) (lf 1004406082405629994) (lf 66526963769369) (lf 66526963769369)) (node (lf 16846119099) (lf 6936804515414115024916) (lf 16846119099) (lf 16846119099))) (node (node (lf 84628054252196339615170568) (lf 927841589735833654) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 864795044787617948) (lf 864791192066850870) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1990885) (lf 122607895183416) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 1044938474622779428) (lf 3219847) (lf 3219847))) (node (node (lf 4362346525) (lf 117660831187030) (lf 4362346525) (lf 4362346525)) (node (lf 12175328519692063694914) (lf 9298140914424935563348) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255266891) (lf 1099000919121363032) (lf 8255266891) (lf 8255266891)) (node (lf 3522875) (lf 129754318340146) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 129754989428796) (lf 1204357)) (node (lf 1315106069256880132) (lf 79171279847440) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 129755929673868) (lf 1004393985495842824) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175177963) (lf 9127100424) (lf 16175177963) (lf 16175177963))) (node (node (lf 9597722763) (lf 3424633) (lf 1098976173398655026) (lf 9597722763)) (node (lf 3959873587) (lf 14630469656) (lf 3959873587) (lf 3959873587)) (node (lf 64327135043605) (lf 122607492284452) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566549) (lf 7969840193544191967244) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161191059) (lf 864780749122306076) (lf 1098997064119582808) (lf 14161191059)) (node (lf 66524816023577) (lf 954868685662224448) (lf 66524816023577) (lf 66524816023577)) (node (lf 1126021967331868874) (lf 13288333382) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 139104664527037) (lf 972858889547218964) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 33537050976269) (lf 1080966176089964602) (lf 33537050976269) (lf 33537050976269)) (node (lf 141300197728417) (lf 1080969471202164800) (lf 141300197728417) (lf 141300197728417)) (node (lf 7315693605) (lf 1044942872669577284) (lf 7315693605) (lf 7315693605)) (node (lf 3178773) (lf 115454895603748) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 3277139) (lf 118760812511306) (lf 2483101701)) (node (lf 15637733513) (lf 7084369458605781860368) (lf 15637733513) (lf 15637733513)) (node (lf 62128917192783) (lf 105012755988492) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584210991) (lf 134149546344456) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731940491) (lf 89620667195420) (lf 1098979471933440056) (lf 9731940491)) (node (lf 7852236851) (lf 131949449314328) (lf 7852236851) (lf 7852236851)) (node (lf 1098997070629994644) (lf 122610042732580) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16577880247) (lf 81370034765844) (lf 16577880247) (lf 16577880247))) (node (node (lf 117108525670547) (lf 1135014318951071772) (lf 117108525670547) (lf 117108525670547)) (node (lf 138001260109995) (lf 981901278542774356) (lf 138001260109995) (lf 138001260109995)) (node (lf 12839366271999406669852) (lf 1826908) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2056439) (lf 14496235556) (lf 2056439) (lf 2056439))) (node (node (lf 720662262378037388) (lf 14362632278) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1459221260487139394) (lf 14362083414) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 6912794663) (lf 122609103142986) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 11140825126) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 129756868477016) (lf 1006706695)) (node (lf 102816082649227) (lf 94568469200920) (lf 102816082649227) (lf 102816082649227)) (node (lf 118211795902611) (lf 105013292859412) (lf 118211795902611) (lf 118211795902611)) (node (lf 13577380161132323242064) (lf 9003074032256896827400) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9731956875) (lf 963859940119330832) (lf 1044938474622943292) (lf 9731956875)) (node (lf 11363716799950966112276) (lf 117658213859356) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 9076798002144061571222) (lf 1004411579695415334) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056315) (lf 127553281785876) (lf 2056315) (lf 2056315))) (node (node (lf 14429642887) (lf 13087637600) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311901) (lf 1135039059036438640) (lf 68723839311901) (lf 68723839311901)) (node (lf 106390194929471084095471648) (lf 1004411580500721714) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034801) (lf 882806686598234148) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826977) (lf 1080977173353726030) (lf 1826977) (lf 1826977)) (node (lf 127008023109831) (lf 954876377143345230) (lf 127008023109831) (lf 127008023109831)) (node (lf 1621357445551800420) (lf 115455097012306) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3522863) (lf 7969840210036866383914) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7305658333200028598407) (lf 3178861) (lf 846774592655032370) (lf 7305658333200028598407)) (node (lf 129754989961356) (lf 819750793317302296) (lf 129754989961356) (lf 129754989961356)) (node (lf 48933972369429) (lf 122605479264276) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577896691) (lf 103363488743436) (lf 16577896691) (lf 16577896691))) (node (node (lf 88520417976457) (lf 113262784528408) (lf 9002983993249698086980) (lf 88520417976457)) (node (lf 135801968418983) (lf 1134992876326617116) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564376788) (lf 1004413778987139114) (lf 14564376788) (lf 14564376788)) (node (lf 70926889558109) (lf 7231970434992514236436) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 3959660571) (lf 107214598307894) (lf 3959660571) (lf 3959660571)) (node (lf 1135012671898615964) (lf 12214796342) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1990887) (lf 1098983324787834936) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 945863679390810148) (lf 3293443) (lf 3293443))) (node (node (lf 6509830169) (lf 119859854639194) (lf 6509830169) (lf 6509830169)) (node (lf 14698537163) (lf 981902372954128470) (lf 14698537163) (lf 14698537163)) (node (lf 15906726091) (lf 134155384815708) (lf 15906726091) (lf 15906726091)) (node (lf 3440961) (lf 108863999754296) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3260747) (lf 115461874925636) (lf 1204359)) (node (lf 10847144907794593103878) (lf 8043483056850111528976) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 61028197556295) (lf 882810539452432392) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091621) (lf 74772964999176) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476787339) (lf 3187075) (lf 9002857885863061717048) (lf 11476787339)) (node (lf 133603213598867) (lf 16912449560) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704470319301) (lf 122608163455012) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135041812513980628) (lf 8707908114877520871436) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14161240211) (lf 927848736091652124) (lf 14161240211) (lf 14161240211)) (node (lf 33539064487979) (lf 105564659974208) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956382669815962) (lf 14966931530) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606910140) (lf 801731996492808228) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 85835946946058649289785356) (lf 1135014320964337722) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1153027620231151776) (lf 119860592590926) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15906709733) (lf 1004413780866187334) (lf 15906709733) (lf 15906709733)) (node (lf 3424537) (lf 1062968266563715108) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630618117) (lf 3539287) (lf 14496235600) (lf 4630618117)) (node (lf 15570616456) (lf 864770299735310352) (lf 15570616456) (lf 15570616456)) (node (lf 1513271053890756686) (lf 12818939916) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16175194319) (lf 8707664918298619166728) (lf 16175194319) (lf 16175194319))) (node (node (lf 95117487743109) (lf 13087211555) (lf 9002983986652628320312) (lf 95117487743109)) (node (lf 4094107685) (lf 954857689472204828) (lf 4094107685) (lf 4094107685)) (node (lf 48934106488855) (lf 127550328922148) (lf 48934106488855) (lf 48934106488855)) (node (lf 1112522164304265398) (lf 91269397528596) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 116558702747794) (lf 107214867365946) (lf 116558702747794) (lf 116558702747794)) (node (lf 9224227824150620029082) (lf 1135023665873649748) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 794719) (lf 15571083368) (lf 794719) (lf 794719)) (node (lf 2023663) (lf 16375513124) (lf 2023663) (lf 2023663))) (node (node (lf 846764701413179532) (lf 1597536) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 11953940565910645915652) (lf 14630518874) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257831) (lf 1044946171204460618) (lf 15638257831) (lf 15638257831)) (node (lf 3260709) (lf 9002857875967457067046) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617434119) (lf 3514795) (lf 16375513180) (lf 2617434119)) (node (lf 8633859947400709554314) (lf 85768349646872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 133605361377491) (lf 765693306889125908) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153054011731837160) (lf 666609716033650700) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11745222795) (lf 1134996725959720976) (lf 972880879779774524) (lf 11745222795)) (node (lf 65424633258023) (lf 10469965852) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526426882133) (lf 1004421475300212774) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980599027) (lf 6936777493816350752788) (lf 16980599027) (lf 16980599027))) (node (node (lf 48929945346069) (lf 13087637624) (lf 48929945346069) (lf 48929945346069)) (node (lf 139101174472891) (lf 819750797746552878) (lf 139101174472891) (lf 139101174472891)) (node (lf 876647) (lf 105015306584114) (lf 876647) (lf 876647)) (node (lf 8657969217) (lf 972878680487821348) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826971) (lf 963886881576763476) (lf 1826971) (lf 1826971)) (node (lf 1035945575865442498) (lf 113257751511118) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175145191) (lf 1062972121699680338) (lf 16175145191) (lf 16175145191)) (node (lf 3408183) (lf 103366038880306) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1188959098322862084) (lf 3342701) (lf 7969876243231931924530) (lf 1188959098322862084)) (node (lf 11142112669538808283150) (lf 12214255640) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327135158341) (lf 122605479362580) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 115458116829196) (lf 16577880275) (lf 16577880275))) (node (node (lf 87970662170764) (lf 119859854393368) (lf 9003074065242245660740) (lf 87970662170764)) (node (lf 9076653869361651826838) (lf 100067101835318) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777876) (lf 1062942977796333610) (lf 1777876) (lf 1777876)) (node (lf 68726792364093) (lf 9002857866071852417044) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85232590957988797898440714) (lf 1135014320695902262) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 516143) (lf 1080963974181027894) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 1004413780195098684) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 1098986069003108388) (lf 3211529) (lf 3211529))) (node (node (lf 10805813393) (lf 10939727968) (lf 10805813393) (lf 10805813393)) (node (lf 14698504331) (lf 1135026961187078234) (lf 14698504331) (lf 14698504331)) (node (lf 16846250187) (lf 76974940848136) (lf 16846250187) (lf 16846250187)) (node (lf 3547567) (lf 118759604551736) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p33403 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4602928c5a10d41493e3208666a49b05b4925c8590f3f22643cf52499e7e491e37c8f38a48b045c0a152438aee1a823f0c8990fc1490603681e8a47f06140da523d84020e7a91dc6150c3e161a91cc74b051607a21f3c0750b920f9a91bc0e301be00ba1dec3a5077948d629f87610aa944de76a9013032e3a0a788c18d226d3c067888475091e122c7804f119e22120c23f8f029e233c4424b90ee88d30ecc2345233870e036c8b4523182ee0682917c1f110c206843d6c7ff0f5948860fe9220a45b1b9419e45598a7e15621e3c04b078d48ae31e863b0b0d48a642c88979132225a913c72f0e6e1c62234c68708d1489677f90dd0902432a234c12108d1488e3b191b52432161a910c53f0ec215548e0838ea43f0ec43018586867f0e0c19f47d38fe21f4a90ed21d08f211c47bc521d9f2a12147bb521b8a9213e2232c5470a92119290cc5c70b861d2a90bc3b3022e11a290ac6e5067d46d63b191b4a4271d941ce5211876611a23c0c8530f01483e1d785bd07c548360688282a41707fc1b2920686830e0c1a0520987061b941a05207830a06ea902c60301460982901c74f0d221c12900c1ff018603fa149c387052547fe1c08201073147f62c785d8a3f70a3c8fcc6490c8a161a279c4bb09e50ee61d283b8849308340468248a3ef139c2728bc8a3eb163c1de51f39c4e03b473a51f1870619e433e8342a3df0e0c33c867d067947b6106809504912026351867b095d0efe2ca83be8f9b16542f683a5041a023401f82490f9a0efa3eac85310111e6642987988f9f169438b86a08f371fc43cd47c98aea15dc378479189d21552358c7650e3d05d621e81fb0eba14fc31b837f01a20c7442a885b115e221c3d787d5115a1e4444291ed050603c407986570cb2090c2d9805b011a00cc2f6858b04921f443e7885311261ddc43387c9002215a4110814d0d62073439581750dae0d028f6c63706fe034414051eb81b603fa8f4c36b23cf1d941cf51e58eaa0e328f1c203073d47861d285950775091e1d7854b0a920f9a081c095048d03f608181d301f943fe8f0859b0b2e43fa8f0cf7d0b263dfa8efc12108d90b961be82e48eff1dfc40151bd86f246f28eec0390775476e0179145053a0bf28ecc549228e00bc0c081e8a3af22bc3ea51d583aa079407d51d390ae474645387a68dbf1b8436f8586a39f080c8e6c0db02010e861c083a0a3971b8c38f51c98406040a218c54b01ce10c28e3c6e708b2146a8e2c0db01f9470e29f81fd237a155c8e0c7fb10bb217c42e51bf840604028dec1fd072146ee026915d005d46e636e817d064d46de1c186ed236b18ec3a551b38a8e0e0c377874aa3631a1c09082a4a35f036c10180f8837f19dc35241bd837a073c0df518f8ad2463c30851ad8b6e018c1ea51aba26646a603f91a78f761dfe450877ea34b190433251a3809a46860d9813aa33f200443783bd0d2617628cec7630e31466e43d87bca3331b8c38c5197832a04ea8cac6f90c21464e3b68800a32315a48c7c877113e218a8c6c655231717ac3065189819e069c0d681e8a30f0eec3089185900a21ee449887aa2ff06c407b80ce8f9b45fc3e65183857642fa8c0c6bd02b20bf28bfc89f100145f600e80150111206640c889f0f71085e01f820d0b3a085a8bdc5990086125c1df51798cba196c3a551778d0a1bbc15351758d7a056426b5173815e206444f8784a2e30664058516f8f42217c44d516d8c7e19928b5c1d303a20a4c39f82fea2d3190414941458dc6146a09fc145002e04fa309c09b019d183e309855d0c1d19a68ae813a8cc7198c3988668a2cf17ac30851658abe175a8aec113022207a23e2d15d0f8910c6325843085230e1c14847238a96192c21a47218e421cb43915141842a45028b1c54b086120564298814a2c31cac32c88ad115e220a406c89f10311db63b6880ca2bf20348aec89f10dd456e44f87cca2b3203c40d4837819e009409d47758eea20da8abc5b107a521c62ec876f8ede21c28aac5d90ac21a62407c76f101d208640e889310691f1e45087c6851b0e1c14647798ef220828a9c4a7229d454644f87c4a29f0eb41e3514d822e12740a1514b90b645264438790a28f054c0ab802ea28b05540a8802e873f0e041cf51438dc6061c28d4b6f81a203ca58cc6650b3e199a58bc54707ee10c2585c35d04020e7a547c7e7115e228a1c7c379071d2a1608a82a48d530214043802e8d471aa42b786a294fb2a145478315061229f2547ca8516de0c1c5474a8586260c141888a8496132c5c1a38b0b161a14845844b17962e2c642908b1aa283045433e82a4a27f07440ec81baa27b08440118579046144ee0e981db037544e6174831aa267082410b512b842215dc14d8230a0df41bc899912aa24b449489c82ab057e3d2289cd073055a3da2899d1331ee60ab483d51378e6a1cb41288340a0df41bc16182ab057e3d4a896d12d05860afc79f51358e6a1cb40c2833ea2670ac41638f42a2633cac15d8fdea25741bc895512f822a00bc2c182a6a0df41bc15b82cd1e8141be7b282b320dd44b679482cd200d44ae7aa90670576427a894d0170caa4052893c31106262412892d06b1eb60acc84c512380da01c40f45121809a050a88fd11f224200cc01b8e58a243447c702803d1bf5447e01a803b008237f288ec1fd0719) (ReplayFast.packedGroup 6 0x4be60c08183005d0ca61a88328a5ef031c13b52f58406479a3d8d1490f61220e4418656a5e7061490452f1830204dc0dc52ef8e5e1cdc38f52ed8f1621fa975c6b50e954ba631c84228d031a043a552e784024b963b3839ea5c718e414052e18402481a96fc76f0f754b763fd92db90ba156296cc06b01114b5e3008262a5ab1bb41a052d388a6146c39b84d68f2b034431b8794a5a30d5c3aa838ea59f034407852cd8a621d4c2ab48ab84961cb4398834103b622aa965c8ab25931ce41a043298db60ca2963c5f904b94b162d4914ea5871d9c33352c1871e1c1c44087f4a57f088c17f81e122d149963b19264a57b494c1fb80e501c2146422d802ea5771b8c95cc1872509496692c8656a56f181c20b524b8ab2492c0b852b5819204e40db52b3851a0a4c3228260a5631b8c94552af8f86202a956d1d70f194aae04380bf01f94aa61c6923902e14a9e8a282fea54b035421252a38dde147a950c26b01f94a7e3118586a53b02fc05a802ea53718a4331527181a20e3c93880f0a52f1ba494b529981b2040294bc189053e0d0a455c24b05211eb63d688aaa52b05f4288529385320be2948c0db240147968f28556a51f16f4216528d830e1472945c4530a2d4a260ed80faa50f05e429586d90a214a161fb851ca507466c308528187f6029293fc3f7086149f606e927b818a03fa93cc3f724ef0644377851ca4eb031c07f52738ebe0e3a938c7930ff549be06d8290a4db1d841c7526b8c561a7438c526983323b5a933d1d303454996312916ca4c7036c91152618ec20e3c92fd1c10aad4976371851c91171ff4445525ba3a21e7292cc8890ab148e63d087fa9113217444452238c820a42906c64b052147ee31c8282a3eb1dd4403450f8db2143a8f2c70723bb220442b51db87761f543d951c38fa61ed28dac06500ce07a23bbc7770f65467e0e6886a8f2b03c432b87951115465631f843281e7034c07951898a6215528c3c641051d45fe3f78860a2e3048434382a682eb0e0c0ba516b8422488a8abc599233d45561c39238a25f01348c4511d870a476a5b7c3a5230d22d62c6915491670e1c8fd48b1806e46aa3c8c7590f2122be01d9170915b164c8ca48a786f2470a452c215225d228601c91f48dc31b848da489f86fe483244cc37923c90efe1d283be91270e948ee41038be2040a447c7670cc9221e0ea916a90bf0e9c8ab4853808e45fa1c8c37907210a061bf8280908f07e45b745578a7e155a1e7c3a7079d0f561d383d485cf0df417342218416088210ec20b0439087e105821e8437082c10d428386fe0a0a13fc37f04fd0fce1d483f285c70df417147ff86f244721c6c37907190e2e1bc838a87770e941dd43b7874a0eda227c3ab089d0f461d383d087a70e9c1e9444b8756112a226c3ab089914462a085108847151421147af8ffe1eba3fec7ff0ff91fbe3ff87ee8fcb1ffc3f247d78ffe1f5a3cac7ff0f29073642f81cc8f57217c3d5482990be20a23f8c85f108d1e4e42f87928f43217c3d040118fe200423e1c7f10f851e2e3f8878a8f071fc43c1477790a61dda427c853109d1e2642987889073214c41c4885910e2212413c887104d20f644c883c9103229c4524845914e21123f4c8a70fd11f6e45387da90cf22bc433477b915e1dea412c8af10491f9e45787e68fbb22bc3ee486d9102223a426c8811099210e440884282ff224c0bf484b9126212a418c89310612076449881c8f0f224c3c3484191422102417c8a1105d1ede44f87b68ed7227c3b54833913e20ca395c8b50e5521ae459872a90d322c43954867915a1caa2b4c8690ad12196433856890c721942b447b790c615a23dac86d0ad11ece4358568839b1ed40e647b18f6607323d7c7b703991e8e3d881cc8ef71ebc0e6417f8f4605fa008c77b00211dde3bb80108ee71dcc00847718ee200423b5c76b00211e9e0f8853f0aae215c45387a702ee068445286db0e0a215445787e7057a0c9a192c37b06490c9e1bd832686530dec194450f8a82143a261c543098513062a184c0898b150c26244258a8a10921f8c3a907e10fd61d483f487df0ea41f74451875611422aac53f0aa9154e29f8552a46b07f491a522d870648b21e3c3ad078d05162a38144a4270e04909521f8426487a90ac3832429482e062920aa37b1d848de51ed8be247b292bc20323d5477e34391dea2f70e948bd5177842a45da8dcc37b237146b61d391aca38f151c8e35169870e45a292ac5a322a50a3e1c3828e886b152c21a425b8426096a12fc21304bd0976109825c8a2f151c28b440587621012542c215150910be2a5842e885b152c21644338a9610ca17dc38505f50bfe1c282fe86030e14180434387060d0a19ec38306790cee1c1833a84630844118426184260982150c21505410a9610a82a488db0ecc23644678766119a1f2c3af07c9136e2a484da89b3152426c44d78a92135a17cc38505f10bf61c282fc96170e0c58542a9842a0aa2151c21505450a9e10a82a684c7084c13143e3875e0f8a1efc3af07bd0f861d783e088d70ecc23544d38a92134a26ac54909a90e6e1c0839a873b0e041ce439987020e62929c63f162d147e2a3851e8a37151c28d45198a8e146228ec5470a390f9e1d783e688cb0ecc2325205842648128f4c20123d145d62a49174a36308548d85181870a)) (q (ReplayFast.packedGroup 6 0x30ec6798c1919f2017407691aa9863343c60794531a76164489994531a7616449fc4c1f8be210741f94c0fa8a600dc0228031055a0aec6b48c0f183e4f9c6184d69a8a6333c1c2838700d208cc1188d69286e35dc2b5857726d151bea0991329a7751bc69d5475881a3502a39c5b10bad510ea218878a8cf107442f5159a2b20fcaa1bd44d286e31ac15c8d4aa86f0b14a334c0f808250dc60754718b4212948a7546f999e08d4a328d08a8db1be45b7546b8cca178aa34c383070e5182a33c2ad289a319aa32c385070229f2a31c039077a1dfc03f546184ee09b4a2fc5f904c55176022859d27f244caa11c383070a0e1c12e942304b517563b785d4a8b7052c9259459a2de05b2a29c385070229f4a29545780ba0202a2ac57d0d41514e18d8c98a8a319ec08b84a32421513e009801f028151361c18385070e512e15182a10aee512600f82309b330e0c1c28d99281a354aa23c09b04c5511604680aaa8871dbc2eb54418aea08c2a1fc383070e50f630180a304c550ee96f85d6a87317c41f95437806e00d462b52dba5b61f8aa1ac41d1b9a140c6e34c759b9a066463a543381da348aa18c3d5089e50be3ba8812a85b13945fe51a7a34e44caa15c54501aa0732508ca11061a284aa14c6c51539509e1c28387284b172403a8230a84715d400e8230a727023c9c980ae96b7023c5ad54218b620f3aa0fc6550c19507603583e4a83702542f883f4a833023c0574b5b8f821e240574a7996b60c3c53c5417881a06daa0ac67b0d3d0aa61c1838502421a1c154525580a24952305c87b0c15504ea0280aaa8231f5c395540f87060e1c963540d8cfa0a8aa05c08d015d50260128140a80f17b412454058f0e1ef2a01c05127cd50062d1914ea7ff1c5c35153fd8cf64fee2d086a4a7f31f043ea83baa7ef0e141c0831aa7eb16c402e83d4a7e716c48fe53f1898e485a9f7c675021e113a9f6c04909464fae08b8140a7d316a425283c6a7cf16a49854ccf870a0e0418d8a7d199d4f9625593e380a2453a9f0c5a9078d4f7e2d183c6a7bb18dc32b44c389ce130a9edc35511314f661bd86db10cd4f5e1a7835517014f563ee87f294874f545218ba108762922521c43d086e290a9eaca4b174610e45e353d3808a4f461db92afa55e44ca9e7c57707c64f2a9e6c21304220a3a9e5c46309b51a063428680a7933bc485b82d11eb54c9e0179237264d4f1e34d869d23f1093e1488293049e089c2c353c583a6458a974c0d525d14d2629186d90ea607c4966835926914f0e06293c183fe06ea9dfc05b007202043bf83b8a77b0644377851aa6971d4c9a553bb81ae036401753b986c648229dbc6bb06014ed63a985230aad4ece1b3839ea76307ec21c92caa75f14c40d144c382961ab426153ad8fc21faa8abc7b722ad4eae2ce83bca3bb477438451bb8136084c8dd53a98a5614a45f95383a7062f329d3c43715b94e9626e84ef09c6134c54a526783e205e429292670aa90606187818085cf0c3c0a486af05cd4e8e54c91f7a3ee2eda9cad395153939860cd819d1cc12b065608b4d0a4a2b1a560c5230a622b029d0c15909b5298e2918a62a3cb1b648f2539f83ee05c29ced39b177613bc54a539b89c6139454e524b8d5a1b3a0c0c1492495047e0c081b48237047c08d81e8a73306ec903818304c14e5e2758bb0a72b13a4549524b8eb207dc277924aa72714ac1fa539183ea0d543aa831107194e3e1c1818503d14e360c28340a71729345e6843b17494e263b3916ca70f03241e18418a70b4ad49a9802ea61b097c321930ca70710dc5d25381818a03f29bfc64b01ce10ca9bdca4d26f62f32940c1830d670384940414f829e1aca9bec0b907f610429bdc43d17914de60d7915ca6ef026c9bac5f904bd4bce1b292f2a4db07f493652958dba4a529b9cbc926e3293421c8ba4a6df0db4317936d819a09da9b5c18524294da625586a4a6cf19f4352488390ce220a8a5c0d303da10e4966914b01e11ec63d880f0a6cb011c067536388a6135a9add35b03160a829b0c5a50d414d063259340a6b746c49ad82a2a6bf0aec71b535d854e45dc343851aa6b71a1428d5359809202229abc15105f1209e413885aa6ab03341b09206a6a7060409b81b6a6a30a5c8dc534f822a0a829a6c15909b14d2e2aa9349a3ba1c128f2c75323c94d1e91b8292a68b0ecc1d88518a6870a5c7ef534181ce0a4a99fc67d0f9d1ace35982e4a67b10c4902920ca6770ffc0c7851ca67301240449337803e04ea99ac3f72669496e92d819e90571ebc41553358e5a1cc4999c51d2663076c8b1532f86320e84397873126454cb63d681a2a6571e7c3d14613809a184a994c04d019d1e9e29887a6a64f0934148532583b61472990c223051e0a3439f9320a647088c149932183c20bfa98fc45322e94c762e4807507c94c6e22983e491570d6c455520d81ce483298cc78b10154c5e3b78802a62b01248da802ea627438c77d8497218d4c460ed8100a61f1e7c3fb8390a61b180c8b152858dc64a12985c4ab229d49860fe9260a61304540a053078ada15f435252ff84a24bfa260c4e502961564260883d10b14c164228856a607068c980c7ab0ff54b2e06980f0915722ac125839f039e074c965422f845e4bfe14c802ea5fb1d9c8f152fb8302060c35451d9817a4762194c1770651) (q (ReplayFast.packedGroup 6 0x152c2a38bd517d6029c20b85a50c0e2bcc047868b03ae077c29e858f007e0ef4400880b100e2034419878b109a30c412485670bde1144085810d0fa62b9429d80a903761bcc3a980d303f60d1438186a7115219f460381cc8fa7029c3e984169113222432b4af3a72636e46de8d8b0b1e00fc23c83bd100220cc5798dc30b4a33ec6308d590cfa1a9c38b8c1b033a35fa67dcdbd272636e423c8dc3175a36f429286a31837029c0eb81df0c5e1c5c0dd8abe95e7029c95b4aef8b524f8a3e9c5470fa62fac59b85310c5e2fba3e9c5470a5e14cc5a3862f17fd02360468c648493140c630408d89562bcc69f846f0956128c2548aef1836023410687d31bce37646de8d95075617c42c7803f077a2004405915b1066092467b8d61021e19d422780110f6e12ec02a85ab048e36aa3e9cd3f08de12ac25184a915de306c046820d03be1cec3e98db91b76362c2c7803f077a2004405883319f6159c68093d11ab134062518db9075612a46dd846f0a92152c087844f002212ec02a83e11b3d33ee419915b07560234106824919ee35640878675089e00443db84bb00aa16ac1238d9e8fa717c467d8d8f0a0630c4411881f0fa61dd46308d5519ee092618e824899f717c42c7803f077a20044068c311a5533de33e8cf1822a0a9a60dc73b03be33c467b8cfb19fa163c01f8503077a20044058805101a20cc3c5887b18c2306c6758d0127a319f408a82a70f9e0d02577c4ab014e2bbc20b4af3814e105a577c4a3095611bc69f8aef194632f46598cad0b1e00fc1de8503011e200440588330f16318464b867d022a0a9c1958c9f033a02ba577c4a3095611bc69f8591007a2bbc1338d3727a2151c6c78d8b0a062ca2577c46f0956128c25480a70a92075c0ef8547037652546c98d8f1b1636546bd8503033a2bcc5775495807a16441de92af807a16449575493a8164c641df5491912e21a2a47c549291b2edc21b8bb887a7018c2db83d2a917140c37c8bc4a91310dc5e74ae38a8e152c20e850315c51dce3ba87728f4720f43d15487a51212b2233c06b048d11962338465002e15bc8a75485893e4e4aa41c5a9094a4f8aa40c5490a9646aa579c54715e2138c579547f89424da2a3ec499078d2fce37986a095db151c5768bef0a4a2fcaa3dc31d06e551e62a3854b28ef028c3018404a8eb19f4153545f8cbe298aa1bd383179150d600e80ce9543152c5504aa390da1a62550caa109c62a8aa19c03f1941509e1958370a83f15242a392c0955f15242a3854b07be0f842ba801d08092aae180831a94bb2974a0f8aab0a622abaa0fc5250a562ad2971c0d525c521064208802a7f3222432c51f78a9213bc8fb53ab822e11b29d3c64f0c614da62a4854726d14e4e33d8464a6d3045c23352c18766477a944c54909f9311662283e7187146ae03583e08e131d4c384519195da148c572513d8dde06441a04e018eaa1b649604d158b2a34526f0c21104791e4629f852d0d1e1e446e9d2290d9d298e9d38ad294bb29745318a5e9b8f127c1e34db5a62e175a6d6c1cf25113686174912b05493676031821e9b330b6410d4d778fd20c9a6b4c56708a1357e39c85169aa70cac17482a09a83113c00483d49a774644a0f4d338dc6145a691c58b183e4b7c8994d1b8de6183a667c08f199d33ce2d8805d07a5333e2f583f2998f1144a17885e998316c42ec47c78f8e44ca65cc2e9054932be35e93a0995300f401b8e00994347d41de47c78f8e1eea636c045275531ae3a486ce986f514c1548c371aa60ae46364c37a8a60aa46338c6b186d322e33d86a498d70ae49fb82ad18d531860878c6098eb1674022913298cf16749e94c618cea114262bc08b04c530de63384931abd22762f686108e931ff444e47358afa1a7a154cc6118ea30dc1548ca107060e141c3838105424d3c151802518ae15f433e8263198e322c667873506e209ac6798cb90df2330239accc7195e328462b84810e7a0e0c3a4873507021bcc679836f228632e425a8719081632a42818b3699e709ac66085ed19cf33cc43e8610999f331c62b82cf193931d66308c750b32328263acc6107060e14a068cc698c30a54630859d0b363662630cccf18ea318415493d30902125c6738de09a2b0ef48c2860c99f347d42274cf38faa45ea673c383070a5032667cc7518da0b4414a8d9898eb0e0c1c2934e94ef0c3418b8a76915b17b44564c31811e140c1fa4c0f981e3414a268cce9833466c3064c0fa8a634ec2c88209181e30c460c804f081231d41d385b122661ee43de87bb10f61dbc6738c1f1b6a37342f591670f6e1be433a8dd31b8e16a424f914e99cf30c4a3a8c1898eb30c460c8409081a303ca298d3b0b22333ca138dad1b42367461fc6550bd630ee306887f0f8644ca60ccccf284e345469d8c19181e514c2c891330f761dbc6918c1f8b6219542eb4c1ba2ce17ac9c94c199a8230fc0f28c31080e303ca298d3b0b22333ca138385070e44f410881dd183201a40258231226615d43dc87c1101a1e2460d80a5005e339c046940b183e36846da8c750be2045c1fa943507e5307e0468ccf284e345460f8d1a9837303c6678383070e508c1338263011602bc699819d1a15306660794531a7616441c18387183650cc89987c10f1251140558c190116517a60ccc0f28a634ec2c88ccf284e) (ReplayFast.packedGroup 6 0x1141dd4be38a8e152c04e84049747152c6ef8dc91b72369432a841d17452f4e32a86c517992e960b68b49a4720e325a1c6670c6102360468c9295e74c5c8fe4aaf99ea0f9c66446998df21a62046cd3f174a2f4c0468aaf13cf15242a585b30b62279a557c54b0b2200f489987c10f761e243b794450bae03ac3278af2811b0234632444780b622c2046cbd30bda0234a3c8ba5007a34fc2c880a70e8a1ccc3308271088e34aca3f93691a26128c69b946d1a91111e1048591088e2abc68c44478bda16c469383ab0a92151c32a8d3b1686111c5a44bdd90161e2ca224bd5837604ea5e9c08d28f233a25d2c03d1a7e16445e9880b07762e925e9c547011a152c2fb8405004a022c00a803d0f1602bc0ca813b18c92e9604684071a252bce5218dd095df045409d4aed883a0f4a572c877101a333a556c5b300b6087a550c5912265279e6d883e719c527862fc82608aa316cc2d88c8907ce329a224c3ab08fe2282123c1fd0ec20e448e09234811b029c0eb81df011a091c63f8c73036e11246438c7f13c215446438c7f18de12442a38445096a2eaa2a8c5490a8e15424f0c5490a8e140c2a8cc790766477c2a88c6890e315242a585b30b6231741f38c708aa30aec62d4449990e34fc2248c7b0d8a1544431cadf0a4a2f22224c44918f2140c05381e703ae151c63b846518e252044f08c1088cb151c2a5841d173d11262a4854709321192123c08d048e112443188710ee651fc41585471baa140c5e14871848e0234224886328fe34fc3b988710d8a375428180a703ce075c2a3854b173e279c6d394811852372c4f0c0fb01da291a438c5471bde378c2818bbf0a92151c2718bb490c734fc6e288710d8a218a438c82b10c71dcc6dd482b8a922f249cd8bba8ee7129c90d45ef8a92152c2d985b119b20f9c6cf45d39056108a2b3c5670abe3502224d2890891003e28183a91862207c3bc87750f66003c228454f8a92152c2d985b119aa0f9c6c3450b8752092408787728893091c0468d3f0892362c6cd8d930d8a142c66a854f1b2615462a4854717f22ff42728aac8a9f16cc10586c50b1a0ea42818d8f0bde2784335887110c5142e6cd8d930d8a30242a4854b07ce361c20fc5490a7a151c2a58ba517922f0c5dd8421083e15442a7850b0a1212fc25e919e889302341238d3f0b1e00fc55083bd10021db42e984490d8e1b146b98ae515da30a402d946301da372a576c049196e0aec6ae941f022a2bae256814095cb34fc5518cdf1b7608cc6148cf313cf10746e54449807e163c55083bd10061dbc4f38448954715242a58cdf07ce369a2e9cd3f0ba616cc2d887b48ba734fc6f7803f0b1e2a841de8801101a37142e988030ede202c3c1876d074a15242a384490d9635e455185ef0aee2b941d991df1aca083c3db8aeb19ca47dc119945718652bae2a391ad07a6138c1f58bbe95cb15242a583df1b652a8e6f785490a8e12b46f1850317d6138c5f14aa1892212146f749e7807e163c2a385610b6616c43da89e7092212b41de8bed17e2201c2918aa293cf15242a3854b0766477c4f383e71aae0aec65349e7999a0aec64447b58a92152c67283e71b65112601f858f074a15242a384491b8a37bc24283bd100220342e987b50766477c6b2820f0f6e2f0c4f0c5490a960fac5ef8bdd09ca2a823dac547095a378c2818bec8bdf15242a393aa8ba715242a385670cd630c49d58de2889300fc2c7873b0e66151c24883bd1002201c4368449095a2fb45f885230a4a1a645fa8aeb0cd619c4337871d06ca33c46ad44498922163c1d285490a8e0ecc8ef811708da19ac2be856f0d321bcc37c86fd0892082415d87b71ac635646a885f119d6174c13393a68893163c1d28cad198a325c64f820f0ba61edc32785f10c62099c6464247811a15242a38df7048e37641d991df1ac20aec65e4247811a091c6de808f1a7e37dc2f78449088a521a224cd3f1bee1634a3f84a71bb2379c362810b075215242a3854b0f6a12ec6d583e729023384616820b00b6176443788730ed61e04224942d01011ed62a48bba8bdf11bc0858001000a00fc0198d95185a51fc25394811bb2379c6d5866f097650c2123c247007a32f2123cdf726d237643378d3f021616346de808f075215242a382471bea17ac90d8de708ea1b145f38bed13ce112425d87b50bde0042123c2471b2a22a602887d38b4e453a123c24726d23764337810b0b1a36f404783a90a8e11fc1de880110161e2c3db85f10fa633f459b85470c5e099c0578bef06b2360a3e9d3691bb20ea42a4854b11520fac5e9410b8a92152c2d985b119c20f9c6d5408d9a7e02349c98c6515de042c6ec8d9513c211cc3e945ef8bde36aa4f0c08d1a7e3194577810b1b2a00fc2c783bd255e32f2454c4490ed617bc6d584bb0fa7486c6f345ef80aa15242a583e0848f082465e410b8216091c23c84712436364a123d3930a92363c24284f71ba9042e053841715e6023c9c9810b0a06363c2c7803f077a202c3c580af032a06742958d810e2e2bb2086c5f90c61042e579808f2726042c6c7858f007e0ef4405878b0fa602ba085c0a7082e2bcc0eb81df0a8e042c08681bb1af60674572410d8a8e15245f189e10a962f542d2808f07521c5c65186a7007a15dc33e8d550492043c41d801100aa0f341238d868217)))) (q (q (ReplayFast.packedGroup 6 0x15346c6441f8cfa1a821f3d19115cd0eae3ac926683cf200c3b78c1e82c7140c6b48c3082c31d14399854b080e517c56d415f82be4a2466f415f812215242e6815f19aa058c0b08c1702d3059454c939b1529058e2a4854b011a319461c947f0812337466c84bb173a107466d415f8122137400285cd0b1e058c0b4808d18ca30e4644820903ce33749b484a302be20aa0f3c3a70a9212ec23989b713720ef4400876d1066159c1ea87b700aa19bc33a8ce5183633320b4cce102c602442c7810b077a20043b68125000a15240eb81df0a8e05a45da8bb707aa149402a805d15ae305c0db80c9018a02220b4c0910a92151c25d8cdd0766477c66682b91911058e0228c8882c304942a481d703be151c670816119b2102461c81b703322b5c56d8ad909c6218a0b0c091180a04942a481d703be33840b18ce50b5205846e38c39036e33740cc84bb15ad058e362841e82c3102466c85490a8e16a46708dc702c233720afcce50d8a337a0aec2d1058a057467282331af10576162815d27d2058a0aec2c502ba057c0b1ccd5046635aa0afc09105720b142a4815f1a9a507c6b884bb152a47dc5dd415f8b52012c8a7849f0122057c1198cdc82bf12ec3a281e704660a4c6028ce10a9214f42a3854b152a2d945ce8bb5176e057c0b180d50c72140c283854d0ba5058625d8503176905761628d730466337a085c46f243611bc085939302ba37dc2478de682bb12542448dee8217042c244847d1ba9042e6ec84771bcd02462a4854b1a320f9c665408386ca1c7202cc2e91509015e2d484ab26cd00162d585b30b6200143d9846700ae1544632855b184619ac6198c250f6a11bc255809080af16cc2d880050f66335c2a882c5046619aa002c5b30b62001402c80571812156c2e6855105720aec0468c650f6a0eac0418091a7a6153a041c04d27cd001602b85b10b66001433581691685001602b85b10b6600140b2808328521ed2041c0050cfa020c1658550810716cc2d885ab0e761d140f38cd71afa0ba415282a3003e0cac1488230800b16c42d985ab0b9a319400280830f6a45041748c108107154401b89e700ae30242ad85610d8a44cc3df886d0d32042a02bc5b10b6616ac2e680570f6a020c0468c650756154402682bb059a016408a813b03661cec6be40838b6216cc02b8c290f6901662a4854b17a9015e2d885b315461dcc2a78039181616bc2ad85610ac615942a4853d0a962fd4438808308de126c1de810b107220040848833089e114428185070bde51e402c816102ba131441f87af00ae1dac0488aae80b316cc2d88aa30106126c41c810b0ac211bc5fa887102121dcc2a780390ab60ef4400883308a2141c227880b0f061e6c60585af0a7a016409a40838b6216cc90d8aa280b3020c04081ed00b2015c3d184c4984b16c42d985cd011a31941d58551055a0afc6ab8c251af930ce16385508ee71dcc2d5873b0b6216cc61487b5094a16a4352867d1aae0ae42a84c2985a215423b9c77318c9302e2a4854b18160f9c6024c23a90208cc66b4c118e76335a604c5b10b66304460487b49823121c0854c0988de16c42d99393107211c40854bd59aae0f9c6664b438d962a7241cc5490a9633741f38da48f6715242a58c2307ce305a39dc5490a960f7a335c5490a9635b41f38cd0800b001410e8d3f0b6616c42a887b50cd60aec666466b9a7e16c42a4854b07ce0aec6ab43ab8a92152c6224005811a34fc2a4854b000a16cc2d88c451a7e00142d9821d0b621ed46498c65022a013433591a10e76077c1a0934f05d20eaa335cd3f0b6616c43da85f917aa09a404d826106560eae1668cd2800b34fc649859118ca0454a0f821d011a1d140f38b4318aa378c026840b1b8a302409d8141036611bc6fb8503000a09a41499376800b507c6f183ab04121cec0ef8d03068217c4153866b0f6e1ecc3dc8839226600142284c09809a045439d81df05d22f54608934e96872d0c63282e90e6630f4026934f022a0c6c585813a97ab09a460493768efb45443be4b439926319408a8b43187a013409d80cd18ca045461e8d3f011a2f546198c28987b02346204c33822a507c39d81df009a102c09d81b306820a9c335840d059a36041d58591041235fc6bd85f1008a455a614cc3d009a04ec0d982cd19dd2f56632811503ae077c2fc937704ba097c195801517a9302604d804d022a08541748a850b06089401745518a92152c2a8421d843a324a5d5c09b04bd2d0e3a281e70525087669b8c65011a3024620821d1756102c68f421d9a7e16445f88d8f008a0eec4009151043a35c415682bf1ab64cfc6c0421d809a169469f87450e761ccc0ef821d0e2e06cc1358375027604541a185f9168508765f8873b03be36041598d5b19ee45041a082d905d217e4134809b19ba097c2d982790439309608a8bf9836644825d5c503181234fc2c885490a8e152c5d58bf9177e2ed45cf8c3307ce0f84a408055184a364c6e58c290872518a612c54d09ca363466d93bf184930ce2818465097615346d144659b9611946d34c1b809a1cec0ef811519ee00bc04d8c11a3420d025fcc47917f12eae6048c650a8e152c2548bab177e2e7c23c852d1b1a2f1421b86251781302663285a527c9301e3c1881697f311c46c94bf58952486a5f8c4a326d12fb617482a297cf) (ReplayFast.packedGroup 6 0x50d257dcafb15fe0c1458f4a6d94e2138c5364cc596260c445344b4189de139c5a04b51857a3c7a5a2ca7316a213945a24cbd8356033a63fc04d18fd32de3e58815235932ce01c8b6e991307f46444cad84460c6a654c2e727aa0e32653c0351c35328e198826095f70c241898afa993f04ac64dd24d0ab1325e0b681c7033d324e0f080f8991b48d48e087fe99131d8496e87fe990f080c1d04b3d967e1a4459e4c7f836620da63dc025019d2afe0978abe81631abc36940ad8162000c0564c77807231da63cc06b241d2cd621c8b3498ef01fc3bfc77f11252d5e914855896ab2d5c3488b5498e7061419f4c7181b60a32588cb1306aa2cc2581cb0306aa0d1c5884b0396060d3c5904c6f83fe0402107c08f041d2ab634b869316b11df602d8aad0efa01fa634c06b07c5319601f8c5d9b6a0eea62dc5b30bad315600580ae989f07fc07c4c4b850e0972285c7390e621c7a107c20f0a15311e273945a988b4f34993424fa3f2093a117c215045d31062c1911c96df16545b74c3d807a348a34cc5930d3130e601f83ba8f231d3c3c84c338a464792616c1f1275d30a60fc92708f4f0d3c3d34c2789162b8a3dbc5b90f6d159e0f8856682bb14940ae4c25807a44ca611c03f0779307e2c58c1e984316548b34c1d8b16463260dc37f2855305e29293a8982b13bc9cb4c1183f24b3a5f3c59d17cd302e3b383a08f5f05543d745ab8d7a16aa604c037154130162d48dc697f701146544bf58d6a4f2a5f8c49d27e12f960f792d097c707c496648a1874a2282081c20d02051ffe3b087fe97b709a49bb4bd581ba46522a3c54722852ea60e781db01fd2e8e5d18ba9133a0d2449a4ba986960d5c4894ba3930226bc1a88916973f0dc45b2c377030a0d0a5a1c58f11252b9e24683bc95c716641de4aaf80920502551c6bd26992a5e2dc85bb0e951e1e10487710f0e04cc0574a9584024eca3c8c4e90f21279e35782e4904f026c04b8290884b155c413842491fb2efc5238439173d23ee0c3851a914f012c0444873858a0b2471148718e7e1ce4344922a907f1b9c41f486380e60f82425c1d903a206da41fc18708be146a41cc01f02a64f3a415c5fb08091ede2f9859f0b0d1ed62e083e28f6701bc0f447af84520bfa3d1d03f0ee738bc0768e808e8307fc06c81e8843f16cc10f473b8e760ae4168908a8e773c3c15d8ee48cd719ac15d82b91e0d19ae77182d1210517be34082a68a97152c06e81e88ba707d40b645aba742056424d84d88acf14942aa456391f623f42c3409189c602422a8c84b10690b5e14b82d689c33c347c882d12219119e1b492f488cb190c2c343b58e72458a186c761114d087604d826083cf1cc439c871883af03740b4c20324e905760bc815c82c307c40d0415f83f610e49da415d83e2068a085c30d06162aca048c7592495023643087fd2379001604881d703be17349448005290a042c0ae8c4f1baa023409281b70b9a02346f381990b9a372c57181611b750576002948502be376400285a927ca024425d8c65000a057c1da816902ba32f20b4c549185a059454a415f8122042c00285cd02be11c425d854903ae077c0b48ad7036e0494255808d17ca15346234169897615242a38bb50a4a2eda0afc10b000a52140af81d703be1734625808d033204940db816903ce059c1198d7083cf042c0eb81df0b9a0014a428c4b011a04940db819914b505a6613816514b5042e00294850122042c20487450e6615242a585cd081a197c0b48dcf1bb236f46fa8655083a12ec5ed416982d21d1439985cd0cbe0f242a4854b174612ec2818b9d291e36da0b4c5490a8e05a425d8bb482d31d1439985cd0cbe151c6ef8dc90caa15345fd410ba51200146f384091b7652146ea850301220f2420484651b7500169448091074e00142e681690b1e042c0468c65043a2fc423381e7189e32dc6f68dd51aba0824022867523b617942f58be31b75079e23385cd021631945f89289043a05a4270809102be0e9c0f382330aa2325c6598563097619d4087847319f115462c780450776200440588330f061544a2b8c27183a159625d93ee89c3163c048815f074e15248fb81e704664fcc43987d50ac601141de84eb09c22eda2b1cc15196611cc450455188e612146ec44f38366026c132932888cf17340858c6517e24a24048821d02d2057c8a082e903cf163c2338cb71bda01146e581e723c1119e3a287330a92152c2e6865f08ce1b2c5dd8bc9270612ec6e444678e8a1ccc2e6865f0a9235c46ba8d6f097619545dc410b82d215442b28467283e042c2c78043077a201c4218091079213cca0f87410ac5119e23382b91a0d119e0af8467192e0abc1198c9a8acb057c2339289196e0b141198d728ac74e9454c44f389e634aa2b0c67b08d915460b4810b251202442c78043077a200c3b78d3123ee4fca2a7c0690111119e0859289024a1524233854f0a0e12bc5d484e51759153e2a485470766477c2a78d5d057232da2a7c5470a920ecc8ef8165183a0ae460a4507a51234c223bc67d1971119e94481690216163c02183bd10161e6c2a38a93152e2a642338a990a922a549cd8de688cf04942a485470a4a12bc09a867b020a11b20b4d2890a92364c233847702d2308223bc46702ba328a233d2891b2602446328bf11b1e12ec6ca8549176e)) (q (ReplayFast.packedGroup 6 0x4e9602e88b082ff1d6c0bf53a180e249f29cec45709ad29660fe81f103ee29629cdca7d1ffd4e5e2fe8262a72b44e411f53939546449a9bbc5a11b9d4da62d18dce81f307fc06180f8a69b17041ef4c9383a2324a997c021003a004c114914500ed4cae3ad81f5188d449e9ce93a2935b1ebc62046d58efa1b52477d127135a0c544774acd868e0d4c1aa8acca23b074488e4ad1951a07ac5685301827612d28e9c21304e106961a991d326020692968c11525a14c9e06380fca62f167c6e753118e8e1ce43a28731152e373c2b6864ca5a34b449dd530386a62b8296ec59518ed4b6e0f783532606474a968c58305492be61a9835515f149f63a387390e8a1cc493e52cf8132025c0f452cd8026050a95bc11d065a0a82957c06f07c54aa62fe825e97f3045c5fc5289814207a293ed219046149ee66a93a2a4eb073c988527189de33aa92fc4af096e19ec350525b895a045c09d4c15982a2f22926c1591b760c02917c1ff175206da90dc213042a269c66d89809f0b07447c25203825607ac3a78691232147f60a38300a3ef1a6c34441a18db214ac0bc81a08e4f1a443ac8726a3cb17f412e4d8b803a038c95942e7886e2a42058c1f71b16216444b84ef0eb2052417380b1030133460a486af19a1477e4a289430b0d477638b86a6a3b700841f151d383de0d4c1c651a9842208ea8cac1fb087215623d6c5770afa19320d0c1a10f5a480a8c8c1490d5e364a8c6c67d2429455e8ab916b87620eb4312840ea2af1d1c39c87450e7e48ac8b58213042a37da55cc353068e2ae28a1c18d04bd05b63a9812b0a6205b288ec1e1020135260a58d48a107031407e80ff17524d4c0db804927753e160f080fe9e8f1ce439f829b1bef37dc1804c6b862e4e443488c6a9bdf18946f74f1f88aa135a783c187238d3b8e0e7839e9b4714cc6d14e3f8c4a198a675c74f03e233aa70dc3e3195d37de0ec83429beb07fc93e4def8e721cc434d87189bdb11641fb85169bcf013409d4de38be618c26efc0c503793766108821505f537562fe8baa9ba71ce4398871c99d70d646e9416d83d6155442c88570f3e4744675816c9ba714c46e8c6910e4f1c9c2aa4dcf8b72178a286c319190d11963238464884714342114dc782b2371c6574b0186162c025d2c3111749372e5938b2f09be2c926e4cb2f14d213b45924ba583ea2e926e3c6870601327e0a481f7060e327a6e2c3b3075e253c657893a974b04ac1a98ba49b87088c11f4dbd89ae134c0ab83e28efb0ecc1d784d281631df40584dbb842a0ecc34385869b730c649978db78446221a6dacb2b086e2c8a4afc95d12be161a4abc95512ae161a6d9c2cf1f4136c615e8f4a957f165c8994173825e05ca535c213042231c20b9c69302e51c9655f8a6b0266295a36ad14709b11b4636a87250da136ae07481e88e4f216442b889711021b3c39392029b4f027c12f4da597a21a4c5d94da38e0a1eb40d04d9f843208f26cec897110235f63488d7c9b2b13f46ca84fe9b37126426d4d9588a632ba6c9d4590d9d363e195825c9b1b0c546698a3899d304ac6744d8b89de361e3ac85589b0718843314d81862a2cba6bfc159060133a61ac8ce8980f1d64348853117c60d648ee4ae9825604bc5744abf82562afa3bec77d193528a691785568f4310f43d0489b844608f23d0c43714511cee39d8f931d620af47a4407f80ba4fd4603807e8f3b1a443a7879d0f42220444d8d7d8e061c9c367470991021c226bdc06b085d35e636c94909aeb07fc93d4d73979a13b45d74d7183fe152a6b7c53106ae32326b6c1bd157535ae0ec83009ad305244f34d658a3a145c0c592109ac71d8492f87fe9ac31d646b04d5b829204ac6ad44c58d5a13126b0c1f705cd35763ae855899bf1d742a9466b8cd6337a6adc1eb24b605b26acc23f04460c6c12042e785ce13bc96d4d5782ae08c26aac0c1228935462778b909a9b1abc18786d29a934cac0b64ce18eaa33825a4c1f502560d4c5a4816e9a8304740f44cad995a08fa689c4ff08a613f23e3c7c71a2534ee01b8c0900ba46a269bc4ef0eb234c60b8916f0d9d34ae0ac82fe9a4f012c2a74aaf955e347e00f80889a331ce439883650e3d182e30587bc9a2716dc6ce4b4196822d1266bc11d19ad341e0f78d0386ae2262422c8450fe9340608d846a99fb00f467e9444815b00f40568cfda80a44ca67dce13057238fa67cc12b02d533d60998b3a99e701048994cef88a64ef20b9c6d511361e840b7c173038605ba675c1c7034133a62988be323a60692672c69102563bfa3d3c7530f4d338e1f180e305192dfe5c78b7506162a6a55bc1890d512a0e55b831506122a0a55bcb7f060e2ada670c1f52551337e7c28ead057a3d1a65ec099197910a6214840e99bb019c26d4cdb83220d0a654ca9b179a13bc5e347918eb607d4654417f83ea0e343a486d2825b1a4c09784ed1e31041e3ac86af0d22374c2ac40938d5e1e4203dc6910e9e034c2a281f30d9e226c44a87a1105207349ec886702da05c4211810701261b64095812d00f605fc3b84cd980e613341f24cd7865a0a9a66acc152729334e0fb84ef0d5e05243ac855910b233463cf87e1112e33423bec0350ef933464f3816d057a1b3a667c74f0d221b3a666c6af0292467a665c06900ce0c02664c75903ee13bc2ac4b1f8026) (q (ReplayFast.packedGroup 6 0x448e89182309dc3548c16882bb1dc154b62e483e2aa572cc43488b2eaa531ae426c55239d560af47a252398c8245a48fdd1fb051d369634082a29763369434b869117611a4e91c89eb0d26283a91cc6970d2227a233fc6830cfe1d2a7cbc49108fe3e5a8fdc0df04c1457e5f38831087d37b690785bd255e01d48b44a8f8e9e1b6c1948a8f0e0920c64188804998f19e433b874a8ce71b9c6f646538dca0d0a2e9c137027248da282c0d523f5130e3b081fd07221fdc44b86ad0da61fec42e85592a46052c8af83170d5a1d840fe853f06f210dc329824707221fdc3f9879f107a219c2e984c5098619cc282810900ba331a8afc3172471217e3fb87fb107a2174262919528e6457c42f55278b3e178aa92c6ad09ce1b4a91cd39f247246f2a91c14b0d5a1d6c1c887f70f3e20f444b85d30986120c36744c58296139c26255218eba07ec21e8558aa3f0c5c8de551d83fe06daa8dc1b7014e30da5a4c311169150060279400aa33416482f84852051545e2fb8404aa2b17143a55513952e178aa88c56d0809541e9eb9506aa1f10543e98410aa1b4c74149864b2699542e9e6802f246e01a41494561896e1584257550983f20e3aa83cb93068e2e22a08c54506fe18e4a088282aa0b18c420b55038b42178c2bb93fa8e6b169439a8630aa0353dc21654e1a03a41042498ecea98708ec2df85e2a9835384a6194c0a3b715ec8ed54ff9286251401754fd8aee4aba66fccdf2046417c24b8ed4a9f7124c80f54f98ad615d431854f787ca01bc8b154f5a046412c2408ed490eb0db4317872083870d9c8f141c18386070443a41c78fee1fcc3f087e7038e0b92a79c7390e5a1982a78c7390e5a34fc33054ef819a06f2894d129201953b639c872d0cc934fe2ef85e10dbd00160028d3ea9d706640ce8ec6a4d349a47424ae7806a2b9aa74c58f18713e9e2ce8fa6a967181ca594f1f8d6a3c7a9d4c757275135a61878d689b8f1af46e352a58c724a92625c5fd189520e635a8838984f00e461354e78dc64a32695c6bd1a552fd60a98bf4a6d70d949b5478780821e1a95ed345257933760358cdc968b2f1c5e0852515b92d0626d84fc94db2d145a08a6ca9cb46141db4bdd807e2f741dd54e3a94e1b243659062a9c35304245848d1db549369269174a9bf028419a811d0325537621b89c0a9b701ac3da54d98b721932a6bd20508210e2e91c838aa9ab17042138c68a9a71ce439f84db29a3076428d51c3a3865316a628ebca38711fc24b8eb299bf337c76d84911d91337e24a8493205122263ae888919bd040e2f891c30205222e44594ac9fa717ac2f68fd29b6b36d459654a1a9422c6aa67c0db01f5533624883bca9970b9c54d488b9116195aa1cc09528712b165628b1c8eef018c3bb54c9842609ba7d4c5991f51531e2cd9064a237164488d4fa78b2a163c7d350fb8b22165c2ce90faa98b12047cd54c3a0b2125c76954c1a05240842478ec89eef3ddc75584831efd52fe5d78b9b086e2eb2a5eccaf09f952ee14392a89ca311cc2458e50a74308549d04a418d0e2902a5cc0411c1952de2ce8cfca96b166c67e54b38b2a43fa55ccab91625297e26384f694b3297c52c4d9b89fe2c3e6cd84fc95a30c3c8c84a5994b22b423a4c75b0e920e42562cb0f15892df60fe81f51531042e0858b7d062e2a02680c7470e8a34020b0c1790a4a0582a58c50313752e2e5c68b8b171d52be74090551e6e3f342c88cfc99ab335460a8a98a95b1d7c1c854aba042517479b54a989b2449a32bc75f0cad529e7ff90550d8e41625c5c437171549663ae9258a94b13bc5c654a383fa1d842ac91c124d95286a508ac2961f0d2458754a186922c326aac0b71aa9450e91691432429527e56d84ef14b5527659584ef14d1297e52c81f503de297aa4dc4ff08ae13f2259c121096545fe5f1917f06512df60858b7ca8db1374a3654998b4a107a5abc75909c62d5c04853d59ebe0ae4836487590ea279a3f7c7470e8a17f413193d5013e07a23f2c37b0d5e0c2414b872b0fca1fbca4bc9e7038f071c19354958d221d249c8549188722e2a3a4c7490da1523e3a48ccea90f022411f5485a2fa08faa40c62923a551fe109826c80f70c5427386ad029601ea938c31524e108860318220a8f34e5412051898e9e13bc8c44d77862a13bc0b648759aee1f7a3cdc79b10e951b636a912683430d640d041a582560692a31c24105de08faa2fca37047d419e777906705723d52a2dc1fd0ab11c064408700a743350401752418e8e1d149d09241046151661209445847a011c2a75435822a379a520c12108d528ee18a8a8a943328645208315142528661888313143128de0238088942328ec5088317061e28da51dca4114320c2c51d44258ea61092a18c3d900ed325e0f5812b192d4c5e32d9316a34f469c0404c1599aa30542768baca85b045c256542ba2e233dc25754298bc2188c331541fa24e42c2a02c03d157d0b9e1738a9897030d345c053f3863608f29f8c0dd240135063a387450232350255bc18d156d4f9e06e80fe871b1d7c1c653e585fa08cc18053d581424e5a9e9c4ff1ffd4f4627789bc9a6f07dc69b53cf842a0474354508ba1160acc7c953cb9ed241cc15d90d8a7670ba411f53af8cfa0a929d5c0dd085d4ea63ac875b172d4e9e06c8076a3ef1ce439f845d23ed) (ReplayFast.packedGroup 6 0x7c49a54be1aa424704a564bd7870e19243a548fb83fe030c0dd4851a456199a34fc5bd07bd147e33d849f0d3d063e0c7851e905f011caa0482d86ce4b92375d32d0e090006a9a882d266a000233cc2030731150e2d085e28a7b129427f453990a210ca000c82d0dd6000429f83f717c2114c5d6442b87ee4cca018c6790cf623ea000c46f00021a8c01880010a8214fc2a18bf70dc611bc1fb8d650cf62f821f7c1910dde0cfa0d2c311034901562de941c806320b41f783f70062076c94281e50a7a0004663846f19aa1a7c27f85a90b4a16846c880551bd50fbe39f803103c210ac26d8d1309b10ed632383d7086500c623784ff006220b210bc3b10b4a085a018cb17076a0fdc01843b580020ed433d873f0efa190c32385390b0d00c600085a90b422f5c02a8d890062365a02ac05507de36fc655865522bd01564068801103620bc02a8be7197d2f5e00085a51a850ed639f8bd709ae109c1da45398a7e26f228fc18b005d00062a2853f00022e82201c6e70a3e100c2c3451f88be1ad46de440387fa145a000c82d0a72000429f851f07661bac22f89bd08ca2ff41eb86e70b0e100c9994bfd88ca10b4219840303c254a42c3451f97fa20b21dac1d903c20ed428f4bd789aa134c0f0873f086514e62a0853f0a722efa52fc42d085e1cfc428c1e109b514e629c885117e230345eb846f14bd303629c8bfd90a22f825f8c42d085e1ce49924be18a2e146439c933097b316f426d45398a8a14fc6a38bd717b214e25efc19125452f6642886e31a26145a5ebc8510a8a150c29f8bdf105a2fc45ec8bd725622f825f8c851105a344c5f8916303b614625f8c82d1a2621446af4bdf9a8e150429f8bdf0d222ff25efcd470a8a14fc5f8869117bd2fc642886eb17e2458c21681db098e14625f8c8510dd61ce4945853f17591bae2a1853f176d1b9e37386eb0b0d2ed631f916290a3151429f882d07ee2e82426c0dd086521066e785e30b7a10ca416c5410a7e2efa2a8c63f1b9d14e634b8be08a6b16ec35a858688831d8c33240318caa00c221fc04b25b10f4602884a1229d0f1602492d8877f013c8a742178bee161a018c5450a7e0fbc21f882f1035000600080310b46169c1df86630caa085a1dfc5a71a85085e29f8bc6806300046a380310b4632fc62885a71bf2150429f83c1078a085c0ca8df10df214e442883b78f86501210bcc511bf215142a08df1082a15446ed821715a60fdc56c42178332491464040318002168c2d38df90b12351c2048df11b7e1be41f7880d10ee459a000c0011a21000e0d994348003351c2c48001000600c402183d109220efc1db8801042e20ccaa243d18ade16246f98c7d00aa0efc416882f1bca1db44019421076e36a423f8bf11bad00c60018589088200c41dd82179002200c3b6882f284201546ee8daf1bd6131c426840f07ee14d202ac5450a7e54e2018c5430a7e122c36280550779000e2b785890a8a15041df884110021db4406942107a20fa401883f10006022c04a84411922085c5da8d16842f0b4410b82cd04d609a46764bb58b1211041df8d291a5e15bc2b68bf1098e213493b826105a2317a426c5410a862ed2420cbe7076e124465d43d19a2e16241df8d1d1a5e21044268f9707a232c2426c045088234a2420c5410a86131c29a83f7176914d62a2854317390f46aa28775100e0eda1dfc5430a7e122c36283b700ab210427840318a8a1504a9d40019a8e000469e859f0062015210bcc49186a310c5f88c4c80ab16244498c2f182601148f04031900e21340188c2f1856124429a403190021db42b785890a8a150c01c84410062122c24884971bca375c63e8bf12a6636a2018c807109a350c29a8d348003351c01885890a8a150c000805500d6085c1db8801100e1db442683d10a6a36a210bc00100d6015401885450a86124410b88010eda0f441df8ca4842f2f9c65d400180024d6410b8c908a6b150429f9542842f0b4463140318b1200c4022844117ce2004405880d0f861db429a859f1bba303410b82d11905085e2b985710a8a15040248117005e022c1f88dc1013a028c629821719fd30362a2854300aa01ac1e88dae8a6b00c41688c810b1201142208ddb00922f9c403884d0a8214fc6f88535092214dc6f48195229914d65f38807109a210c2a085430a7e122c27886910a69110623f91f48063330c65f400181d6000402a806b0a8a150c29f9531088220b43b683d119490006075856f0a8a150c29f8c0d0916125c23f80312a621104416882f0eda200c8f0800107a2329462c8cb117e232d2018c0eb0b12151429f80312a5e0eea606c0eb0b1230328fac3bd23ea55162a085430cde112a018c0450062330e2cf8cc2981b151429f844110620eda018c043007e00c42b985710a7a30346288c8101ee03d48ae80b7005d15462a085430cde11ecaa28551089555162a0853f0df211ec29a5541813a00ba1dfc0450a8214fcaa083bf100e21346d495438df214d2aa0c4911b5154fe4218812aa7b025c04e916287df15142a085eb07dd50862a28543284154ee04783f0aa73195421f5537822e00ba9fac76d27e954d62a2853f174154ce02e83d0aa63151429f8be72a5f20c4220515f8a8a14fc8af552d8eca0e6a94fc5eb07e9040e10681029ac707f46b146198c324a7aa91c0752a59))))) (q (q (q (ReplayFast.packedGroup 6 0xa42bf837504c234bc1cf4a0b8386053c4d18f7d25ea0d7c014857f08ce098493787450e7e498c06d92b30eca321c1a28203070e00b4011819303d20bbc119815b235e1df405384dd123626fc4dd882d24cd070e0a789a30b0600b42b880290afe0eb41d991e91dc2070c6dc82a51bf20984350926324de1cc491e8a0b13af12d434989d68387036c0e180f91a7a1cc411982929bf30d746fc4f9798be3162666c4ef13b127f647f8bdf11d926161d883b3130a2f7c4dd49e3875e0ecc0a4814b034725dc65789ee829f23444d181a323d2053a416c82d14021d74503482d8eae1d644fe414f8ae215fc1d683b1199a20b40a78f970c611ea60a688e8829f3d4c7708db9040233343d483ad0766160c2b886a1096a20b4505802d054a0e7c89a89e30e623e9c181936d005215fc1d783b304c20a440f084db12a624fc49d814f129d282e2b8857f075a0ec41b38a0a9f4f00b4011802900361cbc54a94fe905b15fc3208767105a2c2c91c82350ccd3e5e06684109bd3160c2b883ad07661a842564ccd8f5208041cc82011816160c2b8857f075a0ec41d983670d4212d4505c1b32a0927ee100836b2425278e505899f13ba27ec507890912fe18d43ab837b02fa151406986dd03e633323d4c7a9221d275e1d683b10766337c81d905f20a2140c4f147a9819a0d9c6f441a393463e9c014801b019e1ea448d80a7075a0ec40d189d71f2e18bc2074f97a12228124ebc9a31f4e029c014801b019e246c3d481a31ea6275c45583ad0762103c135862f21aa26261a6899e925300b41d6801b07663e5a0d1cf5313ae22ac49481a28f5343ec1329108834707b43d481a3132a452c4c447a983da1ea48e8914910ae2f8c96589d492d325a4476899b2406267a4ebc3ad0762103c31489d713fa10ec4ea49d7887210f44eb514d922232bc492510f805a008c014801b29fd44261d883b3268a145c0ed8739052143ee1d883b3268a145c0e7872d073d424629289faa0f73fac82f82bb1e713ea631a92589dc71d941af8ee324293e9e1d683b1082124a6494852b0a6227d2494c92d0a4624a26d1c1b309691a5e09986971b453e5e09d84ae9efb0ec41d98d329ea7192c1d783b101ce10d27a7d10f21ea11fc88b4ee9819a105a773c63f08593b860c393449dbf4ec495692e293d313bc4f44df1875e0ecc0a4814b1be11c8e07387229bf344d491e4df38c0e103a6f8c971195e277a6f5c2cd1e9537a6016801b028206f26f2d47522e204740a2468f8d1e13b48c84d519aa22a2a6eed0b71f260afc86c4ddb9bb60b3462c4ddb9bb63af415b8ea49bb70ad41678f5290634d043da8292888720c42214dd786c248fa6e0c18528c136fe26384b49b5f171435e941c9b571cbc6434a2983e214945144d038c7e536a41ecee110791c262988d0306ae1c243fa4da98be617d43a54d9da59e36aa6cbc6bd2499364678c8eb505763ba26c4c2c7057e438a6c3c62d0c3a161a6bfd1f90b0e17e41484217896e085c2574a6195d204cc5304b4f8e5a1a2259ad2f903fe07a407f80b3228928c65188b35169d35962b694549a8f04848ba4d43a1f63e9c7be858b1ef534f61b391fe9a6b4c4c69a8ef709163bfa69ac48d091e432a697c73124dd316e3b78c5a9a5353943074cbf8bf232fa68ec26726e9345e75c82b51e9d34462c785b318b9085e33d821699ff09dc04d826e99db1cbc39f86669987189c1374cbf93c2097404f8292997717e41348630996b45c48c04cb18ece493a655c0db0525329606e8bb4992317e4134821c990707ec6c34c818d7a35fa63ecff105723b6a41ec83d1efd053e1a7829726a24eb40a74c638aee15bc2f14c5f85760b341688ede98b3316415c82cb20f5316677f82b31dd9314e1118292834705dc1a881a298a318fc1ec8432985b442411c90b0901320243504005800a331a3f6c54925d50ca619481770fda1eac07f80a7185920b6100882c989b056435e82230601062e0c5845b0a3131268ae8140988708dc98b8292986b0124a9b45578912121c76d45118aae4c142884c2f8ece0e6a615c6e50d6130661b4952c98270af479f4c0d8ece321a0a6c34f02992ff612d809f25112fa631b8aa98eba548421e93f8954f05bc0fa930e942f4c6405448a3842609d244cc4112a2e106242fc57b0ae6178a41ecee121020ae478247eb8b1e3ea23f2c11709ad137e3f284df09da2aa23f2cbe909ce2a9a3eec5750ada178a3ecd22b0cc11e6e01d8197015d1dde2cb8c1928091d1e012801502751c16133940e8d9b1d1c0f29162898b07d40fc8a16812313bc3fb8897107a1e7c18b81fd17c21d64262814b2a4a02449cf858d00ba217a328d4eb1cb6066c73b45d7896a13da228c4bb23590c9e105877685c71d5418988990fee36743fa42d58212120c0e5c66f08a107260e48eed08fe3b9a0e4c497090242420e3c18b024507062c88c0925be33020a6c309052e1abc36d874f0d221f743ec889511460b5c16a86cd0e06162c0a687eb064e07243f286510b5a0104a1d9132829b1a4436d874f052e0c243ee88a30e06181c38286af112a1b342c585cd0fb20b5c66782d50082071c0e088990fc20b8c6b489e70b66072c0a687e50c6619442eb8a8d17fa2ac22ebc4890a6204d43cd85d697fb1d9c33041c186120a5c0e047dd8fba1f9ca4b4bf78a62) (ReplayFast.packedGroup 6 0x6c1d984dd07720b9418f84af024a04ec1d984dd075a0ee4172831f095e09246f442e586f60ee2124c4dd04920ebc1d98caf0b0600b41d6801b02820a94256936b0d160b9418189fb14f90b961dc84dd075e0ecc12484d50efa1cfc1d881e1086a0fd439b8517028e1aac65783cb120a25ec4fb899b03ee05f414b82e50fc61f7c60d87db12ce0b5c1a3810287970ee426e83af0766092426a877d0e7e0ec40f0843507ea151439b8517028e1aac65784ef0eb223a447f88ed06fa1b7414b89e70fbe1f843ed886905ae18e41a383ca877313741d783b3049213540a38caf005a0eb400d8901140225dc276830f077212b4257868b024a450427c8a0502764dac4ca829713ce1f7c3ed82d7068e47a44d144f987660eb426e8901140213b41dc84ad0b0615c45f94249849213e44f7466b885a23da2aec3af076210dc9d589b289f324042738a0087eb275466688f687e73ca4a2e8ff486f713ac1bd43eb8b0615c42bf857912ae00a42bf83cd84ee09c41ad82628797040c47343b993d227921bdc4e912090c7e4f488f8849326e427288f28443266c5ef89f683bf077c3a5420d808a16746508248838745440e44143830a0cea087c2cd05963c62011c10f068a008c2c1802d0ae215fc1d6857907620ecc0a181c306ca0db41b594e7054e255c4a989a3041a0ab46468521081e252c38b84ac8387160c2b886a1075a0ecc2568345044201e4016801b0282070c4a589eb11f20c7c1b38df1060633844d141438b0600b42b8801b1252050c1dc86a706f50ee61d6810f12520ec41dc8717081d0ee600d802d0286160c0e1894b124223e41b1812b054e364218fc583005a0eb41d8831f058e0ab484a910521ee0a9c5f3831d065620041e58fda863f160c01683ad07620ee485082a717ce0c74195880122b60c7a1dcd18320d90c7e85591ed1fa9043e01185830ae20eb408790c717ce201443d831f0d420ecc86d83b1219e0eb486386f31efa308486f90e10a0618bc4a9431f875a00b400d83b321c60b445758efa821f043c01182b3059651741d6801b20fe2bbc781420d87620ecc849908d0a064212087c023075a0ec4106810f28ba439a106c3ad07665174877410f80463b84a5883ad28ba43d2011c0290afe0ec41d98f891f2a0834792810f041a3c94011831f1ed60ecc7ca83b11f120eb47bc802d00360ee4734808f079a1e143c5880d10160eec2ae8c311f390f363cd80af232e3ad21dcc20d1e4a008c18f8f6b07623e241d68f790b0615c41348f9f0bd62dbc37986fb0d423e8218fc3ad1ef200b400d803f008639a475a831f019a04ea18fc3b31f2a0ec47c480290afe043e1308bdf09f2254a011c20d1e4a0eb47bc802d004600a400d810f007e39a413294fe821f0c7c1068f25075e3e0c1d98f9507623e241d68f79005215fc1d183b904ca22e412f82611ea62f7c195894912a63d2c1f683eb021d0ee61d883ad041a3c944a28267082d0c7e1d683b3077108361d78f8307663e541d88f89075a3de42c1802d0746083404a85f107ea1f448f6831d054e3d2c18f8f6b0cd6043c1dcd21d1f39043e08783b910022034419876b07e60f349f7466b875a3de4016801b007e010c73491a11d690fd61d88f890be202541d98f950ef20fd427cc5031f39137e01b85971875108608189648797456c8f6437b838626d2194d3f51001088679b82211ffe0ec481b83b32092160c01682ad1fd20a9c18e83ca84430ec481b83b32092088434583291fd20ae41bd896d052e0f2e4c2850320a50dee18183af076632bc18c89b9138e268c99588f286530c0c2c1802d054a0ba418c823f138e268c47985cd03ea1d22110c3b320920eb4810905908fe12b44da40818efe02020e4c5b70441070e1d683b31e0243dc78c84812221053e7be8029075a031444c412d818e09b2081ca0b029e070c4d18f53005a006c1d783b304061ccc455813b025a4bf41cc83030206247c49988e3126e24bc49684370e8a1a440fb8caf16ae2492081c203073e1cc493782430b0615c435088ab0392040c5028a0119ca24020e4c3591311040e4558103133e266c6bb88ec8207160c2b886a10406036c1d683b30652283c25a8102825b271c2c185710d420d1400d802d02761ccc45583af07662444081892111c61d140968caf09f1040e34985830ae21a8445583af0766040c4cf898d11da1d3c09984ed062a07ac6238969195e263a081c583005a22ac153810303921ea448441c982ee07ac0958eed052e25c44bf86db0e9e1a5a081c17706f6160c01688ab054e3d4c13c83af07620ecc657866b02060c540f5812b1e1232140e489dd13e2137c2108d48839304ac0f5831502ee1b6c3a78697188e277a081c3ad107a0ebc33585830ae215fc1d1857907620ecc48488f71526158c2998133039253141e58a8f1e2a3c2433a859d020524462c185710d4220b600d802d02760eb41d984b48e8b245449b814d12211cce1018db90e8a49bc69780db1ea60e1c416839906621cca416c20301b61d14149823302011cce01682030046302c1d0882d12b61cbc39981e902b61df426e89d91236275c184896c93b325ec4ec89331402241421b8c9e93af25b44e38df9139d1d1606d820300361d141c38d2f0cd20ecc1d88bdf13ad37e690188f293af160c2b886a1075a0ecc4eb4d2f8406)) (q (ReplayFast.packedGroup 6 0x486a0a1c7f323ae1fec1bf80d103f2227c17081cc805300a410a821302860fd44b0855d06960d5c19d8185121515762c285730d421d2480c43f582860fd401580190e06157449a83530276241c0958ec68e0751fc06687028e930854898470386060d543bc821304de08548988d070fea22040f787550c0e1c243a487028ef30d542c285730d421de44984749842a084c36b86db067a264a0a1c1430e910fd61fa947e8e9300a44d785850ae626ac35087788e0f08547ef43f5842208ec06383f4828700a44a08707005225044d7814306b2245a1a5c34b12811d1642688988d571aac8fe47078aba2e8a249c0cd122500a6014812d04060854109839d073e1cb419e893902c200a4096896082c325740a6893c80530e742498939042a084c0b080290b0609e4013874882c31d14249839d0e0e25e43a888c90b06084c48781ed127251fc13780a712ea181c0b04707873a053c49c44938ae61614350858304f208540158027042600642498ddb027600a43838749819a5182249c7450ae6161435082150426124c01487490ef31a4480c4749842a4d0c4cc4493842a00ac00c813b09261a4462f8931120604ac7544745873a237c4be87451412053c4b0439d842a084418c82fb05f21cbc0e8839c8e8b241c506830f140610f466947338c0e029c13a414f8426053a393c93d069a242a383c961069e24f2380c73103a60e8236ec4bd11ad1b4606691d285bf0c8c16e82df233d1a9e1088213230d1a5e329836e8ceb1aac180466b9e923d6c1578eb086970d2c49e465192160d2449e46358b0a15cc2c0857b23bd160e4b1857f94d64f341088213230e00842b982110032373ca434579819a18a44514571a1ca3db415d90768ac70854109836324591576066947e8287085410983610285155605391d28aa7030ca3f452986d2084c66144f9842618bc137412d842604b2249c21518b23dca0bac19102e9108e00d80dd070a056435e93e50a964f3c04c80fe884313bc39343f58032008404443eb86ba44f21e5c29906850ee6263931c87670cfc19d860117550ec65e58adb0a562efa1d7c493090242e21d6c59d0b1e3cea1d1ced30aae3b521bdd13120310de62f68cb28653122c23a90f0863f121c242847121e5092629485330a5e2ffa110c651226d071674a90d503323be20c0c1f103de07b451f4175842a084c377834282c310f43ca408d8ec202320a7c62904dd034e3a9855481631cdc38e40238e7e136a00dc01b09fe0dea00dc9c7004645ac00d4023875e0ecc0ba8caf137e008c00d8f7d0762297c069816101d61d647be8249016233242a988ff0a4a053c47140b190aa209442c88970eb20924479896d136605241878d4d0302068c01a80b100fe4a92069c7590a7e290c0e288d110aa07ec47989c313760de44b689b3104a0524357863501a61dec2118866838b09246648c8311850236046945a834707dc64d41758046006c1d683b1081e18bc4a741618aba270a081c765190d008e1248023005b12e427e401b8036273a014c35d0285006e081802902c2006c482890104920fac66788950e9e0dfc1d783b10a7e33ac4718ee111fe1b6443386330c7219aa00dc02902c2040c2c185710d4211bc12483ad075e0ecc11083b9134605d43a78691003607dc4168ee1096a049418f8c470a46155488190f910b21e7c44b816f0da20ca4450401b8b0615c4350802d075a006c1d993010052040c11083b9134605d43a7816106fe092477083cb0c6e0e8c0e281a313ea35e466743cb84020d9c97289c287470ee44d18029020608840ba86910e9e05842c185710d4209241d683b3096a04940d189e31b2505d6499820106ce4b9433a8a0714023b844fb88bf04920e8c0fb85230aaa0f2c1a7899b030a05d40dd80c311b90f2e1248ee113ee148c2aa885711021b641d683b10afe1c1a1dcc221005205842c185710d4209241aa83b9084224ca110c5830ae21a842b1416184920ec41d9830311de0f2c4828d3d140224cc3a981f706b214c4095855510ae47440b083f504410f2e18182490d220c544808d3d11c60d645fb86db0db213e2081c5830ae21a8412483cb120a259c2bc810288433b844fb8a010a4632321e5c0290b0615c4350842107720f2c48043b986aa1d3c12483ad076231ac2b181f507720b8c2bfc6071dd10f2e1aa8249075a0ec40fe8df305c500a601483cb134515e69c887fb10ba158c4998ee1140227dc29192348ac700b41d6801b0766065498043eb8b0615c42bf8579075e0ecc35686af0ac632bc47443cb8eaa09242c185710afe15e4472895f079631aa014c5830ae21a8401683ad00360ecc98082010d2e0e6434b85710052080477085830d421a9c2bf8389020615c412485830af20e843a687670c620fac472895f12a607dc29183151ba11a5e2b8857f0b0615e434b835d12be24fc0a6831912751a9e1d683b31b451a5e77080290b0615c4350857f0af20ec41d9895f12a61a4486e90d10a064392349c03f292500a61aa89a3005215fc081825f068a0d641a7890d127e4e343968b0a83470ebc1d986ad0d5e068a33ac7510e9e281a1bcc37906fe108227cc3b1076627f21fac35124610f2e35686af1b890ee61d783b30d5a1abc8a6437b8492008a18fc249075e0ecc623919113da32bc4b942e58e02215a124c02d075a) (q (ReplayFast.packedGroup 6 0x21ac057894d19020582057c5850ae616042bd86ad12bd00ce2c186390db61d4c0fd853f01a20dfc42e87931052057c8ca93b101e64ba4952803300ba02bc0bd84bd0e561f5c3c1417ba35a0f542da9410815f023c05788168287270401483450b06050c46988db119a151431c8761294649b493087fb0fe620a497492a507d205ec46f852d0a46235446c818702ea146446584530dba4f620bdc02906da231a0a1c0290da21e2c0a18a0306da25520a1c0290286276c1b689468287160c01483450ec230a493687fb0f26211c01987f323ae20a493094a3032a18e497492a525c6141404781430a121e0a0a1c05d075200a41a2926d0ffa1d840fd853f0b0603441bf82070e5612f48d688171022004440e941b02f6195c0a1896a8f1700a44d7836d12811b4636889bd13421d4c0ca8029068a160c10a8211294649b49308c290ff61fcc29187931052475c423878312de320447a84e513a11e0e019858325d24b8c04a9173283502be3c580ae8da300a41a285830da226a44e987550a8a18e4a8487f30f06264c1b089548f074f6435789fe8da3160c01483450ea61b44a51926d24c230a43fd87f30a461e4c41491d7108e00cc4d892e9254a4b8c282941b1046206c3c1880f28ae13948d646d180521b444c0836112811b4618e86f300520dc431486d082c325840b089388ee31dc440e941a929307740ea951a928b16948ee493f8b3e18c23d9c0730f6524ee43481b6926f23bc0db49338146180c12f492f9ee60af47a1492d81ca00ba287c1790a1e2114683451182f207c4288492b89464ff2494c4d315461ad415249278af616fc2de8077005d24969d3802e92431b64291886710aa034a48fc5870dc2178a48dc45b005d24561b681bc9223014408b84a10281177665b81c88bb719ec24f92108ab717742ad85da8ed71704a8a421fa2a2087c3b5827918ad243622e867d024524260c392bd07ee032420849078626523c9ed401b803635fa482c01b1669240e00d8d869203006c9a348ff803630d2417c01b105d100e00d84028dcf006c3734535803614d23ecc01b0fb1063e00d818e90a3006c42848f98036542a47bc01b29e1174e00d85d291e7006c8ec48ef80364be2476c01b1a7d23a600d92a68c33006c30c48e780364e82472c01b1aa9238e00d92fe91bb006c55b48d180364bea464c01b265d119600d84649187006c8414871803621c23dbc01b0f6d22fe00d93c69173006c62248b380364eea127c01b049d228e00d93849143006c8dd4895803647e2117c01b045d21a600d9314907b006c94e482d803648ea3fcc01b24551fd600d88b28dbf006c36f47eb803645123f0c01b228d1aa600d86a8805f006c01745878036161a3e8cba901491ea637c860e8f37285c1de479598263c9a3c8c0290ac60db4489477f842a08441688b508efb0d8409d4779936253744de475f8822145c24c950e8e93146c44c47338e72199a0efc1dd03bd05ce27681728653121c194420d88f20832393c3451bb5001660780048e0f07f45f0439d8b0a0e72190c455064109ee2c2827a879706241e547038ec2516a36bc0e518a11aae3208c528ceb16743f5465183fa1312000c0011a4915e600d82790b0648da2aec74f1af9154e1848cd089f30c1c6ad4173862a05ca249c30329c506960fa81a482ff0c5c0bf439d8d6e26b21a5c21525a10c8e184920282db0d640b643218aee386a16ec1eb19d109ee35b8c4082fb07ac8c4414f8b8649020a3c30b0f2104b618a8cd28053053c328812d04f600a42c1837f042a08442bc86250696124c977854102fa0c8446380d103f60c8c053839d128e18e421c93b10f621e340a391d70fce0c0444f91b905ba24e21cec14f24ca00a2191c02904f6053c31287210ae600640de930b08310c86014814f0ec609ec31291cb004e16046fa80c505bf101420a414f8ca204b413d814f05be154c19089411272255493687f30fce4f0c0c3935112a10c860a7827b018a08541088c81029e03ac096827b005200ac1098019227e06f4180872f0e6e1c740a084ab0952449c7eb8e97218e52dc7b542df8aba053e13d802923d2084c1ce814e83f3403c23c9008829f04b438386510b060dfc10a82110426231c4ac894101a218dc0fc875f24e63f1c7d78d0d0fe60c84191877b05be219c0a38675127104b631a812d029d09d606e9162829f09d41a3814e869700a43b1827b0af218948e58950829f13e41a5814f1281124e13d857912a909d610a8213005248b41a5893d04f6065410a8213005248b4313849304e90d2e13d802923d20d2a27cc02923d209ea1a5c4f9068e13e410a8213005248b42c188cb132e264c0fc8637087a24f41a594ad06262662328c215042600a4916898289f313e44a0439d84de18bc014427d930205dc48b427b84f600a431794c904f7194410a8213005248b42c18211127a242c4aa817703e21aac3838faf064609f413d82971272195c1ce89408d5708541098029245a1c9a32bc53f0b060dfc10a82110ec249b43fd87f3039a1aac43346518052009c00c865125ea13e4067890b04263f1c738819d1f9d194610a8213005248b427c89410ca23f1a27cc4f90051157697a802887eb157429883f48abb249c291892a87eb14ac4f9434b8ff222143fd87930b06084c32b873318210b8636b86d90db6) (ReplayFast.packedGroup 6 0x290c2ef82370b46012c5218019011245f4033810b05fe0e74397894f8a22161a085c10b171925360258fff1d8a3fdc2508ffd09762edc26a81570111219611c93df094a495476d88651d45252e1ce8a7c90cb495431dc2c71d8916de8168fb50b6e2192288c63b0a21251e8e3840492833e3c88582bb210d24f61688ef892771a0415249398bfe101249ac4150dc61012498ca3908722dc2497d491147924a65278ba708722f2a491c6e70a39247e79b8ed305723fa2432d057209240dc7da905310ca416248ec1bd04422aea432c20b001515a607f841501ae22cc22d8404875345c493b92c08017164c2f583a90a0619bc4328569103a1dd400543ff916600bc23680b7031e0ffc0524919831a00ba48bc2cb059a3b6a489cd9105a20ae484a43d5965e2cc45938b1307aa2caa487c90f058a0ab4772490f9de20ae4835490b9e520b0475149099e163e3c15c9086920f03fc5d4812311652416298852315b123d607f80b70962046c01748eb818e3e12470c76f0ab5237e5b2833c91b70c6411d48d999924704a8f48d79f2e24bc75448d58e5e1cfc2dd946a91a714d436a429184ae06349648290919f0cac8b848cd80e201b40f448cb82421a1c65c48c7834e07a2462c4d702a60502461cd850576353a460c0490c6922f6372835f0e3922ee31f91630862369a45bc0a103d107be0f7831119f12286100818506ba06d2435c2671b1d21a60f488ef0c6912f639f85c504ea0f8a093c4bd024d1ece25e87b28ed712f43b54847897a24ea414c4bd123d209625e8da4904712f46ce4811897a36a23ebc4bd12091ec625e8c488f2712f45fe4791897a2f5a2f7c4bd0bdd1e3e25e95128f1712f4967467f897a19fa3c1c4bd198d1dfe25e91228e8312f43a0477b897a2a5a340c4bd0d011dc625e93788e9712f49c7472b897a228208dc4bd02351b8625e88688dbb12f48da46db897a4552368c4bd225d1a5625e86e08cd312f490c4657897a45e231cc4bd236d18d625e86688c3312f48ae45b5897a1d2a0f4c4bd03d115ce25e85a10cca544a2b1c1ff1185155625e81a70cd1152625e87b307c5151625e82110e161c4430d92190b0d130e18b84c28a7f466c8c545298f761dbca3945118c2e1992212c5a50849143e2398c668a1346ac2e5450780264cda0b1c80d1066058a282c4bb08a250bc9f744e383861ee225fc049027512f62a491270a0d10962fc871704ce18c21fac04d018a04ea005d29f0016072a1f6ca23143e148c51043d583fa138c356890686ff2cfc2918b3686d714b42908b4c864f0c54a4a42e1a8521fe442886650bbe186213ec895120109160c392bd07862422103c6170c42161a0bfcc2d1c99049e1c087670cfd0186494815309a900ce2d0841e803305fc4b5812706362714478803300560064103813b00c22462103c02906ba0dac4c1814d1395049e0108019024d05fe1038211042a3204014834500420064044823f0b9a268447889c5136e1ab4273817e840f008400c8319024d07361688edc82f7320418d4175842a05867f2904705763cca0afce631ce60aec74441439d1203b48234131a00e3ca415d8fdc824f02248d440f183f603c2079c52b0a1d00ce01980210ae608442bd801901e6178ca4340f38c7e00a42c285730f9e110435040d59c2e4d7c7124033919e00cc4de8439136102be22984d480f7084411f40338066008400c80890c9e15cc108857b0bc608fa030c2150256017e76d8ec305763a8a019c9c10066017c03080af137a00a40fd80d501e601ec294835b133a14c40148345133223ac18a842080f707ec29f858301a200a41a2837f117a26944c0863902ea158c4d389af02f214945f1875305c201ec61940f380520d142c1876124c249b461485310a4a14bc3fd80a7105203cc4c3899d1322262c97487630c4e1b8c8cc83e9082e127c28b40f382ea158c4fc40d580520d14489879102ea0d6c49a891707ea4982057c05f006602bc4aa891901aa00a41a2852524c22502057c9550066018402f890b015e035649e817512a102be0fd853f0b060344014834506fe05e4292893d128e22ec1af863912c22f8c3a98c330db201ee212934910aa144451485eb10ce1a5403d406180be00cc46288db11960184463407b8d1a1dfc1f68131024e16d4193406182ea2364292817900520d141ad8563119a237c3b08d6326920b24514405f8066270401483450b060dfc31a805f118a234c46d81f102ee02bc2a280d5119a528c93692610ff614c4292852f1052073446f88d911aa4ba495284bf0dc60fa494588d680bf18d401989c100520d142c1837f040e03444de853f03f6017c294862923a6029c078878d0f1e45248eb882523a2216c03d817717c605743bd819f13b62304098812725d24a949718061048a1dc203dc38900f5017e019805f28f600a202fc9bd03f614fc2c180d10c6a0c7401989c100520d141bf82070c4e03cc13e8917117a26948e980a701e21ec476f878d0f1e09148eb882523a21414974819f02ba017c09881270ee103ce2c18029068a1d842aa8c2880f7160c1bf8215040e084448e88b7122e18e42948935126223840a6807b121e320449140af8a521e9c46f40338052050c1b589cb0052050c1b388c712aa00a41ae8367032a0dac4c189b10db61d4c29f858306fe085410886390066)))) (q (q (ReplayFast.packedGroup 6 0x1dec1cb81e527be012c28a841501fe035c5d4857b0aea10142b4851a8a2b21ac04283810b46178c1d0877b072e14542dd857b05b631e49ef804b01ea02dc354811b11d613f43f084da91d715ec09283810aee168c35088f490d70e042d185e307421dec1cb81c7009623ac65e886a91d7290c2d185e30b7615ec9ef8c790ae520860c7851a8ae7012c8be946d0ae50e8600883030b46178c2dd857b038e31e49ef804b0e5a321c1d08a4322fa51b4429857392c640fa28ac01106060e042ba81e5038e1d94a968c8707421dec8be88531269079600883030a2a1894a9381e507021d94a96870f0ef5079602585a3046e004418181e50a2a18944af81c715f514560e385a30a2a0b6c0928011038e07942b980190096116c181917d129515ce00c93df0b46012c1c085150cba196c22d812701121e0c4a984b083cb071c008830303ca303464382030732549c38a94f883cb10347c28011060608dc0f2821505f229f20f2c40d1f0a004418182370b4629f417f89610b761adc10341d583aa079407f4515a9f2178a22dc5df040d0b9e05d8415014609c20e3c04b0b460b9c9ef81c7093231e42b28459907613f20e3c1c705ce0044181823705b631e42d1804b0a2a30142b9801922fa25ac52185df08b61cfca3684588ae7145417393df0096031c8e98415010a09c4a3b80a3123514569ef82db024a071c173801118f2168c0258515004201942b98409018e290c4ae85df0bba23f482989512091177637385168ae70b9c11b93df0b461054138882d28ee16e49de82932879145663c84b10a2a0224063912723a617722b2c06711d6022228ac4d509a6078c39787370e7e15ca22cc2c505923e820e3c2e700220c0c11b82db27be11bc63c81c7081214544b4849f08b2159413291248acb0b147c88f811f0e3e347918f8f1e92140c2b288212835116602585a3060602ec063896b12d219f40638459054925ae00c87eb05fe257c46ac72f0e7e199228ac01112da0b6a22dc5e3111e29f222cc01f146d071e1738011060608dc16d93df0b46012c138827723a625bca3b88d5014623a422c896b038d1166195935a838f0b9c138896f28ee474c11b82db024a4f7c2d1804b08b2127c41693bd0b7250f4149890103c2071a22cc96f0b460b9c13888d528ee4f7c00883030096028c11b91d311d250fc13b82db024a12c422c851508b6144c90f802f0ef61b741cb8a7c92df0b9c20a49678232056a4afc96100ce0222173c62905ce004416d8c790b4625b44b3895f180a25a24b6d3df12d712944b4c2c505923e4a4b3c2c51f1d258e025849909fa136c66e8f8501110b9e3148a430c5210340088303046e168c7c28961286e2a0c18a82e692c30bfc2dd85e292b709c41988276802308e4008444d889a2c8a4abc2d118f920ee46a84da889b10e4595401180220b6c1688f28802308dc16d93df18f2168c02580110812101c8039471093e113441682711076178c4a185870a221d8c350483b8cee19f42698a6d27a920b6a3b921f277a471ca1e85e303b645a2226c409080e4f7c24f804b28e231e42dd84d3089a51dc1388a6d1ffd1136025947127be127c63c85bb09a6177c2bd85770b4611340c781450d4111360428a43283d0e9e0cc85970159004616d93df08de31e4025882d216e51c424f8fbd214e3d6c85490b3216242bc1058063074e010428184bb0212113441d87c30022023c746840d157e42d2416cc7900963fdc8038ff9200251c44168ffe920f02dc354482d883a20b2435c6dd01112196a028843a3361ea2416c54d174120561638f0e90271f8426a47cba93a2cba2eecd2d1f0a08e42788a7d0406321c4838765083d13c611b823905fe0be439787370e7e16ec35b841f0f1e20b42b943fd8bf221aa16dc237047231e49ef804b10ca256c2ee881305b63c747d682c71f750b6e25084a708de168c1fe82db1ffe3fdc8008ffd0a9a12ec228953f09e10b6e25384a10b02210c16d87cb102a255c22882c71e69210e79782c7206516de05b802e85b7072416d89671e4e0b1c7f845819e6e0b1c82c43fd88de210c4b085750afa16042f182070ac61444397876309a6449c8168fff20a616dc0e4830f07fa29724b0c96112c6072481686c92065258e16d89631fd2259e10a8965822a158c09d49638d92449c7f884d3042a14d24b0cfff200215349d189bd0a6a134a421c7cb102a255c4218fff1fee11447fe4957a0b240cc228905090871b241638f369027256c4ab85dd88de51c4255849f1da63afc7658ec51daa3b442a684bb153211442ee8813061e210c278495f8bc6449c2dd84d290cb08e49ef886512b52576044912700ce13524adcf331ff63b3c2558959858e411a4abcec512ab3a8c4a6c2c71db521964328a43003208e49ef8c790b46012c044917d129a254c4aa86170a221cbc3b1946d12523b4c82b84ab20a61be482c495594864dc42ef80190b0e234c1ce91271ffe284421c892f062e2a424a9d3df0b46126427e8cdd0e5e144429a494da2fa012c0448a43003208e463c93df0b46302c6178397040214444a6849909fa14d466e494d8b46006446991270a0e3b4a432c019047231e49ef85a30096219452185df129a302c617839722fa073c28888d30b0e449c76984a1238e414c82488fd080a25462819036929b4f7c63c8239129a) (ReplayFast.packedGroup 6 0x187c33249ff81fa1d8c2f0923327020dbc31285110cca2eac51d4327831e1f2c2e689ff063229a45978b31064e2c4a3cac1250f2927fe0c7831b04064bf43b385e10bbe08e491980fd02024e041ba851101822eac4a189fe831f08fc0c7820303fe198c31283030f962a5a0c7c6630c4a063c18c87cb0cc6181c5348b2f16822c6c5a981f505c52d065978a69162607dc3e586630c0e2cc4171c35505c51d066a082a0825b29a45978afd025a2caa0c7d233010e02143318b4d01ea2f6c2058d831aea18945a0863d1a061d044a1818f07612d3691987cb0cc6021c04280eb01fe4f9c06b93751b06185c5a0863d295e13f4a7f883923bd2d06961831a967f0e1432e8617040e26543408300966f19ec0914b35965602345894b27865e0a8a54bcb3116562a5c2988aba928f251c2c340bd816602f40174b23865e17ba4a7c943129d2c3e1bb8ff295eb0d4c55d4aed8f064fea563c35506a62b1a575c497090643124f5c73713d52ba63aa8b4895b329a45988b2b02da2aea34bc69706ed2b5627e86bd1b352afe9de84690ddd19a66078668956f2c4c6448b2a952f2c4c1238b2a85bf0b7c1b849058a4e2d1a1d8c3b1120a2b842928bc4867b0d040c4893b06792a461c287eb005e07a408e8300951f056c0f449ef8a622b523a0cfb720823f3c81c8095205d03ee06281ff23aa324c6d680fb0e8227ba541c3fb19492a0635c85ca9403054c500420d9fea3fe48008fdd1ffa08347944a7b89fe13f422a84da94d73cb481482bb1fc129861c181e894773d1c8ab45218a422bd251cc4a50d4502562f88095083a45645764a2980b64b72511c6711f25288627e90108f8b16ec35f471b8ec61c6a0e4c7c50391287e76382d12031187e30a861f0dbe26e250bcac915be04b452d4a138ec6187c4284a11829a2a02507c0431d4527ee54694a5173125e62cb94c692d303dc4fd481592f225a440a4a0d9b7a07848b141278702049c3c184b49417028465149a193422922504c32b054615f410e425984b20cac503c995060126763c1899c940b08046054a038c0a161a4f9c9f30475280622b84d493ff161c94b88b28da71d5c36949fd8eb21d3c60149fb81ea186435449f98b321674a598faa93ef1684386878e8ddb0d0c37486ec93eb16843c186a093e716fc3bf49f18b3e549ca7c87150e1e1e3a4f7c0d7114527b66a39180935f16f4a944639870616d431c89ae93d7181429a49e98dd20d0a4efc73713bd279ea4d812293cb1d0c0f194a91a59278e27f8b0f082123ce05988f293bf18144ca49dd870a0c6a377c6ef19b5276e27e815903d119863b1866093b316946b2863093af18ac30d899482b700740ad49d5825606824e9c3fb22c510860fb8420934b2e0c4d28b728e671cb439944f982ee13e24e8ccb522e9273e14c88b2938f0c6412049c38e6e0cbc18049bf8cd21dfa4ded449054926eea1181d31b4e15d43bf49b9932a16d24dbc3710536237a47cc01d11f10af67b28f41057a3a9a4dac7b307c126ce0289152936313749c94061a36201822fac5f5135f1ba42c348f9802623e24d4cbcb13522f423f6c7ed0d72161a4d6ca9f060e2de24d5ca9916e60c8c56d49a9953e04b45bc49139b22244c6d88fa0934f15f413049a5829a2f224d1ca87029a29fa4d0ca1b149e28549388a4c933f07dc509499d8cfe12d24cdd26f0e62321a376c6ed0b0d266608d9210932f1dac1f149958d761adc2c3418f8dce063c28e45ff8bfe16d24c9c7570eb22f1a4c8ccbf051d263e2fc858692bb16c44ae415b804a056a276c4ed025e05ba002c0050f9d263613c8583070e09843f0898c92eb1dc40d781a912e90cc619880a113c1263619881e893172ba45308a9293131c3c38a85b4930f460427e498591da1c7a4c1cd2b09f90c2e5af830b14f526066df84fe92ff00a446e834092fb526c5a0497b8e5a0cfa47cc01f11f106963b081a492cf076c0e981b8845f036c1c380bd030a4dac3a5822f119a1f844b34071813601c4994497992d23ac24bbc09b0c0648149de840491cf01aca9188308887110c5a146d18e7200a402380f7010a2374473833e80e3026c36881ad00e21caa4bac15b03d125ce84f82d11ddd25c651e8a4d1472051c50a496f88de13fc69a496d853e161a49ec93d21b1258e388878292c316c42c78c5c92bb163c6324957840603fa4a9c2e92849254625486a292970b247b94935a2fa4d9248dca3b172123d6334823091d70454017486b8df21bfc80c46eb82f21b64375479592ae1e5228fc0651af513c62d4851e872f0e5c736858b1cd50e5e2c885971d3d0b7e0ff8185036d0b6e36f871883cb0b141648f3e802307940e38011060608dc1cb82df05b613c42b9cc2f181645f442944f18096168c1818afb074345f44b542db85be0e5c0e38011060608dc16d812527be168c025808501ee03d46068afb070a34ac27e894311ea239427842df8b4608dc00881e5072e0e8400c85150ece0b7c2b4c7f90cc90b7e1cb80110606145460581cf046e07941d0917d27be15f48e382de8a2b08dc00881e5072e0e8428a444d889a289a28ac3030b46012c8be896b14f90e861818c0d1f0a29f446a82fe872f0e5c0e38cc500210e5e2d185e30b7615ec0e38011060631e49ef804b072e47fc33c8a4322fa033c2b9439790d60e042d185e30742)) (q (ReplayFast.packedGroup 6 0x3cc5e54d3fa99604ac5314a9197160d4c5314a8b87622a2a0c6c18d152134de83982b91df124f649e8f689a6b470c7bb4a2394463d22697d0ed057641f21e9c76d07a5235e21b8fa8831b00940c681e88e4f1c9c46b4d25964e3dba686c7c90ed5341e388870b13713326664900299f3195482e4ce9842a23ba672c6551db133860d881ab03d1336e1c28b1b26ad277e39f89de99a715ac9214cd1854e1eb42f74ccf9d9e0b3c8234c5798ae3a8a666cc671e512c6e08c8b1a999319548024cc7840e18f42e54cc38dca1dea65cc62d24bd32de2d288110e1618c20c6c301031a51d265acec908f23b4262ccecb18b240ca652d3af0cfa298608e811914c20a8a5ccc2d11e6d07960f28b98994712d48d8805e99430b2c65046938d263f12650c2b91fbd327e7958c9b98ce402261dccab03ce30ea618cc311f1d324e38b952c990b18bc138827706c650f2635c2c5055e3c9a632c311299512362468ec498c33ca476282b91fb9317e499835b287917fe3d687828bf717ec2ff4ae981ba255a545cae9048e2e4c545816d159d05be095816e98bb04ac76a4955809610420f2c1e512a91c062178701085931661688f2e98af0b3c79f4c5383fe375a628c2b7059a3d223cac7951e7531268d5941d0c8e09d2622cc291e6531061688ece98774a441258372943f287c7954c35822e12fa618d45d21d112ce08a84b28fdf10bc216937f03a607843f74c2d831e0a9a614cecf18430b448234c1b8caa3cf259dc18f28e928ae59d8a2a8f2b3b5c168906280bf1e5402f4ac7958e2c4a4dcc3851371304e86a8e9b032e3c32608ce9d032e3c5a5d1c04517453036297852d15c1300e0c2894296772ce421e8b3a97ff1abc0a48d3697fb22cc4ab4bf38e7e1ce4344846497cf464c1e94be188f244425efc5a7078d298e5318ada875f3fd41d78ec48aaf54642ab90210922414a2abc48b090e408a247c5570746123c82f45059f6640ac7f2850520792f5e2b786308927124ca5390030d8a401a5eac46508652ede44a8292974700fc73145138a2610420e1cf1d038620025d0c99505f12c9e59382cb05663baa593d07905723bf2504ced71e760ae47f647d190663182038d42300e1151631585448e9f035c3e8430f8e9e0c3a00dc57f003527f61328a0889db0c5427649bb850a26ea22dc70908b524062cb889c91ef4f3448046a78d4e23da127c57f049d1fd62bf87f491e31a1459342918eae27f206fc0df0521236e0a89292917b1d9445e42078e12081a198c26706611c2646d80188cd30864334468f91e251b2187c30f0d1d139e0f887088987139c26148e3842a238a5cccec51e520b448034b9185960b3477a4b839fe63ca41658ec496fb0a7c19f40e981d207a25b8c933081d25b604d8265288e00bc0c4c18912d92dbe7978f311e3a3ccc04a8f2096cb3b2479682b91fc1280e049801914052d7e7698f3705a241625abd0291e5a0b4476447cda0ae40847e687cd1d01205640a93c8966f19f459b49d583d62752566c2cd056e3d32559cacd15652ad617e8dd90fd52ace9eb8b92954b00bc45987d0951309c4131818f84e20cac13b4093812618a40c78662947700f4a37432189fa0c8427f48e989fa526c657418f9476024c314818e85f33764474418f8126031c0c782f90cc52a0e1b19171095d1c6e18a8b948a2b0c4c1888aa4838f0c4454e418f8126031c28a818f0bc2177c049871b23a609c40e384fd150631a45448f8510752a2627e84ff2936115435482550b0d2a0e27e84ff012609c413b91d3046e48cc2f085df194a2f5490f943d0146133426584c729da2ea419586a90d1212a44f341c7812609c48e985df151231a40e38a83181a23547c28b4d14fa1fb2544c087010a17842ef8ca517aa487c05183e511aa1aa42318ab6938b19fc26b48f1938a4f444784a1195662a245088ab496a33d7c63390a0969b1374a544b4186c6098a4b6c02912da0d0258dc11d03d12c6622a8cdc93ff27fc56f4ae997962a645c68ae915b52bd6150883905452b6646e8942934b26945e5496d84a625b419f490d8d4624349b04ac9a84a08fa55bc7e109ad2a5e229851894071fe45014a83831e28ee11c851493ff2b2c570814d1591253e5e88adf0f4e2e1a4a1c0a104c51586257811b0ac1236e04980c729011c6e314809280ef1f8426380768a2b4c9c049418fa536024e0c78c0d198a14543e585e10bbe024c3b1818f0e3619947ff8763129e37bc27f471b8c4a024a28ace3f0127063c6068cc501250be607e8f85046e0bfc17c872f0e7e16ec46a821516322cfa049c7cb0126063c606871b152e1f2c0c78c0d018a03f428a87ed09fe250c2b147eda14251747af471b8f96063c6068df5152d0f569078c792531024e0c782410cc61c6c10880930456081c30b8d83045233b40c78c0d010e09ec54180b707c63e149f28dbb09b60f52049c7cb031e303457d8b1316fa024a38dc18f0479024e0c78de1181a2cc45978afd16562a5c04985631649187e5898af5156d13e63f685b4864f0864607806924ea23320c7c18f046a198c312818f046603f418187cb018a2b620c7c18f04720c9c30f88db25fa0d7c1a291e90f9603f40538a6915fa2aec27c8b048c3f063c18d8327047217842ef911d13fe00a4476861f0e7e196c3fc83010cfa1c6a30fc3850ec6) (q (ReplayFast.packedGroup 6 0x5b45e1c9a919aa449c5e189a515b62a645e481a199de07b409581a1177d2f0e0fd8a17180e0d644a78c3319de2f0a77ec9a90c0e05b477ccb7315b62a641918bc882db26a450b8c0702da2a722bcc57905193bd614388b895930c645644ef198ce3c82776c7590d9d3bae174805e9dd32ec45c64ee19a821a8c76fc46f193d1d2e3a582629dbb18bc6a08f2b2032327c168846f027e3b1a74fc5f91d3b06ec90389429d373ad46338f029d2b53d423e94fa9d1b00e40218e0493cf09a407e4005800a09a4133823f0c5e39c42378c9f1d1a084ca838d4104a253bc89f831b227204e411489e69d1b00141338e7108de327c11f862f0c5a084ca838d4124be094409c8137063608a40174e7189fe3354a554329a042319c79b4005800a03341944df385d2512a578c2b519423c9a194c23f000a102c316862f04d62bc46a083291be639c2194c0290d46334c237849b0bba0ca2738ccdf193d2bc600280c7081618b4317826b15e220246f9cde7027e062c237832895e3350457883291be648345f8895306f537ce5218df29c874c748ba9424800b03f40024de998ce408a178c62f0d45001617884ff00092e3679f8919a8ba40a2074c8cd05de03a23fad20d2a461fd4a7e828c8ddb398c6338e7885e32464002862f0b4a1a843b4841f09520064136805305e2212c4a486830636088c11485ff26fa279a178c5a50d421da41b9838323e2073c0ec82f10dda17fa48cc26d12320d845c68cb9896a45c402f4b8d803204dc09c81a9035e08fc10c8c0f119a00bc3598acd948627a6799945d20392466136862f003200141b9891900a601ea48cc46f093a1bb448c407b80f608fa48cd3bd14860ec472146eda4f22be2178c62d003208fc112822705e2240c2fa873f252e246436d4683a9320c366b28a07063506d60ed81d303690016317800506191936238901e861b1a8c66a8acc85e3089c1128903252e22e2002c62f000a32e203dc31b05d208a411583730c5a240c376929712310016136823f0432303c317807b06061da418d913928c60bc4115822310220c340d78137027206a40f4892d1bd2193400284ad0d06240a186c26d00f60dcc377830d1b5a27a4481430d94b201ec30389a107620c343b991271e3e240a5b3c1d9065a0c025b0cbb120b12be61d889fb9e725174811433985d60bb419c81df03d1222e57c8b8e91130ad47584437979e2f2c21b8ba6861b0c345b08b8f171a27ec444430d861a2f1c4458b669cdb13f424e83d909b539ae34384ac865335041d88328911318dc4444de99bd216d2496c0e1125939a60368432868f0d1c5654e4d88ca3272721d0eb18ce3e426fcc93d19e23142667cccf28ba37e2058c72f016132761eb8a809187230c64e4c5198a24f2a71fc2cb059a3c1270dc015281137a6334864c959b2ec45664af19bd22bc2705c6df0e3937e67b390710576432a342d34f150a1a149c64df3a186319c7b4433983d20ce46a64df18fd60c026f7c2a30e4d37ae33a859b0b2243f25f0ca4f179e10ec5d34b7b9ee6517486543299eda319c864431f86520c7c5f0849116f52f8618f8be121ed37a66f48485090e432a6f4d0e30922431a6edc72f1bb52bde8ba927a86533d3c19490f908e6444a578d0df21ca122c864488b8c6e222a28cc1870a31149e57b852715e1376e39b873f09f12b367d0945d21ed15c65668570999f0acc166945d21010cf619e87ad85461eb4412433d86820cf40ed87ad1aa1308e33a8c2298a331448454acd959a3e941599096992b325466782b71bd5333e84a82b31f413256871907505763daa5cac7370e7e1d0c27c4a6194c20a925bdc47b21dd2bfe3b58586927b333c49e4a5786e646cc1d8430794ae0c1c18a8afe96db0aac15f8c94860b2db4189830516f5020601c805b01012db65b683091729376656d843915a5375e3d981e90a9203840174dc59cee40340768e28930b1d8c4c248b7813e22da63dc01718f536fe3c593289a97024c3148a26930b024c00c89849933371433248ed91da4672590cc990566352a580d163180203941f24a7394ea2c0459042e58ea60b9406946f1866e1bc2533d019202e1be4809491b82ae36fa0e3c91b0626071a52bca67061229ca1d5ca7114e6295c1d58a6e9ba3396c0768ece9b0336045344dc5a2da20aa6dfc0e52861279e27f802f11de04dc4f34d158bda3452497c92f171936c609b81a70f6600ba6d4ca5b13521e9c5434da58d361a742c34ccd999a3fd24e2c9af0b0e14d44e24da39c860b447054d9d9e8a0ac47bf4d93a0d23d5c15d90a4973729145d68439173536462d193e29087165c42191329ab717ac26f469fa9ee1a7a305c60b22651bc630086f090c7548c4314d5196360a926a7cd5b1a9d35268968d491aa240622dbc0c10b6d36268f98ffa9b0f1dec2c342ff932a0bfa431cd2b07be218c2e282fe9b0b186c2c34d83859a4262528c52b14a135fe3e58ffe9afb18dc92c4d7b8df22a7a6bcc2b11e4d35de06d8da69ac704741a04d5b9b123dac1618fa092e725cc7aa4d558b4610626a8c2c71e55353e7af909b059a42fa6a6cb1b054d35268968ff293f735444fd4d47927646c408a84b0980311942164391a95a0e449d48c008a43092429685209a8335045c98359159d2f5e2be8bd69a830d549814d0d9a1a0f92079cadb177e) (ReplayFast.packedGroup 6 0x26c45af8d9515150a3e00281c3010a0a3c90080d7010e06d41b088a527e209ac7c2823302d20c6c64093e5276e1adc4d884fd18621de4481428f838606d41338005010e08cc3178aef06860c6a0dac029000a070c043828d046605a476e80c32402234406b88b3036a518408a833f0e6e1ce437485788387001431781c3051e0d9c99c81a118890a3e0e18381051a0014317828f040253bc8be8675003201249ac86e100ca15546e0428fa672068449e41c3800a163411981690c5e0c6c16c828f04d63ba4237890d0dda070c7968fb1007a138c89941c398ce070c611428f800a18bc0b4828f063653bc33a8049028211bc4d8832912df1274a5e428fa672350414748f9805209b42fc8ad8915709b401488ab004a51a458d48ab8d5209441504749835e06a436e45798b96240a147c96f15a10a3600282330af2099c638828d00ca4d641478319115619d4324c2a100bd0a3e00282330af2099c147828d03a631c413581db00ca4d640db862d0c9215fc481873f0c5e05322bcc00504661d2402382690af231c433a4749800a08cc0b4862f04da093412589c325221d243988a9513011d2647c93590e912606a838980938708cc2bf89c3010e32ac7c292570d521cfc5598acd169a25f44b78e9b142f438c1688f6a938708cc9a089c326720c6433a8a4305421cea4e1cab31303285c5bd4675802e347a2c6cdeb0cea3dfc2c68f7a907b029c07b80f5107a30dc58d497b86b60622486cf2f18ce406a3cec39f12f651823a4c28f052609a40da432f85da0cbc2da44cb925a10ca1a1c4bf06e6044c08889c3068512ce77b82d121950d2e8128c671e7502d605a896882df26d4767903d090240720b4c4b30c5e26040b4800509fa13342d28233010e13fc25480c717524d8420f890d0b0a2ff4186416989660014317898109fa133426384cb097208cc04384dd00f2181c18184ff08de18740638ba916ae080c18c816915d2215c06b91db0d52041425a874911320d2c3968cef073e0d1451194cb286e298c0b7879d16cf2694a448ba69447288c6978f74944719d46338a231f1a399ca19844e96af0014043823306360c0410a856315de12d24c0c9810c3a18b400284b3003208cc26e862f0c0e13f4266868310ae0c6418181a102d92606259800500d60224024898109f929066f48f38936b40746338f3282db26840b689a88bdf0e0c150451398ce4092259c4b3000a2d5ca6a80c7082112ce0028b5700d618bc04384b30aca4d8466986a31e3e0f92259cb57000a18bc06381d51752021c2b285130966080c0b48ae9136a035c63491db0d5217149ce44b380d60c6c3b48daf27ca16d425985ef1646238c1364513818e07545d480870aca144c101816915d226d406b8c6923b61aa42e284d708c22262289c08706361da46d793e50b6a2d9c8ba851314812d9e10a806b189246ac1fb89d3053234324e9c02f125a274a5abc00500d618bc5ab85a5011201244044857819a215a5abc00500d60224024862f096e53045ab8c6717623cfa5aecb991da52b466a08c9e959b0c6c57793e48b831704a0e4a99925a20bc21749b58a9626d23fac3950ed101f601b807c87c30f84a12446d895a1b6423643e1a41a1fd2071d50d01c6039c1f04a7f9cda13fa3fac7f52a4615ac6714a578f9226e250bcedf176117d672482bb1c7105361b985f5063500160a680c7000a0534135840b0052167c2f185770b7a30045664337835a36c20a6c33723920532450c9af2a4d053619b862f000a181c11a87dd029a228442bc36710ae09b2450c1a1180d053618c8a49134228545268c3309de053242bca9504021cc489d82931d390cde317800510ae1da42cf88a108de08d42f193170b7a16ec16e877b066e285c1b087c91b2a0c6a50bc76914ae27ea19bc46f193e09b4a838d41066e44fc55545f58bea2d9c14d8342935751745ab47efa87a1fba450c4ff10ad22062cf8cd30bc521a6014913f0619215e002859f0636178c2de89b129551d360cd819d1cbd1d0638587110f1d1b66a1684b68abb394c23f8e4e8ab3403482382cd1e650f764ca829b1ad6485216ecd0f18ce323a145cd3705960acc7724107a89620941458740800b0014083826b23920b72191c38106320b963bf823e85bb0014083836706b60da40d08319034726a44ff89a51b5249c44a74107800a041c06391c8820f041c06680a70c5e00143038303063206844d089a91786068c5e48a9d05ba2b7a0d1c9ab19d6285a083c62f000a0e043038323152a080439781a3020e053654a872d14864ae41008319029a4d544d2414d85ca10f45e78bcd16ea05349aa8b8485cb293c50a8a4d148e07dc36c85230d220b92083ca950e5e1d34100862f0702181c18183191352068c0838a4915322f244d28b7303e61a44450812515a1041e0838c32834700a426e8cd5224e53bc89d913f027221a45a68f1f07ba240a083c1fb152a1d34083855916ee05240d1812529dd15660fd8a950e9a156442d888510ae220442c88970aa615745ba834f27ba2dac4558b5c820f29fc0838a9c986728546c68a4c864718bc0028c3303430c0c18c89a1064633548938ca9087a269456d8a99179206845e543239df22dcc56d8a9917920c8c5e54ef9887a2f3c5e68ceb15b930ce31780051342301e303830306322f0c77e416d9df2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27e487f4349962a2af41a48b068143028419a89a71a992b4637484da959f19f408e4acd97022b3a561c59319cd2a56a0e8c490af620ba487c6bf021919ae487866a951f2c9c68b8d24951b14945944a5b880a105a4cfc7370e5a32da444c9791e7a162c79d46ed9aa2369c37648139582204a145c28b1e9222247b4418d870a0632328c651133d28fe3288a5b03e628fa545c1e1024624b2129c25304dd2a1614e858694b719444cf8a8c86a32b0c5a9835116190eb61d68f2d0b22409252bc02508ae2ada030caa300c128c605c875e94473cdc82c89e505a24c247694a1785663b0a509c223268127de70385051c6d13e630d84f8836b1b140da49eb86e237ba4cfc1fb133d24ee7638ca11e55155600c802f0aaa033a2f7c5ef1275279682c8fe905763cda4e1d03b20be140c82849c190222bfa4ddc1a90275263e30d8da48f231aec3c8498da14a0aec834498184560c6a4bdc629000925b64b6901092e73ccc80682cb1d9d25b676982b51fd10626012818904c5252e37484d69287098c4a1809f151d249e0b690408d071a0c869434385320d0a2aac8ef024507760ee855488430c54210406d8e4601b2384cb6d164115fe2bf8bb68a4f1cb429342458e120912490c0b9250124361ae92e091f3191c64e48eb8186314a2fec1db13750a262fe82889157085447548a58426263a416c019012627021d0c3a10cc5087e2d0882c8417082c10f48a3842625b2434c709167d01de0098076845f263412f40b3816608ba2a0c54112411f5e1c287d690af1cfc4f546eb8e2627da093c767024d096610982588a5714ac375400b88f6002a2b9c0930ae51b4607a86d08aab073c2aa45278e722c8a290ca130cc50f9e1f385210a4d20f68b187a090272d4c5a3852b15851f3e30e82ff073a08ac48147ad85862a14837430b86162d8a3d0ca310f4228bc21d8b32833b374c6f1419b8db606740cd8e5c837723bc0dd479d8e5e48f23afc139026e00ba376c2a51ac60a8a0e2c1c518251b6e777909d03323a2a35fc5f922864b1a2ffd22d0bf2450a194c3291f75047615282a3023a4822167c6bf0db50a261448da6856f0adc79342c3859e17fc161894b1d510b0e16182c11d790b3e4b98b911eca0b3c75346e98e5e2e5235bc6b71bba0b0c1638f688d6f37746c18f5a8bff0b1415f82c71dfd043e2ff810f1b663ad21d4c3a909611a0e78582cb1f1d060e3af818b22ed02960c180a48ce30e1417688108bff285c77d4579a2c610bc32383e48a0b0b4470b448f8d0e04842c243a395b62b5c2728a5a8443123c1d19059092a414a04ac8f1256e26fa03dc22104ce00142d385050c5e101c03d85790bc64c5c2de842d012915e611f804b0112147c035809596de30a49c58be10d220252110c00500f6103411094ef0c5e101c2ff804b0112147c2bc45ff8c5e10346a08dc514351616496846522c515e61108ae10bfe16142bc45ffa01a161650d8add08762b4a2bcd0470dfa4102036c42d085e01b493e450580f6138e775831a890744e439343439e2200ba194cebf05a23c7204acfd11f7640cc04a903a851f19bc3388fe6838b1d340e2416d9c6203b4741414da0963b54241905e80f718743178005080e01ec02880190b4e24440a6816d0a320d8418d85e3262e1da452b414d800a169c03d93e3081a08d4028823904da05b409b913f2276178c0a68577124e0944678416d846a04ec5778111029b0c6c9db85e280f70534002840d080e0144488828f094e01ec09b81a9035e0ca411f81c302d205b2194c01922fa4d64370806b13c901ee133862f00324ce403d414d800a169c1e8814d080e44e411f93590a3e290c2ac414d800a10342038051051e129c0a64169863645d4893414d82d208cc9ac851f00d6290c0a6416988de08fc0e1816d02d20ca409d913b085e290a194ca01224d0a3e4548004851b089477a420f844a22e20e1d5230862390a0dacf3b03430aec7f6416d9c5e41548168f370f4634ea0a6d03f029a14120b4ce2d1e6640ac8208fe5206a39f481e803700ba083a0a6d047208211ec81e40b5822e204a002c005047218bc0028233016a05341c0936102d2075c0b68267072a31c42ff416d829a18bc05a8169018e080c002808726c2161411985a5083e478c3988cab11f21e740128bfc82d300140a682330c5e02d46b288570c0e0c6418189a103422f0c0b6414d816a18bc146814d02d218bc05a80c30369053631780b503860014133814d051b16149b0414d846605320e1c169018e070a0dac5a5036a00120e1c62f016a1694002802902d206d61198f850d0505a6002862f016a05a48be8675003208cc0da826b06c251d42d2831b1aca1a0c3518995199607640e888a2836b05a4066800502d202d42d282330c5e107c4344169800a006405a82330c5e05a4133814d8b4a1f3c6698677029905a63178ee1016b06d418c8381000a070c146823302d218bc05a828f04d60e541ad836715d21eb44ff8ae9134a1ceca1b94cb24e22d9a147c203010a021c01491e30e5e1cb439885cb0e4e20f4455862d17fa035c4bd9460816b06d400281c3010e0a340b480b504d60d9c7c2813b027e30d401584ad09fa25f45fa86b9120502d61018381010e00a405a88f917fa009408a879c836b070c0da826b051e48bc317828f000a05a403c83030636) (ReplayFast.packedGroup 6 0x8dc11c8565004613748938cd5135e34ac2378a010bc631e42d181d714fa3332011c0c703aa021c049885f010a00bc3ee802300aa092c0bf92f7079a0d8c19987691aaa1e3a0bfc0230126217c0438085005e015412580c703aa159411c9527262e347431784050b7616f4426867909fa00443b491b30de244940b9c093299650dc5c583170fd9015611c823711b6031c5d480870aca173403c809304e209b49dc9527262e10141ad85bd109a13f453e801102e605fa011c0c703aa021c2b2809310be02140178c630fba08e42e680790046015413182710b3e549c98b862f0b7a1f2442684050f9e16ec2da801109fa1da40b98a2905462502202c0932a4e0a44a4d89ae80ab024c3ee82372682036c00884051886104a011c0870aca031c049885f010a00bc3ee823700aa1184148827104c6036c655883100450a4642f87dd0b3e549c29a8bd880ab031c04987dd0472173403c80eb09fa0154443826304e24c5c317884d002205cc8748f8f1d3252dc7ec41738126532ca1b829102e60c545a84887818e08dc11c91eb24ae3ffc4438a7c95870c7c5924abfa17a3d7c8508e8f1faa165467e4a8b998a3ffa3e3c2790afe16248108fb51e6e40b45d187c695033d8463390a29453119c9284a079fea3ca4800900713d712446334939a4a227aa492c7dd127d23968148c671e7d235e23c8c6c90d716d417688248e13196c32e845b0f0619f41c28c2f14fa1c246b34071850a01c2376c037234d194e2c38cc30439189ea128e69046118065968a27087a2caa2ffc627000917f62638a808a970f5c26c44cd83b62a2a1ffd49f15bd0f5626684fc80570ffc04982e501fa4c9c88e80c507aa167c205840d027e141c6f386d90a96067413a920f0056024c3ee84fd0a6a25f22a5c3d505ca4c9c04989f087ab0b9407e80c507fe013488e9275264e379c57785fd0bfe080c1cf854b0e5e1f2c1ea897d192917fe02680c515de08d418d8c8114da13f464a45fd85ca447493a823501fa4c9c1ff80c5009a2bbc2fe82030a960c6456c45fd818a0ddc1b7831b0dca489c49c45c78e5e2d3a1d9d48d17390d2656294a111ae0d22172c2e501f90d1e1a28ac286472b1c2ff8ab885cb0ffc2e380c7018a0b9409f823f018a02dc02683230632370c1749275018e0ecc237840d018a0d1c64f4323a23a49d418d813b15de473c19142e58ca60b922e3c0fd07fe013405b80c50bfa080c31a813b15de076c0f080db0647080c11f8ac90646171c347897d13c917f61ff831b060608fc6e180c5009a2bbc93a80c7012617f43008721158e44a45aa8b7a8c032dc434b45fd809a031409d8117027e031c0498409094e1f2c72193ab0c3d120e8948b2c84b7097c12d860118e50ffe2fe848307fe03f411a80c7016e0304206911d0052024c49288a110d50ffe07e84830bfa4bdc11a809318c61f7455f83ff04060c641cf872d0e6232ac376872687ff00a418d83ff018a1c8451443ff91ca024c3ee85a307fe281a55fc0c5018202dc97b8029012613fc27e87210fc249d455f8a2904060e7c8df854b0e5e22cc1ea897c945303ac563901720123ebc5148e2887ff024c3ee8c630182168c9b483bf223a178c65584b10b7a26bc5d58121274e0ffa55fc5a30932178c546c5bd1075288e5118e611821288e77d8e970332437a435ca6d021d17f607e8483264e17f45118093072a27c442f80c10632080c0f3922724ea44748df854b10d622cc1ea85a3077e366c5464a23a64e120c04989f101fa17f41ca8319264e120c062837501261f7442f80c50182080c5119275223a46fc8e7854b1166369c98883d5151a500455f4a8d9a8e280489389129447024c3ee885f018202dc10184ff09fa1f846779275237e152c45983d5080a115c20785a3107517f607e8483223a17f426e809319aa449c25b89af0b46178a2fec483223a49d42fe80c1016e4c9c1a282350606024c42f8a8d124a12dc511492589fe13f425a8457098e2492546c0c50812497454645fd818a4c9c1bb4483890603f2271c0931a7d120e06284e3090617f2259c4b31ecd120e11f92f5090524e61808df704262392271c0c70bfa08fc329893909c6447411f91cf160e2c8c56485c7169a244a329d275047e1c54387866916460dbc18d91390ca6088c5ed4b23a4ea080c8e78322927308fc775911d24ea08fc2fe831b04060e548e783230a961e2c56489bf0b8e1b8c49c8d9b081d17f602f8b23018e2c9c1018319073e473c8df823f24ea1cb4a2585fd06812c9e9ca805e937b15ac2b789bc9647017c0638377047e2c1e1748203239e2c1a172c09304d60ddca7c82030632473c1724b158b4e001227cc7150e1e13e2546cb1516562a3455d4b2181264e0c27794ca962b2cac6468b12961b0ba453040a185d602840f449fd93fa0f82583c3950129051e5978afd1626051c5344abf8f160dd42078405157e11849de4ad9812636d4096486b84060e543c5854b15b2103a37ec6fd10d6419237dd05d0df6417a378c6810de216d2555c33f0e6e2aaa57fc5930b16418a56cd19912721c6256bc00523a50b9693a82e495a751742fa43cd92ae035c1e64acd8b2e4a0ca024ac396562c4c6e48c88868f2b341a98346957b11d472246d3a4521b4a4fcc5ed15851206763900f090240224f9c9f30481187e6da861e934f)) (q (ReplayFast.packedGroup 6 0x18e44bb9523107221a404982a1089a1cea22fc09300324954461875f11321b5c27e43838cb61974269809300323b9c36691630d3e131c1ec878303b6074c3af94170969077e04980190bbe167c2c3865b0cba134c0ef80a7081a0e0c9948c37133a13fa1c1c40d014e024c00c858709fe299c3af8c3683bf134c27f81df012600642ef859f0b0e196c32e875f0706115456883e308be13d64a4899c88bf0f0c20393c5126d0e0e27e84d283bf077c26984fd012600642ef859f0cb6197429a863907030dbc1ba83811311077e04980190bbe167c2c3865b0cba134c1c186e70d0213d429a845f03be146a340c59f0cba024c00c865b0bbe161c26989f50ae31ba427e4383812600642ef859f0b0e196c32e84d315860e0c25484a50f061c2409389dc87072b0c2ef859f0cba189404980190b0e196c269835124aa12641e184071576071422686cd22c61a042664351812600642c384fd0a6a115425a863907061a042b8906f158208e41a88dc5145d0e0e1c2934f07052b0e27f84d294cf103441b899c93eb1b9c0ef91c68e9b0d143a68d6c865f373432d865d012600644fa8615065d27d66e6865b0cba27d4197d10d09c2299c6e68f9105760b1c16690892166435408a8cf1065e0a92533cdcd0f061a04886908905763e4248dc4a909fd20de0268837118712a424e801903c601340d980b9066e230c390861b0c56299a461c1e3035a069c00c80b90ebe2334026833703664bc437088c31235299e27e89778fc22b4248dc1e3035a069c00c80b90ebe2334026833703664bc4370897717ae12a427e896f12360a945218c5094c31e846284977894e103c0f181ad034e006405c875f119a013419b81b325e21b84254849d09fa25bc48d87e112ee290c26d833b0d6a37e2528d22314c208c2461c23b12de4b9c18d4743817204ea38dc53114a11bf600c81e303a6078404b80e50ebe36fa37dca670dfa1bea326c1e301721b82302ca570e6e1cfc30286e885530aa43269020855311e4242904883bb076c0ee41e3814e078c1548ac328a6351415d8d0483c724146968cd51a5a078c3a184a10e350e0e1c183811606230a561d4031a1e5174a294abfa882098a558c4a7027d241625384fe86d70dac4828b528e8301a411e46158b4a18543a04a93894a5002342d3770b4219ec3fc433b830a1a1419d4289885a0a2421749bb822626ea540c02b0481283692d84b686731a0419c49c5807a504ca02477d822a1df49a7415b82b622da2f7c72f05da17ba4a0c89b1b9e4c8a269c62909a519fe98e937f0c4d134e5408a0d0cba196c2cf80930032116c30b867f1282376c4e284d292832a042ef865b0d3e3b9c32e8a0d08b61e0c3408093224e11344a04a818b3e283432d865d012600642ef85f70b0e19fc3c1840715012a2e6ed84d2950312b45614a0d9a5a078c314845b14da3c7c6e449c58b7a1a7c50689c494c3177c1204a298b5212941df4a238caa183a50fc5bd0a85280602884a7261124e6008855125b2245600c80490cea132a294c5910a523022489c5910a5233ca2eac50700ca004c0ee81ad0db9157ea0287770f76157c2ea48db818e2cb2450d171195e2bd244eca1f122e315a2cac5950caa34a238dc4d7224d145654985150e35221e0668915280621d2259ce3f0965217e66a93d28c17165c30542db8aea15b498382da843b087450581b68d27401473a86931fe920ee6628a068fdb06cc390479b94d6057c5d1879a8f9f00f45ad8c248f9300f401b8dfe8f8f502c976889c81230244a8f47878f962a2a378c049155d153e024854f04790ce619c8a608db306f45118aba8c2b1d8c2d0870b0c2a196c4b18d8688c346c49de935a880b4d046f643a5978e091c5c7429181262e2ca65943714c64ea45a4417f893a4faa0b9cbd7054904f6133810c82530c44558406381262e2c0498c6480ab3c7c2bc4023810a021c0498c6310be05fc0118025016e01544e983fb0f6e104a02ac02301ae02dc07f81ff010e024c42f802517fa022c0bf8237047203ac63c805519aa13fc09e817321d23e3c74c8fc122023c2c1d2859d18ce02b403181290f0d0156043809310be008c05b802517fa05fc11b823908de01541488413014609c43e582dd998a2d42148cf850126217c3ee859f11420bfc8938a7d16a10156237802301ae02dc07f81ff03aa3e14043809310be00945fe817f046e08e427e8d2b00aa0a44689849b093a0b743178a7d07622a0216ec09313e20b0a02ac0b70831008e0bf809310be0214043802f00aa13f43f08405004603d420c40238126217c0438085005e05fc02a84fd0fc2101411b82391a56526c27f802318c60b7463c8419107625f407b872f0e6e1d0c643926b03d225a446e893885bb024c0bf885f010e0214017805509fe13f43f08405108210642d0846f29360b744b484b482ff024c00885a301ba210202ac0550046024c043808518c608dc11c817f08c21b6406d88310f8d1b6604987dd01d6097c55f86d905f236ac66246d981d6097c1838abe88c334b4049885f0fba167c4f88ba10cf22bec7ff417f80aa34b4011809310be021c042802f046e08e407a80f712d2336c0498c6302fe3ffc57d810324a105fe6968b1b12250156049885f010e0214017912719aa1f844d785e30b42168c36c40238126217c0438085005e) (q (ReplayFast.packedGroup 6 0x2ac42188170884b00146a44293827a0e1c059816b0bf224fc1498a8120be3ce4043907b05a22bbc76a43dd829208cc9a04293821a169c149833f9922535a149c0b30762344c9de4291a08e3ccc0cdc2c71ff504f65ed813d0336043449985a70821093612081d58b3e07120cdcbdb01fa008c0ea823d25563e145d48267016617e412684bf0e8e2bbc131833f0e6e2ad40cd424d83aa099c0b582c283ab00140598267156205ac44e413d8c5e04f20e2d4c30481066ea12897c827b17e4a07825f258e0074372811f004613f409e819b0e2a363c8c08290833704f408f862b0bf2097c01192c7004a007410986bf047a065e895858704560a9209ec11f0c5613f42fc816b258e22f40598233027a05ee2fc825f0466009400a8933258e084c25f831b07ba16140b8c149127904f66c7817a823f2f6c07e40f983361b6c74881971de502ce07c862f0166482c96340b3823e036c07c862f281e07fc2fc80b31416276a08fc0f902d6047a059c0db01f218bc0ff816b0bf2084c9cc8dd3192202cc149411f823e07fc1098c9101660d946e98caa823f47a406d862f281e07fc2fc8213299e4e644688023010a07a4a8e8975099e262418d8287047903e62fc813d01f2099c50594f901b6031462780db070e0314a8e877103fe07a410986e119b2095c051872306e236e456c40f9827a07fc2fc80f9018a4e6207cc0db070e07fc109826901f209343548619023d04f62fc8c0317b64f04133813d1b4e313a09ec17108de2f6c0ca816b01d617e4133813d1b1e34742c485a701161e6a0b8c1d50bf213dc0e2817083ab17e400a804926ea23ac13141c583fe007406c81570e9505c610988ef17b607fc2fc817104ce1c146d387b12a3905c65ed81ff1d3d05ae22f85a502e232ec2fc810d088e0214011842504260ecc11e840727c24fa4a018c05060607547c2856302d6312425e84d682d74eac545816b038a1a0a22fc45f02e24d8222fc425088e08cc33c8219181e05c422f82870ed21e0a22fc6770cfa15dc22385a502e204340428087046215949f24171888e169410985f902e236941e38e7082e318bc2d285770e221c2c33483cd17b6111c01184250bf2084ca07876b121e097c9638933004a482c11e93af26ce275c68382eb0b5626c43a389e308ca05c4341445b9be20c6a223c5a513ce04342128213088e03f45ed8c9124ea463444a44478b4a279c086940f12c6151410985f91a0e1094655890f04be009415243cd81b615fa1d9c00504790e362328274852323d411e41eb812636d20a4c09300c636d2079c90717f9018e0f5814901e602140638f8503aa05c4011823d2a460a441e3856b0462495c031885e85230f04148872f0e6e1ad447a80db049d0a466cd84d883d708cc0a480f3010e031c7c2817103d613fc1e387d30ad615b463484d90e7e32ac1e6831a83d705c404380f3029207ac042831b01260f042b19437018e3e142338bfd1072115c35081ef09c6129c76d8691086d07ae04987788293024c063802302922b5c6f04149818e07ac0b880c71f0a02140a481ef004601e414884db06af548c11e429189ba1cbc27f8c870ac60a420f7c4d709aa17141f14149818e07ac079808702e201e404980c706ae158c22b8a6317fa052426e82908293018c0498b8b29963ffc5908b73029207ba1abc4ff19aa111c7ff41eb92f61062079c087010a024c0638f8502e201e435e93e5042a0d5c1f188630ad615dc18c80f3078e07aa079c09317160c0c10a856305222bbc2718a9109ba2c840b4931f088a45c407983631d8d0d5e04980c71f0a05c435e93e5042a2a8c657868715aa07ae20c8005120608ac6954171888e05ae22d8093299607ac5c581f5175205ac3cf87f71b6a05c41a282770c5e10dc47d835714c505c61c6845e82d707ac049877929962e2c0fa83b3029601e40b8816b24f6158c271445f8ffe2f1a22dc093018e36d2223c09329960c54a1b41eba24e024ca1b94cb00f20ecc3bc899303d647a42b194bf176213b48b7924a83d7024ca1b83b30d5a532c0a58993224e13f4043808500f2298c27181eb1a621a2c76989e507171d1c45541ef83ea0d4c1c581ee8877103400243a38caa137a0e2c1c507450f6e323842d07ae0f6c2de85c904ea10c420d8447087613f4a2f8a6d1d02415481b8f371f9a00f4a1c88191541111e323842d088e191c2168275078a458c07083db086215dc2ba856b08b6117c27a8a890d42017a27ac629114e001222fc5750c5e09dc5a0827088b7191c216827507b628da223c5c90b7a08f221dc6470aea24cc6d3916287a74d042e4937e870700dc89984470f7210ec1e941c180ba00dc37691331162070429481f30f721d5c62393f48703164432a91650eed0d461568ff0865f03b445841df837a1134096c1c51575049e049801909a6196c093801d002a00944e9845b0c520c84226812c824f134c27f845b0c4a0e0c314865b0cba077c1978127133a0ddc5638d0a865f177c314838308b6077c26984fd09a612a404988370c4a185c2cf865b0cba006429a863913ea0e041a841df8c4a185c1c186290bbe167c32d84d30126006424c84070bba0ec4197844d1dce458c66c80e503bd0e0e2ef845b1586197432d84d30c523c1c22f84f5080e0e0c206884b0786129430b859f0126006427e853508aa) (ReplayFast.packedGroup 6 0xaa3edc7630f1511ee38b80290c2903e607c8aba829b05343ed8ed108f63b6a14bc227052d1ffe7ac8f5d0a063d823f4ce6f03323e923f1c241057b349c11e41cd857a31f415d81cc8fbf0ba447847db829a11f424a90508abb18fc21544ed8aba13b227ac55d09e908262ae82088fb315746b8415b8aba056a30ac55d0c291d262ae87488fa3157445b47b38aba2a2a27cc55d09f10b962ae82e48057157401546538aba194a04ac55d01291ec62ae886a8143157405043398aba0ce23cdc55d13e51e4e2ae89c08f1f15744a142878aba0a1a19ec55d06791e2e2ae8aec8f0f15746eb47838aba35323bfc55d163501de2ae80768ef715744cf47798aba26623b8c55d19a11dae2ae8ce08bf715742fd45618aba15823b4c55d13111bae2ae86ea8e9715744f8473d8aba265a39dc55d137d1cde2ae88cc8e57157446045498aba1522391c55d0f651c662ae876a8e13157442347058aba20a237ec55d10491bb62ae88228dc3157440846df8aba1ec236ec55d0f251b6e2ae878e8da315743c546cd8aba1e0a35cc55d0efd1ab62ae877a8d3f15743b8411b8aba046a34ac55d0db9195e2ae86568c6b157431a46198aba18622dac55d0b6907a62ae81e88a8b10f4a5143e7a6c6114ca6843258aba024c00c919d0d2a369213dc27b0b0d09261f38c1704922fbc2988bea85af129496242d39d463b2c76b8e070b8a070214bd1fb0afd067e2ae854482ef04ac14b8d69052e0d340bb87e30fbe1eac3ed87e9033e0b5c16994b5064913963b3810c841f083c47b414b82961d842728ba481c7005c14c8ab4801f1f2c2ae812711aa024c00c85df0b46003c07184a5024e53b4a01867d0d361b645cf87670d3d038e09388d5094a127c0498019082a038c9de920481c70f0c20a80a328ee24cc55b80e305111a7e049916d089a1f2c48446978aba168c8a78aed002a19049cb46818ec6177c0498019280214446d2467f975a29145cd843d24ca2eba144d37f12660a221c0c38125be501232ec6c51db5196e62d87ba83bf077c3148a428ca3014457740f38aba03ca155c2bf05560b04752424d8c7e09347734639a08a39f47998fcb0c4700f42cb87c68bdf014402684188baf00144ec45d582e20fdc6af45c58b2e16448304589848208fc19b89530d2d03c606880f08b0312846c8455da8ca4fdc684454b92f609da2a0c5ed159901663438058823f030c08f951c8a6b24b4217452d9d0e03b482245298dd22ada293c49f1915146662a81348a1314043e844f795d648921fecdaf06010a0e31b8282841319f410a85a1001f20a4350400b9d4608241e38ed528fa3b4423793e91db6017c44e81e5047208cc76b8ebf0b66003c72d8409081a3b340058ed8801f3afc2d9859b0cde012c27b8ed9080e3b3400785f11d82006c19583fd04ce362c04444f78df250143de887b14463b3a27ac5870dbe204438f44ed83b207440f08b1b05d648241504021803a00820f1c1e312d1138e06e86fc899f078c2ea44c1802e295a25ec1271309034e29680d2891f1cfc2f7446386be30aa22fc6b90a95111e3288a3e884b1cf429343dd8c462c5200dc0930035033e02680cf076706b40f188c68743024c1d04385804625aa186c41f061905a626e816881d30e14074439188ca2c021c3d1bd07210d264518baa867f008c4af433795920902149c04715310a1e026833680ef07fc4794021804201da134c7530a8106ee01481ba84bf39442ae4107a89a041a12ec215091d095e1a28af0849b16f434f42138b4a341a0c3c187105a4aec95c83f7048a2f3c39c851903162f1c109875302e21114229817b14962ee421a81fb0792130454d4213830e158c52192b907ee1ce40c58b1702f7074c95a892c82e30fdc13a416b818e04f60498277003609b208fc8d11b59043633381270cc9034e0fb84eb01a503ce45b825e816753cc04980190ec61c6434d87d880c7014425092448037018c00d816b01661f2c2c08ffe8167018c08f810d01e6006c0b580b325ea08cc0ce8cab197e482c0bd40b38bf2084c059813d17b6363c7c2831b132a4f9208fc5f900c635dc079811f1aea021431585a7281e05ac19f832b06ee080c4ab872b00bd047e03180f3023e19e42fc8d7712ae08cc5ed81711921047e031801b0b4e03cc3c38233023e0cfc5ed817181361b44655411f97523e1411985a704260c6c19f84111556028c14c86a881e705c408f406393ce021404380230c5a09a4133801b02d617e41098ba91f0a03cc4ca93e511c645c48ba824d000a0ecc44d86b7263a50f49d58062849b0f1c47d8aef096103ce1348f85004618b4133801b02d617e4126823d07660f1c18d80870046084c07991e303ae495c397872d0e62295c2848188849b08cc95580690d6e018c06e824d24fa5094426424d84260f4c1278287117219fc231894a827b08cc04280db07ba20c481f89b1063502ce2fc92f506be09746489256803704f40b5801b04260e1c06d8c91013610340598171870e05ac015824c816703dc46e86a912d207a40a9811b0bad006e09e81710c5e02cc26e860724ae03f452c801b04ae4cf40a4834906de403200dc13d02e218ac10980fd0d5218bc4f08f851752036c2fc85710036239c4be401b8dca0e1c32583d313122df400d4171827a02cc0b5829304ce09a48e28425080e)))) (q (q (ReplayFast.packedGroup 6 0x2ce041811b0166500c20c40b3823602cc074808301fe006433d84650b5210620a7cd1922e103a607f936f23d203a40ab91390482053c8be94ba82af02cc074811b0c86192c9b7823f029e363c0de414f810619f407f92f30cea0a9a074c083023603fc00c80b30c8e190c6d2864b26de47a40ca936b23ca055c662814f01d1055e0a787e2823702cc04182fb0ade16a41a3850b023606cc148411b8a1606c40d580ff0032020c32386431b4a192c8f484290ed6340408d877929ce05640ab882f06db0c6c3cd4347a6de192c6ea92f3054e046428584290ed50a4607f80190106191c3218da523d206dc14842fb81fe006404186470c8636948f484650cf6142c0d982fb077e06da17dc67d0cf60a4628a8c61029f0c6c27f917524f6247a059c0ff029e02cca2c427b8f4227a20a7c0b326de03fc8f486f3032a08f412080691a32312c4538d43198a3fd48028fc51cea2e8c3e340e9875e1a4a059cd1926de020c07f814f0d3a02cc074827a829f4dbc07f814f0cc61e820a7d36f060647a41a3850a81d303fc8f4850b035606c407482571ab103a628581b1035603fc148823f01d2053a148c50b036203fc0d582578d2a28da074c23f28c61b4407440b18162283c79640b1808a010476440a59276095c50b8ea2810721d404180a503c9020e04180b10e420d943f680ff0afe09ee379819502ab10549028154810702c439081af03521fb407f80a503ce489c04182fb04f61e6c11d82410b7e0a4407089210fa20fec21a815907c90a46052808301621c8491382fb23d20874028883a84f7006413d86750e1109ee49081370fa108764558ab4816303fc04180a5003202c410e92c705221c540d481af0e1e0db411e82410e761cdc334804911021b84315892104f50db6148857f0e950bee0d781a90e921ebc3cd4291814a352210ec0b10106029407f92f306ca2f6c9ba89331ba644ec21a917d11320902058c57f014a0a4407f8a42810702949b780b10e7e1cc40f386410c8a374c041836d264236dc11189e1043a0bec00a8cf1047a08ec2b7833e86db02c4052864b0c8203fc8f48a7d08d902c69b780b106da1244353919c89234dbc058862506d9020e3728082816302949918223244e02c41b2899086db02949b780ff23d20db41b28a7d267a11b65218ffa86db02949b780ff0c021ada0a6c64102190296248857f06da02941b2814d01fe1bcc0ca8415240a180431c40a589220d9405287150e1e11b439f87b100bd11b62488769262e15fc24880ff06da1da4052814d10960d940ca862b08da32e400c84070ba6290c232933d00be1a1c6f984b1047e13f421f84da88db124431580ff014a0d94324846d078e151c11f464999be19fc6224491829a02940de414d8c920d9439e91710e4612440f3836d0afe029407f91e90ee212d48b8814d145631123b8d1710032013c2048c45148610c407289d3085a37cc3b884b107820c6c51b84fd053a08fc1eb87dd0b0d1dc6a00843f047d1cf6052805e8e47192405291e90ed60c6c175805e8c931c84248c0a509221c5444e4491814a227407f91e900321c3c24885b50be7275c18d4491881a17cc07f857f014a337c3158c451486017c3238dbb092117fe76782d11e6515fe31280ff003223b4331406d80da08fa248c0a501fe12d433f446d8fa6005c32441558f4218e2052c0a50fda055420c415b8e6e08fa0aac0a523d20c6c0ad891122ea449c390836501fe12440aa846c892300644768c6319e22792236c31b047e0ba44f2415b920a02943f6841882ab1d249ac413780ce4d62052c137046a08cc0aa815b0c4a02942ff80ff003247a489c831b1ab21afc114875f1242298209bc1550162056c09c8625014a03fc09b801923d20c6c248823f1132318c464896f15461d7c23686e32675124600c917d078a1fac5a6896f2955055631280a501fe17fc09b91e9035e06a40f4849102aa0c6a248d35909221d2c11f449185de0c6a0adce71014b22a409b8887080e103431280ff094e1284052913f1ba602c48b184d7148629b48698f8f059a442a052c4a1026e221c2538625081a101c052861b0b4e03fc00c8365035e06a438a870f13c24b1c0f4801d267a1cf43d9815b04460bac4eb86890afd0296028888701fe00640ca80a50ba612440d781a90d3e00bc52187230a6912466e9883c826f124407f8625081a44ec1b28715026d174e8238f331cfa40d42cd87ce826f01440ed80190fa604dc2e9817b14861dc40b044918c4a03fc2ff86010921226631285bd2a4d124680e9047208212444da488181fe00644eb454780be0ba40f241b79d2a32d4a7a40ff83fe03145d481b703fe031407f80d701fa021c5d486951102037489d836d11364fac2a3889891374d4ca7f488183fe031407f80d701ba03f40438ba90d2a2124440951d1222151c44d81750ebd226e454914f2a221052440d403036d21ae07a823e90d303f407f80dd029121260628df5029203f232fc4070cbd211e3968763173d07ae0f5844c8a67211c5e58adb0a662eb2423cc0d13de2eca41cc5a10d9a161a039c073003e01340d381ad0f0d20c601b91329053126c9fe482588f62202411c5a50e22186c38c85868a6f128c33d8944877b163c1de452b909214da0dcc18506ba06e20f6c1ed0a55132e03584ca903300ac11d48118046) (ReplayFast.packedGroup 6 0x24cc18d80a10182105a0b7c67d02de065e1e680db161905be03192f50636065c0b7804f018e028617582150dba273c050416f80621944031813d02dd065e031803125ea024c181826f032e1024285827503631f2c30f41978062018c137865102df018c48e4151842a119406e8338829f009414c826282430bb417b823a80c70464031940d06be048418d939a8243018ca0683630f95018e03185a1029e055417b82ed0479018e0a7815505ee0bb438b812100c6024c375823c8243053c0aa81190cfa1a94a15835f02a211bc176812114da0b720a7c717029e018c0418121023219f466b816f0d3a11a40a28197054e00941138416832f0d8c195831d08d2372c82982a90f9905be38b814f00c6020c09081190cfa1a94237815128560c741958a6d0f99054608c836319ee2a0a0a7c14f0242046489380930dd60b6438b815105d240b482b8fb520aa40fc0e48c1e82a3054404387130a1a048408c91270cfa08540b784650d3a16a442f8469261206dc28a416f829240fa0a8c0930dd6090404986eb2765053e090867d0e2e08549a68465084e16a420741218d7a055408c8aa322ea45c433e8121029e11ac93b84272a46535410a8685047d053e08c917522e20d8c33e87130e1a2a8c38c86bd02aa08543428717029e233c66b869d117e11946348588823305440d887130232024c0a8870d0cfa08549bb816f08ca13f427f85ab0e3231a4a91823e82df1a7427f41198e2e04620a8c1510e2e13fc252841882a350341b1835f06ca11848a08345014e29f418d84dd15760eac0958ec48233018c041841880c719f403182a302a20554389870d0f62046417b823c82a319f403182a7004a37940a84119823216a4389870d0db5046633e80630b521c4c38682150ff2055415182f7042a1fe43d882a70cea08ea031c063002e4b14031829902de19f42d482150ff205540908119003e0cac389870d094a198435688390f8a09ec501416f80c6005c2d4914f032e055403181210232007c1b185a90106129410a8415052e18040b742978dd209ee1fc81ee832f19f466b80630242051401281518b52020c10a846510561052031c67d06c616a40418713042a105403187f90cbe003c3c54063810619f4152841502a20d8c2d48cd7006208540cb8465044e0514031849f04f5065e041867d054a10541b185a90e261c3410a815513720b6c35e83f9094a065a0a8c5a9010619f4389870d042a0a5c3348150852f0d8c19585a901061c4c386867d042a0a5c35687190d76172c3fc84650de61e8473e90451e6615047e542978cfa16a4041821502a3161c200841481ff376450d4083810603fc389867d042a1a742b440ff810619f410a93fb0a41020e01880ff06c62c7c0a885a128be020c01880ff06c631ec0a885a10cfa0a9458f821505d20904417840e82a305449b3408382a2020a13dc7250f423b3a0a8c67d006203fc1b18c7b054a085434e81510812013c29384a50b0a45d40cbca4302df29b481f4151806203fc1b18c7b163e103c10a882f0d3a19f4152871302a20bdc11185fb032d0546375823e81ff00c433e82a718f60da413282a302a2007c66b821502de16a420489df02aa119407f82050dd905be33e82a7004a005c6f282a30e261c342078c9902de05543d882f7047608f42d0833e82df19f4153840f1bca00940b7821522e233dc379882b084e11942d081b701620d2c13d8f2d204e348c80d427b8b2a0986a2e8f3c82df45c467b816e844f19f410a8419105616a4232421389ba2bda08dc09300321fe207fc2790b062252059cf39057e4002041c5a9077d00c604180b326de03fc00c91e90062089c979821304c206b40d3804d19ee07a436f811b06360bbc1798df10c2a5212130c08301661c5c9b791e904c233145c142618062089c979808301661c5c9b780ff05f618942d287170e161c4400c80a50f621194206827a842700c411392f3010602cc38b936f01fe47a44b3840d0c4a102ca73821308de138c3d089b484271c5c14b403181fe020c0598717037a00c49b791e90cee169410986a5023711bc255811a842700642f94031810602cc38b821325e64dbc8f482610d3600c414bcdc909fe03a2130c08301661c2c38885b50dc21c5c0de821325e633dc89f85a501fe00648f485870f6e170c11e93b70635084e04180b30e2e06f42d2870b0e224dbc07f80190bf2098433e9141114a084c2dc85c30f2252149544261816617e404187170e161c449b780ff00324dac35f8261052e16d445f8e1a852f17e42d2873f0cee0a5c45242fb8cfa0292113c08301661694385871126de03fc00c91e917b632442fc936b0cfa229432982270f224fca148cfef1e7a0ae476c41b189fa1af40aa40018002220a0d5c00122c1055e000886682ab1c4c38685b4816702cc07f91e9088e4dbc662815516260e1c3fd885d0c021c0c5954155a6de1f2a059c0b30881046e6628ccc81d3414c58490108167046c20c811b1a3203a405985b926de1cc404180ff0de606540ab81550d2e13fc66a8fcd1e6e415c3118e8082ab1bcc0aa41578e721cfc00c86f3117e0c9452191e50c71046e05985b90106168439c87310e7e046c19286da823703a405985b901061684398873f01fe006405c811b081e17ec41580310b0d046e2d083be81d3020c05985a10aa1)) (q (ReplayFast.packedGroup 6 0x640df84ff094a23b41e181c924aa17842ef8767041e10242ee81dd07da02e410f86f9044f411c4e188fc843f24a462240b9817203340238093003209345da84310fc21b5c0ed81d312ce24b42aa837105320db2107c4ff078612940e49255024e1054107816f87f605ba107c7310e5a1cbc0938093003223b42f085df043e083c41081dd07da212c22c420f803a007c5138271041e053a10fc1270ece1cb4397804709ba17842ef8093241e37b4a91801d029e08ec1388303089a1d345178c8914490876093863f0f6a105441594d309f506fe0e481be841b178424c914f002e177c04980190bb61a14a0a867b09921d8c0aa84f4837f495409381bf041a28a4743420d824e08220eec71b14a6149452a41bfa4aa178409385df037e0774104ced920ca0b4479e41dda4aa049c04984a51db2066423e86a3006228720dfd2551f323c4c0cc80ad0b36445425282b9037e0824847416f82de072624c84fe82df049c8b68767008e17842ef809303ba07241388a27041a08d418d8093003205bc27f84fd082a0f0c36b83f9150a00ba106ccc51b110776093916d0ec628e20e4c12722da1d9ca7688d524aa011c2f085df012607249a08a1301ce4dfc93f8431043208d466c921f0d12205453e91f303ba06f41a2897083bb537c10281e88393049c2f085df29da235420a814f9266487c3018a890d11011e09388d5029e08dc11c85e1012600648be81c9008e0e1427f84fd0322127422a87f9111e29f48d881cc8393049c04988d50bc213f40c6947d19ba229a0dbd255083106c60249359032f1d2409d4113858a253204bc83718f64482038c1131b2208d41f9823500e2044c0d88127032e331404b8a7c8363281409f419784e237246c08ffe812f049c03882770226364411a8097032d044e08980710bc208d409385df036235fc13b84150146487c30183f300a226ec1ce877d01260064a0183d10b8e45b44a341b184e235fa089c0710bc208d411b81270bbe36041388243038e30bc1a28a05012630641ad81131342449c3b981b1135a26944ff917f0a62253c2108a868363302c0e78c2f140a024c00c822318be248c1d890528227025c5028c0b06b607440e987470a0e3c7c1278abe812f45d4467918080e301c4283809700e2178411a8237024e177c0d8912702261024a55411381264ca40268019005e193c0898231036e29440e98c0b14fa42f47208f5f1fa6137a0dbc093050a09940db8618822701340498019005e044c08893290446087439789df22da099437681b7985e08120d8c02500e2379a04bc04d0bc208d411b809703a2074c0d881b7013602745288aa322ea460412e8862836f01340498019005e045c0f78ab7052e2ed20d8c04d024e024c00c801d00ea02d646a86d4812f013411a82370bbe0774026809300321cdc05a809701361b440ac8a50816b1cdc3f088ab005e07a48c081170d72039c0f74071846a177c05a80cd00e102d60d681a70e6e024c00c80b90ebe06c2038c1a7035a01340498019016a01c44f681590f0d01c61f08071284902d60d681a70e6e024c00c8aa3016a190435c41b19b22065e93d94aa816b01345518231104e02d40174189923608d42ef812711aa082404980190c9e05bc18d87672712199434284ff08de129420780b1043e2d941488d151de105be64084fc829f4fa411c823709fe11bc0a78c2f02de13f46958afb199905be093814f04ee011c13785df09fe126c11b93e9012600642d094ed081e180c10f93410c7e0d240c484ca829f13fc049801902de053c3b1869b05c1053e2d084ff0936053c3508677032e337427e4197812628da0c8ccdd146d0636093841882df024c0a78151808e45f465e885304ad053e09393e90831047609387db012600642d087f90c7e1a1479490011ffa19f47ee811d280208347fa809d11ae11e441585091001047679485972002106473a8c2524aa0f1c3e08ec51b121e2445741018fb61a8a06cc59929990286031821500624bd4050856b0ada168434e85a5063644e409f939505da0bac042808701b2063407b84ff19aa040206cc087027e085406d80dd10d622cc0a78c6904e60a644508dcb0e4a13ec76940a180c6036408e867d0dca2fb41e682a7004a4b5c67b80a103a64bd40188093060609bc0a8884103610546137939501ee247208ec063014200c408e808701ee2bbc09e891c823b018c97a811d0e5e036405081d1272a054433e86a50936082454684fc82a302840e9803101fa018c97a811d272a19f489c83cd06361cbc06c81d101260c0c10a87dd10821c144d785bd224e4e9c30f821519fe09bc05f834304c5047606c80630e3d036605081d1039e018c33e82150e221c2c00d811d06820bb4174867119ee45c43d8879315a21edc97a816f01ee08fa050c06325ea024c33e8215032e0284388870b0036054419e84ed05da0ba433887930b6a536406c81e9068233dc8b88ad110d605be27e8169020304f436c40d98036076c3c1897f0201028633e8063014232943c182eb0dca07a419a897f006202843bf8ca505d607a46d68de70cfa1e0c0c88b0d02de024c352823f143e16ac27e85608143028406380a100c604f2050c16f083219f40ed806301424824153917119ee047417480dd01b205bc352886b095e483c47440a182de19f40cb806325ea) (q (ReplayFast.packedGroup 6 0x3ca2041cdbd156e0fec6de84d703c22ed2037c0af19aa049c01085df0bc202bc03788d529da12dc192880880df024c00c83bf081253b4893806f140615f422a8f1f01061eca037d4ed077e449c46a83e701260064260804f01361f84347802f1e3e01bc2c385110ece1f2c066826504a608140c981e8815f0084769812720ae193c79b8041015e193c093802120ae177c2f080e1021a3cdc740809300321ddc2f285870cfa247a086d0571e6e165c769864f0812087481b40e180423b4c093905720423cdc2ce80210c9e33cc63387bd08de530443d8d1b0d4502d61bb891c813b024c00c89d2806b17840938035047208dc008804b1e520e849c48a7c806b01c475181271e7a00842f085df1c2e00d40b28cd5224e027405a8f3f1af63ce205ac4b908de127c79c8f35021202d452e8195026a1e5c41993ef083e3c9a05ac09300321b9c2ae8402813b01c475181270126006401883ff11da3ce434081991cc501c6038809d224e0084093864f20ae3cdc71794ab006e500c057d0591086414a04ec0710042178411c91271e6e3ffc16382ad057e41647f4901100e7018c20f40718042178409380930032193c03890571e6e165c03984df0c1a38bc43f82390f863ffc63a82c72042500c82c40738bca17ac2f686e9206e3f3405194ab07a2014455b407180e601c404e801d241e03845da409d80e201cc2f0812701260064057811707a202740098cd5082e0a1c09d409d824e024c00c809c815f01c42ef8127004201cc04188d509ad020e0ec81d103c22ed42a4407180e6049c049801900e2020c3f0804d00a2105a041c02100e2024c04180730bc2049c2ef8019015e36f43d9885704aa1f2a057c01502220f443a1841680e301cc01085e1024e024c00c84d909aa215c1e880710136105a038c127004213642f084d507a2045c35a8093003201cc42b8071016a004c13e80af083213cc066806104b502be0498019024e008403984d50bc20f4405a8117259a11bc05784a311da0ec452040b5822e0276017804d082d020e77380738042049c04980190106013404e80b5010602740498019009a1f84010812700e60f6446a87e5005d01ce041809d0126006402687e10bbe102401085e1024e0f8c00f8073224211bc78f88d514821c149b183b08107008403885e1024e177c0498083080a33543e5827104ee487c301943d18be3c7c6cb895b03a204dc1b64083804217842ef80930032020c90f86030f66115466a4083824e011e13887ca804300840c6816f029e062402281bf008e177c04182c503ba043408e41dd8312020c16282b9008e178420f8fdc81070624023814f010603660ee86a28107062406c8047024e024c25e80831d8a0ab4761418981b2011c2f0816f1e523a8c15782c11e4e062479541bf84120364023814f0bc2049c0b781dd037d082606c8047024e024c35184bd01060a420eec46f18cd06fe7b18ebb055e0b047a88f710313046420f416f8312011a06cc91b008f193c0938047029e05bc0df8e171e7a3cfc01c87a9230a03620dfcf3902df51740a7c1270042409c01080470bc2177c32790231e5a38ac2cb8037029e05bc26f91330bda1ef47e4887b0c1e1bfc804809309e63cb42cb80190c9e1ef443d81bf0c121bcc20f8b64837f17942c3867d16c905be796864f108640a20a7c0210319043604980190c9e1bcc6d285e50c15040601b94b8817314e427e402180421024549812701724954023814f1e36040488c40218042049c086402182de02e492a804700422a4c204814f829e193c79c8d5b2071053e70f8e1105a23952010c0b9008e38c402380b9024e1054a7688d502de49542f085df012606fc90783df255e37b4a918013003a0084a38814f04e2113427041bf924e3ce48178597274905be05c9255024e06fc0b78f1a837f02e409384ff094a44620b7c0b9024e04061688fa281734954093810101721a2c10440b982021be42f080b9077e1264204812729da145c04980190d1623b41d880cd166102e608081dd092a049c04980190d1623b40df80b90a5a1be40b78499176505be0808127017206fc29686f9082a05bc0ee809300321a2c476864f041a183c43b883305aa1404a3b8271166108360ee810105a23cd20eec1bf017249540ee8499280237420eec12701260064080868b11da49542f085df041a10242ee81dc841b06fc05c92551ba107767688ed929163b32080c1bf017217840ee9401229e004c00a8143041a04020eec0b9037e129410781dd1e7d083e204814283bb129492a8127041212940df864f1ab640ea0dfd255008e049c327853d037e10240ee820f1db6388c7258597043b14fc679420f8a0a381a0dfc53d24aa011c09381bf03bb384c72b82d11c4106fe32780470a7a06fc92a8e370f52077443f83b71c09077632780470a7a06fc0cc9255223e125437c85930f521f1c43e8789109e506429d82d11c3a140470a816f28ed07260b18785283106fe92a8dfb1c06164c3d4887f0f8633cc6fe4101843a0402086c16f082902e60e485e1024e177c0498019037e13fc25288ed017245b40ee84ff094a495408686f91db63a241d38f3e821b049c049801909fe129447681c90bc2024c00c810d234a14444388a3505ce2a220eec4a50126006420485dd03ba1be452741dd8126089a05cc1270126) (ReplayFast.packedGroup 6 0x1034096c1bd0259065e470887882c33004217867b0cfa1332037c04b27be01bc76387d32252198c0b08409037a09dc67a8aba82c33b1c20a8b2d019a262a08cd1290cc609dc596406f827e01bc0258aae80df00a446893c280af3b1c83382c5055e3d0a016c06b00dd00067998001005a411c4f485a91d9e25cc15c80731fc900b62ff8001805a40fc08c90430336000436282ec8003066c0b0840d033605841568fe500ae411c82086070232065c79990430b2234840008f331cfa00f408c82de80031efc3dd886d0ede22d42ad85d90dee1bd400042ad83363ccc15d82ec82c30ab40b0802d207e046482182ad208e1b14822819b032e3ccc2c882ef094240f4820866f0d32224444687c30ede50146608e7d20560bcc716806b0ca2000c05e843e85e700b481f811920860ab482386c5032e41140cd82ef2082128481e866f0d3222443e18c091e650bbe0cd805126110ab6a01819b936a065e016903f032e40742429040832f00b481f9403208e121c8204119805a40fc0cb903d033611bc2398118833741040cd82391e660bcc80e859d1c5a31b4177880a8337066c2d08f331ff60ab415f8fe500e640320cdcf33208e066c11c9047032e40f4016903f05e640747168c27100e21b4402887b0cde12b42e68d2105ee411437c869919661ea436086c30bd2179c0d542f789a6001459242f3832e40f4799802d207e500c82382e10b3638b41638ffb046a3ecc0fc902b08a2205c177c7c3106107e62d181f885db500c82342e18b4601440118938832f3ccc0cb892b208e160482090450df200b481f8487203a31b4402887b059a0aec480900d1fca233c7e54197805a167c269819712560f44002874b0ab1065e7fd8f3312b23fec7998537057e403208ccd9120390166120800f00731684a61402d805a0164823849b1e6600e4767897305721a8c08c8fe482eb16a429340598bfe00e601c802d02ea090411f891b00b20582000c5ad0b5e000201cc02d093a24ac823813f00622ec2016c197005a411c252846f136900b60cb8f33005a129c620402d805a1a2c62281751c5a3ccc01b803905bf2a8482140399e660b1c7fd868b02c2156408a8003084a123c20c8657000a1d2a016d03d0cde065c23787b9106600e42538ecf021200b422740398f821f540cb846f02ea38b480e803915c5065e16f8ecf1e66065c61042df82ea38b4799803705be410c55082df2086065c823903d02ea38b43e087d505c2112480e42e1832e28040b042dfa07a065c8239255203a11fc92a89b4832f065c81e891b1d9e11f48204197832e246c7674197936a16a479982b926ce3f920bac197136a05d4a70819782ea4fa4622417585be01240cb891b02ea25940b042df8092246c9848160832f0124044944f0952007c02481970ab10b761de86c515e507e62de81b881d31c5c01887110e1618ac30d841b00320a2416e80e90b0e067c5ea8c010d5a076c203840b24122ae4804900b1cee40547d78be729d103a69bf82dd05121c5c34d867b23de07e45f88a5f09fe49ec07441f98cfa19ec34d87170062101c191901303f22c9216ec71700621c443158019073e074c5ea869b0cfa04fc27f8cd512d90b6e5278a1b149228f4526869109cd0b062cf81b8856f2b1c58742a99e7a0a9615d8fee852f1aa407a877e850f147c453427d8b7e063213dc5bf04e7168c0dc425b80621a8a12bc0451d19010e0218041194d09562ba856d0371094e35681b881af0b7c0de408b84ee2472013c43f00d6012c01280270116095c12980d70117009c012843f00d6012c045840704a7006c552408b887e022c075823904a6271479d8f330292106c1fd8f3115ca307206bc08b04a610fc11c83971cc6095c73d8e8301ae396c67987b90f7a203443d825484af0fec0a48e7c84ab4a7c8b385030df239fc6028e8881af10fc06b8025087e012c6ba813a84a710fc07582391e7a3a1c2e28a3a849f36b428d424d99f2416a113c2e913f9087e3bd87110d9a208a10ec2c706a1083e2cf8240841b0dac1bf8b3883b30064025867503b108269bf87ee83bb168c9b4928f0bc507662d18011001e24b442041c98f121e640cc8518837f12c48a741bb807606640e441b9801e178a0c9c5bd031b003c2a14189840206e20b7c5f10745059e09f8eda829f0b3415b41398272044c6d141399c3221cc70241358c520432093d127144104761818a05038d02f60ff92f1005202f40de8139037504461858a7714f10436007866281c304546a940cf801e08fa057c8370969026e0078240810705544044071a24e26c46ab8b4c80df019421a400f80e2003a029d43d0829011e8be813726b2019406740218866078426c400f815e3354057802100de17842ef8127001e08e489388d50106104c029803508aa011a041d12711aa0f0c01a8455082a011e90f8046806b024c00c8082801f02bc010912708de01bc2f085df024e024c00c864f11aa003c666900501361f2c1e185e50bd609c42c38ff908aa028c55b400f824e23540578021224e11bc0378093003200d463380e1204e3b641e18167153a1b24832849f001e0b9c55b40e1824e01bc237803518ce02bc01085e10bbe0b1489380930032193c7648e5b07861ddc3e585e50bd609c42c38ecd01461f8478f403580de02bc09380350831026e73a90050eee))))) (q (q (q (ReplayFast.packedGroup 6 0x10f45278ddf14fe02f209acbcb0126293c21c8ba7053204d45888ff2853309145e286d7052a44e4007813511f22c448dc8b8905320a6c19a809c84ff2e4ca8f87f709de07dc3ac855316f21af40ac87f323ae225c18b89cb05fa0c046268219046608d45b480fb149e1c1c44f80d1179e1ca413f81350e663bb41218b9f029d047e5e584ef17260c5c7ff88d90eb2272c18d811f024a2a9c03c80fb149e0edc1d78b10823f2f2c2778b93062e3ffc18d89cb166253bc1a2811f076f2f2c5c984ef11b2272c527837f012210e45de8ba702b245d431f86d708be3c7c22b8207270e274a1d7c43d026a2f3a1d5cbcb09fe2f445d984e917621a8c82c43a780fe0e8e18a8ffe874315b42be85f718010e7613b826f04aa094c11a86e52682511a1cbc1090a06058c295438d831a11ec66941b18cea06c21c5c59722350e1e0148e0a815f02bc20842df8b7a0b02158c5bb0581084e27e8ffe839b073415782c7056106b65f28845250d05560c68cd30b7616e40aa41a7846a116a0adc1b3035a084c9788029034e19340d681a70366084c16f802902b628c216fc0c5000203340078600842701349f5804d26120b7c0d983870636084c1c5438785be0134984838724f606cc1c5c0310d4632521c3c1b3009a1e7446242df819a13fc062883684bf097c16f40f381e6039c150438584de06cc138437f9726293c5e58545179d07f60fe82e286e354ac5c6414f829e44c204ec63f013903c621e80f084db15ec1364101808a0402071c02501c50db695f894086d7005c302434380520d0a10ec21d13190d9631584f8869301ac54a426d8ad639320bfc35126b201a411e8351267200c49ac806906ca1d24267806b026e01240bf80190b3e09b42fc834886cb08f4007892486a3006419f804926b2019c035817f12f60d1c30b862106932b4427e43478c02000219fc4a717bd0cf627e84ff096a344c263874485630ac41648ea4855f3b6c7f882af0399062e00c8a4307ee2fc40c5856b0782103c208862d067a1ce495c8517163e4c6a19ec3f7162e54040ed8a9683170fdc0c5867308ca161421583c30dce103c20880cb29f1093e229824e867301fc0814335840e4e1a192c507052e0e2a191c07f190d0c2e1b8803106dd0bde2d4936685cb319c2468ffe85bf391c55e8e488543290c00042978542014414b42a185ee012411d804d05ca005c00a818f054230b411182de85ef0124120823b0b7e063409842e585ca01242cf82f38136530a172c049048104c6098821d1af23cfa16fc57d15110a5e4bd85ee852708d4015818d0636334c05093b685173c5c88b82d11f3908be9d580190a6907c6563837700dd078e426814882ef2f2c1238b9282d72c740498a2482cf1c940b340c38c0608ba05fccd3031902ce059901281634d64161407f82ee05ac03f80c30162119c18c8bc915b626944ea812b06b20d6c5df813d1d8e0fbc05f8aee82ef01fc05884671795030e1b380c282d702c403f8319018e04f41ad8467142102c603f8467016205ac18e80c7027a0d9c18c89fe82d705ac1ad83671595030e061813c816301fc23380b102ee0d6c0b54177950e2e249388b86816301fc2338203063202c406dc0c710d102c63d389a880ff0c0c058807f00f20c6406d8b2b2a5603ac01892f506be2aec0f88a6915fa2cbc0bb8b0481b72cac5348afd17fe2cba058c09318c6204492886eb25e901fe3e582e501d6078c06d8f3709fa13fc48d84a5097202c4145807e81b71f2c17281e301d6036c7178d3b205a0a2e8e7833681b70b9418c84fd09fe246c24d84a5097211bc0588aa10f7220cc633820301d638ac80f8d3b27de406c7f0833701b632920f1cf3b20aa13fc252846f0a2506465568b3c80ff385c03f8f2e825b318c9284119842a0a5a045c275029101be03781190956022c037811909560644014812d052e0524145412d825a01bc08c84ab1d8e06440089129087e0a4c7b490d71226433208cc2df113a078c08c80cd26710b7e44e81e3008e04660c88011025a04620f1c06f113a064404280bd0126004409680290e8e078c13b84828527198c521419b885a14d408a8bf2832301bc01482df05e6066c17b83c100961024232851f032212c422e8455125a15e20c8c4090a3e1cfc02584a117e6064408a85c105250bde0cd82f305be01bc025802909320f042048bf30a3e022414bc0f7016e0a5a0cdc2df0096102428f819a85e70b7c096804b00524fa4a018c050b5210240b083db283a064439f82f283232adc05b819085e700a4a9e8ab70a524bbc6b242ed8b2e157a16fc08b05e60b7c049863f05d90bce096827685bf022c170812d0905022e096808a833709d4044412d833604b4203840d0096147c09e8088833b147c2b2808904ea4eac1c68f1f0b81066e096862905ed04b6206806f0336129c0ce82df05de04b216fc19d081a01bc0cd84a70126077c096419d83364fa42d382df0c7e067216fc40704ea10fc216419b880e10342d3806f03360c2c16f9403033a0bca185c19b05ef0bbc00042f38a3e09d49ac42ef8292290a176c43f12290b7e014812d0c023e144348149010a074c02ac0550719066e2698ced0336103436c8093055b012c21f917d0d1d066e0cd8093080e0f14773844c8337066c03784a121a6185c04985a700520f143d991268337) (ReplayFast.packedGroup 6 0x8cc8b4806b00ce007402e8031001e18a43998ced198e4dd403881d700d2332c4db829b160601ba038c005001e33b46cd406983ae0c6a02ec0050c5200143128005001e024c32783030c0e01a402e807b06ee2b1c80490151cee00fc16d8d1100e101ee00284e50c7e061202ec00501262c7c49a80cf00f60c643b3805c80f70014205800f0e662b1c1bb812720260ec4945853280e33ebc1198dc480d31034002800f19da01c403d808919620cdc0344089800a2b1c1bb8dc51a9501ee002800f19da01c40678407081a1ccc049940309e228e428b81d70386204c56383771dce077c86a40718b4e0014049804b03e2075c27e808928fa3372034c005081a169c0078ced00d226cc02886510e8e1a3c4f240698126050c4d0405d89ca053493e402ba4ee4a341b74005800a00ac203806900e20e344ec807b047d00ae03482f100d2001424f84a500e201740158169063645d425294030b4a03cc3418073121103cea01838d0b4a006452184070786058498e823e81d32acc0374071800a101c015828705410016034802b003200143bd80710542175c38b80e910460f1417d407180e200ac00280690542175c0bb807b80560a84034819f01d21a6c33d84ff038501c6034838d047d01b65ed841080d300ac02e807b068d0176015806909fe000402e84a7000a180202ec07100ba1c5c036405d80e203cc034805d0a7a175a079c02b0002290c00c859f03461d2c203800480bb01c40158001148601a427f84fd00ba03cc00282670932101c906833714bd03ce038802b0002290c02e8319003203cc9068337074218c411f89bd00bd03ce1c9802b0002290c03485f905120cc41ea80f303d101c60158001148601a427f84fd003201c4002817305120f5c10889d9113905ce0388005063222740b980a48423263c03640718056000403484ff00ba103425281bd00da01c20b9cacf13b101760eb802b22fa006427e84ff00ba0f7400283c3087e51f430e897680bb13fc015835109fa08cc11c8019054223e402e85a513b21a6c6c2405d80560c6433a806d02e6017a015c26d00560e3410a840d087601fc00d80eb047e031493a821113b21c5c90480a115720eb4714900918ee029402e83f5027e402c10f91f7033d09b610a808501ea03dc2058001029215e4211807f0635085600d826d07ba0014203874f01fa08cc7c2807f0002052410a827484db00045d4801b01fa05243598849010e021403f826d0c5616941bb8ac7113a22ac1bd426d80fe03f41198ba9003605243598f8504da085618d873f06020854354829d08c909b65d4801b01fa052435988490466021c7c2807f03c609d420385f70c620c6c3e583fd1b5e02845778769067a1b62135c577045609b2036c06d0c5618943b2807f00d20e7c27e81d305420ed41c3406d8c561894036807f00320c641af806909fa13fc150836508ca115425a934f17e501b603684ff03ad01b631784070c4a0c6403f826b0e9601a427e849900da0a8452f83d9114d09ae13584a703ad09ae3b288bd0632374c37e872684932c4c5988e01165109164988b72828700044fb8dd101da050c1688e62834b0c440d2854d192d027e04f80a3086907ae66a8b6083af01a43b384d30cce18fc016807f0c5205ea0d1cc6305be30020bbc62f003203a4213821e80d300b4034897b080e01fc15081dd06320a1c036c2a108620cdc0364071831626841d8892680d300b403f8346805b00b4649952d020605dc0d881e4805b068c016863f09c900b60bb81a300d201c46f186310bee00b413a8a3712aa02220d1c069030b07ac000417b889a0002038c1770ad6169c2d2859f0c4208f409a801b190e266c397873102f6548c1778071186105ee574840b04e901a60bb806902f6091411e826b06b634f4316862f0c5210440c283f703ae06c492f880919aa09241454185aa460bbc61889b1034501a60bb817b048a08f40348de104d6099c69e862d0c5e18a420383c700960674a9182ef0112321c5d4874f0e5e1cb428e868f030909160bd862918c605dc011838d06b619d40d882a7039905ee316861d0c5205dc014839903a205ec1c6823718c60bfc3d6417b87361cb43978399039e19e469e862f0c5205dc0bd8407087e0ab428e8701148606161d8910682f719e40bb862d0c5e08f4034935910120b0a0bbc20f02ee1d9c0e241678322059a0bbc20f02ee18a40e241778736026c3a58240826b0004249937a823f1cb41cd40bd881210b2048c75b06264b6a046cbcb09de023452783a7011a293c5e58b9311b22f2c0498bcf17260c5c277817709860eac5de80bd0762114c08f408d979613bc09a8b93062e1c1c5e7808d01222b8405e83aa826b2f2c277817b179e04d41d1417b979613bc0bd89a906320e8a0bdc43909ca18fc5d34135979610f418c89a88123024c5278bcb09de1d6421c8ba70c7e02445e2856710c21ff4a8f813481232f2c0498a4f08722e9c31f925303b60784048813589ca2e4a048cbcb01220eac9698bbc823f024c2ea8436817b2e4c5e5951f0fe61f9c3fb84ef062e23640fb87591396047c27e855316f21af413f8295017a0d1409a8093149e10e45d386d7048a0a645e291b917120614071829b02f602741da8334826b0d1427e89cb086e0dfc0ff842301f502f627e86bd02b22f2c09a8bcf086e)) (q (ReplayFast.packedGroup 6 0x2760de80f880eb01d403d8093011213fc00483b900d64d6425a400980f20022044c00f015501ee007808880eb01d498e816280eb001403a886309a618a4509807b02c2024c00c826b22ea46044f68687013a161c2fb8bb503b64b54153409d800a134c67687af01261694058820e80eb05840028c2f0c52134c049864f02c6172403a9523284a106c073809d176a102c0b58a7d0002389c6c48ff50886400a0b5c019000a05ca0b0c16b00d6024c00c80051a0613940b185c9263a05848ba81c3080e05ce9ac821719aa4e6a0b5c4d30111058e00284d3047905862e495230c7e13443b4820708aa19ec0f541599fee400c4b08ff4819f290c20382870b4e00140e2405783ba290a01ad2a10002008c0bb402d800a00d40b18159039a058402b8717080e10340b5866b02e612940bb802d019d05de2d380052542012c1778de1033905ce38b85a7078e4a8439a416b82b2001401a840702c619ac0028a43050e09020b1c16305c200d40934163806a001441281cc806b169c002803509a626cc01c81cc806b00d40acc005280604c201ac00502c2015c0e6803502b105861558ec505960ad47a04159800a4ffc0e6403599da0014252849f014a1c5c669929b078600b401a837702a70474084414d943628f452781ad148d050e2cd838a80134fa40044053800a014c09cc00106560c6c1fe81e2825b000404982ef264d036e10180db000104a627b8ec6824f00140ea411385d63292084d127042503ce18c93ae81d3071c7ff40e581262e5c049812881af2f1c27583a4819f035c1bb401f803e054c0f740cb86ba0cea064c4cf018e28da060c297115502e60028418816f49d48e6879a815f008c03688188157001411e40a98caa3a1a02ac0dd00a9023e0028270803b228427e401186e603a2004c00501560cfc00480b701560024168833f015e02e4004833f1db6169ca3e800500220b1485d4011867e3b6c0028011058a4302008c33f1db6169c1e3846f00390026057833f0b4e51f41e3846f080e02e4047804b081a00140048fa51f263b6c7cd87e90076140c08482af02c6060c3c280a901d60a1c47e4009811e101c2d383c7002211bca3e833f01823adc7588eb31d7219bc28180cb103e206c3ba880f0396112c00484b90192519c75640cb867e3adc2d3947d1d66140c75883f1283610747508ead003610fa060c00501820b247b040c9989210fa060c03b011e169c1e3846f28fa101c002819905923d6c7ae87ff072e042416a8163106a1e1440e80a908720fc205cc40d000a02e47328e59059239ba05cc40d000a02e40898e928173001416880b782263b12008c01100460a1a057c33f080e001405780b705a218ea05bc113215902be7ac8eaf05923e2a055c0050272169c4d94089800a0902041c15b1bcd000e0f28003026101b611d8029801e16840dc8cd3010616f40aa80290aee2f5407281e103a601b49bf8c01046a00148f3831b276e00043008c85073a09bc06583430411020e00782a100db08e403f911d052501a600380aa807300040c685bb1052003c50f80390b42373c05c8a428087010c75540679c1a0ae471c403980ce024c011803880cf01a40498067000a055420c80c1016e01b4977802925ea069a036c093025901a6050803280cf1294a81405d8c6e1d5c32c401d821206ea00ac5bf037208d42d183f3002a0da40e340158b3e1c82002c005081a0052002c06d00d2019c002800f0e660074044805d0062024c00c863f010610b45da815b0192259c496830b173e089c14f80cf07b6081a036c067000a0174310806d006210440ad925f101207aa036c0690636019c002805d0c420224018800f012613f427f806d040e046c9b0822b0bfa02ba036c31b09fa056427f801906421154114830d015d01a6002805d0c4200c40498019001e0c643b38b0b09ca075c42889a50c6618fc00084dd09fa24a41229371107e268c1be86af11fa07dc134406788160056044801500d2001200ec0050112019c9ba800f0126007431e92c31302521200ec06701124dd45ed8005001e1ccc00e8617126622ec02e80310126081c1f1806d251a229ca42823113620c843d190531492293c2918a4680db0224033893300d9019e0028641001e4b0c03380f3230d019e002800f0c824b0c0448067197e03ce1198d5880cf001402e8067001e1904961862101260c6c6ac86ab04464d640f0825912cd0276203920d0bf222ea044c6290009020e0028629002b001431f800f25860054509831a802b00140498067002a4d6403d863f001e4b0c399805d00620c6c04184fd037a09ac4db820681070014049801500ce4d64453800f0c7e1884676805d006206f4041837080f717e44998da717690056002800f0c7e199c961805d0062181c044801526ea0c6c067800f0e66024c32782e9108e237c03d4089800a033c007863f0cce4b0c399806700ba00c4049864f0c0e0274012937506360ba41e5884700f72c0c6e287cb02d628d451981fd145d019e0028067019e08b4112822900f618fc313407b800a01c63148069812605ea033c005046601ac0498019001e185c310806700d215c466384ff163213f2033c005046618a430b805d0c4201c4035806701260064018800f06322654665830d198e1a1c14d8dc706162c0c27e8b7b095a0642038c065000a) (q (ReplayFast.packedGroup 6 0xd201ec36307d24a545c24035978e2e3c0068bc1179e148c1aa8ca92441009e00d8a4b178e2e3c006802700622b745a2835302da4982016c027001a2d147414027814e00c45e68b8f001a2f0456e8b4502f2024200dcb2d00230024993400d801a03ac150801b179e20b40068bc70022061c93c8add0f4e2e1200dc01b171e009c1b48b2c804f47a456e87650dc61ac438e8005179a484c0e78a9b028a04ac18a845328a23b12011c0051925006e416800d178e00445e688d9153500460758011148500365258023171e003400d8bce8047080c00088db10d100365258a9b001220b407d800c803720b419c8b8f0036158c1a98adc80370ce45c78bc7105a158c56e8a9b03ee1d841c787fb0f561fdc3cf86e3000200240d2814b014e093c5dc401181d619cc1fb933503162fc469986e30e32114c01f400d83ea1d54379838911160e3c3fd885d15ba2f1c0be8bcc8017418483186f920b500260168009000a1064005802d0012001420a400b805a002c004808f0c06028c006801b001200b4917800b011e028c3018233027a036c7c280110496014c005802d001200140478603014600440c791d30466036c955873f08b50046013802d001600240478233000a036c13180230021006e013802d001600240478233000a04f406d801b1876098a011c1e71955006e004800b005a04f4042800523a623fc0008023049a0d8c1b093bd0761003601380090046001444482330002003479d8f1d1e7e3cf42d9944300ed00360048005005a009c011800d20c2418c742886520b50036005802d001200148e98027011e028c35481050c0608cc09e80db1f0a0004075801b1f763a248328c3d007a50144e2800d2065006e013802d0012008c00288890466006c7438fb90cb6309200dc027005a002c004808f0146021400d8843007a010472d80c102bd006e005802d001200148e9808f01461aa40828603046604f406d8f85000203ac7db8e83187a00f4a0289c5205e00363dc8007001a535409c820a801300b401380010046006c0048035200a400c73a8f29200e195401e8843200100d600d804b0013002c016813d2556024c2038009006a1f4a025c023004e00040258f3b1e7e3cf43638655032e01de32a87a91e71012e01380231112002c016813d068a036c00080eb00960b1c7449065015a501432a87bd05da1ddc43d86cb0bd2183c5fb80e480ab2444827404b804e008c163906280370fcc01180270b1a2e3400d82c71e59006e0168001004603ac5d1945d07763cec73188030d8e2f743b78f210ab6006c60d402d818e002a013c00b018e00040a4802d004e0fcc06e8957038d00b6000804b05ae052406e85a9180a500c9f08027004637845d48f85047a021402a83fb07f21aa42948b37263a2f52013c00b00020014119827123a62ea47c280b9280630140a4841505ce4d043018a8902461aa2005c02d00fe00040138149001601dc5d48f850fb202d203bc0870017002ca01809d00ed021e062802d004e01fc08c83770149009e000814901ba021c013802d0062001439580f70831021e016800b014201fc119831b190213f4893891e804f00b400580a1010e01fca0182d7180a05a448f400b805a0004002809b0016102401381e70115009e016809b0016031403f81f080170004434809b005a00040028023012603ac0ff8027165a2aec05883c100161f2ca57400b894e002c1268199015249a2058c093005a001459681ff0002008c09f872519ca1e52013c02d046600040a4934103a6026c9868027051102ae79d8f3f1e7a2f4c79b409d810e03dc07a80c50c69026e03b80f501ee021c6ba863500ee046402f4077817200b603b802d07e501de03b8103038d01de000807703c61cc40a493ab005a008c20d8323038e3fd40848ff72006163c25c85b1079e1db4400886f1872307c73a840b200901de04280870002052406e80231bc201dc3eb809d0406026c211931d19b60d2204ec1c7056d01de04380010292037401180770406026c33c8c870e6209d4a9e823d263a030c1f040778046378404280010292071c084807717523e143ec82b680ef037403b82b68137080c434402d805a080c0008c870e620524434840904e900b601180010126071c04d802d081a027204dc1c70046000404994032006401c04d8fff0012401432a8b2c81371b14597402d80461d040e380230002024c04d802d013b3324596402d809600b4674951c8137071c7628b13157639d43e58b2b0332091a044c00f019d01ee2d4807280eb129417b4071a6820a8201fd26b07210086086800f80ea01c4773840b000a003c269800119da01c403a863f0042054c77386290cce1d8c1f492c30126181c1fb83b1029a02ac741400f8c5200fc0008075001e102c773862509ba024c3039373125224bc17181fd098900fe00780050ae6026a007c00f00f6022400280750c9e047473a8ff5007e0562044c0890c4201d400280b10236027460581d114f502c6272809d80f60004208800f0c4a13740498607013a0fdc07f8929125e4dcc0c082e2813b01d432783b1013902ae56380ef049102768118e8320b625748174089801e33b203dc00900f501d60078075000a0d5a03ac093000a18fc03d806b26b2003c04482190b924c742728629040e511403a867d230229f404e8345028d) (ReplayFast.packedGroup 6 0x84110800107822ebc0048794818b03e412040ad808a0b4476b40098012025e32a801a812709dc03ec0210125001e5c6809701ba38dc0f28f3f000a25e40918001000e3a24204903b0bd601f47dd84df070607e462c407d846a0792003c1e5000a3cfc4bc8e371db603b4a0289c5015a1f04003812b0f0201f204bc00100420794002801b005a418a044c02d0035003601080e4800749540078039011200340018f3f0036491c00d8e171e5a0de4790400d8042003c01c808901b61bec390800101d20032044c00f036d000e00180cd064a013409f84a90261000e0268003018a096c04b404d92360134482808920520b3407790088113319c23780ce809b001448d8045009a056c558813f15de11bc6338a6a80ab053c1bd804985663fc2022c0450d1601240af8a011cf227ac7414049808a0aec00d81b700aa28040248fec80ab011416381b707e6006ca0287bd10f60b34345945d14d640244fd88ad1f92038411f40458036011448d891924aa418c024c381000101163e4801b0b2e37fc74491330f821f54a4188931cf1006e79e8045024e01242549065003638d416680ef202d01260249065024e246c0224049803638d4093804926120aa2022c01b1c6a415c022902700aa012c8184055a0ae0114813812700aa0f2400d8e35024e111404480d309a9022682b84bb003638d4022902701ba418404490650d8a2eea044d057008a04bc8134045808a419479e801b1c6a049c9f6850f209d011679e8045003638d424580891f7204b4802823920c216cc16e412d858e3cf2044cf3d003638d411982c72009006e0448e8700363cf42e2906118121f043c4802700010226044801b00f209040938f3d02b604bc0969064825f500c093401b8112049c92a905720ba04bc000852d0a9a006a097c1272806419479e82c7200a056c096c6510549049e79e812728ba409a093ced91e7a0b44165829120ca01ec80b412382463b6401482d120c9048e79e8ed9058a4012064c2651755011e0648046823b02d418d411b82b604663a3808682233fd471380dd01f104362c58c3e82172aa46ae87290da504160ad912081ef0014616403b80760722075ce4309a903a65e5843d00d1003e0078126814312b432884b0802300440078093818e0002008c01101421694002809318321a8c00786a1147234f4072867315f102860498005014207946a4813106b64d3a050c005012600444c380051a7a0c940f240938022003c002862d0c5e028453e8987083e024a050c00501422544a4c8c608143003c0028093838a03ac0f24091852e0502008c093001e0014072862d03ae02842e68c6305820ac416f801107a607844d78b4d021202440858b7f17d20442050c00f03ae18b4049800514fa3ffc66a846f038a03e466640938c5a03a4007861d0142041400280f706da001411e822b1c8619ec04940e983ae00140744105800a0b7c0eb80e9936203a2048c1d70121040e67f80c081ff03fc76b410182b60c9207fcce50001010e12b8101008503f676b865d1da503ee6d08df28113098481340098012022207cc0090579015e004805680e3002403840f7801204d2008c01117a903d6004828681df00240d840978012025a075c00902fd039600482a081c700440cd40dd80120762023c009008d036e00484f281af00240a840d3801204da067c0090de1031e0048600818b002441b40c380220daa05bc009288902d60088df0816300443d940af801219d2054c00918f5028e0048612814300444ca409d80124ce204dc01111a5024e00889028123002450c408f801228da046c00918fd022e0049364810f0024994408580221f8203fc009040900be008802e80ef002451a406b801228ca034c009149d00ae0048a14803700245244019801228b2008c01900130044049801b01260004004812d1b69002600480fd01ba0024637801100fe00ac0638b12805700441818069237a1fec42e875d00fe00140638abb00d6159c6b78b2916620fdc0b886e30056142a035c0c70f9501a60638b2a802301ac0088001001201a41018103190e03f48d48849048202bc05b83270e5e16dc071837480d719e4034c1c70012090411d827b07e5000e0018d4880a700242a7404b801210fa01fc06b007b00249ac403580420032016c6550019009e01b80ed00d20cba011cbd1011a2a7a006cbcd15360c54006801b153635cc9e9401b80462b741818bc700362e3c8de87fb10ba00345d78a9b01a600d2011c303178e006c0068baf0a5e035c54d401b801a2ebc54d812f00362b740188bcf00fe292c0f9800d175e2f34187831916e9006e0068baf032a04cc5e38a9b09fe04fc2758ed2801b00b456e8027007a00341ac8bcf08c6008c45e400d803600340168b45202500f600d800d005a2d1456e8b85069a404a00dc03d003600fc006802d15ba2a6c5a28c7f18b900fe0068bc1005a2b741a28bc7014e05743d287e70036292c5a2802706d20d6c5e78b851e721d4c0f682bb237100f654d801b001a00b45a28add007a19d425f8c5c807b006c525800d005a2d14493403580622f3a016cb2d004e08045e3800d17820d9c9aa8b8500622f3c291834f2025009e01a8031178e2e3c3b0801b149600345e08add168a2cb401a80270c5e00b405383532a121fec3f88419082a00f40374027804e)))) (q (q (ReplayFast.packedGroup 6 0x7c022813f08de333415f8c9a808b013c1728060803f137401c804480330064023934f0656014c026801e80a70064023934f065646c48a080030022007c0ca81b3019612b418f83050d250136065831a808f008400c801f03662fec018819500060044023802d0632269c89987bf10da013400d94270aae290463388e500d23f243118e78809b00b4001811500a639ac04840478032007c0d781a90062008409080030022045411d87af05ea0134023835d19ee45c44e8935d095a29b41069052808f00640d98031032a000c0088047284e33142ab8692809b03043e88384803f0064192807c803326ac0268029003219f4010823f119611dc1748bed065601cc4de920d272a007c02b40619d920b147fa404d9356011e031867d004249441204019935600e40238061009a19f4010823f17da0d6c00c40578726015c1ca806319a619f466b8021047e0c643ef82cf012901864d58047009a0e4c02b867d19ae07a41ca80631aca00e499f8021047e0c6423b809508c200940738a5a809b00e40109394808f26ac01c824100430084023804c80430084030806f0596004400b803581fe00d2030d45d00423b241659008809b0044010809280970684831402181de0134010807b0013005c5048001001200d2010c04d0042102407a800c804301340108011002e006c003879501c22d743628e5b01fe0bb2010c04d00960084008801700361e5462c80e11cb630f4000404d809a03bca2e8b64809b02bc0309475275e0cb403283030632013406b808f019a01fc34a404d80222cec026406580c2018c03280bf016d0196057806100c6004403c8b3b0d4611bc6338d810221018607789aa809f0afc035404d8f960132015c20126aa00ac486404d81562cd2022cd4f00060b0a00ec7272362016200bc07d04f6037403685a301ba0bcc044801d008a168c026805f054e45c400b81be809b00140fc804500be00740228061031e500420483a8803b013403e8021007201142d1800504e209dc0fc804f015a094c199801c809f07e4002807d004209dc1388039008a0d8c00ec05f04120072026c03903ca011613d807d009a022402992550b460f440fc8255016209cc2dd804f000a014403b827704e201944dd804505ce02d2022c31b07260034022878e80ef02f40064065800a09dc138835b04a20472029c00519e204040c7404d8b460374179403d828644ca005c15b1a79000e001800b00a6000c120800b8006002c01680050036013492480ef0e42008a001c0110006495401c8239046e034c01e898300ca281c04e8749076647fc37d8277006229ca03ac2b91c7901c66c9821d1b3901ae1628ec680d31a44346869880bb046c08c808d23fd016669a8917025100ae02c808d0032017405588148033017402c801900e6168412080d700b1006602e806918c201641af8d651b720324377868b00d60d7c1ae8345014e02ec55d802b0ea2006418a81ed169501ae02c835f1b7200ac18a8b5880d301741838c6080bb01641ae80a9000a023418c805d00524ebc5048027804e000202ec35d06be0174046805f236202840108ca280b30164034815b031101a68ff805980d2016404380a30132047c1a0405980d20b0c034839b0e5a0162034c0a90632379c44e93af01490166054805906324ebc6f380a480b301a406f808b00b101a60348399039e0d046b28baa80d300c41af88bd0eca02a477180f30735006600c807713aa01aa02ec6a302cd00ae0538a6514e200ac06880bb0c6e10f40fd80f100221e348a4846323ae216c53a8281276a2f8c1218a6f07d62aea02bc1e10225011614b864b01ce4d0430c87371171009e04b80ba80430004204802100ad008e5e580450046009a022cbd116f20c245bc8bd1006a01a421e804516d201c410c8d61153d01165e88045004713740114045806a18dc357837d0eba01a421e81fb139a2724641810b1afa216442a85cf0ba2225c0ab86cf0bd219b48c7402780d200d421e8bd1190621843fe885523ae07ec01391bd02162e4c2e683191b722da40688d9f0505009e1818069006a10f45e88c8310b6221442a91d7008a0344141802700b901165b48db9038d009e2e68d9e8017001400d8001001600d432a90251e76013407f82cb202a28243ca806301b1002e002801b000200d402b86551e76011400580751411002e005802680af28a401740218042015a038c02100e102ee0108b2c815b00843fa40ab8042031a044c02118c502160109376809f00846e7402d809e12ac23780050052006c016834a809f04fc002815b04b612ac20c403f803600b600080210059009e719802f1d0a418c062800500362bfc79d803f20aa1e54488904d0cde11d482d94051a72001400d87c10f7e1ef43c4886d10f61a64308860f0d861b042f485e7004e06aa01fcf3b005e418c0628005015900be01780c5007e3cec0268794807f008400080c5000a0222017c0210002003406380bb01561024027803f022e0f44250822f005e15bc1ec9216807f031420480cf017602ac0ad804f010a00fc5f883b1224e414a01fc03f038608fa042c43114be0214075803f047d033e01080c50156001439081e701de036c072823f1222483472180bc8157033c0278409229e12c4055825d00bd02ae01080c500020014a1b80fd015603861688006819f) (ReplayFast.packedGroup 5 0x14004800b005a269c01b91330f821f54449800b005a00240098a6a803b002405c400b8002004c02f8029141100260008017001200b4009804a8013005c0008013141100060008013006a009a000c001001200b40154009803e000600080210b9a08fc002803d001200b40288911003a017400591a301b6102409f83c1001a030c98e80e2803b24440168005002600843e480d513ca007483d8aa1224e0aec3dc84b920a220cc017400980260022017c47127dd00060008013005e00d60168054805f0004013c0130149000601080130002009c0168ad3005a004c60487c10faa2d0c535402b8026517453540278002007e015802100862a843e087d500262d0c5b240018b9a0004016802f000200b4010801f057638dc0028027000204942c88303003e0aec0e0891100a200b402280210b9a08fc01a8e432065007e000802d003e004c01080d4806b00141388285051a1a7c03f8618803f00140228001005a244400ecc090f7e21b40098ff10b9a006c1478fe91fce06d423a86991fd5000600280270072102413285cd000a000415c80348003004c0108001003e382471d801d00820432000c01300363f0c7f1816f000100e601085cd195a011401d82b90042011401c81750d16173411f85cd000a0c0c0108e4305a500ee01080131c4a008488f8aa10f82004c7f48e731d863fac0b284890075011601e80210006010c55087c10faa0114015d45d005501162c888930006004c5b2403d800614f401cc01300bd00ce009945d00e100ae009802100cd007e009802119f50076009802100ea383a00cc013059a0122009c01f0026005c0108241003200cc00f8013002e00844e3801d113a014408a934f005604ea00ec01f0026005c0108241000a271c11f83950726041c18e832b06ba194488f803d0f72456c00e40338026005c017401f8026005c0109478803b006c0708ec1280e396a00cc0110b520c6420f84632819004e00c8013003e001400e80290042370c8d8802d1a86008402191330f821f5401982cb1dae381c5a18ec88067120464f401d8032007c002801304f200cc11a801d008a0454041854a803b269c0108043122e12cc8998e291d8e1ee43e082d122a21f547df8ae700b6086c08782d9003a00e2019c01f000a004c00c80211b8608fc11280330206011608d8092806700740224013803e001400c803308de004c0238115020a024a023c021047e00a444e401388de232c17489bd26ce016408a9309002603ea019c01f000a006401981150106024a01cc039008b319c25940338032319c64f82cb1d91007e00f8019004200c412080331a91007e00c80210482)) (q (ReplayFast.packedGroup 3 0x840f28239046a004400b8019003e001c44e8329003627dc0028497277e0334132812b00122b7c34889f8800b003c12a8089002e006400f8005000e017c005917b00b603dc0c78801004a0a8c8a880271b3100860108011007d000600080228067007c0058081000900be635801880030004924402b8002242a013c279151100860008f3a803f0004796401d80023cda00cc0011d45004e0008f2a8017000470b400980023c82002cf1d000300840008241002e08ec13e80328003004c00080050012005c0148cce8013004c5479015005a0062002c0090016000c016801d000a004c01085f518ce11bc5fc825e800b) (q (ReplayFast.packedGroup 2 0x29f408440078042005c0008011006200140018297002a001c11c89a7003a00cc5068c14800f0004008872100020084044800506c633c40984001800a000400980110036008c37d86ff005a02ca000c001000a00b40aa80ef048100060088001003500160108017000a00a42d083f3005e01cc0158012800b) (ReplayFast.packedGroup 1 0x3e8005052e000c000801100420954003802d010a06342d081551832064c2dd85bf04de003404f82f90136)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33403 : (runProg 6 (evenMask 217) (s33403,get4 s33403 0) p33403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h26 h36 h76 h82 h84 h88 h90 h100 h102 h104 h110 h112 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33403 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R (R (R Z7508 u24 24) u88 88) u110 110),(R u1 Z3 1)⟩,⟨(R u79 Z787 79),(R (R Z4716 u112 112) u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1907 102),(R (R Z5869 u112 112) u124 124),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2744 113),Z6721,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3823,Z7596,(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1153 u24 24),(R (R Z4987 u76 76) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2145,Z6159,Z2145,Z2145⟩,⟨(R u113 Z2953 113),(R (R Z6954 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4108 u76 76) u112 112),(R Z7777 u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1393,(R Z5351 u22 22),Z1393,Z1393⟩,⟨Z2295,Z6344,Z2295,Z2295⟩,⟨Z3198,Z7131,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z645 79),Z4470,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5653 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2536 113),Z6512,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3357,(R (R Z7258 u82 82) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3668,(R (R Z7526 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R Z941 u20 20),(R Z4764 u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1990,Z5992,Z1990,Z1990⟩,⟨(R u102 Z2791 102),(R Z6762 u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3868,Z7647,(R u65 Z237 65)⟩,⟨(R Z1282 u90 90),(R (R Z5032 u76 76) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2171,(R Z6194 u82 82),Z2171,Z2171⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z7038 u82 82),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4164,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1464,(R Z5372 u22 22),Z1464,Z1464⟩,⟨Z2349,(R (R (R Z6373 u24 24) u88 88) u104 104),Z2349,Z2349⟩,⟨(R Z3228 u110 110),(R (R (R Z7188 u24 24) u82 82) u88 88),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z694,(R (R Z4514 u36 36) u100 100),Z694,Z694⟩,⟨(R Z1657 u88 88),(R (R (R Z5764 u36 36) u100 100) u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2569 113),(R Z6574 u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3437,(R Z7286 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3726,(R (R (R (R Z7548 u24 24) u88 88) u104 104) u110 110),(R u1 Z43 1)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u88 88),(R Z4857 u124 124),(R (R u84 (R Z1022 u82 82) 84) u88 88),(R (R u84 (R Z1022 u82 82) 84) u88 88)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z6048 u24 24) u88 88),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z2841 127),Z6824,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 Z286 102),Z3971,(R Z7684 u110 110),(R u102 Z286 102)⟩,⟨(R u26 Z1300 26),(R Z5083 u22 22),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2211,(R Z6226 u82 82),Z2211,Z2211⟩,⟨Z3074,(R (R Z7068 u24 24) u88 88),Z3074,Z3074⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4270 u22 22),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1497,(R (R Z5404 u22 22) u112 112),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6394 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3258 127),(R Z7215 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4578 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1755 102),(R (R Z5780 u36 36) u100 100),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2632 113),Z6623,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3495,(R Z7378 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3764,(R (R Z7564 u24 24) u88 88),(R u1 Z103 1)⟩,⟨Z1074,(R Z4918 u76 76),Z1074,Z1074⟩,⟨Z2122,(R (R Z6114 u24 24) u88 88),Z2122,Z2122⟩,⟨(R Z2907 u88 88),Z6896,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4050 u76 76),Z7725,(R u79 Z341 79)⟩,⟨Z1361,(R (R Z5156 u36 36) u100 100),Z1361,Z1361⟩,⟨Z2246,(R Z6280 u110 110),Z2246,Z2246⟩,⟨(R u127 Z3152 127),Z7097,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z576,(R Z4310 u22 22),Z576,Z576⟩,⟨Z1534,(R (R Z5454 u36 36) u100 100),Z1534,Z1534⟩,⟨(R u49 Z2515 49),(R Z6436 u110 110),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3274 63),(R (R Z7234 u82 82) u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4653,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1813 u100 100),(R Z5834 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u84 Z2686 84),Z6670,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3575,(R (R Z7491 u24 24) u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R (R Z7512 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4726,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1957 102),Z5914,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2774 u38 38),Z6735,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3831,(R (R Z7614 u104 104) u110 110),(R (R Z189 u76 76) u100 100)⟩,⟨Z1171,(R (R Z4998 u76 76) u112 112),Z1171,Z1171⟩,⟨Z2149,(R Z6172 u82 82),Z2149,Z2149⟩,⟨Z2961,(R (R Z6958 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z415 1),(R Z4120 u76 76),(R Z7824 u104 104),(R u1 Z415 1)⟩,⟨(R u26 Z1398 26),(R Z5356 u22 22),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2303,(R (R Z6354 u24 24) u88 88),Z2303,Z2303⟩,⟨Z3203,Z7151,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z656 79),Z4484,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1606,(R (R Z5671 u36 36) u100 100),Z1606,Z1606⟩,⟨Z2541,Z6539,Z2541,Z2541⟩,⟨Z3378,(R Z7267 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3686,(R (R Z7530 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R u84 Z951 84),(R Z4791 u22 22),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2019,Z6012,Z2019,Z2019⟩,⟨(R u102 Z2795 102),(R (R Z6795 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R Z269 u38 38),Z3878,(R Z7660 u104 104),(R Z269 u38 38)⟩,⟨Z1287,(R Z5046 u76 76),Z1287,Z1287⟩,⟨Z2178,(R Z6202 u82 82),Z2178,Z2178⟩,⟨(R (R Z3017 u90 90) u124 124),(R Z7042 u82 82),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨Z466,Z4172,Z466,Z466⟩,⟨Z1471,(R (R (R Z5377 u22 22) u36 36) u100 100),Z1471,Z1471⟩,⟨Z2355,(R (R Z6379 u24 24) u88 88),Z2355,Z2355⟩,⟨(R u63 Z3241 63),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z703,(R Z4538 u112 112),Z703,Z703⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5768 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),(R Z6587 u110 110),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3455,(R Z7291 u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3742,(R (R Z7552 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R Z1048 u22 22),(R (R (R Z4864 u36 36) u100 100) u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2096,Z6079,Z2096,Z2096⟩,⟨(R u127 Z2850 127),Z6847,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 Z291 102),Z3998,(R Z7693 u110 110),(R u102 Z291 102)⟩,⟨(R u26 Z1304 26),(R (R Z5117 u36 36) u100 100),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2218,Z6236,Z2218,Z2218⟩,⟨Z3087,(R (R Z7085 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z518 15),(R Z4284 u22 22),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1503,(R Z5409 u22 22),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6400 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3262 127),(R (R Z7220 u82 82) u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4585 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1765,(R (R (R (R Z5784 u36 36) u100 100) u112 112) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2636 113),(R Z6632 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3501,(R (R Z7401 u24 24) u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3771,Z7568,(R u65 Z117 65)⟩,⟨Z1112,(R (R (R (R Z4942 u22 22) u36 36) u76 76) u100 100),Z1112,Z1112⟩,⟨Z2133,Z6120,Z2133,Z2133⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6912 u82 82),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z349,(R Z4072 u76 76),(R Z7749 u104 104),Z349⟩,⟨Z1369,Z5175,Z1369,Z1369⟩,⟨Z2254,(R (R Z6296 u24 24) u88 88),Z2254,Z2254⟩,⟨(R u127 Z3163 127),Z7102,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z585,Z4424,Z585,Z585⟩,⟨Z1541,(R (R Z5472 u36 36) u100 100),Z1541,Z1541⟩,⟨(R u49 Z2524 49),Z6454,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R Z3316 u112 112) u124 124),(R (R Z7241 u82 82) u104 104),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4668 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,Z5842,Z1871,Z1871⟩,⟨(R u49 Z2705 49),Z6679,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3591,(R (R Z7496 u24 24) u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,(R (R Z7517 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4738 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z5960,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6744 u110 110),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z206 1),Z3849,Z7622,(R u1 Z206 1)⟩,⟨(R Z1179 u88 88),(R (R (R Z5013 u36 36) u76 76) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2153,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2153,Z2153⟩,⟨(R u26 Z2978 26),(R Z6978 u110 110),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z434 65),Z4140,Z7836,(R u65 Z434 65)⟩,⟨(R u26 Z1406 26),(R Z5362 u22 22),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2319,(R (R Z6363 u24 24) u88 88),Z2319,Z2319⟩,⟨Z3214,Z7158,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z660 79),Z4494,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1631 u24 24),(R (R (R Z5715 u36 36) u100 100) u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2545 49),Z6551,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3395,(R (R (R Z7274 u82 82) u104 104) u110 110),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z35,Z3691,(R (R Z7537 u24 24) u88 88),Z35⟩,⟨Z969,(R Z4796 u22 22),Z969,Z969⟩,⟨(R Z2027 u104 104),Z6026,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2801,(R (R (R Z6802 u24 24) u88 88) u110 110),Z2801,Z2801⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3883,(R Z7668 u104 104),(R (R Z273 u22 22) u38 38)⟩,⟨(R u26 Z1292 26),(R (R Z5051 u76 76) u112 112),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2185 u110 110),(R Z6211 u82 82),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u63 Z3031 63),(R (R Z7046 u82 82) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4182 u124 124),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1481,(R (R (R Z5381 u22 22) u36 36) u100 100),Z1481,Z1481⟩,⟨Z2364,(R (R Z6384 u24 24) u88 88),Z2364,Z2364⟩,⟨(R u127 Z3250 127),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z711,(R (R Z4558 u36 36) u100 100),Z711,Z711⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5772 u36 36) u100 100) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2597 49),Z6596,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3463,(R (R Z7310 u24 24) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3749,(R (R Z7556 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z1057,(R Z4894 u112 112),Z1057,Z1057⟩,⟨Z2108,Z6091,Z2108,Z2108⟩,⟨Z2860,Z6873,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4012 u36 36) u100 100),Z7711,(R u15 Z308 15)⟩,⟨(R u26 Z1308 26),(R Z5144 u112 112),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2229,Z6248,Z2229,Z2229⟩,⟨Z3095,(R (R Z7089 u24 24) u88 88),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z550 79),(R Z4294 u22 22),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1510,(R (R (R Z5413 u22 22) u112 112) u124 124),Z1510,Z1510⟩,⟨Z2467,Z6408,Z2467,Z2467⟩,⟨(R u63 Z3266 63),(R Z7225 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4626,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1787 u36 36),(R (R (R Z5788 u36 36) u100 100) u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2658,(R Z6648 u104 104),Z2658,Z2658⟩,⟨Z3524,(R (R Z7410 u24 24) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,Z7578,(R u65 Z128 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R (R Z4948 u22 22) u76 76) u112 112),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2137,Z6136,Z2137,Z2137⟩,⟨(R u49 Z2921 49),(R (R Z6932 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z377 u24 24),(R (R (R Z4082 u36 36) u76 76) u100 100),(R Z7755 u110 110),(R Z377 u24 24)⟩,⟨Z1376,(R Z5183 u112 112),Z1376,Z1376⟩,⟨(R Z2263 u36 36),Z6312,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3175,(R Z7111 u104 104),Z3175,Z3175⟩⟩,⟨⟨Z590,Z4444,Z590,Z590⟩,⟨(R Z1548 u90 90),(R (R Z5609 u36 36) u100 100),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2528 113),Z6472,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3321,(R Z7246 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z762 15),Z4692,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1893 u38 38),(R (R Z5848 u112 112) u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2719 49),(R Z6691 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3613,(R (R Z7500 u24 24) u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R (R Z7521 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z917,(R (R Z4749 u76 76) u124 124),Z917,Z917⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z5970,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨Z2783,(R Z6752 u82 82),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z225 65),Z3861,(R Z7636 u104 104),(R u65 Z225 65)⟩,⟨Z1273,(R (R (R (R Z5017 u36 36) u76 76) u100 100) u112 112),Z1273,Z1273⟩,⟨Z2164,(R Z6186 u82 82),Z2164,Z2164⟩,⟨Z2986,(R Z7017 u104 104),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4150 u36 36) u100 100),(R Z7851 u110 110),(R u65 Z446 65)⟩,⟨(R u84 Z1425 84),(R Z5368 u22 22),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2343 u110 110),(R (R Z6368 u24 24) u88 88),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R Z3224 u110 110),Z7166,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z689,(R Z4506 u124 124),Z689,Z689⟩,⟨(R Z1653 u88 88),(R (R Z5748 u112 112) u124 124),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2549 49),Z6566,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3418,(R Z7281 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3704,(R (R (R Z7542 u24 24) u88 88) u110 110),(R u1 Z39 1)⟩,⟨(R u84 Z1016 84),(R (R Z4828 u36 36) u100 100),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2039,Z6040,Z2039,Z2039⟩,⟨(R u63 Z2826 63),Z6808,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z282 102),(R Z3910 u22 22),(R Z7674 u110 110),(R u102 Z282 102)⟩,⟨(R u26 Z1296 26),(R Z5076 u22 22),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2189,(R (R Z6218 u82 82) u110 110),Z2189,Z2189⟩,⟨(R u127 Z3061 127),(R Z7050 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z503,(R Z4262 u22 22),Z503,Z503⟩,⟨Z1492,(R (R Z5399 u22 22) u112 112),Z1492,Z1492⟩,⟨(R Z2372 u38 38),(R (R Z6389 u24 24) u88 88),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3254 127),(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z4568 u36 36) u100 100),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5776 u36 36) u100 100),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2621 113),Z6608,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3488,(R (R Z7318 u24 24) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3760,(R (R Z7560 u24 24) u88 88),(R u1 Z90 1)⟩,⟨Z1064,(R Z4910 u76 76),Z1064,Z1064⟩,⟨Z2115,(R Z6103 u82 82),Z2115,Z2115⟩,⟨(R Z2884 u24 24),(R Z6884 u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z331 79),Z4030,(R Z7717 u104 104),(R u79 Z331 79)⟩,⟨Z1341,(R (R Z5152 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2240,Z6264,Z2240,Z2240⟩,⟨(R u63 Z3127 63),(R (R Z7093 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4302 u22 22),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1519 26),(R (R Z5417 u22 22) u124 124),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2479,Z6420,Z2479,Z2479⟩,⟨(R u63 Z3270 63),(R Z7230 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4644 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1809,(R Z5824 u112 112),Z1809,Z1809⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6660 u110 110),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3563,(R Z7469 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z141,Z3811,Z7585,Z141⟩,⟨Z1129,(R Z4955 u76 76),Z1129,Z1129⟩,⟨Z2141,Z6148,Z2141,Z2141⟩,⟨(R u113 Z2943 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4096 u76 76),(R Z7765 u110 110),(R Z400 u88 88)⟩,⟨Z1388,Z5191,Z1388,Z1388⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),(R Z6322 u104 104),(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,⟨Z3194,(R Z7121 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z622 15),Z4458,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5616 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2532 113),Z6492,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3326,(R Z7252 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z766 15),Z4706,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1900 102),(R Z5855 u124 124),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2733 113),Z6703,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3617,(R (R Z7504 u24 24) u88 88),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R (R Z7509 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z792 79),(R Z4718 u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1911,(R Z5870 u112 112),Z1911,Z1911⟩,⟨(R u113 Z2745 113),Z6730,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3826,Z7604,(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1154 u24 24),(R Z4988 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2146,Z6163,Z2146,Z2146⟩,⟨(R u113 Z2955 113),(R (R (R Z6955 u24 24) u88 88) u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4114 u76 76) u124 124),(R Z7793 u110 110),(R (R Z405 u88 88) u104 104)⟩,⟨Z1394,(R Z5352 u22 22),Z1394,Z1394⟩,⟨Z2300,Z6348,Z2300,Z2300⟩,⟨Z3199,Z7132,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4474 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5668 u36 36) u100 100) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2537 113),(R Z6520 u110 110),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3359,(R Z7260 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3670,(R (R (R Z7527 u24 24) u88 88) u110 110),(R u65 Z27 65)⟩,⟨(R u84 Z948 84),Z4767,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2001,Z5996,Z2001,Z2001⟩,⟨Z2792,(R Z6763 u82 82),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z239 65),Z3873,(R Z7648 u110 110),(R u65 Z239 65)⟩,⟨(R Z1283 u90 90),(R (R Z5034 u76 76) u124 124),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2172,(R Z6196 u82 82),Z2172,Z2172⟩,⟨(R (R Z3014 u90 90) u124 124),(R (R (R Z7039 u24 24) u82 82) u88 88),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨Z455,Z4166,Z455,Z455⟩,⟨Z1465,(R (R (R Z5374 u22 22) u36 36) u100 100),Z1465,Z1465⟩,⟨Z2351,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2351,Z2351⟩,⟨(R Z3229 u110 110),(R (R Z7195 u82 82) u104 104),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z695,(R (R Z4516 u36 36) u100 100),Z695,Z695⟩,⟨Z1659,(R (R Z5765 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u113 Z2570 113),(R Z6576 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3445,(R (R Z7288 u82 82) u110 110),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3729,(R (R (R Z7549 u24 24) u88 88) u104 104),(R u1 Z44 1)⟩,⟨Z1023,(R (R Z4860 u36 36) u100 100),Z1023,Z1023⟩,⟨(R (R Z2053 u36 36) u38 38),Z6067,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2846 127),Z6828,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z287,(R Z3976 u76 76),(R Z7690 u104 104),Z287⟩,⟨(R u26 Z1301 26),(R (R Z5084 u22 22) u112 112),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2212,(R Z6227 u82 82),Z2212,Z2212⟩,⟨Z3083,(R (R Z7082 u24 24) u88 88),Z3083,Z3083⟩⟩,⟨⟨(R Z510 u90 90),(R (R (R Z4274 u22 22) u36 36) u100 100),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1499,(R Z5405 u22 22),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6395 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),(R Z7216 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4580 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1756 102),(R (R (R Z5781 u36 36) u100 100) u124 124),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2633 113),Z6624,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3496,(R (R Z7398 u24 24) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3765,(R (R Z7565 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z1075,(R Z4920 u76 76),Z1075,Z1075⟩,⟨Z2125,(R (R Z6115 u24 24) u88 88),Z2125,Z2125⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R (R Z6903 u24 24) u82 82) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4052 u76 76),Z7726,(R u79 Z343 79)⟩,⟨Z1363,Z5167,Z1363,Z1363⟩,⟨Z2248,Z6288,Z2248,Z2248⟩,⟨(R u127 Z3153 127),Z7098,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z578,(R (R Z4330 u36 36) u100 100),Z578,Z578⟩,⟨Z1535,(R Z5462 u124 124),Z1535,Z1535⟩,⟨(R u49 Z2516 49),Z6444,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3292 127),(R Z7236 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4656,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1814 u100 100),Z5838,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6672,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3578,(R (R Z7493 u24 24) u88 88),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R (R Z7513 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4728,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1960 102),Z5918,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2775 u22 22),Z6736,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z194,Z3832,(R Z7617 u104 104),Z194⟩,⟨Z1174,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1174,Z1174⟩,⟨Z2150,(R Z6174 u82 82),Z2150,Z2150⟩,⟨Z2965,Z6971,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z421 1),(R Z4126 u22 22),(R Z7826 u104 104),(R u1 Z421 1)⟩,⟨Z1400,(R Z5358 u22 22),Z1400,Z1400⟩,⟨Z2304,(R (R Z6358 u24 24) u88 88),Z2304,Z2304⟩,⟨Z3208,(R Z7153 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z657 79),Z4486,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1627 u24 24),(R (R Z5709 u36 36) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2542 49),Z6540,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3380,(R Z7271 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3688,(R (R (R Z7532 u24 24) u88 88) u104 104),(R u65 Z31 65)⟩,⟨(R u84 Z952 84),(R Z4792 u22 22),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2022,(R Z6015 u110 110),Z2022,Z2022⟩,⟨(R u102 Z2796 102),(R (R Z6796 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3879,Z7662,(R (R Z270 u22 22) u38 38)⟩,⟨(R u26 Z1289 26),(R (R Z5047 u76 76) u112 112),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2182,(R Z6203 u82 82),Z2182,Z2182⟩,⟨Z3018,(R Z7043 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u26 Z471 26),(R Z4174 u112 112),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1478,(R (R (R (R Z5378 u22 22) u36 36) u100 100) u112 112),Z1478,Z1478⟩,⟨Z2358,(R (R Z6380 u24 24) u88 88),Z2358,Z2358⟩,⟨(R u63 Z3247 63),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z705,(R Z4546 u124 124),Z705,Z705⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5769 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,(R Z6588 u110 110),Z2594,Z2594⟩,⟨Z3456,(R Z7292 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3745,(R (R (R Z7553 u24 24) u88 88) u110 110),(R u65 Z65 65)⟩,⟨Z1051,(R (R Z4865 u36 36) u100 100),Z1051,Z1051⟩,⟨Z2104,Z6080,Z2104,Z2104⟩,⟨(R u127 Z2852 127),Z6862,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u102 Z292 102),Z4002,Z7696,(R u102 Z292 102)⟩,⟨(R u26 Z1305 26),(R (R Z5128 u36 36) u100 100),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2223,(R (R Z6240 u24 24) u88 88),Z2223,Z2223⟩,⟨Z3091,(R (R Z7086 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z519 15),(R Z4288 u22 22),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1504,(R (R Z5410 u22 22) u124 124),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6402,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3263 127),(R Z7222 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4586 u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1782,(R (R (R Z5785 u36 36) u100 100) u112 112),Z1782,Z1782⟩,⟨Z2645,(R Z6636 u104 104),Z2645,Z2645⟩,⟨Z3505,(R (R (R Z7404 u24 24) u88 88) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R Z7571 u104 104),(R u65 Z118 65)⟩,⟨Z1122,(R (R Z4945 u22 22) u76 76),Z1122,Z1122⟩,⟨Z2134,Z6122,Z2134,Z2134⟩,⟨Z2912,(R Z6914 u82 82),Z2912,Z2912⟩⟩,⟨⟨Z353,(R Z4074 u76 76),(R (R Z7750 u104 104) u110 110),Z353⟩,⟨Z1370,(R Z5176 u124 124),Z1370,Z1370⟩,⟨Z2255,Z6300,Z2255,Z2255⟩,⟨(R u127 Z3164 127),Z7104,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z586,(R (R Z4430 u36 36) u100 100),Z586,Z586⟩,⟨Z1542,(R (R Z5588 u36 36) u100 100),Z1542,Z1542⟩,⟨(R u113 Z2525 113),Z6456,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3317,(R Z7243 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z759 15),Z4672,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1885,(R Z5843 u112 112),Z1885,Z1885⟩,⟨(R u49 Z2706 49),Z6683,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3593,(R (R (R Z7497 u24 24) u88 88) u110 110),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,(R (R (R Z7518 u24 24) u88 88) u110 110),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4740 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5963 u82 82),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6746,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z212 1),Z3854,(R Z7623 u110 110),(R u1 Z212 1)⟩,⟨(R Z1180 u88 88),(R (R (R Z5014 u36 36) u76 76) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2154,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2154,Z2154⟩,⟨(R u26 Z2981 26),Z6981,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u65 Z437 65),Z4142,(R Z7839 u110 110),(R u65 Z437 65)⟩,⟨(R u26 Z1407 26),(R (R (R Z5363 u22 22) u36 36) u100 100),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2338,(R (R Z6364 u24 24) u88 88),Z2338,Z2338⟩,⟨Z3216,Z7161,Z3216,Z3216⟩⟩,⟨⟨Z669,(R Z4498 u112 112),Z669,Z669⟩,⟨Z1644,(R (R Z5716 u36 36) u100 100),Z1644,Z1644⟩,⟨(R u49 Z2546 49),Z6552,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3397,(R (R Z7277 u82 82) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3697,(R (R Z7538 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R u84 Z1004 84),(R (R Z4797 u22 22) u124 124),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z2028 u104 104),Z6028,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2806,(R (R Z6803 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨Z275,Z3885,(R (R Z7669 u104 104) u110 110),Z275⟩,⟨(R u26 Z1293 26),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2186,(R Z6212 u82 82),Z2186,Z2186⟩,⟨(R u63 Z3037 63),(R Z7047 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4184 u124 124),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1482,(R (R Z5393 u22 22) u112 112),Z1482,Z1482⟩,⟨Z2367,(R (R (R Z6386 u24 24) u88 88) u110 110),Z2367,Z2367⟩,⟨(R u127 Z3251 127),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z714,(R (R Z4560 u36 36) u100 100),Z714,Z714⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5773 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2598 49),Z6600,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3464,(R (R (R Z7313 u24 24) u88 88) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3756,(R (R (R Z7557 u24 24) u88 88) u110 110),(R Z87 u82 82)⟩,⟨Z1058,Z4897,Z1058,Z1058⟩,⟨Z2110,Z6095,Z2110,Z2110⟩,⟨Z2865,Z6877,Z2865,Z2865⟩⟩,⟨⟨(R u15 Z309 15),Z4018,(R Z7713 u104 104),(R u15 Z309 15)⟩,⟨(R u26 Z1309 26),(R (R Z5149 u36 36) u100 100),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2236,Z6252,Z2236,Z2236⟩,⟨Z3096,(R (R Z7090 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z551 79),(R Z4296 u22 22),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1512 26),(R (R Z5414 u22 22) u112 112),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2475,Z6410,Z2475,Z2475⟩,⟨(R u63 Z3267 63),(R Z7226 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4634 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1788 u36 36),Z5817,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2668 u36 36),(R Z6650 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3525,Z7426,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,(R Z7581 u104 104),(R u65 Z129 65)⟩,⟨(R Z1126 u88 88),(R (R (R Z4950 u22 22) u76 76) u124 124),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2138,Z6140,Z2138,Z2138⟩,⟨(R u49 Z2929 49),(R (R Z6946 u24 24) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z378 u24 24),(R (R (R Z4084 u36 36) u76 76) u100 100),Z7758,(R Z378 u24 24)⟩,⟨Z1377,(R Z5185 u124 124),Z1377,Z1377⟩,⟨(R Z2266 u36 36),Z6314,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3177,(R Z7114 u110 110),Z3177,Z3177⟩⟩,⟨⟨Z591,Z4452,Z591,Z591⟩,⟨(R Z1549 u90 90),(R (R (R Z5613 u36 36) u100 100) u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2529 113),Z6476,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3323,(R Z7247 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z763 15),(R Z4694 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1894 u38 38),(R Z5849 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2727 113),(R Z6695 u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3614,(R (R Z7501 u24 24) u88 88),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R (R Z7522 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R Z938 u20 20),(R (R Z4758 u36 36) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1977,(R (R Z5974 u24 24) u88 88),Z1977,Z1977⟩,⟨(R u102 Z2787 102),(R Z6754 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3863,Z7638,(R u65 Z226 65)⟩,⟨Z1274,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1274,Z1274⟩,⟨Z2165,(R Z6188 u82 82),Z2165,Z2165⟩,⟨Z2997,(R (R Z7018 u104 104) u110 110),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4152 u36 36) u100 100),Z7852,(R u65 Z447 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z5369 u22 22) u112 112),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R Z2344 u110 110),(R (R Z6370 u24 24) u88 88),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3225,(R Z7168 u110 110),Z3225,Z3225⟩⟩,⟨⟨Z690,(R Z4508 u124 124),Z690,Z690⟩,⟨(R Z1654 u88 88),(R (R Z5761 u36 36) u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2550 49),Z6568,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3420,(R Z7282 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3706,(R (R Z7545 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u88 88),(R Z4836 u124 124),(R (R u84 (R Z1017 u82 82) 84) u88 88),(R (R u84 (R Z1017 u82 82) 84) u88 88)⟩,⟨Z2040,Z6042,Z2040,Z2040⟩,⟨(R u127 Z2834 127),Z6810,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u102 Z283 102),(R Z3911 u22 22),Z7677,(R u102 Z283 102)⟩,⟨(R u26 Z1297 26),(R (R (R Z5078 u22 22) u36 36) u100 100),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2191,(R (R Z6219 u82 82) u110 110),Z2191,Z2191⟩,⟨(R u127 Z3062 127),(R Z7051 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4264 u22 22),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1494,(R Z5400 u22 22),Z1494,Z1494⟩,⟨(R Z2373 u38 38),(R (R Z6390 u24 24) u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3255 127),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4572 u36 36) u100 100),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5777 u36 36) u100 100) u124 124),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2622 113),Z6612,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3489,(R (R Z7319 u24 24) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,(R (R (R Z7561 u24 24) u88 88) u110 110),(R u1 Z91 1)⟩,⟨Z1070,(R (R (R Z4911 u36 36) u76 76) u100 100),Z1070,Z1070⟩,⟨Z2116,(R Z6104 u82 82),Z2116,Z2116⟩,⟨Z2886,(R (R Z6887 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z334 79),(R Z4034 u112 112),Z7718,(R u79 Z334 79)⟩,⟨Z1343,(R (R (R Z5153 u36 36) u100 100) u112 112),Z1343,Z1343⟩,⟨Z2241,(R Z6268 u104 104),Z2241,Z2241⟩,⟨(R u63 Z3128 63),(R (R Z7094 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4304 u22 22),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1528,Z5432,Z1528,Z1528⟩,⟨(R u49 Z2509 49),Z6428,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3271 63),(R (R Z7231 u82 82) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4646,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1810,Z5825,Z1810,Z1810⟩,⟨(R (R Z2672 u20 20) u36 36),Z6663,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3564,Z7482,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z146,Z3813,Z7587,Z146⟩,⟨Z1141,(R (R Z4964 u76 76) u124 124),Z1141,Z1141⟩,⟨Z2142,Z6152,Z2142,Z2142⟩,⟨(R u113 Z2946 113),(R (R Z6951 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4098 u76 76),Z7766,(R Z401 u104 104)⟩,⟨Z1389,(R Z5341 u22 22),Z1389,Z1389⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z6328,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3195,Z7123,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z631 15),(R Z4464 u124 124),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5636 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),Z6496,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3327,(R Z7254 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z767 15),Z4708,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1901 102),(R Z5863 u112 112),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2738 113),Z6713,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3618,(R (R (R Z7505 u24 24) u88 88) u104 104),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R (R Z7510 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4720 u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1923,Z5890,Z1923,Z1923⟩,⟨Z2750,(R Z6731 u82 82),Z2750,Z2750⟩⟩,⟨⟨(R u84 Z173 84),Z3829,Z7607,(R u84 Z173 84)⟩,⟨Z1167,(R (R Z4989 u76 76) u124 124),Z1167,Z1167⟩,⟨Z2147,Z6167,Z2147,Z2147⟩,⟨(R u113 Z2956 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z406,(R (R Z4116 u76 76) u124 124),Z7811,Z406⟩,⟨(R u26 Z1395 26),(R (R (R Z5353 u22 22) u36 36) u100 100),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2301,(R (R Z6350 u24 24) u88 88),Z2301,Z2301⟩,⟨Z3200,Z7136,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4476 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5669 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2538 113),Z6530,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3372,(R Z7264 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3680,(R (R Z7528 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u84 Z949 84),(R Z4788 u22 22),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2002,(R Z6004 u104 104),Z2002,Z2002⟩,⟨(R u102 Z2793 102),(R (R Z6793 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z244,Z3874,Z7651,Z244⟩,⟨(R Z1285 u90 90),(R (R Z5040 u76 76) u124 124),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2176,(R Z6199 u82 82),Z2176,Z2176⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z7040 u82 82),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨Z459,Z4168,Z459,Z459⟩,⟨Z1468,(R (R (R Z5375 u22 22) u36 36) u100 100),Z1468,Z1468⟩,⟨Z2352,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2352,Z2352⟩,⟨(R u63 Z3233 63),(R Z7197 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z697,Z4522,Z697,Z697⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5766 u36 36) u100 100) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2572 113),Z6580,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3451,(R (R Z7289 u82 82) u110 110),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u1 Z45 1)⟩,⟨Z1037,(R (R Z4861 u36 36) u100 100),Z1037,Z1037⟩,⟨Z2083,Z6068,Z2083,Z2083⟩,⟨(R u127 Z2847 127),Z6842,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 Z288 102),Z3978,Z7691,(R u102 Z288 102)⟩,⟨(R u26 Z1302 26),(R Z5085 u22 22),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2214,(R Z6228 u82 82),Z2214,Z2214⟩,⟨Z3085,(R (R Z7083 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z4276 u22 22) u36 36) u100 100),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1500,(R (R Z5406 u22 22) u124 124),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6398 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3260 127),(R Z7217 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4582 u36 36) u100 100) u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1757 102),(R (R Z5782 u36 36) u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2634 113),Z6628,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3498,(R (R Z7399 u24 24) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3767,(R (R Z7566 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z1110,(R (R Z4937 u22 22) u76 76),Z1110,Z1110⟩,⟨Z2130,(R (R Z6116 u24 24) u88 88),Z2130,Z2130⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6905 u82 82),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4060 u22 22) u76 76),(R Z7729 u110 110),(R u79 Z344 79)⟩,⟨Z1364,Z5173,Z1364,Z1364⟩,⟨Z2249,Z6292,Z2249,Z2249⟩,⟨(R u127 Z3154 127),(R Z7100 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z580,(R (R Z4332 u36 36) u100 100),Z580,Z580⟩,⟨Z1536,(R (R Z5467 u36 36) u100 100),Z1536,Z1536⟩,⟨(R u49 Z2517 49),Z6448,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3294 127),(R Z7237 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4660 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1815 u100 100),(R Z5839 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2700,(R Z6675 u110 110),Z2700,Z2700⟩,⟨Z3579,(R (R (R Z7494 u24 24) u88 88) u104 104),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,(R (R (R Z7515 u24 24) u88 88) u104 104),(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4730 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1969 102),Z5943,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6738,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3843,Z7618,(R u1 Z200 1)⟩,⟨(R Z1176 u88 88),(R (R Z5008 u76 76) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2151,(R Z6176 u82 82),Z2151,Z2151⟩,⟨(R u26 Z2972 26),(R Z6975 u104 104),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4128 u22 22),(R (R Z7829 u104 104) u110 110),(R u1 Z424 1)⟩,⟨Z1401,(R (R Z5359 u22 22) u112 112),Z1401,Z1401⟩,⟨Z2315,(R (R Z6359 u24 24) u88 88),Z2315,Z2315⟩,⟨Z3210,(R (R Z7154 u104 104) u110 110),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z658 79),Z4488,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1629,(R (R (R Z5713 u36 36) u100 100) u112 112),Z1629,Z1629⟩,⟨(R u49 Z2543 49),(R Z6544 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3392,(R (R Z7272 u82 82) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,(R (R Z7534 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u84 Z953 84),(R Z4794 u22 22),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R Z2024 u104 104),(R Z6016 u110 110),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u102 Z2798 102),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3880,Z7666,(R (R Z271 u22 22) u38 38)⟩,⟨(R u26 Z1290 26),(R (R Z5049 u76 76) u124 124),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R Z2183 u110 110),(R Z6204 u82 82),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u63 Z3024 63),(R Z7044 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4176 u112 112),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1479,(R (R (R Z5379 u22 22) u36 36) u100 100),Z1479,Z1479⟩,⟨Z2360,(R (R Z6382 u24 24) u88 88),Z2360,Z2360⟩,⟨(R u127 Z3248 127),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z708,(R Z4548 u124 124),Z708,Z708⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5770 u36 36) u100 100) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2595 49),Z6594,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3458,(R (R Z7308 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3746,(R (R Z7554 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z1052,(R (R (R Z4866 u36 36) u100 100) u124 124),Z1052,Z1052⟩,⟨Z2105,Z6083,Z2105,Z2105⟩,⟨Z2855,(R Z6864 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u102 Z293 102),Z4006,(R Z7698 u104 104),(R u102 Z293 102)⟩,⟨(R u26 Z1306 26),Z5137,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2224,Z6244,Z2224,Z2224⟩,⟨Z3093,(R (R Z7087 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z524 15),(R Z4290 u22 22),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u26 Z1506 26),(R Z5411 u22 22),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2465,Z6404,Z2465,Z2465⟩,⟨Z3264,(R (R Z7223 u82 82) u110 110),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4587 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1783,(R (R (R Z5786 u36 36) u100 100) u124 124),Z1783,Z1783⟩,⟨Z2647,(R (R Z6638 u104 104) u110 110),Z2647,Z2647⟩,⟨Z3517,(R (R Z7406 u24 24) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,Z7573,(R u65 Z126 65)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z4946 u22 22) u76 76),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2135,Z6130,Z2135,Z2135⟩,⟨(R u49 Z2917 49),(R Z6915 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z366,(R Z4076 u76 76),(R Z7753 u104 104),Z366⟩,⟨Z1371,Z5177,Z1371,Z1371⟩,⟨Z2258,Z6307,Z2258,Z2258⟩,⟨(R u127 Z3165 127),Z7106,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z588,(R (R Z4432 u36 36) u100 100),Z588,Z588⟩,⟨Z1546,Z5601,Z1546,Z1546⟩,⟨(R u113 Z2526 113),Z6460,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3318,(R (R Z7244 u82 82) u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z760 15),Z4676,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1886,(R Z5845 u124 124),Z1886,Z1886⟩,⟨(R u49 Z2707 49),Z6684,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3595,(R (R Z7498 u24 24) u88 88),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,(R (R Z7519 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R Z5964 u82 82),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨Z2781,(R Z6749 u82 82),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z213 1),Z3858,Z7626,(R u1 Z213 1)⟩,⟨Z1235,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1235,Z1235⟩,⟨Z2155,(R Z6182 u82 82),Z2155,Z2155⟩,⟨(R u26 Z2983 26),(R Z6985 u104 104),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u65 Z440 65),Z4144,Z7842,(R u65 Z440 65)⟩,⟨(R u26 Z1410 26),(R Z5365 u22 22),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2339,(R (R Z6366 u24 24) u88 88),Z2339,Z2339⟩,⟨Z3218,Z7162,Z3218,Z3218⟩⟩,⟨⟨Z671,(R Z4500 u112 112),Z671,Z671⟩,⟨Z1645,(R Z5736 u124 124),Z1645,Z1645⟩,⟨(R u49 Z2547 49),(R Z6556 u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3399,(R Z7278 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3701,(R (R (R Z7539 u24 24) u88 88) u104 104),(R u1 Z37 1)⟩,⟨(R u84 Z1005 84),(R Z4798 u22 22),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2029,Z6031,Z2029,Z2029⟩,⟨(R u63 Z2814 63),(R (R Z6804 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z276,Z3886,(R Z7671 u104 104),Z276⟩,⟨(R u26 Z1294 26),(R (R Z5053 u76 76) u112 112),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2187 u110 110),(R Z6215 u82 82),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u127 Z3056 127),(R Z7048 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z481,Z4186,Z481,Z481⟩,⟨Z1490,(R Z5394 u22 22),Z1490,Z1490⟩,⟨(R Z2369 u38 38),(R (R (R Z6387 u24 24) u88 88) u110 110),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3252 127),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z718,(R (R Z4564 u36 36) u100 100),Z718,Z718⟩,⟨Z1712,(R (R Z5774 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u49 Z2608 49),(R Z6602 u104 104),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3465,(R (R Z7315 u24 24) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3758,(R (R Z7558 u24 24) u88 88),Z88⟩,⟨Z1059,(R Z4900 u112 112),Z1059,Z1059⟩,⟨Z2112,Z6100,Z2112,Z2112⟩,⟨Z2871,(R Z6880 u110 110),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z320 15),Z4022,(R (R Z7714 u104 104) u110 110),(R u15 Z320 15)⟩,⟨(R u26 Z1310 26),(R (R Z5150 u36 36) u100 100),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2237,Z6256,Z2237,Z2237⟩,⟨Z3097,(R (R (R Z7091 u24 24) u88 88) u110 110),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4298 u22 22) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1513 26),(R (R Z5415 u22 22) u124 124),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2477,Z6412,Z2477,Z2477⟩,⟨(R u63 Z3268 63),(R Z7227 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4636 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1789 u36 36),Z5818,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2669 u20 20),Z6656,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3536,Z7429,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,Z7583,(R u65 Z130 65)⟩,⟨(R Z1127 u82 82),(R (R Z4951 u22 22) u76 76),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2139,(R Z6142 u104 104),Z2139,Z2139⟩,⟨(R u49 Z2932 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z380,(R Z4090 u76 76),(R Z7759 u110 110),Z380⟩,⟨Z1381,Z5186,Z1381,Z1381⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z6316,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨Z3183,Z7117,Z3183,Z3183⟩⟩,⟨⟨Z618,(R Z4454 u112 112),Z618,Z618⟩,⟨(R Z1551 u90 90),(R (R Z5614 u36 36) u100 100),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2530 113),Z6488,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,(R (R Z7250 u82 82) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z764 15),(R Z4696 u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1896 u38 38),(R Z5852 u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2731 113),(R Z6696 u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3615,(R (R Z7502 u24 24) u88 88),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3665,(R (R (R Z7524 u24 24) u88 88) u104 104),(R u65 Z24 65)⟩,⟨(R Z939 u20 20),Z4761,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1978,Z5980,Z1978,Z1978⟩,⟨(R u102 Z2789 102),(R Z6756 u82 82),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3864,(R Z7639 u110 110),(R u65 Z227 65)⟩,⟨Z1277,(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),Z1277,Z1277⟩,⟨Z2166,(R Z6190 u82 82),Z2166,Z2166⟩,⟨Z3008,(R Z7027 u110 110),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z449 65),Z4158,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1447,(R Z5370 u22 22),Z1447,Z1447⟩,⟨(R Z2345 u110 110),(R (R Z6371 u24 24) u88 88),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3226 u110 110),(R (R (R Z7174 u24 24) u82 82) u88 88),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z691,Z4510,Z691,Z691⟩,⟨Z1655,(R (R Z5762 u36 36) u100 100),Z1655,Z1655⟩,⟨(R u49 Z2551 49),Z6570,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3433,(R (R Z7283 u82 82) u110 110),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u1 Z41 1)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u88 88),(R (R Z4849 u36 36) u100 100),(R (R u84 (R Z1018 u82 82) 84) u88 88),(R (R u84 (R Z1018 u82 82) 84) u88 88)⟩,⟨Z2050,Z6044,Z2050,Z2050⟩,⟨(R u127 Z2837 127),(R Z6811 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z284,Z3931,Z7680,Z284⟩,⟨(R u26 Z1298 26),(R Z5080 u22 22),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2197,(R (R Z6220 u82 82) u110 110),Z2197,Z2197⟩,⟨(R u127 Z3063 127),(R Z7052 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4266 u22 22),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1495,(R (R Z5401 u22 22) u124 124),Z1495,Z1495⟩,⟨Z2401,(R (R Z6391 u24 24) u88 88),Z2401,Z2401⟩,⟨(R u127 Z3256 127),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z722 u110 110),(R (R (R Z4574 u36 36) u100 100) u112 112),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R Z1736 u36 36),(R (R Z5778 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2623 113),(R Z6616 u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3491,(R Z7336 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,(R (R (R Z7562 u24 24) u88 88) u110 110),(R u1 Z92 1)⟩,⟨Z1071,(R Z4916 u76 76),Z1071,Z1071⟩,⟨Z2119,Z6108,Z2119,Z2119⟩,⟨Z2896,Z6889,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z335 79),(R Z4044 u124 124),Z7722,(R u79 Z335 79)⟩,⟨Z1355,(R (R Z5154 u36 36) u100 100),Z1355,Z1355⟩,⟨Z2242,Z6272,Z2242,Z2242⟩,⟨(R u63 Z3140 63),Z7095,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z567,(R (R Z4306 u22 22) u124 124),Z567,Z567⟩,⟨Z1529,(R (R Z5433 u36 36) u100 100),Z1529,Z1529⟩,⟨(R u49 Z2510 49),Z6432,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3272 63),(R Z7232 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4648,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1811,(R Z5826 u124 124),Z1811,Z1811⟩,⟨(R (R Z2673 u20 20) u36 36),Z6667,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3572,(R (R Z7489 u24 24) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3816,(R Z7590 u104 104),(R Z162 u20 20)⟩,⟨Z1142,(R Z4980 u76 76),Z1142,Z1142⟩,⟨Z2143,(R Z6155 u110 110),Z2143,Z2143⟩,⟨(R u113 Z2947 113),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4100 u76 76),Z7767,(R (R Z402 u88 88) u104 104)⟩,⟨Z1390,(R (R (R Z5342 u22 22) u36 36) u100 100),Z1390,Z1390⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R Z6336 u110 110),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124)⟩,⟨Z3196,Z7125,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z634 15),Z4466,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5648 u112 112) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),Z6500,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3351,(R Z7255 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z768 15),(R Z4712 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1905 102),(R (R Z5864 u112 112) u124 124),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2739 113),(R Z6714 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3619,(R (R Z7506 u24 24) u88 88),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3637,(R (R Z7511 u24 24) u88 88),(R u1 Z8 1)⟩,⟨Z811,(R Z4724 u124 124),Z811,Z811⟩,⟨(R u102 Z1956 102),Z5902,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2753,(R (R Z6734 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u84 Z179 84),Z3830,(R Z7613 u104 104),(R u84 Z179 84)⟩,⟨Z1168,(R (R (R Z4992 u36 36) u76 76) u100 100),Z1168,Z1168⟩,⟨Z2148,Z6168,Z2148,Z2148⟩,⟨(R u113 Z2958 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4118 u76 76),(R (R Z7823 u104 104) u110 110),(R u1 Z411 1)⟩,⟨(R u26 Z1397 26),(R Z5355 u22 22),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2302,(R (R Z6352 u24 24) u88 88),Z2302,Z2302⟩,⟨Z3201,Z7144,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z648 79),Z4482,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5670 u36 36) u100 100) u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2540 113),Z6536,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3375,(R (R Z7265 u82 82) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3684,(R (R Z7529 u24 24) u88 88),(R u65 Z29 65)⟩,⟨(R u84 Z950 84),(R (R (R Z4789 u22 22) u36 36) u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2015,Z6008,Z2015,Z2015⟩,⟨Z2794,(R (R Z6794 u24 24) u88 88),Z2794,Z2794⟩⟩,⟨⟨Z247,Z3875,(R Z7653 u104 104),Z247⟩,⟨(R Z1286 u90 90),(R Z5041 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2177,(R Z6200 u82 82),Z2177,Z2177⟩,⟨(R Z3016 u90 90),(R Z7041 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u26 Z465 26),Z4170,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1470,(R (R (R Z5376 u22 22) u36 36) u100 100),Z1470,Z1470⟩,⟨Z2354,(R (R (R Z6376 u24 24) u88 88) u104 104),Z2354,Z2354⟩,⟨(R u63 Z3237 63),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z702,Z4534,Z702,Z702⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5767 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2573 113),Z6584,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3452,(R Z7290 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,(R (R (R Z7551 u24 24) u88 88) u104 104),(R u65 Z62 65)⟩,⟨(R Z1046 u22 22),(R (R Z4863 u36 36) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2095,(R Z6076 u104 104),Z2095,Z2095⟩,⟨(R u127 Z2849 127),Z6843,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 Z289 102),(R Z3986 u22 22),Z7692,(R u102 Z289 102)⟩,⟨(R u26 Z1303 26),(R Z5087 u22 22),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2217,(R Z6230 u82 82),Z2217,Z2217⟩,⟨Z3086,(R (R Z7084 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨Z512,(R Z4282 u22 22),Z512,Z512⟩,⟨(R u26 Z1501 26),(R (R Z5408 u22 22) u112 112),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6399 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),(R Z7218 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4584 u36 36) u100 100) u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1762 u100 100),(R (R (R Z5783 u36 36) u100 100) u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2635 113),(R Z6630 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3500,(R (R Z7400 u24 24) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3769,Z7567,(R u65 Z116 65)⟩,⟨Z1111,(R (R Z4939 u22 22) u76 76),Z1111,Z1111⟩,⟨Z2131,Z6118,Z2131,Z2131⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z6910 u82 82) u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4064 u76 76),Z7743,(R u79 Z346 79)⟩,⟨Z1366,(R Z5174 u112 112),Z1366,Z1366⟩,⟨Z2252,(R (R Z6294 u24 24) u88 88),Z2252,Z2252⟩,⟨(R u127 Z3162 127),Z7101,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z581,(R Z4364 u124 124),Z581,Z581⟩,⟨Z1540,(R (R (R Z5469 u36 36) u100 100) u112 112),Z1540,Z1540⟩,⟨(R u49 Z2518 49),Z6450,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3299 127),(R Z7238 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4665 u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1817,(R Z5841 u124 124),Z1817,Z1817⟩,⟨(R u49 Z2701 49),(R Z6676 u110 110),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3589,(R (R Z7495 u24 24) u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R (R Z7516 u24 24) u88 88),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4732 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z5958,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6741 u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z201 1),Z3847,Z7621,(R u1 Z201 1)⟩,⟨(R Z1177 u88 88),(R (R Z5010 u76 76) u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2152,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2152,Z2152⟩,⟨Z2977,Z6977,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z426 1),Z4138,(R Z7833 u110 110),(R u1 Z426 1)⟩,⟨Z1404,(R Z5360 u22 22),Z1404,Z1404⟩,⟨Z2318,(R (R Z6362 u24 24) u88 88),Z2318,Z2318⟩,⟨Z3212,(R Z7157 u104 104),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z659 79),Z4492,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1630 u24 24),(R (R Z5714 u36 36) u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2544 49),Z6548,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3393,(R (R Z7273 u82 82) u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3690,(R (R (R Z7535 u24 24) u88 88) u110 110),(R u65 Z34 65)⟩,⟨Z960,(R (R Z4795 u22 22) u112 112),Z960,Z960⟩,⟨(R Z2025 u104 104),Z6023,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u102 Z2799 102),(R (R Z6801 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3881,(R Z7667 u104 104),(R (R Z272 u22 22) u38 38)⟩,⟨(R u26 Z1291 26),(R Z5050 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2184 u110 110),(R Z6210 u82 82),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u63 Z3025 63),(R Z7045 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u26 Z475 26),Z4180,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1480,(R (R (R (R Z5380 u22 22) u36 36) u100 100) u124 124),Z1480,Z1480⟩,⟨Z2361,(R (R Z6383 u24 24) u88 88),Z2361,Z2361⟩,⟨(R u127 Z3249 127),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z709,Z4550,Z709,Z709⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5771 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2596 49),Z6595,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3460,(R (R Z7309 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3747,(R (R Z7555 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z1053,(R (R Z4867 u36 36) u100 100),Z1053,Z1053⟩,⟨Z2107,Z6084,Z2107,Z2107⟩,⟨Z2859,Z6869,Z2859,Z2859⟩⟩,⟨⟨Z294,(R (R Z4010 u36 36) u100 100),Z7707,Z294⟩,⟨(R u26 Z1307 26),(R (R Z5138 u36 36) u100 100),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2225,Z6246,Z2225,Z2225⟩,⟨Z3094,(R (R (R Z7088 u24 24) u88 88) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z531 15),(R Z4292 u22 22),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1507 26),(R (R Z5412 u22 22) u112 112),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2466,Z6406,Z2466,Z2466⟩,⟨(R u63 Z3265 63),(R Z7224 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4588 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1786 u36 36),(R (R Z5787 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2652,(R (R Z6640 u104 104) u110 110),Z2652,Z2652⟩,⟨Z3521,(R (R (R Z7407 u24 24) u88 88) u110 110),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,Z7577,(R u65 Z127 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z4947 u22 22) u76 76),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2136,Z6132,Z2136,Z2136⟩,⟨(R u49 Z2920 49),(R Z6916 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z368,(R Z4080 u76 76),Z7754,Z368⟩,⟨Z1375,Z5178,Z1375,Z1375⟩,⟨Z2261,Z6308,Z2261,Z2261⟩,⟨(R u127 Z3166 127),Z7107,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z589,Z4438,Z589,Z589⟩,⟨(R Z1547 u90 90),(R Z5606 u124 124),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2527 113),(R Z6468 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3320,(R Z7245 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z761 15),(R Z4680 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1892 u38 38),Z5846,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2717 49),Z6688,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3596,(R (R Z7499 u24 24) u88 88),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R (R Z7520 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4747 u76 76) u112 112),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5968,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u102 Z2782 102),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3860,(R Z7629 u110 110),(R u65 Z221 65)⟩,⟨(R u26 Z1236 26),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2156,(R Z6184 u82 82),Z2156,Z2156⟩,⟨(R u26 Z2984 26),Z6987,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z441 65),Z4146,(R Z7845 u110 110),(R u65 Z441 65)⟩,⟨Z1413,(R Z5366 u22 22),Z1413,Z1413⟩,⟨(R Z2342 u110 110),(R (R Z6367 u24 24) u88 88),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3221,(R Z7163 u110 110),Z3221,Z3221⟩⟩,⟨⟨Z688,Z4502,Z688,Z688⟩,⟨Z1648,(R Z5747 u112 112),Z1648,Z1648⟩,⟨(R u49 Z2548 49),Z6559,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3412,(R (R Z7279 u82 82) u110 110),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3703,(R (R Z7541 u24 24) u88 88),(R u1 Z38 1)⟩,⟨(R u84 Z1006 84),Z4827,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2038,(R Z6034 u82 82),Z2038,Z2038⟩,⟨(R u63 Z2815 63),(R (R Z6805 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z277 102),Z3903,(R Z7672 u104 104),(R u102 Z277 102)⟩,⟨(R u26 Z1295 26),(R (R Z5054 u76 76) u124 124),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R Z2188 u110 110),(R Z6216 u82 82),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u127 Z3057 127),(R (R Z7049 u82 82) u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z492,Z4188,Z492,Z492⟩,⟨Z1491,(R Z5398 u22 22),Z1491,Z1491⟩,⟨(R Z2370 u38 38),(R (R (R Z6388 u24 24) u88 88) u110 110),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3253 127),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z4566 u36 36) u100 100),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z5775 u36 36) u100 100) u112 112),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2610 49),(R Z6604 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,(R (R (R Z7316 u24 24) u88 88) u110 110),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R (R Z7559 u24 24) u88 88),(R u1 Z89 1)⟩,⟨Z1063,(R (R Z4905 u22 22) u76 76),Z1063,Z1063⟩,⟨Z2113,(R Z6102 u82 82),Z2113,Z2113⟩,⟨(R Z2883 u24 24),Z6883,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z328 79),Z4026,(R Z7715 u104 104),(R u79 Z328 79)⟩,⟨(R u26 Z1311 26),(R (R Z5151 u36 36) u100 100),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2238,Z6260,Z2238,Z2238⟩,⟨Z3124,(R (R Z7092 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4300 u22 22) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1516,(R Z5416 u22 22),Z1516,Z1516⟩,⟨Z2478,Z6416,Z2478,Z2478⟩,⟨(R u63 Z3269 63),(R Z7228 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4640,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1808,(R Z5819 u112 112),Z1808,Z1808⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6659 u110 110),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3543,Z7439,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z139,Z3810,(R Z7584 u110 110),Z139⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z4953 u76 76),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2140,(R Z6144 u104 104),Z2140,Z2140⟩,⟨(R u113 Z2940 113),(R (R Z6948 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z390,(R Z4092 u76 76),Z7762,Z390⟩,⟨Z1382,(R Z5189 u112 112),Z1382,Z1382⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z6320,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3189,Z7118,Z3189,Z3189⟩⟩,⟨⟨(R u15 Z621 15),(R Z4456 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1552 u90 90),(R (R (R Z5615 u36 36) u100 100) u124 124),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2531 113),Z6490,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,(R Z7251 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z765 15),(R Z4704 u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1899 102),(R Z5853 u112 112),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2732 113),(R Z6700 u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3616,(R (R Z7503 u24 24) u88 88),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3666,(R (R Z7525 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),Z4763,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1989,Z5990,Z1989,Z1989⟩,⟨Z2790,(R (R Z6760 u82 82) u110 110),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z232 65),Z3866,Z7642,(R u65 Z232 65)⟩,⟨Z1280,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1280,Z1280⟩,⟨Z2170,(R Z6192 u82 82),Z2170,Z2170⟩,⟨(R Z3012 u124 124),Z7034,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u65 Z450 65),Z4160,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1452,(R (R Z5371 u22 22) u124 124),Z1452,Z1452⟩,⟨Z2347,(R (R Z6372 u24 24) u88 88),Z2347,Z2347⟩,⟨(R Z3227 u110 110),(R Z7175 u82 82),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z692,Z4512,Z692,Z692⟩,⟨(R Z1656 u88 88),(R (R Z5763 u36 36) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2568 113),Z6572,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3434,(R Z7285 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3724,(R (R (R Z7547 u24 24) u88 88) u104 104),(R u1 Z42 1)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u88 88),(R Z4855 u112 112),(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R u84 (R Z1019 u82 82) 84) u88 88)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z6046 u24 24) u88 88),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z2840 127),Z6816,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z285,(R Z3966 u124 124),Z7681,Z285⟩,⟨(R u26 Z1299 26),(R Z5081 u22 22),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2198,(R Z6223 u82 82),Z2198,Z2198⟩,⟨(R Z3068 u124 124),(R (R Z7054 u24 24) u88 88),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4268 u22 22),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1496,(R Z5402 u22 22),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6392 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3257 127),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z723 u110 110),(R (R (R Z4576 u36 36) u100 100) u112 112),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R Z1737 u38 38),(R (R (R Z5779 u36 36) u100 100) u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2624 113),Z6619,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3493,Z7352,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3763,(R (R (R Z7563 u24 24) u88 88) u110 110),(R u1 Z102 1)⟩,⟨Z1072,(R (R Z4917 u76 76) u112 112),Z1072,Z1072⟩,⟨Z2121,Z6111,Z2121,Z2121⟩,⟨(R Z2906 u104 104),(R Z6894 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z340 79),Z4046,(R Z7723 u110 110),(R u79 Z340 79)⟩,⟨Z1356,(R (R (R Z5155 u36 36) u100 100) u124 124),Z1356,Z1356⟩,⟨Z2245,Z6276,Z2245,Z2245⟩,⟨(R u127 Z3151 127),Z7096,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z569,(R (R Z4308 u22 22) u124 124),Z569,Z569⟩,⟨Z1530,(R Z5441 u124 124),Z1530,Z1530⟩,⟨(R u49 Z2514 49),(R Z6434 u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3273 63),(R Z7233 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4652,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1812 u100 100),(R (R Z5833 u112 112) u124 124),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u84 Z2680 84),Z6668,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3574,(R (R Z7490 u24 24) u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3817,Z7592,(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1150 u24 24),(R (R (R Z4981 u36 36) u76 76) u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2144,(R Z6156 u110 110),Z2144,Z2144⟩,⟨(R u113 Z2952 113),(R (R Z6953 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4104 u76 76),Z7768,(R (R Z403 u88 88) u104 104)⟩,⟨Z1392,(R (R Z5350 u22 22) u124 124),Z1392,Z1392⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),Z6343,(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124)⟩,⟨Z3197,Z7127,Z3197,Z3197⟩⟩,⟨⟨Z643,Z4468,Z643,Z643⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5650 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),Z6504,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3352,(R Z7256 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4714 u112 112) u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1906 102),(R Z5865 u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2743 113),(R (R Z6717 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3620,(R (R Z7507 u24 24) u88 88),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33403 ok33403)
