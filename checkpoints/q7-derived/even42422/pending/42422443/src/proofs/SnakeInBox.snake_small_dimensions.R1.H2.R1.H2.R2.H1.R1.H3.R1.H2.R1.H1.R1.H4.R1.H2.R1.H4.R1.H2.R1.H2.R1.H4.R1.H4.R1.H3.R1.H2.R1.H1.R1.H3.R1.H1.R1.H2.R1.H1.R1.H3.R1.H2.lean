import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s36173 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 57349) (lf 57349)) (node (lf 1035923583082487942) (lf 95668786282536) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 16040730827) (lf 936823494652559368) (lf 16040730827) (lf 16040730827)) (node (lf 1958119) (lf 846770195682263082) (lf 1958119) (lf 1958119))) (node (node (lf 15944059559947) (lf 3506553) (lf 15944059559947) (lf 15944059559947)) (node (lf 131403384938639) (lf 589876) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470319253) (lf 891787500258377736) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121147447) (lf 1099005860212703280) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801187861) (lf 8855193839290336739344) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 138554572243056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369885) (lf 101162317971468) (lf 8389369885) (lf 8389369885)) (node (lf 114852565098911132447113276) (lf 7674737350748855124028) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 121506840682645) (lf 123151745187864) (lf 121506840682645) (lf 121506840682645)) (node (lf 581699) (lf 91265841004582) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 9002839851673342902292) (lf 7986798631) (lf 7986798631)) (lf 3244301))) (node (node (node (lf 4630585349) (lf 3391829) (lf 4630585349) (lf 4630585349)) (node (lf 12416524455) (lf 1134999473396187176) (lf 12416524455) (lf 12416524455)) (node (lf 6510223377) (lf 9002677715489687502856) (lf 6510223377) (lf 6510223377)) (node (lf 141303419314385) (lf 846774590507466800) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1187983) (lf 774698305241579536) (lf 1187983) (lf 1187983)) (node (lf 11215841098488869093392) (lf 1080983764853276724) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804116066455) (lf 891794094777597964) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077753) (lf 990889780730953778) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838921751) (lf 954842291477315600) (lf 5838921751) (lf 5838921751)) (node (lf 136351858475176) (lf 9298167936022699835476) (lf 136351858475176) (lf 136351858475176)) (node (lf 1135030266232471708) (lf 936857579513495564) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1056887) (lf 990900775847247940) (lf 1056887) (lf 1056887))) (node (node (lf 1319067) (lf 131948912115736) (lf 1319067) (lf 1319067)) (node (lf 14430036103) (lf 105015306387506) (lf 14430036103) (lf 14430036103)) (node (lf 62129453998121) (lf 891794097328144404) (lf 62129453998121) (lf 62129453998121)) (lf 3490073))) (node (node (node (lf 13355835527) (lf 3514795) (lf 13355835527) (lf 13355835527)) (node (lf 102815948431499) (lf 11543314476) (lf 102815948431499) (lf 102815948431499)) (node (lf 120410953392339) (lf 6789203534629336137736) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880243) (lf 936852081955274800) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907429036952849072140) (lf 589859) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1089973376620322962) (lf 116560715481146) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 104576584825608357357895706) (lf 93461709930508) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712114409) (lf 9002857885863061717048) (lf 16712114409) (lf 16712114409))) (node (node (lf 10330428900450345582600) (lf 954842291477479440) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 138001260044443) (lf 74774039224328) (lf 138001260044443) (lf 138001260044443)) (node (lf 15101206689) (lf 1044956066809085964) (lf 15101206689) (lf 15101206689)) (node (lf 1153058960071049406) (lf 115455969345604) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 6509830161) (lf 954848888547082268) (lf 6509830161) (lf 6509830161)) (node (lf 12101532530700077023240) (lf 114362027737156) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1117020816129425576) (lf 846767993437683750) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3326247))) (node (node (node (lf 756683911430455428) (lf 3441009) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59926403964941) (lf 9298276000423524368428) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132995624981) (lf 7674692286165279014920) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905641320661) (lf 1044943972181000240) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10403094675) (lf 79168327057424) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796967) (lf 119860995244116) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555816989) (lf 127550328537100) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315739) (lf 936849884811231288) (lf 16846315739) (lf 16846315739))) (node (node (lf 1286173) (lf 954848888546885656) (lf 1286173) (lf 1286173)) (node (lf 103916399599773) (lf 111063492804620) (lf 103916399599773) (lf 103916399599773)) (node (lf 1089999768121016514) (lf 1044916484390125588) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3187075) (lf 936859780415881290) (lf 3187075) (lf 3187075))) (node (node (lf 15302230148) (lf 1008892084880998428) (lf 15302230148) (lf 15302230148)) (node (lf 7315628107) (lf 115455969452114) (lf 7315628107) (lf 7315628107)) (node (lf 7584194661) (lf 8117459196424061763622) (lf 7584194661) (lf 7584194661)) (lf 3424565)))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 1138821) (lf 1138821)) (node (lf 31339370061863) (lf 954855485616848936) (lf 31339370061863) (lf 31339370061863)) (node (lf 16040681671) (lf 1098953083653816328) (lf 16040681671) (lf 16040681671)) (node (lf 62129722695761) (lf 990885382684442666) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 24740957921293) (lf 3375485) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176664227982) (lf 15033172020) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134705007206549) (lf 8560226073697495678984) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130791) (lf 8117396152626348228658) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670533) (lf 94567664025616) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524279136309) (lf 1008922871206674504) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103053766869) (lf 936852081955274764) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067049149) (lf 909830486070214716) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 990879889489084564) (lf 1080963973643681816) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1663171) (lf 860288695306485802) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 846758101054357524) (lf 15638257863) (lf 15638257863)) (lf 3440913))) (node (node (node (lf 10000343173) (lf 3359063) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160359) (lf 8855401018067335692328) (lf 128105521160359) (lf 128105521160359)) (node (lf 62127843385361) (lf 765686708007419912) (lf 62127843385361) (lf 62127843385361)) (node (lf 1153054011731804368) (lf 990889780730806320) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1171591) (lf 13087506460) (lf 1171591) (lf 1171591)) (node (lf 32439284441139) (lf 12214403126) (lf 32439284441139) (lf 32439284441139)) (node (lf 16711950551) (lf 990873288056143884) (lf 16711950551) (lf 16711950551)) (node (lf 13872496543863466164280) (lf 8560181060790966075442) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14429642887) (lf 8264961079325340647440) (lf 14429642887) (lf 14429642887)) (node (lf 67624059232307) (lf 9298167937122211463254) (lf 67624059232307) (lf 67624059232307)) (node (lf 1843297) (lf 1098987168514752524) (lf 1843297) (lf 1843297)) (node (lf 974959) (lf 936859778536783940) (lf 974959) (lf 974959))) (node (node (lf 1269911) (lf 756690502795198492) (lf 1269911) (lf 1269911)) (node (lf 44535120453701) (lf 97863783407666) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807751488355205487591464) (lf 936830093601931284) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3440925))) (node (node (node (lf 7305658333200028598407) (lf 3260771) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129205167022219) (lf 123156845821996) (lf 129205167022219) (lf 129205167022219)) (node (lf 120410819158163) (lf 7674647250169005228040) (lf 120410819158163) (lf 120410819158163)) (node (lf 9224480056519836713138) (lf 1098981670956531760) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114909770817673) (lf 14631329882) (lf 114909770817673) (lf 114909770817673)) (node (lf 33538661834773) (lf 136351925076026) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733373595) (lf 936842186350477324) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956185273) (lf 945857082321043512) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6107144219) (lf 8265105194513416765456) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150619963546) (lf 105014769303564) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876611) (lf 134148204101644) (lf 876611) (lf 876611)) (node (lf 8658067553) (lf 1098999263142838340) (lf 8658067553) (lf 8658067553))) (node (node (lf 123156108116112) (lf 1134992876326256668) (lf 123156108116112) (lf 123156108116112)) (node (lf 6107521035) (lf 127556167467076) (lf 6107521035) (lf 6107521035)) (node (lf 7315742795) (lf 801731997700866086) (lf 7315742795) (lf 7315742795)) (lf 3195179))) (node (node (node (lf 92368641532038) (lf 3539313) (lf 92368641532038) (lf 92368641532038)) (node (lf 59927477723149) (lf 11677532206) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327672045637) (lf 9002857859474782650376) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641205973) (lf 990902974870536240) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14161207443) (lf 1008885487810838544) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 138552693194836) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369947) (lf 97861098684428) (lf 8389369947) (lf 8389369947)) (node (lf 16846119099) (lf 9003002001051137835064) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569877) (lf 92362466721816) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916332482716) (lf 120959097602060) (lf 103916332482716) (lf 103916332482716)) (node (lf 7047258181) (lf 6936777493816350752788) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 945870278205522000) (lf 3285391) (lf 3285391))) (node (node (lf 88859811084653856798556166) (lf 8265096193911231774748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315529797) (lf 127550597431391) (lf 7315529797) (lf 7315529797)) (node (lf 8389500973) (lf 1044926380263669798) (lf 8389500973) (lf 8389500973)) (lf 3506487)))) (node (node (node (node (lf 1204359) (lf 3539273) (lf 1204359) (lf 1204359)) (node (lf 57728185999399) (lf 116559507521576) (lf 57728185999399) (lf 57728185999399)) (node (lf 130855844003982) (lf 6936642379230459625480) (lf 130855844003982) (lf 130855844003982)) (node (lf 70926084153393) (lf 8117459198623085019178) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 3020136461) (lf 3473789) (lf 3020136461) (lf 3020136461)) (node (lf 62125695688749) (lf 116553870278708) (lf 62125695688749) (lf 62125695688749)) (node (lf 12618104422856248573974) (lf 8560280116893024223240) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577880247) (lf 846774591044419634) (lf 16577880247) (lf 16577880247))) (node (node (lf 954848892909928580) (lf 9150359758868735950864) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339638497305) (lf 981902372551442504) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709890928797) (lf 108856349327372) (lf 123709890928797) (lf 123709890928797)) (node (lf 139104664395965) (lf 9002956967253887303740) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 990895282853224596) (lf 14362001432) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 97926681115941660810297348) (lf 105014769844266) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781959) (lf 936830091722784788) (lf 16577781959) (lf 16577781959)) (lf 3178773))) (node (node (node (lf 2617319431) (lf 3391835) (lf 2617319431) (lf 2617319431)) (node (lf 15637749897) (lf 95669054717996) (lf 15637749897) (lf 15637749897)) (node (lf 16174948497) (lf 828737101985349640) (lf 16174948497) (lf 16174948497)) (node (lf 7852679219) (lf 101159633616944) (lf 7852679219) (lf 7852679219))) (node (node (lf 26939175854089) (lf 13087637548) (lf 26939175854089) (lf 26939175854089)) (node (lf 102816619585683) (lf 123157516910646) (lf 102816619585683) (lf 102816619585683)) (node (lf 136354475983060) (lf 91262686642188) (lf 136354475983060) (lf 136354475983060)) (node (lf 16712130805) (lf 9002947954557074407474) (lf 16712130805) (lf 16712130805))) (node (node (lf 31337759301653) (lf 9664266256) (lf 31337759301653) (lf 31337759301653)) (node (lf 103916399648939) (lf 860280996443275272) (lf 103916399648939) (lf 103916399648939)) (node (lf 106390194929471084095471648) (lf 111057922768908) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105583) (lf 1098989367538040900) (lf 2105583) (lf 2105583))) (node (node (lf 1564815) (lf 9150341751067296202780) (lf 1564815) (lf 1564815)) (node (lf 44535120453641) (lf 105015709368376) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835915945) (lf 9002956945263654748180) (lf 136904835915945) (lf 136904835915945)) (lf 3359007))) (node (node (node (lf 22541666230281) (lf 3211625) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053944578930204810) (lf 1008900880974020652) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8929206034056162730178) (lf 828737102790721544) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 66528305913909) (lf 115454224400432) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 114359947894926) (lf 16107724912) (lf 114359947894926) (lf 114359947894926)) (node (lf 64325524332597) (lf 14227767368) (lf 64325524332597) (lf 64325524332597)) (node (lf 990912328639266970) (lf 101158828245004) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2056315) (lf 1098979471933341752) (lf 2056315) (lf 2056315))) (node (node (lf 12550643867) (lf 9150666003643397701648) (lf 12550643867) (lf 12550643867)) (node (lf 33539064504349) (lf 97862910623756) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990885) (lf 828743699055116308) (lf 1990885) (lf 1990885)) (node (lf 17249050873) (lf 8560226107782356140102) (lf 17249050873) (lf 17249050873))) (node (node (lf 11611218053) (lf 116558702215196) (lf 11611218053) (lf 11611218053)) (node (lf 129207314768011) (lf 7248535620) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040943819) (lf 846767993974652966) (lf 16040943819) (lf 16040943819)) (lf 3359023))) (node (node (node (lf 5033271307) (lf 3309941) (lf 5033271307) (lf 5033271307)) (node (lf 26941189349415) (lf 123156980039726) (lf 26941189349415) (lf 26941189349415)) (node (lf 12544200348022960848916) (lf 945830694041976840) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1135043461982863572) (lf 114356457701424) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 7748434236364146507923) (lf 85771570872336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 123159932829786) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057749) (lf 1098976173398310924) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329366109) (lf 891816085010546748) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736280084) (lf 94561490010136) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138551150084252) (lf 12818677772) (lf 138551150084252) (lf 138551150084252)) (node (lf 16443580645) (lf 9002812830075578630164) (lf 16443580645) (lf 16443580645)) (node (lf 3383707) (lf 1098992666073202768) (lf 3383707) (lf 3383707))) (node (node (lf 127005338443943) (lf 8265123215508996046876) (lf 127005338443943) (lf 127005338443943)) (node (lf 7315529741) (lf 666607512983797768) (lf 7315529741) (lf 7315529741)) (node (lf 7584210991) (lf 1044928579018031146) (lf 7584210991) (lf 7584210991)) (lf 3440955)))) (node (node (node (node (lf 873778601320824964) (lf 3195219) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 57727649128457) (lf 131952670539816) (lf 57727649128457) (lf 57727649128457)) (node (lf 6510223433) (lf 7748299118475156291592) (lf 6510223433) (lf 6510223433)) (node (lf 111225898279995991998988336) (lf 1044928579286925354) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 3154255887) (lf 3383707) (lf 3154255887) (lf 3154255887)) (node (lf 26941055115281) (lf 1008922871206674484) (lf 26941055115281) (lf 26941055115281)) (node (lf 16577650887) (lf 81367081844748) (lf 16577650887) (lf 16577650887)) (node (lf 9150697582724241866934) (lf 891810587452407858) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1677910023) (lf 8855220860888101011472) (lf 1677910023) (lf 1677910023)) (node (lf 136901614297257) (lf 1135030259721961544) (lf 136901614297257) (lf 136901614297257)) (node (lf 1008927827197329564) (lf 120952453627916) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1153060609606779068) (lf 9003056046445689634876) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 221207) (lf 16643981336) (lf 221207) (lf 221207)) (node (lf 12027736542807803314182) (lf 108864469516336) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 81371108769812) (lf 1908841) (lf 1908841)) (lf 3375385))) (node (node (node (lf 10134560903) (lf 3408225) (lf 10134560903) (lf 10134560903)) (node (lf 90068884532266470469812234) (lf 1080958476085526572) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033618231379) (lf 936823494652854280) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846332147) (lf 1044936275599491120) (lf 16846332147) (lf 16846332147))) (node (node (lf 44533509398537) (lf 1597492) (lf 44533509398537) (lf 44533509398537)) (node (lf 102266796662930) (lf 954863182198407222) (lf 102266796662930) (lf 102266796662930)) (node (lf 1794139) (lf 936839987327189004) (lf 1794139) (lf 1794139)) (node (lf 16712130745) (lf 7305757431078695960632) (lf 16712130745) (lf 16712130745))) (node (node (lf 10330320810210796666888) (lf 123154966773776) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138001394393259) (lf 105012487815176) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101304993) (lf 1044949469739221004) (lf 15101304993) (lf 15101304993)) (node (lf 2056383) (lf 114356457701444) (lf 2056383) (lf 2056383))) (node (node (lf 2214830097) (lf 783712100559470620) (lf 2214830097) (lf 2214830097)) (node (lf 57729259970569) (lf 108864469516356) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803241) (lf 1044916484659019796) (lf 136905372803241) (lf 136905372803241)) (lf 3162407))) (node (node (node (lf 79791760605864921497911300) (lf 3244397) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131661) (lf 8265096202707324796972) (lf 26941055131661) (lf 26941055131661)) (node (lf 8929206034056095482002) (lf 828737105475076104) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434528969722038816768052) (lf 134148203774000) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3422724115) (lf 1008926169741606947) (lf 3422724115) (lf 3422724115)) (node (lf 11363716799950966136882) (lf 16107044936) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1810525) (lf 111055640854540) (lf 1810525) (lf 1810525)) (node (lf 16980599027) (lf 9002902921859335503928) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627467) (lf 783712100156669976) (lf 12550627467) (lf 12550627467)) (node (lf 33538661785629) (lf 12818350092) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892547) (lf 909808493555744788) (lf 1892547) (lf 1892547)) (node (lf 17249018081) (lf 990900776921169990) (lf 17249018081) (lf 17249018081))) (node (node (lf 11544100996) (lf 131951865233436) (lf 11544100996) (lf 11544100996)) (node (lf 5436432397) (lf 108858899685446) (lf 5436432397) (lf 5436432397)) (node (lf 15772246187) (lf 990883183661187110) (lf 15772246187) (lf 15772246187)) (lf 3195187))) (node (node (node (lf 11476885643) (lf 3408249) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 12214255668) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16443416787) (lf 1098953083654275080) (lf 16443416787) (lf 16443416787)) (node (lf 2023543) (lf 1044956066809086000) (lf 2023543) (lf 2023543))) (node (node (lf 15944596496389) (lf 6346436645261274316816) (lf 15944596496389) (lf 15944596496389)) (node (lf 7010591510958326464662) (lf 131956428636256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 909828284765110284) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419804) (lf 990895278289092668) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 103914386186389) (lf 95661001654296) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564859) (lf 81370236354580) (lf 1564859) (lf 1564859)) (node (lf 7986815079) (lf 7748461254658811691028) (lf 7986815079) (lf 7986815079)) (node (lf 3260681) (lf 1098999263142969436) (lf 3260681) (lf 3260681))) (node (node (lf 127005875364007) (lf 774711498374479912) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315628045) (lf 846751500762972168) (lf 7315628045) (lf 7315628045)) (node (lf 1974511) (lf 828755794488393770) (lf 1974511) (lf 1974511)) (lf 3547567))))) (node (node (node (node (node (lf 155655) (lf 3342661) (lf 155655) (lf 155655)) (node (lf 1035927981128999046) (lf 8855220874082240544808) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14027415695) (lf 990866690986311688) (lf 14027415695) (lf 14027415695)) (node (lf 16040911023) (lf 891806189405896746) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140957195) (lf 3539321) (lf 1140957195) (lf 1140957195)) (node (lf 855780147877691534) (lf 14227767348) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443482325) (lf 9002902895471056437256) (lf 16443482325) (lf 16443482325)) (node (lf 7986896951) (lf 134148204101680) (lf 7986896951) (lf 7986896951))) (node (node (lf 83418980840614172431630340) (lf 6420241635954756255760) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515577) (lf 138555109113976) (lf 1515577) (lf 1515577)) (node (lf 123709890978005) (lf 1098979471933243404) (lf 123709890978005) (lf 123709890978005)) (node (lf 114852675792886373586534460) (lf 8560181066288524214332) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121508719763613) (lf 131948911951896) (lf 121508719763613) (lf 121508719763613)) (node (lf 614467) (lf 105014501408806) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 846758098370002964) (lf 6912794663) (lf 6912794663)) (lf 3293453))) (node (node (node (lf 1409392645) (lf 3424597) (lf 1409392645) (lf 1409392645)) (node (lf 11342766217) (lf 8855392010868080934952) (lf 11342766217) (lf 11342766217)) (node (lf 7583965201) (lf 6789149491433807593480) (lf 7583965201) (lf 7583965201)) (node (lf 140753663541480) (lf 97861098684464) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11745222795) (lf 9664225296) (lf 11745222795) (lf 11745222795)) (node (lf 11216124826914795126824) (lf 1135026961187029044) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1108003719927611542) (lf 909808493555515404) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13872528070710259515496) (lf 1044932977064706098) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12282159251) (lf 1008885487811067920) (lf 12282159251) (lf 12282159251)) (node (lf 16644513960) (lf 9150666041026793046100) (lf 16644513960) (lf 16644513960)) (node (lf 794719) (lf 990900775847247884) (lf 794719) (lf 794719)) (node (lf 1056879) (lf 1044943972181000260) (lf 1056879) (lf 1056879))) (node (node (lf 1319063) (lf 1008922871206674456) (lf 1319063) (lf 1319063)) (node (lf 15503777927) (lf 891817741525762098) (lf 15503777927) (lf 15503777927)) (node (lf 66527500509225) (lf 8117477200926966628372) (lf 66527500509225) (lf 66527500509225)) (lf 3522841))) (node (node (node (lf 11208417415) (lf 3539297) (lf 11208417415) (lf 11208417415)) (node (lf 129205167038635) (lf 116559775957036) (lf 129205167038635) (lf 129205167038635)) (node (lf 133605092925651) (lf 6936777487219280986120) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315731) (lf 990895278289027120) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849072136) (lf 1597512) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 33538930286643) (lf 117660227125306) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510733439179) (lf 828755793682972684) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905641238713) (lf 891813885987291192) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1269787) (lf 1008885487811231760) (lf 1269787) (lf 1269787)) (node (lf 7010609527555859234970) (lf 105013292728332) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214430625952) (lf 120953527566348) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 2105473) (lf 1098993765584617540) (lf 2105473) (lf 2105473))) (node (node (lf 10805813393) (lf 981870486713958428) (lf 10805813393) (lf 10805813393)) (node (lf 12101532530700077006856) (lf 114355585286212) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1117024664621465768) (lf 91264028901414) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3424553))) (node (node (node (lf 79174032212100) (lf 3457393) (lf 79174032212100) (lf 79174032212100)) (node (lf 33538393350157) (lf 11677368366) (lf 33538393350157) (lf 33538393350157)) (node (lf 64327135158341) (lf 8117414143935113560072) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576213) (lf 108858899480624) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013707411) (lf 9663873040) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508531) (lf 123159530176596) (lf 65424767508531) (lf 65424767508531)) (node (lf 6241869909) (lf 7248150540) (lf 6241869909) (lf 6241869909)) (node (lf 16846315707) (lf 8117513249515194957880) (lf 16846315707) (lf 16846315707))) (node (node (lf 15944730714125) (lf 1008892084880637976) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100906021037) (lf 111057050353676) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876069) (lf 81371108605972) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 990902975944425546) (lf 3195139) (lf 3195139))) (node (node (lf 1368103) (lf 1080949679992668188) (lf 1368103) (lf 1368103)) (node (lf 6241738765) (lf 120959097733212) (lf 6241738765) (lf 6241738765)) (node (lf 8389533805) (lf 8560181054193896308774) (lf 8389533805) (lf 8389533805)) (lf 3506485)))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 1204357) (lf 1204357)) (node (lf 26940786663433) (lf 100066832859176) (lf 26940786663433) (lf 26940786663433)) (node (lf 13624729743) (lf 666607514862911496) (lf 13624729743) (lf 13624729743)) (node (lf 62129722695729) (lf 1044928579018194986) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1946296333) (lf 3391869) (lf 1946296333) (lf 1946296333)) (node (lf 8781505959233624260750) (lf 16107044916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269653364884) (lf 936823496532164616) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130775) (lf 8560118010396182773810) (lf 16712130775) (lf 16712130775))) (node (node (lf 85771907383428) (lf 774698305577123856) (lf 85771907383428) (lf 85771907383428)) (node (lf 31339772715033) (lf 1080980466318344264) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733455517) (lf 990895278289027084) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224719069) (lf 8560226102284798001212) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117414157133615939732) (lf 12482723864) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1728707) (lf 105014769516586) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 9002857866071852417044) (lf 15638257831) (lf 15638257831)) (lf 3457297))) (node (node (node (lf 1122437) (lf 3424599) (lf 1122437) (lf 1122437)) (node (lf 128104447402121) (lf 8855446054063609479208) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192721) (lf 7305676339897124077576) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753663492304) (lf 1044932977064558640) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 1433743) (lf 13087604776) (lf 1433743) (lf 1433743)) (node (lf 30240126951443) (lf 116560447045686) (lf 30240126951443) (lf 30240126951443)) (node (lf 16711950549) (lf 1044916484389896204) (lf 16711950549) (lf 16711950549)) (node (lf 13872528070710259417144) (lf 891810590002561074) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14429905047) (lf 8855256889685120040976) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 9298167939321234718810) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450695248) (lf 936859778536783884) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 115457138689183988937637950) (lf 990902974870536260) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269903) (lf 92369446043676) (lf 1269903) (lf 1269903)) (node (lf 57729259987013) (lf 105015709040696) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205353373736) (lf 9002947938064399990804) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3473693))) (node (node (node (lf 1122313) (lf 3309923) (lf 1122313) (lf 1122313)) (node (lf 837765199746654346) (lf 131952938975276) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 133604958691475) (lf 8560090965708674318344) (lf 133604958691475) (lf 133604958691475)) (node (lf 2007157) (lf 108856349327408) (lf 2007157) (lf 2007157))) (node (node (lf 87970662170760) (lf 15033983072) (lf 87970662170760) (lf 87970662170760)) (node (lf 64325524299827) (lf 138550948364346) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003407855819) (lf 1044928579017981964) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249018041) (lf 990893079265837112) (lf 17249018041) (lf 17249018041))) (node (node (lf 6107389979) (lf 9298140877041540218896) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 93464864047116) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 747678906567671828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 127550597431364) (lf 8658034801) (lf 8658034801))) (node (node (lf 319523) (lf 100066027552796) (lf 319523) (lf 319523)) (node (lf 15772377291) (lf 127550328922180) (lf 15772377291) (lf 15772377291)) (node (lf 7315742763) (lf 828753595465138214) (lf 7315742763) (lf 7315742763)) (lf 3244331))) (node (node (node (lf 92368641532036) (lf 3178869) (lf 92368641532036) (lf 92368641532036)) (node (lf 12684992683) (lf 116559910174766) (lf 12684992683) (lf 12684992683)) (node (lf 51132995510293) (lf 891787497708224520) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664461525) (lf 111057922768944) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12013756563) (lf 1080943082922508304) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 131955757547606) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869853) (lf 936846584397053964) (lf 6241869853) (lf 6241869853)) (node (lf 9298289549712696230074) (lf 1044936275868319800) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51131384569869) (lf 11274616856) (lf 51131384569869) (lf 51131384569869)) (node (lf 138551150198956) (lf 120952655151116) (lf 138551150198956) (lf 138551150198956)) (node (lf 7852630117) (lf 801722102096216084) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 990906274479308880) (lf 3293443) (lf 3293443))) (node (node (lf 88859811120682653817520134) (lf 8855392004271011168284) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436383245) (lf 134148204101695) (lf 5436383245) (lf 5436383245)) (node (lf 110016824881924623630630956) (lf 1098969576329019430) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3522871)))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 117659019165736) (lf 57727112241161) (lf 57727112241161)) (node (lf 130855843971214) (lf 666607516205088776) (lf 130855843971214) (lf 130855843971214)) (node (lf 62129454063665) (lf 8560181056392919564330) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 80999653353768227677749252) (lf 3506557) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941189333009) (lf 123151745351732) (lf 26941189333009) (lf 26941189333009)) (node (lf 14430134471) (lf 1044909887589253128) (lf 14430134471) (lf 14430134471)) (node (lf 16577781975) (lf 7674692309255023198258) (lf 16577781975) (lf 16577781975))) (node (node (lf 116558702747780) (lf 9297933711458680799248) (lf 116558702747780) (lf 116558702747780)) (node (lf 66524279119913) (lf 1008923970718318664) (lf 66524279119913) (lf 66524279119913)) (node (lf 139103322218653) (lf 111055641018380) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609606975708) (lf 8560280145480326545468) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 270363) (lf 14630469656) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 105015708942384) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 945837291111743508) (lf 16577781927) (lf 16577781927)) (lf 3277077))) (node (node (node (lf 4764803079) (lf 3490139) (lf 4764803079) (lf 4764803079)) (node (lf 1044936279962468488) (lf 11543150636) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 132506252353681) (lf 846751500763267080) (lf 132506252353681) (lf 132506252353681)) (node (lf 7986896947) (lf 891813885987192880) (lf 7986896947) (lf 7986896947))) (node (node (lf 26939175837705) (lf 13087653934) (lf 26939175837705) (lf 26939175837705)) (node (lf 133603213631667) (lf 131953610063926) (lf 133603213631667) (lf 133603213631667)) (node (lf 16644751572) (lf 828753594659684364) (lf 16644751572) (lf 16644751572)) (node (lf 136905775554745) (lf 1044932977333436466) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 31337759301641) (lf 116557896908816) (lf 31337759301641) (lf 31337759301641)) (node (lf 103916399648923) (lf 105012487651336) (lf 103916399648923) (lf 103916399648923)) (node (lf 12987084341976450596896) (lf 1098989367538040844) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105535) (lf 945870276460675140) (lf 2105535) (lf 2105535))) (node (node (lf 855771900466610318) (lf 774704901304713244) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 57729259986953) (lf 103360468910140) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803301) (lf 8560280123490093989908) (lf 136905372803301) (lf 136905372803301)) (lf 3440927))) (node (node (node (lf 40133852274697) (lf 3260777) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053944579064422538) (lf 1080958476085690412) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8043744303020015894674) (lf 7305739390291907379208) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727329169461) (lf 120952453627952) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 936836693155233928) (lf 16644595832) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 64325255864341) (lf 14362001480) (lf 64325255864341) (lf 64325255864341)) (node (lf 1126020867820241050) (lf 103358119936012) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 8389615707) (lf 7674737348549831868472) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698127515) (lf 9298239956233342550032) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860085) (lf 105015708942348) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876163) (lf 846758097833033748) (lf 1876163) (lf 1876163)) (node (lf 17249050865) (lf 936857581392625734) (lf 17249050865) (lf 17249050865))) (node (node (lf 15369347241) (lf 117658213859356) (lf 15369347241) (lf 15369347241)) (node (lf 1053962173196812426) (lf 134153237332036) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943787) (lf 846767996659007526) (lf 16040943787) (lf 16040943787)) (lf 3211569))) (node (node (node (lf 5033517067) (lf 3342709) (lf 5033517067) (lf 5033517067)) (node (lf 26941189316623) (lf 131953073193006) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544308438262509879316) (lf 990866690986770440) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1117027414004498644) (lf 1098992666072973360) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1220629) (lf 702640711539064848) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 131956025983066) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555767837) (lf 846777889042399244) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727329366077) (lf 909830483788464188) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736280076) (lf 11543085080) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516155) (lf 7248535564) (lf 516155) (lf 516155)) (node (lf 1908965) (lf 6936804515414115024916) (lf 1908965) (lf 1908965)) (node (lf 3178761) (lf 9003002015344788996178) (lf 3178761) (lf 3178761))) (node (node (lf 100616656707719) (lf 9298140883638609985564) (lf 100616656707719) (lf 100616656707719)) (node (lf 7315628101) (lf 747672307484426248) (lf 7315628101) (lf 7315628101)) (node (lf 7449960495) (lf 93465736511530) (lf 7449960495) (lf 7449960495)) (lf 3506491)))) (node (node (node (node (lf 1089541) (lf 3277139) (lf 1089541) (lf 1089541)) (node (lf 57728185999369) (lf 136350717116456) (lf 57728185999369) (lf 57728185999369)) (node (lf 7583965257) (lf 8117233999950018412552) (lf 7583965257) (lf 7583965257)) (node (lf 111225898279995991730552880) (lf 9003056036550084984874) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 9731956875) (lf 3408255) (lf 9731956875) (lf 9731956875)) (node (lf 62125695672361) (lf 1080980466318344244) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430036119) (lf 828743699054886924) (lf 14430036119) (lf 14430036119)) (node (lf 2039929) (lf 909824986230325298) (lf 2039929) (lf 2039929))) (node (node (lf 3691192343) (lf 819734300642934800) (lf 3691192343) (lf 3691192343)) (node (lf 12416630952) (lf 8265105231896812109908) (lf 12416630952) (lf 12416630952)) (node (lf 9298167940976811344028) (lf 127550328700940) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1139548161054572732) (lf 1098981670956924988) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 221199) (lf 16912449560) (lf 221199) (lf 221199)) (node (lf 98531217821732469624815622) (lf 127556167467056) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243913) (lf 1098959680724041748) (lf 62129454243913) (lf 62129454243913)) (lf 3408153))) (node (node (node (lf 11208302727) (lf 3440993) (lf 11208302727) (lf 11208302727)) (node (lf 102816082665643) (lf 100067101294636) (lf 102816082665643) (lf 102816082665643)) (node (lf 102158438020456222141603906) (lf 1044909887320358920) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662547) (lf 101162317971504) (lf 16443662547) (lf 16443662547))) (node (node (lf 82208726765350394861289480) (lf 13087719478) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 133053390700723) (lf 8855446061760190873654) (lf 133053390700723) (lf 133053390700723)) (node (lf 51133398278219) (lf 1044926379994693644) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283625) (lf 8117414170323392626744) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10330428900450345598996) (lf 131951059927056) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 102816351084699) (lf 74773166587912) (lf 102816351084699) (lf 102816351084699)) (node (lf 141302345474257) (lf 114356457701388) (lf 141302345474257) (lf 141302345474257)) (node (lf 2023663) (lf 1098992666072973380) (lf 2023663) (lf 2023663))) (node (node (lf 6509830173) (lf 95667980976156) (lf 6509830173) (lf 6509830173)) (node (lf 57729796874249) (lf 108858027065412) (lf 57729796874249) (lf 57729796874249)) (node (lf 1117024664621465828) (lf 9003056024455457079316) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3211559))) (node (node (node (lf 79791760605869319544422404) (lf 3285391) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926672416811) (lf 8855446056262632734764) (lf 59926672416811) (lf 59926672416811)) (node (lf 1744981) (lf 9002839845076273135624) (lf 1744981) (lf 1744981)) (node (lf 112434676543674628493180980) (lf 936857579513495600) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5570207763) (lf 702640708586242064) (lf 5570207763) (lf 5570207763)) (node (lf 11363716797751741530132) (lf 16643981384) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 53332555817045) (lf 114354578391052) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599019) (lf 909828287046959160) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111115) (lf 85765396856856) (lf 14698111115) (lf 14698111115)) (node (lf 68723570810925) (lf 6375899148) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990891) (lf 936830091722620948) (lf 1990891) (lf 1990891)) (node (lf 17248952545) (lf 1044943972449714246) (lf 17248952545) (lf 17248952545))) (node (node (lf 15302230184) (lf 136349911810076) (lf 15302230184) (lf 15302230184)) (node (lf 6241738821) (lf 111063493083210) (lf 6241738821) (lf 6241738821)) (node (lf 1126030764498567338) (lf 1044926379994939430) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3277107))) (node (node (node (lf 13624369291) (lf 3424633) (lf 13624369291) (lf 13624369291)) (node (lf 96218744414351) (lf 1080963973643681844) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916693) (lf 7674737322161552801800) (lf 14295916693) (lf 14295916693)) (node (lf 8121147507) (lf 120953527566384) (lf 8121147507) (lf 8121147507))) (node (node (lf 29139004497941) (lf 756683905725431824) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 136354475212896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369941) (lf 936849882931986444) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672658419772) (lf 1044938474622844988) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121506572230805) (lf 11677319192) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564855) (lf 105013293449236) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 8117396136133673811988) (lf 7047274567) (lf 7047274567)) (node (lf 3293449) (lf 1099005860212736104) (lf 3293449) (lf 3293449))) (node (node (lf 127005875298439) (lf 94569274638376) (lf 127005875298439) (lf 127005875298439)) (node (lf 12249124504285802479684) (lf 74771354189832) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16175194287) (lf 8560118005998136262698) (lf 16175194287) (lf 16175194287)) (lf 3178821))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981531652230) (lf 11274715176) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040730823) (lf 1044909887320064008) (lf 16040730823) (lf 16040730823)) (node (lf 1958063) (lf 909820588183814186) (lf 1958063) (lf 1958063))) (node (node (lf 1946263563) (lf 3187075) (lf 1946263563) (lf 1946263563)) (node (lf 1071961176664260774) (lf 14362001460) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14832803989) (lf 7674755336560062316552) (lf 14832803989) (lf 14832803989)) (node (lf 7986667575) (lf 6936804531906789441586) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980840616371454885892) (lf 774698304234946576) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 31339772813353) (lf 963886874261880904) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103322218715) (lf 103358656905228) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067245789) (lf 891816087560699964) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121508719730837) (lf 138546787024920) (lf 121508719730837) (lf 121508719730837)) (node (lf 680003) (lf 91266713640998) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 7674692292762348781588) (lf 16040927463) (lf 16040927463)) (lf 3375377))) (node (node (node (lf 4630618117) (lf 3490133) (lf 4630618117) (lf 4630618117)) (node (lf 15637749927) (lf 9150539916047970631720) (lf 15637749927) (lf 15637749927)) (node (lf 62128917192777) (lf 747672309497905160) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507124957392) (lf 891810587452260400) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1171595) (lf 13087408144) (lf 1171595) (lf 1171595)) (node (lf 91882494582086001678942224) (lf 1080987063388209204) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15101255893) (lf 936830091722391564) (lf 15101255893) (lf 15101255893)) (node (lf 113643749955258445950943288) (lf 97863783186482) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429642899) (lf 1080943082922737680) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 8265123247394833252438) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 1044943972181000204) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 108858899480644) (lf 1007735) (lf 1007735))) (node (node (lf 1319055) (lf 1080987063388209176) (lf 1319055) (lf 1319055)) (node (lf 127008023044231) (lf 1044940128856637490) (lf 127008023044231) (lf 127008023044231)) (node (lf 108807456308923179341512744) (lf 909808495837659156) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375389))) (node (node (node (lf 13355901063) (lf 3162467) (lf 13355901063) (lf 13355901063)) (node (lf 102816082649227) (lf 117659287601196) (lf 102816082649227) (lf 102816082649227)) (node (lf 118211795902611) (lf 801715505026449416) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315699) (lf 1044938474622779440) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907429036952849055752) (lf 14228676692) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 31339638579221) (lf 123157785346106) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003542139091) (lf 846770192460890124) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712114361) (lf 909828284765208632) (lf 16712114361) (lf 16712114361))) (node (node (lf 1946378259) (lf 1080943082922901520) (lf 1946378259) (lf 1946378259)) (node (lf 9224227824150620029098) (lf 81370235961356) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 843877) (lf 127550597431308) (lf 843877) (lf 843877)) (node (lf 8658067577) (lf 1044956066809086020) (lf 8658067577) (lf 8658067577))) (node (node (lf 15100813469) (lf 1008892084880834588) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 115455096930372) (lf 1663051) (lf 1663051)) (node (lf 1117024664621449384) (lf 891803990382477350) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3457321))) (node (node (node (lf 756683911430455428) (lf 3482023) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59927477755949) (lf 100067235512366) (lf 59927477755949) (lf 59927477755949)) (node (lf 46734814781461) (lf 8560136001704948105224) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028069) (lf 1098987168514752560) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161191059) (lf 79169669234704) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258023) (lf 131955623329876) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605909) (lf 134148203610124) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250203) (lf 9002956965054864048184) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537050976269) (lf 1080949679992307736) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021021) (lf 114355585286156) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315726437) (lf 1098959680723877908) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 1044946171472969802) (lf 3219847) (lf 3219847))) (node (node (lf 88858040197222780681601030) (lf 1116978477548503068) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7315480589) (lf 120953527591004) (lf 7315480589) (lf 7315480589)) (node (lf 68727060930605) (lf 909818391442309158) (lf 68727060930605) (lf 68727060930605)) (lf 3359031)))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 1597573) (lf 1597573)) (node (lf 57727649128487) (lf 102265856147496) (lf 57727649128487) (lf 57727649128487)) (node (lf 130855844004038) (lf 6567707497755597504520) (lf 130855844004038) (lf 130855844004038)) (node (lf 70926084186161) (lf 93465736675370) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 3020038157) (lf 3416479) (lf 3020038157) (lf 3020038157)) (node (lf 26941189365801) (lf 16643981364) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761367) (lf 9002947931467330224136) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 828760195219259442) (lf 16712130743) (lf 16712130743))) (node (node (lf 116558702747794) (lf 8264916043329066860560) (lf 116558702747794) (lf 116558702747794)) (node (lf 66524279136297) (lf 1117009263874179144) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766813) (lf 1044938474622779404) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719037) (lf 936852083834486844) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 990895282853224602) (lf 589848) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 5704851525) (lf 93464864260138) (lf 5704851525) (lf 5704851525)) (node (lf 16040911047) (lf 891794094777991188) (lf 16040911047) (lf 16040911047)) (lf 3490065))) (node (node (node (lf 1220741) (lf 3539287) (lf 1220741) (lf 1220741)) (node (lf 12416524425) (lf 9298239969427482083368) (lf 12416524425) (lf 12416524425)) (node (lf 16175079633) (lf 8560054936911655288840) (lf 16175079633) (lf 16175079633)) (node (lf 1990771) (lf 97863783039024) (lf 1990771) (lf 1990771))) (node (node (lf 1187857) (lf 11543085091) (lf 1187857) (lf 1187857)) (node (lf 92487031301390908245950482) (lf 117659958689846) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 136354475983060) (lf 81371108376588) (lf 136354475983060) (lf 136354475983060)) (node (lf 13872528070710125199416) (lf 909824988512075826) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 963870385950048390) (lf 102264245534736) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558541550600218) (lf 105012487356424) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12986944728738600452128) (lf 990902974870536204) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105595) (lf 1044946171204288580) (lf 2105595) (lf 2105595))) (node (node (lf 1564827) (lf 756690504137375772) (lf 1564827) (lf 1564827)) (node (lf 40136939708425) (lf 101161445654584) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803303) (lf 8117513229723985657876) (lf 136905372803303) (lf 136905372803303)) (lf 3490077))) (node (node (node (lf 22541666164743) (lf 3342691) (lf 22541666164743) (lf 22541666164743)) (node (lf 1053944579064430763) (lf 136350985551916) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 133605361377491) (lf 801715507710803976) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867093) (lf 111055641018416) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 936836693155233928) (lf 16107044899) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 64324987412501) (lf 954865381221662778) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407855771) (lf 93465736462348) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712016057) (lf 1044936275599589432) (lf 16712016057) (lf 16712016057))) (node (node (lf 10537361555) (lf 8855446040869469945872) (lf 10537361555) (lf 10537361555)) (node (lf 1548349) (lf 12818186252) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 765693303735009300) (lf 1892581) (lf 1892581)) (node (lf 8658034785) (lf 1099005860212703300) (lf 8658034785) (lf 8658034785))) (node (node (lf 352291) (lf 102265050841116) (lf 352291) (lf 352291)) (node (lf 14698504331) (lf 7248314431) (lf 14698504331) (lf 14698504331)) (node (lf 7181262891) (lf 8560118003799113007142) (lf 7181262891) (lf 7181262891)) (lf 3309867))) (node (node (node (lf 1138699) (lf 3228021) (lf 1138699) (lf 1138699)) (node (lf 12617883818) (lf 117659421818926) (lf 12617883818) (lf 12617883818)) (node (lf 64327672045589) (lf 909801896486141960) (lf 64327672045589) (lf 64327672045589)) (node (lf 9298276040563618513108) (lf 990906273405468720) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14161240211) (lf 6420169578360718196752) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 136353804124246) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605853) (lf 1044932977064558604) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 9003056044246666379320) (lf 2072701) (lf 2072701))) (node (node (lf 85835946946058649289785356) (lf 954855485616750616) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138551150198940) (lf 127556167467020) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315693637) (lf 7674647256766074994708) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 1044949470007853136) (lf 3350935) (lf 3350935))) (node (node (lf 100617059377319) (lf 9298113862040845713436) (lf 100617059377319) (lf 100617059377319)) (node (lf 7315628113) (lf 134153237332076) (lf 7315628113) (lf 7315628113)) (node (lf 1957999) (lf 828755793683021866) (lf 1957999) (lf 1957999)) (lf 3359035)))) (node (node (node (node (lf 1597579) (lf 3490125) (lf 1597579) (lf 1597579)) (node (lf 31339370061833) (lf 119858042454056) (lf 31339370061833) (lf 31339370061833)) (node (lf 130855441318030) (lf 7305577260705321746440) (lf 130855441318030) (lf 130855441318030)) (node (lf 111225898279995991999184976) (lf 891806191956049962) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1171471) (lf 3539325) (lf 1171471) (lf 1171471)) (node (lf 62125695688745) (lf 131948912115764) (lf 62125695688745) (lf 62125695688745)) (node (lf 16577650899) (lf 9003056017858387312648) (lf 16577650899) (lf 16577650899)) (node (lf 16577781943) (lf 846774593728774194) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 95667175669776) (lf 1237015) (lf 1237015)) (node (lf 66524279119897) (lf 1008926169741606984) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103053717661) (lf 114354578554892) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153060609606975676) (lf 990895279363031100) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 270359) (lf 15033171992) (lf 270359) (lf 270359)) (node (lf 12027736550504451858498) (lf 12818350128) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15503777959) (lf 990873288056537108) (lf 15503777959) (lf 15503777959)) (lf 3293461))) (node (node (node (lf 4765048839) (lf 3318163) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 94562832252972) (lf 1400875) (lf 1400875)) (node (lf 131956429430928) (lf 74771354484744) (lf 131956429430928) (lf 131956429430928)) (node (lf 7718199347) (lf 945857082320945200) (lf 7718199347) (lf 7718199347))) (node (node (lf 44531361882121) (lf 426019) (lf 44531361882121) (lf 44531361882121)) (node (lf 133602945163411) (lf 136351656640566) (lf 133602945163411) (lf 133602945163411)) (node (lf 16644833494) (lf 846767993437601804) (lf 16644833494) (lf 16644833494)) (node (lf 16712130793) (lf 1098976173398786098) (lf 16712130793) (lf 16712130793))) (node (node (lf 31337759285257) (lf 117657408552976) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001394393267) (lf 860285394489851912) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101305041) (lf 945870276460675084) (lf 15101305041) (lf 15101305041)) (node (lf 2056439) (lf 990906273405468740) (lf 2056439) (lf 2056439))) (node (node (lf 1318945) (lf 94568469331996) (lf 1318945) (lf 1318945)) (node (lf 57729796874309) (lf 103361341284412) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388457) (lf 990873289130475540) (lf 132506789388457) (lf 132506789388457)) (lf 3490079))) (node (node (node (lf 40134926016521) (lf 3309929) (lf 40134926016521) (lf 40134926016521)) (node (lf 1417261) (lf 1116987273641525292) (lf 1417261) (lf 1417261)) (node (lf 8929188018558074372242) (lf 7674674271766769500168) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434676557187077582389332) (lf 127550328700976) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 114359947894920) (lf 16913031292) (lf 114359947894920) (lf 114359947894920)) (node (lf 64325524299797) (lf 14630469704) (lf 64325524299797) (lf 64325524299797)) (node (lf 1126020867820175514) (lf 4563795980) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8389615675) (lf 8560181064089500958776) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627475) (lf 756690501989793816) (lf 12550627475) (lf 12550627475)) (node (lf 33539064438813) (lf 101161445556236) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925351) (lf 81368424251412) (lf 1925351) (lf 1925351)) (node (lf 17249050849) (lf 9002947965552190685254) (lf 17249050849) (lf 17249050849))) (node (node (lf 15369314437) (lf 119857237147676) (lf 15369314437) (lf 15369314437)) (node (lf 5436432453) (lf 134148203995204) (lf 5436432453) (lf 5436432453)) (node (lf 16846250187) (lf 891803990382641190) (lf 16846250187) (lf 16846250187)) (lf 3244337))) (node (node (node (lf 11476787339) (lf 3252619) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 136351119769646) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12544308438262509764628) (lf 1044909887320522760) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1135041812513980628) (lf 990907372917112880) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 15944596496403) (lf 7822122127965194256400) (lf 15944596496403) (lf 15944596496403)) (node (lf 135801968418983) (lf 136354072559706) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389402717) (lf 101159633616908) (lf 8389402717) (lf 8389402717)) (node (lf 68727329235005) (lf 936852081955340348) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663780156267462668) (lf 94562832187416) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516151) (lf 134153237331980) (lf 516151) (lf 516151)) (node (lf 2007269) (lf 828743699860488212) (lf 2007269) (lf 2007269)) (node (lf 3211529) (lf 9003056058540317540434) (lf 3211529) (lf 3211529))) (node (node (lf 127005875314855) (lf 9298167905236374257692) (lf 127005875314855) (lf 127005875314855)) (node (lf 6241689613) (lf 74770012012552) (lf 6241689613) (lf 6241689613)) (node (lf 16175194347) (lf 1098971775351783466) (lf 16175194347) (lf 16175194347)) (lf 3522875)))) (node (node (node (node (lf 872488965) (lf 3293523) (lf 872488965) (lf 872488965)) (node (lf 89464347826477860678582280) (lf 138549740404776) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5436416017) (lf 8559955857719852957704) (lf 5436416017) (lf 5436416017)) (node (lf 111225898279994892218925104) (lf 1098971775352274986) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 9731956871) (lf 3506559) (lf 9731956871) (lf 9731956871)) (node (lf 62125695672337) (lf 1135023662652096564) (lf 62125695672337) (lf 62125695672337)) (node (lf 16577650839) (lf 846758097832804364) (lf 16577650839) (lf 16577650839)) (node (lf 66528440393833) (lf 936846584397201458) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5838675991) (lf 9664102416) (lf 5838675991) (lf 5838675991)) (node (lf 16644513974) (lf 8265123246295321624660) (lf 16644513974) (lf 16644513974)) (node (lf 1135030266232520860) (lf 7248314380) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1153060609204125884) (lf 909835981346619460) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 188431) (lf 116553870278680) (lf 188431) (lf 188431)) (node (lf 12027736550504384708614) (lf 12818677808) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642313) (lf 7674737328758622568468) (lf 66528037642313) (lf 66528037642313)) (lf 3424537))) (node (node (node (lf 13355786375) (lf 3473761) (lf 13355786375) (lf 13355786375)) (node (lf 96218878664843) (lf 819749695013699628) (lf 96218878664843) (lf 96218878664843)) (node (lf 102158438020455122562727954) (lf 74774038839304) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662515) (lf 1098979471933243440) (lf 16443662515) (lf 16443662515))) (node (node (lf 82209907356971112272592904) (lf 1116999922186387510) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 133053122240658) (lf 9150666024534118629430) (lf 133053122240658) (lf 133053122240658)) (node (lf 67626206978131) (lf 91266713174028) (lf 67626206978131) (lf 67626206978131)) (node (lf 17249018101) (lf 8560136028093227171896) (lf 17249018101) (lf 17249018101))) (node (node (lf 10330428896601853558792) (lf 136349106503696) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001260109995) (lf 891817738707189768) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709890896033) (lf 1098992666072973324) (lf 123709890896033) (lf 123709890896033)) (node (lf 2023615) (lf 990907372917112900) (lf 2023615) (lf 2023615))) (node (node (lf 2214797329) (lf 10469408796) (lf 2214797329) (lf 2214797329)) (node (lf 12101532530700077023300) (lf 111063492804676) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 9150666052579048063144) (lf 1098959680724369428) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3227943))) (node (node (node (lf 92918464454791) (lf 3375473) (lf 92918464454791) (lf 92918464454791)) (node (lf 33538124898317) (lf 9150666019036560490540) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132995625029) (lf 846751501300236296) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676557187076642734132) (lf 945864778902454320) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 5570453523) (lf 756683904919994384) (lf 5570453523) (lf 5570453523)) (node (lf 11363716799950966136852) (lf 16912449608) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 6510321755) (lf 115454224236556) (lf 6510321755) (lf 6510321755)) (node (lf 16980599003) (lf 9002920936257845018680) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698373275) (lf 10469212184) (lf 14698373275) (lf 14698373275)) (node (lf 68723570810909) (lf 108864469516300) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925315) (lf 945837291111579668) (lf 1925315) (lf 1925315)) (node (lf 1157563659344281824) (lf 9003056051943247773766) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 125355869667460) (lf 138548935098396) (lf 125355869667460) (lf 125355869667460)) (node (lf 7315480645) (lf 111057922941002) (lf 7315480645) (lf 7315480645)) (node (lf 7584194667) (lf 91266713419814) (lf 7584194667) (lf 7584194667)) (lf 3309875))) (node (node (node (lf 13624500363) (lf 3449251) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971431) (lf 12482723892) (lf 131403384971431) (lf 131403384971431)) (node (lf 134705007206611) (lf 8117459179931387346952) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147495) (lf 1098999263142838320) (lf 8121147495) (lf 8121147495))) (node (node (lf 46731190542357) (lf 92368640737296) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 138553498501216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820701) (lf 990893079265738764) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792889672658288700) (lf 103361341325372) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121508719730843) (lf 426008) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564847) (lf 81371108990996) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 8560117993903508357140) (lf 7047274535) (lf 7047274535)) (lf 3326217)) (node (node (lf 819750800968704134) (lf 774711499716657192) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12249124504285802430476) (lf 891787497707765768) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1958123) (lf 828755797172748330) (lf 1958123) (lf 1958123)) (lf 3195205))))) (node (node (node (node (node (lf 1106053) (lf 3211591) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 92363808997416) (lf 1384489) (lf 1384489)) (node (lf 14027382927) (lf 74774038544392) (lf 14027382927) (lf 14027382927)) (node (lf 1974385) (lf 936842186350690346) (lf 1974385) (lf 1974385))) (node (node (lf 1140957189) (lf 3219847) (lf 1140957189) (lf 1140957189)) (node (lf 1071961176664260750) (lf 14630469684) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443416725) (lf 909801898767892488) (lf 16443416725) (lf 16443416725)) (node (lf 16712130803) (lf 828760192534904882) (lf 16712130803) (lf 16712130803))) (node (node (lf 117108525670547) (lf 6715389541134645952528) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772813337) (lf 981901273039798344) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709890977949) (lf 909830483788398604) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067245757) (lf 7674755365147364638780) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 846764701413228692) (lf 12214255640) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1630403) (lf 860285396771553322) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 8560136008302017871892) (lf 16577798375) (lf 16577798375)) (lf 3408145))) (node (node (node (lf 4630683653) (lf 3539285) (lf 4630683653) (lf 4630683653)) (node (lf 101716168335497) (lf 9298113868637915480104) (lf 101716168335497) (lf 101716168335497)) (node (lf 53331750363153) (lf 747672312182259720) (lf 53331750363153) (lf 53331750363153)) (node (lf 140753663541456) (lf 936846584397054000) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 11745222791) (lf 1597464) (lf 11745222791) (lf 11745222791)) (node (lf 1466419) (lf 1135030259721961524) (lf 1466419) (lf 1466419)) (node (lf 16711868629) (lf 945837291111350284) (lf 16711868629) (lf 16711868629)) (node (lf 13872528070710259515448) (lf 1098976173398458418) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12282159239) (lf 100065222246416) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487979) (lf 8855446079352376918102) (lf 33539064487979) (lf 33539064487979)) (node (lf 778327) (lf 108858899480588) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 1098987168514752580) (lf 1007727) (lf 1007727))) (node (node (lf 1564833) (lf 1117024657037197336) (lf 1564833) (lf 1564833)) (node (lf 1035945575395639430) (lf 105015306715186) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751456828358694338600) (lf 8560226080294565445652) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391773))) (node (node (node (lf 13356032135) (lf 3228003) (lf 13356032135) (lf 13356032135)) (node (lf 129205167055019) (lf 119858310889516) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605361361107) (lf 7305712368694143107080) (lf 133605361361107) (lf 133605361361107)) (node (lf 16309182643) (lf 103361341259824) (lf 16309182643) (lf 16309182643))) (node (node (lf 114908697059465) (lf 14362894422) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864371) (lf 131953878499386) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003542139083) (lf 93463052107788) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249018089) (lf 936849882932084792) (lf 17249018089) (lf 17249018089))) (node (node (lf 3959660571) (lf 1116971880478736400) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 105014500835340) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942181) (lf 1099005860212703244) (lf 942181) (lf 942181)) (node (lf 8658067569) (lf 120953527566404) (lf 8658067569) (lf 8658067569))) (node (node (lf 15100813457) (lf 1080949679992504348) (lf 15100813457) (lf 15100813457)) (node (lf 7181393995) (lf 120952655151172) (lf 7181393995) (lf 7181393995)) (node (lf 1925227) (lf 91266713255974) (lf 1925227) (lf 1925227)) (lf 3162411))) (node (node (node (lf 92368171745412) (lf 3506545) (lf 92368171745412) (lf 92368171745412)) (node (lf 59926672416781) (lf 102266258800686) (lf 59926672416781) (lf 59926672416781)) (node (lf 64327135158293) (lf 846751503984590856) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028053) (lf 936859778536783920) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12013723795) (lf 954842291477086224) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 136353669906516) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398294557) (lf 828760191729549324) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846250171) (lf 990893080339775544) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129237020685) (lf 774711497837576216) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100905906333) (lf 115455096930316) (lf 139100905906333) (lf 139100905906333)) (node (lf 7852597349) (lf 6789203541226405904404) (lf 7852597349) (lf 7852597349)) (node (lf 3260675) (lf 1098989367538319434) (lf 3260675) (lf 3260675))) (node (node (lf 88859811120685952419553314) (lf 8043735265026314502172) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 6241787973) (lf 127556167499880) (lf 6241787973) (lf 6241787973)) (node (lf 7584194605) (lf 936839989206581286) (lf 7584194605) (lf 7584194605)) (lf 3424567)))) (node (node (node (node (lf 1138823) (lf 3457353) (lf 1138823) (lf 1138823)) (node (lf 31338833174537) (lf 11274879016) (lf 31338833174537) (lf 31338833174537)) (node (lf 114362766901390) (lf 6789068426640514777096) (lf 114362766901390) (lf 114362766901390)) (node (lf 62129722499121) (lf 1098971775351947306) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1946263557) (lf 3441021) (lf 1946263557) (lf 1946263557)) (node (lf 26941189365777) (lf 16912449588) (lf 26941189365777) (lf 26941189365777)) (node (lf 12618104422856248672278) (lf 9002956938666584981512) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880279) (lf 9002839868166017318962) (lf 16577880279) (lf 16577880279))) (node (node (lf 116558232961156) (lf 8855211853688846254096) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524279136281) (lf 1135023662652096584) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218709) (lf 103361341259788) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224522429) (lf 9002947960054632546364) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 990895282651873428) (lf 14227767320) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 6778593349) (lf 1044940128319766570) (lf 6778593349) (lf 6778593349)) (node (lf 16040911015) (lf 909808493555908628) (lf 16040911015) (lf 16040911015)) (lf 3522833))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 15637881001) (lf 9298275998224501112872) (lf 15637881001) (lf 15637881001)) (node (lf 15101206673) (lf 801715503818473480) (lf 15101206673) (lf 15101206673)) (node (lf 7852679251) (lf 846777889042399280) (lf 7852679251) (lf 7852679251))) (node (node (lf 26939175854093) (lf 11543273516) (lf 26939175854093) (lf 26939175854093)) (node (lf 92487031319405306755432466) (lf 119858981978166) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 15034138836) (lf 1098959680723648524) (lf 15034138836) (lf 15034138836)) (node (lf 136905775554793) (lf 8560226096787239862322) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 13745439023113) (lf 8855274904083629555728) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124557991190806554) (lf 74773166129160) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12987084341976450695200) (lf 1044946171204288524) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105591) (lf 111057922768964) (lf 2105591) (lf 2105591))) (node (node (lf 1237135) (lf 8855193845887406506012) (lf 1237135) (lf 1237135)) (node (lf 57729796874311) (lf 891817741928415288) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789404841) (lf 8560235087493820203028) (lf 132506789404841) (lf 132506789404841)) (lf 3522845))) (node (node (node (lf 13745036271621) (lf 3178857) (lf 13745036271621) (lf 13745036271621)) (node (lf 1053937981860438154) (lf 138550008840236) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 133605092909203) (lf 6936804508817045258248) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867061) (lf 114354578554928) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114358941237384) (lf 16107044931) (lf 114358941237384) (lf 114358941237384)) (node (lf 33538930286613) (lf 8265123232001670463546) (lf 33538930286613) (lf 33538930286613)) (node (lf 1126020867820241098) (lf 97859890708492) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 9445854497302812360888) (lf 101162318069816) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537361547) (lf 9298167898639304491024) (lf 10537361547) (lf 10537361547)) (node (lf 33539064504365) (lf 105015306240012) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925349) (lf 765693305077186580) (lf 1925349) (lf 1925349)) (node (lf 8657969249) (lf 134148204101700) (lf 8657969249) (lf 8657969249))) (node (node (lf 417827) (lf 10469572636) (lf 417827) (lf 417827)) (node (lf 15772246155) (lf 12818677828) (lf 15772246155) (lf 15772246155)) (node (lf 109412288176133265261412394) (lf 828753598149492774) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3326251))) (node (node (node (lf 2885787659) (lf 3277173) (lf 2885787659) (lf 2885787659)) (node (lf 1433647) (lf 119858445107246) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 936823494653018120) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982863588) (lf 1044949469739221040) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161436819) (lf 702640710196887568) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669491) (lf 138552827412566) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510321749) (lf 97863783038988) (lf 6510321749) (lf 6510321749)) (node (lf 68727732084845) (lf 1098979471933669432) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127537679366701088780) (lf 1080956277062172696) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1135011022429847708) (lf 127550328922124) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7852564549) (lf 8560090972305744085012) (lf 7852564549) (lf 7852564549)) (node (lf 3482023) (lf 9003056057440805912656) (lf 3482023) (lf 3482023))) (node (node (lf 96218610196615) (lf 8265105201110486532124) (lf 96218610196615) (lf 96218610196615)) (node (lf 6241787917) (lf 134148204101727) (lf 6241787917) (lf 6241787917)) (node (lf 7584211047) (lf 846770192460939306) (lf 7584211047) (lf 7584211047)) (lf 3391803)))) (node (node (node (node (lf 1597587) (lf 3162451) (lf 1597587) (lf 1597587)) (node (lf 57728186064937) (lf 123156577386536) (lf 57728186064937) (lf 57728186064937)) (node (lf 1712209) (lf 7674512142180183867400) (lf 1712209) (lf 1712209)) (node (lf 111225344864161882050265136) (lf 9002902914162754109482) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1140973575) (lf 3359103) (lf 1140973575) (lf 1140973575)) (node (lf 62125695688721) (lf 981901273039798324) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430134423) (lf 1098953083654602760) (lf 14430134423) (lf 14430134423)) (node (lf 16577650871) (lf 9002857882564526833714) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677910035) (lf 7895990169053459496976) (lf 1677910035) (lf 1677910035)) (node (lf 66524279021593) (lf 1080987063388209224) (lf 66524279021593) (lf 66524279021593)) (node (lf 1135030266232520916) (lf 115454224400396) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445872513900345000124) (lf 1044938474891575356) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270351) (lf 16107044888) (lf 270351) (lf 270351)) (node (lf 12027664485213765386246) (lf 6375899184) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9076870068535266164902) (lf 1044916484390289428) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326229))) (node (node (node (lf 9597689991) (lf 3375457) (lf 9597689991) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 954857684640104492) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 891787497708060680) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 990893079265738800) (lf 16577896691) (lf 16577896691))) (node (node (lf 44533509398541) (lf 548916) (lf 44533509398541) (lf 44533509398541)) (node (lf 133603213598867) (lf 138550679928886) (lf 133603213598867) (lf 133603213598867)) (node (lf 16644833492) (lf 91264028819468) (lf 16644833492) (lf 16644833492)) (node (lf 136905775456441) (lf 846777889579302968) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 84626873552489231146975240) (lf 119856431841296) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 103916399583387) (lf 860288693024784392) (lf 103916399583387) (lf 103916399583387)) (node (lf 17248821469) (lf 990906273405468684) (lf 17248821469) (lf 17248821469)) (node (lf 2056431) (lf 1044949469739221060) (lf 2056431) (lf 2056431))) (node (node (lf 2214830105) (lf 7822194192156302082076) (lf 2214830105) (lf 2214830105)) (node (lf 44535120437257) (lf 103361341546556) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899561) (lf 9003001981259928535060) (lf 136904835899561) (lf 136904835899561)) (lf 3522847))) (node (node (node (lf 40134926082057) (lf 3391851) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538393350187) (lf 1135001672419442732) (lf 33538393350187) (lf 33538393350187)) (node (lf 8929206032956583854226) (lf 8560117987306438590472) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 112434676557187077582258228) (lf 7248314416) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1204243) (lf 1008922871206674467) (lf 1204243) (lf 1204243)) (node (lf 11363464596172608782356) (lf 15033172040) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1126020317460381850) (lf 108856349163532) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8255135803) (lf 891813888537444408) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111123) (lf 774704900767711256) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860061) (lf 103360468844556) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990887) (lf 891794094777827348) (lf 1990887) (lf 1990887)) (node (lf 17249018097) (lf 8560280150977884684358) (lf 17249018097) (lf 17249018097))) (node (node (lf 15369347205) (lf 123155772080156) (lf 15369347205) (lf 15369347205)) (node (lf 7315529803) (lf 108864469827654) (lf 7315529803) (lf 7315529803)) (node (lf 16846250155) (lf 936839987327434790) (lf 16846250155) (lf 16846250155)) (lf 3162419))) (node (node (node (lf 13624270987) (lf 3375481) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 138550143057966) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832804051) (lf 74774039003144) (lf 14832804051) (lf 14832804051)) (node (lf 1135043461982748884) (lf 1098993765584617520) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 46730922074131) (lf 9297861653864642740240) (lf 46730922074131) (lf 46730922074131)) (node (lf 135801968320663) (lf 138553095848026) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321693) (lf 891813885987192844) (lf 6510321693) (lf 6510321693)) (node (lf 68726792364093) (lf 945859281344299068) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736230924) (lf 954857684640038936) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516143) (lf 134148203995148) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 7305739396888977145876) (lf 1892455) (lf 1892455)) (node (lf 3227913) (lf 1044956067077619804) (lf 3227913) (lf 3227913))) (node (node (lf 100617059360903) (lf 9150666010240467468316) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315431437) (lf 828737101985054728) (lf 7315431437) (lf 7315431437)) (node (lf 16175194343) (lf 801734196724121642) (lf 16175194343) (lf 16175194343)) (lf 3350935)))) (node (node (node (node (lf 1409359877) (lf 3342675) (lf 1409359877) (lf 1409359877)) (node (lf 10920940896786848227336) (lf 954855485617012776) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 7584096337) (lf 666607518889443336) (lf 7584096337) (lf 7584096337)) (node (lf 132507192074449) (lf 828760191729549360) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11745239183) (lf 3539327) (lf 11745239183) (lf 11745239183)) (node (lf 62125695639569) (lf 1008926169741606964) (lf 62125695639569) (lf 62125695639569)) (node (lf 118211661586583) (lf 81368424022028) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926621122665) (lf 945853783786160178) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3691175955) (lf 79169669464080) (lf 3691175955) (lf 3691175955)) (node (lf 136351858475176) (lf 9298140914424935563348) (lf 136351858475176) (lf 136351858475176)) (node (lf 1135028616763703452) (lf 134148203773964) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1056891) (lf 936857579513495620) (lf 1056891) (lf 1056891))) (node (node (lf 86441664369572614215221262) (lf 123151745351704) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15503909063) (lf 860288695843356722) (lf 15503909063) (lf 15503909063)) (node (lf 66528037642281) (lf 8560181044298291658772) (lf 66528037642281) (lf 66528037642281)) (lf 3473689))) (node (node (node (lf 11208351879) (lf 3490145) (lf 11208351879) (lf 11208351879)) (node (lf 129204361732267) (lf 102266124582956) (lf 129204361732267) (lf 129204361732267)) (node (lf 102158438020456222074355730) (lf 1098953083654111240) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880275) (lf 103358656905264) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907429028706310520840) (lf 13087752250) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 133053390676114) (lf 12482838586) (lf 133053390676114) (lf 133053390676114)) (node (lf 104576584825608357357961242) (lf 1098969576328445964) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283577) (lf 846777892263657528) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10330428900450345598984) (lf 138548129792016) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001260109979) (lf 105012488142856) (lf 138001260109979) (lf 138001260109979)) (node (lf 17248821457) (lf 1098993765584617484) (lf 17248821457) (lf 17248821457)) (node (lf 1958079) (lf 1044950569250865220) (lf 1958079) (lf 1958079))) (node (node (lf 6509830169) (lf 85766739230748) (lf 6509830169) (lf 6509830169)) (node (lf 12101424440460528091144) (lf 111057050353732) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1080992019110461608) (lf 828753594659766310) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3309863))) (node (node (node (lf 92918464454789) (lf 3408241) (lf 92918464454789) (lf 92918464454789)) (node (lf 59927477723179) (lf 9298239971626505338924) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327672045651) (lf 7305757404690416893960) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028083) (lf 990900775847247920) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10134659219) (lf 774698303697911824) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 117661971955796) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 120952453464076) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980598971) (lf 8560226100085774745656) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043618171440365453450) (lf 85766739034136) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570745373) (lf 108858027065356) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990851) (lf 990873288056373268) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 1098987168515063878) (lf 3162371) (lf 3162371))) (node (node (lf 15302197380) (lf 954848888547246108) (lf 15302197380) (lf 15302197380)) (node (lf 5033730061) (lf 114356457824336) (lf 5033730061) (lf 5033730061)) (node (lf 8389501035) (lf 1098969576328691750) (lf 8389501035) (lf 8389501035)) (lf 3326259))) (node (node (node (lf 909820593553129611) (lf 3473785) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 131403384971407) (lf 1080966172666970164) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510330785941) (lf 8560181037701221892104) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147479) (lf 127550597431344) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801155093) (lf 7822176171160722800656) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651826838) (lf 136355548954736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718556701) (lf 1044936275599491084) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672121417788) (lf 1098981670956597308) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914654638229) (lf 4832264216) (lf 103914654638229) (lf 103914654638229)) (node (lf 565315) (lf 105014501081126) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 828743702544842772) (lf 7986798663) (lf 7986798663)) (lf 3178765)) (node (node (lf 1035927981531660455) (lf 8855211866882985787432) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14027415751) (lf 909801896485683208) (lf 14027415751) (lf 14027415751)) (node (lf 16040943791) (lf 846770192997908522) (lf 16040943791) (lf 16040943791)) (lf 3260741))))))
set_option maxRecDepth 524288 in
private def p36173 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c1014f3d88ce3cf279fc46f08ce3cfa844c74d09e641f4843c1bb108605c43d7c7f90f5d42160a586d7087212fa299c5230a65420e2c585c0a10317dc2fa8560a0ff20ec43dc87d10f541f629181bb09e614ba60dcc1b12d60c3c5054c1b862e0c344c34c03a0fa300c0b4816b17e1300e60d8165180541f66088bf902ce318a699c3dd07ee34ca7b9cdb71e9211947b9507b8e5e1cd4389507986fe009c0818797072111563238454a0e341c44cc50778ea61c52788cd8b1e22119477f50759cb235942328e7688ab03bc22a434786f20d1a839c02b00760182426c5cb00de152c11b884d0f9f1fdc3e7507194360c2c55a506f81ca115a836d06520cd41ae0088060a0d31cc438c50678076080a832c5930b1e1d02831c23b06890ab60e782aca0c30a5c53a505f8716039422a505d8dbe0d1a7fec7531ff9416e1c58454a0b321543bdc8350ef5201601480668fa3162c0ff4633900a1f422c0c09904ed0b962c0863305ca152c0f5876d10990d261bc8348a0af0de436f8348a0ab05440c650538bb201f412850518a2610d2666c7450c9e1bf2662c1c301a10a261be8288998315d40f0425f84be095c662825b1a1d095e13482571999097e6608cd304be338a700c2631c01413e2b485a6a09b0a14823c6030bfe1582696cd2d208e34641ee8d42a08f34b482383db1a39412e1dc85690721412611082fd0409411e1f08d2d9a6234b41f98d12816f02dc61880b519a102de05b80b917ed41167cd904514f20c3c54650459f3625f2821c02d021532ee10c820b1975309e6138c3d041a324a820c7470df940fe6e182131ca940f61bc86390c7a0d2a81dc3e307be3d1a11cc3790c7218f41a24073839a01cc11c4801906a200281cc5750cdd1e5641a8794a06f1b1419150358e223e7e24186708f2f200c3fb8796908f0fcc1fa8c068f9715542ab86ea8f1716547cf4683820205c208fc42b03821d3c29185f106ee02641928837107a226443287b10fa2225c3c5886304ea09dc06080c30c32186c11a857d006201bc00e85cb0aca08e43e687cb106a21d43b588470f7a00142a581eb023e1a0c0cf872b02861b441a442758be20ddc14b809904e940ce3a386d30bc613a437f86192063222c446885ea05f148c3a7842b0a6140b606a8790a0573d843a887409e53071c79450298d6e1b243a0502780e608da3ebc23d047e0f4a06ac8850fad033e06a81a5019d409601681dea0470a5448a40cd81420332810c0ef08b10b9e1ba82e6a03f1dd43fe501d8042007468a501b8ae6077280cc2eb1f3d0ad600c8fa5056a0bf280bcfa7003205340d9501591321f42809c5230a6205bc808c839201322343d34f618db61b642b04f29813e034a733ce7107ba399a695cd2b1e7240247944d2b9a560f7c1ee8d3a9a573d841fb8d2a990b31bc64583dd1909403e0cd80c0a01b1b742868718a0170524260500987ca0f7468a50078be20a5430d4fbd81563ef2802c6e1088e134a801cc6f19160fdc6004f6b9ed63ce41fa8d3a9ed70fcc1fc8d149e6b34dc7b583f71e6920fe420883ea0031b5c0a5832a9fff0de43738ffd8bea1d027fdc3790dd21d027fcc6670e2d3fde32380ef0579064631b85610d1219ca0c7c18f034206427fac2cd08de03640824ff38b0600d41cd455980f215642aa825302aa00623bac8870ee93fc62fd86269fdf1d4c3894fed905222643cc4feb8ec21fea7f4c3370365216643a88589fcf1bcc32d4fe58d2e04ac17e4fe38aa20cc415f4fe18c8a1ba415f4fdf88ce036c082479390b61e4a7eec6af0d761d027edc11d0cfe04fc7ecc6ab1faf1e8442088809fab121c0354fd38bf2189a7e8c1a503460a2439d82fe9f9f17ec1444fcd86ea046c34082e90d561f9444c887682271b74269410d8ae6076a035c11300160432034c06b000e01a27e5c5bb1f931ad436387409f8f162c11482f11f8b010c101462b9f82042a312c6250e6218aa7e1cebf0442374a7e0c0e101be06ca7dfc22103b1206e3eb888510d51ee640d87b89f7b18142084e0586fa181414447c186fa0a1a38ec60508291c6e38d872d0e391db63b687c090a31efc404c8351011201644c885c8ec31d84402481b910a213a3e3c8850f8d17262e585c91c091da63b4881a8ecb1d9442847db8ed21f6a403c765100d3eee3a3861a8f77221c3dd4fb98ae63d2a141c37d05053ede3dd88870f913ed644287b89f6721d43e54fb18afa169a7d7c0e508f604427d6c83d1f5721943c54fa9838606227d3c125025200627d2c127024600627d1c6dd1f43054c2694f9f808e080a3b8c7ed113222223b7c5f1083e1d3c2928099038214c441b883d0ee21dbc417878b10c6130406083e50c313e7607182bc8cef017402f80188ce319dc2a886709f373e6c18a8309130d3e6e55a83071331380613382591c013e66309860f1dd53e5e0718f958c7a0af27c9c1a3035206327c8c14f02a60f4a7c7c731070e0e2420a4edb9f1e3b6c1fb8ec49f1f0f941ef8ece9f1b0fdc7794f8b834a06ac0c64d0b9a16343c1fa8f149a170fdc1f98d0a9f130bac18e4f878aae0acc1024f858e661cb412083489f071ccc3968151068d3e0646888a5052e22ca7bfc0e30032157c15f4b17962e183c3048e44962f391c3098f16928b2c5c21089449efb00fc02181b284d309a4132825f1981) (ReplayFast.packedGroup 6 0x45863a98ff0a2bf1cdc87a515d905220dc299515b856200628acc83f0735455e2b985c08fb705340a786768ecf046408b82ad0fb61d9a196c147065945560a6814f00310cb61ab832ca2a7046c09f5151872610528a7c1e305fd45363c480c2a297054482b5149829a041c0c551478a6645168558140a2871cbc39a8718a283121c087513b8eaa44ea89fc0e508f6043a89eccdf19aa0f6c66c513b8dbe1c6289cc225215d44de1ef8e56a26b1a3c3a051338dc60d1c898c6410e81447e01681e09cd3054488f43e39cd20fd41f18e4c9cd3394c1ef8e68a25f175c129512d8dce0d22895c5050e3143ee1ab90faa2533eac41e852ca24f13e4892c7490735448e11d872d0e620d240d590f48b0320f44318fab106e405414f80990be2401c2c08213018544860898ff720b9047e14b811ea23f08ec87a873706910cb636a832ca23b203c41e511b83da0bfc0d78fcea233014c06151178dfe224c41f852aa22b070402991138a6642ac09f511185fe4112887c283051217fc12847898f3a1e22886c147221705cc884d009107214b2883c053018a44167d68532a2073e9417f51018dd2135a868c1bb08560a74044902f21a220f40cd8fab018143fe34290fd8242124287dc14709f206ec41c9009011605ca87cc6e302aa0adc1a550f7813e43d611d87c0a1e720bc3d250f18dfe43be3d78894a1db052c36b832ca1d7052c26050e985620be2873c03b040143963a484f50bd2427684e839aa1c7162c10050e1823a04fa86fc1c50a26150a3d5c7ab027143760a984d4a1b7119c79950d98b2a0e9a868c1bb21a11c8e86186188c3b057437484d48c2f18743918616a1af06ec1cd50d5813e1f02869c02b03bd434681790cfa02205ca866c5710b81432e1f48cd4a19305cc808839aa18f1b7426a50c5805641223d5d0090f3502ee3d487ab0f3a3eac05d819d0271430e860853280cb404c03250c1907e219a85fd00b018542f62fd87c0a17718143e050b98b12170285bc7690ffd42d6858909d8dfe421642d8838a0e340bc831cfad0185413640087b4a09700b4824c57303bd40ee71d8e3107ee3342813c845106d408e3b58836a02700dc01c81b2a0171e3c4344ffd8bf2104a030c00f00c13fe62b7909c9feb215c2a54fd18bf218a27e6c02b03b13cd63a484f9216137c62318d549837338473f82611be11fce3f9874909f220fc85847f58fea210a44fc0ef0c8e0afa44ec0070022044208fc379023d21360e6884c9137412410042b586f60ad23b7c4dd0edd0b960e582e491330df482648978376404a12bc26304ad14be3a6852e911b0c3c7e6488b9ed63cd2443c525210922161f2903a90fb008482548758db63ff22c0c3770b0121be1be906290cb306c8384841853e408a2e6c5cd204d1f5e1c487d6906b14948054833834e3f423fcc0271fe914c63a88ff8846f073411b439b8a4614c21cac38107290dd61c0839a85d30dd417441eb839607aa0f3c1cb03cd07a60e581e883cb072c0f2427786ee09da13cc37704f10abe0e782ae872f0e041cb439987020e621cec381073910ee1c2843a887f0e1421f44c18a4a13023d9c7f90f651fd63fc87f48fd71fe43f547a38ff21e8a3c7c7f90f1d067e420819e904b210441247ad90821eb240ac84110291fde42088328f1b21043c647a190821e823bec7f70ef91f7e3fb87de800b20d40024783906a1e0a40ec8351039218e4328862901f219440747c590ca1f12411c87d10451f8643e87e0905721f4415480d90fa20322e7c88d0b9d216e446888a906322344184821911a2082409c88d10251fbe44687ee908b2264422476b91321daa417c899105d20a644c88288fdb22643f647e591321f9242bc85b10dd1f5643a87d48f0321d43c047d3910e1f4a3dbc8850f6d1d7e442875e902f221440b472b913e1caa425c89b0e55212644e872a908b225c39545cf90ae173a2a5c8490a951ede422854a8f6b212c2a5419f8f6a067a3d9c7b7033d1ec63d9819e8ed71ec40cf40058ed600123b3c76700091d8e3b180048ebf1d7c00247a78376148c2988839111a1e9c0a3817111161b5437e8837216722643f682cd06550cbe1b9832e86570dcc195432d86e60cb225fc525097d123e293848e8923149c248443d870a10f2858c5230a5d14ae291852a8a5b148c29650678446419a845c225211541ce1119072a0d31cdc834505d86f24172837c38b20dd40662ca9018a05f070481740738b9a01ca810c647204140061b990009fe70e047f94fcf86fa3f3a7d1c50d1f453efe0168fbe850b0df4142428b86fa0a2a17dc37b05f50bfe1bd82fe86030dec1804451871611421a5c37906950d161bc834486870de41a1445987161162229c38b08a50e9e1c383a685f30dec17c42fd86f60bf21e9c38907a5115e1c584569f230e247c850af8aea40927f2c37b1fc942b609d90ab90761e7643e879c850f07f4101858f050d42a604f8060a14f009c1c850a58aae19ba3e1c87d0f851f9e43e87e6a14717ec31150a182a2061a84fc1fd03fe001c2a681dea13b19641c8909b900221c284cc48500d5425e3ca8870a12b164c2c586ce814f029c0518018a127404483e439186fe0e42848cd5f1c86059466f4f8582b23e12847c299053624ea22ac38b08a942361be809f1f9d419e01590670a9a0772845c58b2036)) (q (ReplayFast.packedGroup 6 0x9c081902d05592d261388a648edb1db440147918ebe1e425a1d28b16ea0de41bd82b90576156c1be801304a6469459e8b6d16862d245a6827105a60df45314b6da34a2d0c1bc837b05720aec2ad837d0026094c316922916e22e845ac846f06fe2cf40e58b53169208b411785cb165a2db443e857d20992e865d0856f0ad62f3a5d0c37906f62e842b68b7f17d94a4631682baa51f0dec946c6cd06414a2e1bc837b16fd3f9e233862f1fcd2e861538ba0a34b0de41bd91a4854709c4151528988c61962940c6a10cb12e661d58b98a4ff016482c85a4a4fb0a3c5394b5d852e25ea5a3c63b20b52cf65a3837b06fa2d7459e526f95520c3c56d525d8ab6094a929c6c10b75407e80f839097af12140874bab80420e4480f805897470dec1be8b5d844a1f4259ecb4724a649f493f928316ba4a24103822117562ebc59e857b17ae494c5d78b3700662e8a5ebc84f24b92e8e3b08399175d2d761bd837d213e49f49378b5d165a0fdc59f4b5da4ca494c93e92830e7e06c439981a725022e645d1862317ae182c0658b5d01660de41bd8925125e0aa44955281a4de49f4941820724a62cf41bd9281006615ec827884f0ec20e62943c75f01ae043a937d28324fa494c5dc8b3900660ecc10d9289250e2e5442a877b16b20074937528986f60df484f5287a4a62ee493e8b39076615ec5ca820724fe16943058bcea50b0c3c51d4b3d87560ee459e52818d36411292ecbb1175e15ec92e4be7a5022f9a941cbe717924a061fb8b6ca4ff49fc5e4856d17cd49fe2b28569179d49f61119224a4f703743af5279823a478493bcfd7027549d614b8a6aa4e7130c22852718d422a32937c0b300b149b62ad866ea4d718ec072848120b549a60038011021d499e019813500b549961bc837b06fa498e15d82b90aae2f4e008820497430de41bd8bd316fe2e82930c5350869497e3b285a4a4bb2ebc5c983ab24ad496e1bc837d24b3176403e8252a4af182c2d25255844240923b7c14b0dae1dba929c37b06fa49462ca804704090e562bd8394a49f00f41d345eb8c1617aa926c535095d492e3f487a10275492629a84b681a710c40695247927a0a3c53a4b838206425c32c4b7f8c7a0aea5a3cb8316fe0fdc5a352458026043a921c6cd063949062b88672a47f1b1418e523d8c162a2a1bac3b30af600cc1ba504f875615ec827523b8926417a91cc493246f16241d35235890248ce072810ea46318ec837522f8e660dec39e831b0d9d48b6015922b8aea077a914c37906f60aec15c8551244f002c0ef522586f60df4911c03b03f946d62f891b49ffb10c47fe522186e61b54422521f95020d4c55f432f8dae052c197521d8eae16e431151318c8a44c290dc91d08422a2290cc6d50dfd462600c80a723111dbe14b876ea42f022c0dc8172a42b198c3359046a4271f04144823f03e21582908c67f0d45483e3af87910205483683f86aca4171cbc39d8622a41319fc08e8490a40f057437484d2a3471d248d15205837e014c2139146a407026c04e8018a403051c36a832aa3ff0d8c82b51fd8d2a0c028fdc1c1084e14ca8fcc68502420ba28fbc11d0cfe123a3f8c7e70fe143c628090f0a3eb39841d68e54a1e30d5c87851f3907620f443d88630d561ca430a51f18a6647b43f58842a3df13b42738b20a19f06ec0a484e1219e42c27b1c30f1ec547b6187811b0d020ba28f5c59d145d47a62f28702a3cf04ac25151e58da642728f1c1bf027d478633f86a69ec7046c8eb4f2b9a5a221479583f71ec5477e07680e90365477622084b4a3b713d427b84dd13e54766004800f00cd475e3a69113837e444a8eac5b50c49474e1bc8151036547460a88348a39f1cb4313515380a6454a145c1ed0515473630280ab0825472e84d8654a32f04848cb51c982fe3f028a5c365229543ae36b90eaa38f054482e51c58c7a19ca2e2c14909ce1a0a2e1c5c30a9a17128e1d12723833eb4060514d84760d223ebc605217602ac14487d703de07c41d38414a20b070488280c2a04706e407d8053229a05023d8c523023a408c29940b1828e0dcc0dc80b102da02bc05987b10f3a04da058c7a90f4a1e743b580b1026d46ce8d98157057146fe01881eaa33318148cc51bd80a604fa8d9cff723660aea8ddc5d704a146e607d81b702e146de36986fea36b0a5c30c47ef8fde1e6a8d9c64509a546c60148062a35f0a0c1228fa4a35b0ac405351ab829a041c0c451a9855240028d3c4f1037e468a8d2c0e30571468e85891a1a10a1bf2395c7eb0e55467e22c848aa13b1d2484e519d814e0a228cdc38b071213428ccc0ab0511465e34282e6a2fb109c8be51959f7a414c85d51938022042a8c8c1570365463e26a81ab082146363978731230943c60a386d521e205ca8c5c20105fd1e9e27c87a6a31308f43e0518786e61fb43b5832b022a0a9c17e518383da0a14141873b230546160f68289230706bc17f5181847642ee05590baa2ff00143e6517d860e44528bdc04b03c6166411951799f82043a8bbc6e704860d22899c379226545d684290b0a2e7011424d8591074d45160dd80fd228a41f28b8c1530a0e06328b7c0e3021d399e7338e4ea2db153c2ad8672a2d715d40ed516983b2076c00491678a9e093a8adc24122b520c64188838a2cb15d433951638462189286fc75521bd) (q (ReplayFast.packedGroup 6 0x379416582d514c20f7c6778cad1f3a038c16f934d021e1efc22d880110f9298610385510ac634c47568da501663e745d583190ca619445304f67834206ac0654de59e9e3d9c1ef8d489887158c7b88c8b1e7200c41dc8d3b019e02cc48989050ca62eaa608cde71bba10046f283df1979297e07382bc8e571cdc39885750e2a08b410383030ac63bf47e18f1b18ce0ee40188c111e1a184c05c8a5f0e562eaa608c401176f343c1ef8f08947300841dc803125fa4c3402c49ff8386061a157c9ff0c260abc51c8bb587d20fc468242af93fe184c39b87310aea1c54157937514950abe309936f0aea158c77e8f1b1b120ed4013846f055e0e446e987fd0afa083492f49ff976a182c4ff8a3984ca292a4ffcbb50c161cdc39885750e2a27fc1338a39041a32d49b3825e947317a451649ff8c1627fc1068219147237441fb8cb494734dbc2ba936526c6076451c802b18d230441668c42976b1cdc39885750e2a4de45da8bb705364dd25dbca1d06b628125dad36f0aea158c7868efd1e363624987802708de0e443fd87fd1f6a1d948fb82af1ba615f49b982910b490abe77e936f1b12009c2b185751e3611bc1c887ff10ae1fec06a8bb7176a17b40f1936526c63a5431882cd01b20aba9bcca4b13f616845205371823a444a987c3ab26e11cae3298a38855f3fe415782ad0cb61a7c340930f0daa1caa9bbc63101b20aba9b2c5510a9e1cdc9b3936506920bac07582bca3ef08648fb537596020d6c5455373a67e00d49b8c4051e094d9e2a7854d26cd4dbe01681d8a6db027c9b5c1c3019547de7e68c66974303648fb480380621fec40187fd1f6a1df43b28ba0a6d34da413282631a754da668482671e194d9e13e8201001e093a9b2c737068a0d1c13e8079049d4d8e2a8854d05d64a8c00882c0a5db119c9765213a08e484a8a3c1bf228d473e39b91ce8f6306fc3d85107837a441a426c26110994d862e883d2856b157c15a52818ace4a02297c7450a5d3f9e2b58fe6a57b159495e51e589be47928f4c74723d1469e3a491a6a2a706f48a947a786a61e9a836d22520d94cde0dd9336a38307048e052b780464ada8f7c4e123dd39a61b08e68a6bf09849af5343824e4d0a8f3c69723cd4d3610992a0a4030d5c900523b88f648ea8b8c1c522e1449e0dd912690fb0dfc43e45cd839a1732918c02b2699120624092309ffb02847fe535f80de172c11b535d89860f4a9adc02d030a04429acc029021d4d5e2c285870e814d3e285934e85cf1a0417353558ae608ca9a9c36126a308ec89e534f88823e829a6c23120354d2e02b830b23c54d260d481a303114d1e02081b2929b106420e841b12994d0e0f982fe9ea3043c0c44c7f838602740d94c7b853a2902635cc6b18f63d441d98c7e98f731ac63d8c6f075e31d2635d34318d54d161168068a6873d449a18c7e98d731ec63553439ea20eec78f4c7f98fe3cda7a8c3b71ea14d069a083ab07523dba9a0cf5d076a3d5299fc57d03d13d461dc83ad1ea131fe1dd83b11e4531ee63f8c89075631ea63fc3b5075231fa6f1c3b9075a378a862c23121894cf689882bea67702840d95339870e16547b051e788f2479a99bc4e121614cd699a9337150603ec4c75337820203f44be533592ba26f407f89d0a667176403e850d07a54cc62fe8560a3830a5c04c842b238240ba997c5e50e8e1862996c07b09920f4a995c7310e6e1c4a994c14706a21d340dd84e1216220ec41b883910f61fb480486ad20020b340b85327837605c2992c1bb02e54c8e3a691e0a3ef18c4156515d8e9a06fc8ae91f6a64318f433749ed93da27a298fd1e1105221da98ec74d219d4c6e1168066a63308ec8ff53178aa2077a5bac57516e9499e00f9266a4e30b4c938465988ce196298ac22324594c4e116931180564bea987c02707221fec06a80d9055a47b483c530d9f6a1dca985c77d10154c2617582baa60f121428c5305830a01aa981c2bd06954c061389296a5ff18bc32c52fd8afa00c410981e8a5f700ec03350c1a182186297cc63d25ef038c15f52f5845a434a979c57525e300ac0f052ef8dda145a1ccc0350b060e62976c62f212e3f7a975c6cf09694ba60df874d21624b9e83f86aa97af038c0168bd6a5cb04740df874925c742b485852e1862e3f6a96fc00f11354b761a5836ca5b71c4428d52d98c7a0afa96bc87b0d554b56198836aa5a70cc41b452d186020c7284bd0970cb54b3e17f82baa59b00b466052cba182186a964c27103d14b1e0719042a58b061c28c5021871640825d0c5a517420162961c7490e0527b64f684df13cd44f6374815d06910f8e1f1913c9ab332646ac83df1aa94b0627a86a720fe42c286cc04721b114be29184f10c9a14bc95fd07f0d4d4af610c9256a57700d40f452b98b7e17042fc9028a56f0b540b28fde899f1b7426752b58aae080a959c5d907a54ac625b92a90eae1d02957c51702a61482956c5170a424aae0a984d6a55312dc34584aea54f1d4425b52a58af60ecc01983989fcf0b547f3816510e21e547ef52a385d6080a950c57d237d4a7e2bd83b30b4d4a7617582bca5371a5c8f35299848205641a1529783d20a943ea87bca0df130c837529585c22d4a88ac41922294a4e3629034a09b0b845d8502d87ba2dc25d0c29703d12dd6362867296db1b14338410381b2) (ReplayFast.packedGroup 6 0x70c180837113b20a9c389809105ad4f16181834d06324e2c0da81c3132e276407d84f7278e14b298ec2af272a033c50142d789b22bfc4ec82d7263a142457942d793b24cd40bb82d70fc21ea29b3c1bf26cd49f693e893aa2fb046c8be53678d02046c3a693c4940724ec147860514e5240639d81d9000e24049c58f67034606940e1831b06d24d9c18083310506246650c828d14e524065018901051a181448c4a03851e0a643028a02a7034e048478900a78b14cc41d879d0fce21ec173813b059a1a9a9e1c60b1e714ef627d8db4a7774f149e15395a792085c15793bb05220a742b985750e6e1cc49e0939523ee298c534859d277a29dc38984d9221e4f34538510f885e443a9e6c59d0e9617b4212852b107a218c2f38614a72b088439d9394a7930abc9dd829106060c649e4860512f54f26157829d05224f049e493cb838e4e2a9e4c60514c629a45388a65084a1d3c0df811b0a6620ec3ce813b01f626ec0e1938aa78f20ec41c879d201204ec0cc811b02e2272a9e2c6130c1e36e29e1cda90c16369a9e0c60512294efe07f8932a7770a6c14893ba85bb03fc32882dca77b17943278f7aa777181450053b9895e115c25153b78e8a193c35353b5807600e418053b38e9a4ec60df8532a75f048c15f53ad80ae27ea9d5c30714754ea64fd8a33062225ca9d3c11b222507a67db81e89fe71efc4048ff2a74b14d43894a618012298288ed11d0a65443e0e380cc8e570cdc03c910e8c1b1d3497342af94961834157872b0ae64e944b98a33062a3f8e7f18ecca74b15cc2ba873b0e621b3c5264fe387ee33fa306c217055e1cac7f1822d0ae6183463a939f87ee3012306d39f042e15d41578fe3045a183434d831d0e6e1cc4067938b085e10140e184b7096a0dc494d84770e2518367f1860d0c1e4e7c5198a4d12e608b418183191476046c9c581b50386071c4da8a49274703ec9d0d0ad0a654e7e4b9890900a631ea9c9cd4719560b346764fe383b200ac00580070e764dfc18d8f672716068c0e1836926ce0c047f193791f7327ec14a8a3093f304ec0cc816c8e571cac157c217055e292c2b98fb91dd615d439d8f7b0aa615444fc81d5272628cc16382d31d6636e407192f724060af47f183332686042c00c81c300fe100406849f99dd60764016802b1b72324c169821513f13ee69d080ad273e08b42ba87370e62033c9c581c306e21c4c2b9822d192608846f48031040e15d47bd8fb90ac642646dc846f17560eb42028f5aa74315cc9cf822d192635140598908a6c74d8c43f539f8ae615d47bd854d26de07646dc80070056351464980b3273e3d9c9c581c306d24d9c6f4820b13f54d9e2a6873726ce4a8c1a5539f91f2241410582cd1bd24a8c759538ba7164e760d780caa7370ecc1dc8f24855f0abc5255399a0b201626f3c50f0e250abe1578de6a72f31640598d009bcf15d42b9873b0e621b3c6f342af842e0abc6f35395a6f2027c065831d0346070c9698300855f0abc11683030c22184c2ba87370e620c649c980cf014210bc06581c306e21c4c84c8a33147625cc4da8a491482046c07d9113077236629c9c60526eb28c414b8908989b477c22c42af8ae615d42a6936f03b2001c01582ae984f086461342af93f628cc10c8c97183e309c16692a31899085e10b9375055d4b9e9738532a72307b417f538f949a4e36519831512e54dd62ba9374936f03fc4db538b8e7e3d9c99d5389890612da9c3c7810f794e1636284b6a5af4b5c29953838d021aaa96bc83b0d024b5a9c0c29914314dfe484829f13f54dd639b87310e2a4dd29bed07f0a654dd62b9930f04ce0994686530f9496178c52742af842e0abc2ba930f0ae63dec77582d126ea28ca9b9ca4d13f60c5c4b9530f842e0abc9b9930ea6f721ec4305379813e0a0a9b9c7370e621c542b98f7b26e64dd61318d44a6e715cc2a88a4f14660b54165864f1b723acc52683191f394c3e10b82af261e098c2b98d44a61f085c98782aea6cb20f49b1c8630c294c3e2b989fb261e37a41058fcd19254c3e2b9936726ca38649b18a3f064e3aca157c5731e2d085e2ba8217055e1cac39b87310e2a166439d87310d9e182c987936995fe2a2c18a8996a61f166439d87310d9e09943058ec11f872c0457f864f1515085e2ba8fc3055e166439d87310d9e1cdc38a821726ea3a541ad8b030b3a2b7274aca8d0b3a2a0210bc5990e761cc436785530aa21cdc78d8ebf0d42085c50d81d5151a0b1c1698e951b12038c97b82bd268600640ac8349048a497e57f91f7852229d27e1c2af0e62166439d85750d9e292c6f3ca4d0b3a2902683ca33182328fc1a98a4e855f0abc608872a9887341c1ee8d04982309941338d0507d24da420083dd1a0d1cae3058a4a855f15d439582af0e6e1cc438a8207044208b4621840118222ede5db8efc9887081c62193750c260a741488f39191628e46f34c439dfa3c341f58d0e9823098c9ba829d052232f468e8a39180d1cae39582ae8f231e440824a61801e018a395c2070e6e1cc42ba8221045a1c5452586131822310c200872b18ee321c1ef8c068e5707542ba8221045a1cac525861318221cdc10387310e2a310c2008551146629847a78d1d1e5e0b2c16a801d016601c47528d991f3a038c16f934d20861efc0b087830125298601885510772)))) (q (q (ReplayFast.packedGroup 6 0x465c21b82a70c911aa635687210d51522e3888670a91329a41478930a90f24e41478a70a74b1cc439b93a4a9071d24a41547f86b651faa42c48526b54afe3a6865109de4afaa41c4f50a555206328864f144d51fe27a947d8e9a193c295947b907620e443d885b0d4e1c9466641b58bf206d2a3cc3650e2951de03a824ea697046c9a549b981fe03f44dc5475a0124c9a877d0ef02e151ce3298a8ca89f1d14a2786ac904b13ec1c680ff0ca651c423a8825112551c627d86530e0551bea238a6285cb0b9413c540b8122502aa29c4fb071a03fc329945302750a36507828d14d1517e25a945f096d51b621b929aa8d7093c03a80caa8d3378c6ed5467823a51963a491129da73b7c76983ab1d8d4d069a08f4d075e3c9a95fd2bf0a554b5e0dd92d6a8c7168c1e154618e8a13d40df91a30e4a4b02a2fc4412535517629a8f46a8b715d47a75459871a0ff2a2bc11d0271515607f84fb071a04f4a29c47510421e6aa28c09106b203ec27b8174a1bb143486e544fa83a1c0aa26d2770d4d512604880fb2891512e198824ca30f1b548c354498bd214040ba90ef0e0528de07d8a36a88f1d341ad85e90c9e13d438154458e9a14ca894d1290179510e856852c94f703ec0de835d14f602cca1c544189e606f418a874d284602cc8a2542381f60c543a69423274150fe0de80fb011628daa1ed43d287e24241468914a87f23f4a1ed43d05320a4c518543d93f60a3c500543b82560c02a1cc0fb06ba449c27c883b10721e74804813903324c9a8bac4f702ef0d6407d8091221205da54dc4d708ee148251bc35d14f527ae8ba92c2938f28dc4f589c6946f03ec07e8a9a93d703fc4f549b7823a02c24d9ca37136e26ca51bc0fb01fa28daa1bc1bf0a6620e480480fb2742451c0cc80b302d9421e843839aa6174c2c02c54359a721a8469e5433980234e41dc8d14a86318549bd86aca8131094a044ff39fe64aeaa17c7a111024e0aa16c42527f550ae3a484f1216150a607d8419228d509e0e1933a9fdb3fb409f53fb837e4fea9bad27d26e950161c683c29ea3004c0a78f50a7fb4ff4a025425a6823ceaa11c199112d1dd602c87750ec5508618a8a04a83f1d348f8541d90b621e28f8c1bf23e1506e3a78532a8331d3c2955417871a13f407e8d94a82b06dc4e754139fea196aa08c50509a922362ce888ca81f49f49ba8a4a9f7324647dc8a4aa81b0d644ec53fd85224ffc9fe8a70a81703ec0ba54098b3a4feaa03c997280b0a444bd54038e5606caa00cfc102594ff60df85ed27fa4fea9ffc2912792167453a53fd884a18149e353fb8e9e4d9429953f981d606ca7ebcfd7027d4fde3a7842522253f8e7f18eeaa7e725cc5198a43149e292407f8747228d33e676d8d0119ea0f7467c4ec5a7e63b1476783e11d954fce9f98edb1a014fd637b86f31dd14fce1fb8d2ca3bb477425b53f197f631dc1f28c6ca7df160c1ce53ed82ba055422b53eb8e9a4fa609f8fd70d4d4f9e09582fea7bf1214982488d8e9622329eac01100c5385670c8e0d075638529e0cd451a3a0eac69353af9a8a301c1d98d269eb7324c7a583ad1eb54e2e39b873106ca1c629bfc1c10a663eb67d680bca577160c95d520d9eca35141ef8f4a866703ac19951f786463b3278acf150a6a3c320bac175032605da3d3c64f0e8e1ea43d6887b1126333438187250f4d0656220920682831ab444087a1027b05040ca813ca2234834299508f833205c2808c4ab00d529ee27c9127202205da3d3c60b0d490b5e847937f14950abe3a487a6842f181498e41b5a71629ec0da82af042e1cc439d85750ae600ac11186cf278244448fb904527b61cac16b51f7882e1cec39886cf0096153c4d38605049a10bc19882fb23ee4f7c54551f7852247dc532897b1ec629c2888c73b0e621b3c9ea81a322224f9c7cc81c70c0a4f4c9e44833896e12d423b84a285af154c2a8873b10660bfc16b93af05f54f9e67d82671dc1246e4c4829d12364f8a9f2c29d12654f8e14e893ca7c3055433b538b9f9a29ea96fc96b14160c1c5024a7b836a0abc53d82169237238c1878315123529ee53d857326aa153c2a6873f0e621cec2ba86cf27824e2c0d181c306d24f849ed89a706624b7c12753e183da09f482289a7934e340412c8dfca7bf2be457f899726ce2aca55ecd0304ce3bba53dc6051231269e133825b198526264c48a8d14f60c3c4c14989934e0c541848988934f2af418389a6a7bb11bc1708631020549f693e829d052224529edd369052247dc4bd831514c53e667cc8ee10c163b7a9e0c60524fa0a7414893c0a7b30c5c4cb4c23a7b2315c1068c22a7b308641058dcca7af3bac62c83b91d9d4f5605080d0836b4f2c0da53d388322be29e8cad9053a24c29e7c89f06014f3601c84a2a703479c25a508fa702423c14e88fca79708b47e653c995b24f1e1488a6892332464148829b14014f1656c829b141d4e560ae834aa63b011c1004fd98d023f648a947b98afa4bf43dc85a49bcf1cdc3988de6a35f193c95f8532a35b193c8f0472b83561cac1414a03990632541d58c789203011424d83a686670ccc15f41b5836a4e5415793cb14050b5e16b81af235d0b5e39f873b036646b418041b5842e15d49ca82af12020884501931d082e2a2c57c93c506060c749c5834d0e6e1cc439d81b50346) (ReplayFast.packedGroup 6 0x49f29ffc74d06b203eca5653fd89e6510a8c3c0fb036e1d143279186a7d7227c17e53c78c9e1d34a3d50c989ee43229bac11b0d0206fc327936701724faa6f3c605019a181c9ed80cd0c0a4dd49fe94930522179c53a874b0c0e17b46f393c727fe192c20d9430a927033414886050bce527a665c25b19954ff630280cd0c0e179c9fe5375819a0a443029375292629dc2f281b50c0e4f1ca5293ff083610bc7b6549f8c0e06d453593c7294a4ffc1c68f4aa937174c12654938c0e1814066829114ee17949fe53758c0e4dd2a46c11d0cfe51d618a948c82670e34099546ba9263db2a2ec64d230d361e0db8d86a113193ca1844438886128a700ce0104bd225e27b889692af255c0cc9088888f142c223508981fa42224b8c30f12e1509628a8530a7f7046c51d53f3836a076a971c74925c54d8e2c285bea68313cc07e81bd00a6109c296949b10720664a3a5331a6825092961c44d0c9149de392885b1999461e08d86812899453e2849004819b03342fc8a4aa2230bf417d8127040141fe3a480fb294d361e07d92769ae306bc0684971837e511483f89709a0f193c99149718e9a25c213cc74504f10336066897298231d2c32785e326c61a9213cc1bb2951033688880cd0956527c0668279182210bc86f4c11819a2904521841b136a01ac247c0fd071a505c29a8d9084f3290c0668a41149e178c1c684fb083604cea2e8f38819b35c488887370e62033409985150cce1c4a099d111019a04cc1818a4f1492107c0da87310bda1cec45886010bfa158433085e30d9e16649fd4133836a181c3028a4f019a29240df8fb9083e1d3c299883b22221cc42f6873b116218042fe85610cc2178c9fd85990d9e0c642538a3b091e2912066ca330c0a290c52481bf1ae2107c3a7853310761e74a4f81c301fe03346088307146228eca6083030e7629240df8d71083e1d3c2998837202a20ec40685ed033a045408e813305fa0bfc52281e304f2290411a914b113e4a6c1c983be982303343028a4301fe29240df86071f7235c420f874f0a6620ec411879d22221cdc398813b023628ec18c8a4109de0e3423a8d751d96192c0c28714819b181452180ff149206fc6b8841f0e9e14cc41c885b10761e7441b949f03861cdc52786531162033418183071476304409c804b1b0e0d34683946b23a1361e27885e32585304652781bf0a461cec0ce8199266228fc6089186819b290c07f8a49149e13c40df8d71083e1d3c299883b1046194c2398437293e070c97193f325ca046c0258a4514764a6c20280cc9ae329246b88a33136a06fc3a7911101f6361c33394ab083e0d34299883920124cac26c850929724c9a6c3c605136a03ec0df874f293e17b439d8a4f06e213e41ae90b1211e20ec41b883906060c1c3ce9015201228c451d9327033605240a38a47147e44f4a5f82350346453c13c4d71936a29240df874f293e290c07e84f320fa20ec41c879d2012361c519806b297a35c49938199298304e402594a18142032a6b8c1bf09e61d3c83e8839201203f4a508a33296228fc1838a3b116244440da82c305a218042fe85610cbe0acc6b853318e7606d439f87370e62045417e82ff0566419499854bf837e1cdc9938199028604e41a4804b28d7174ca3554bd83465284181874f20fa20e480484f3037e06d439f87370e621cec18388b114760bf417f9065296228fc1599330a963051c1a886829b0f29244da8a4301fa44445278a330e9e41f441c885b09e60d74329837100d64b0c6c5860b0d82361aa50c74f20fa20ec41184f301fa18143038fb92222527c0da873f0e6e1cc439d914512ae423c025811b023a0d3451d8a4506323f949f38f67019e4194202929b086e26cc23985d30c960d24a508357147d4b8e0df80ff09e24b8a855d0ab21614446a4f80a12222071ca57c42f01a144465268a49037e52bc88885ed096e52ec52785e3296152ee39b87310a2a198c38954afa95e2932a5cc149148d50bea17813aa96f11ec6da54a789f2423a888d49f0e62529ca5b81c3222252d6288938d885e150a888ca49037e2934a5b94a7271a444428a81bf296a4caa888ca33149a293c3279110a96f06d4a5394b7136a06dc526874b271a28cc07d94b91bce192c2529279148952e651989b5149a0dc43378a4f0c9e0d742f18f1aa96f293452494af936a06dc9c694af296b192c888c74b1482107c2ce9110a96741fc35454b1a8122902a57c74b136a06dc9c68a332952293c07d94ab069a52b627b908ea9571cdc3988714a9530d74a54508f836e42c441d88390f3a4024847813aa95313e4327947ba8f642c2a53ca43149a06d43398a330ca2293430381b5148216741c68f4d294b16142dd54a38e9e193427886a70d521c9430586f8a9431cc439b8715149d527e303860526e9527630093308d4f1d1432686a6a93713cc07e852d293342ac09c54979afe182c6be549586ba26d2223c4471f41524e29a8f76a92314d49dd548f8202022c657548d81fe1944a2653a3823606fc18393a2a50b07b418c93e6a3e307b418c8232a2f70c1c51950ada50a29324d9c38b0c8e15824bbc27d046525c68f88f6322f64e0a1dfc38d077d123e34281210e6e1cec41587e7091d255e0df80fd215a41f2390c6d7029612fa221c443096d1ab64d9897112ee04044ab448f891e)) (q (ReplayFast.packedGroup 6 0x544c49894090b3a4b9c1f28725106905c62218b5d20c224fca85891d1276193ca9194fd11e203ec1ae95350f4e05c40cc813b289a49dc3cd553f91e20d5c496553d862a41faa9dc5e3243153fea7f8926aa730d441a989dcaa6f0d4c564448f926624c424788f0aa6b14044785533926e05244785531883a4b5aa97c6130c1e3dea7a4cf3b0a6a3d22a96cf710a6a3de2a95c64f0d5221fc43185e30c29524639b873129221c62a94c7370e62549e2878718aa4b49d45725523836e23c2a90c877276d547e0e09444aa3b29dc531835314cd546e0a88361068d54662ce8930aa2f0d4c5635493837e1d3449d893f0c9e524c2f184f5258220e4392951590b61be2a89c41f12753eb67d6839aa4432b6c910898caa2303bc22b550f8a0a1c4aa86cc5b075a3b42a85c91d127a0c544715509862a4dfa7aacf3b1eaa0eb464654ffa9fe2acaa83c9d92a0b0a5c4dd550396020a5c53b53ef806a4fba7f9c2711fe554069bf92d6a9ff0a5c53254fd8e9624ea024c3a1009153ee545829714c54226293908893f306dc07d89f8a6ff1d340298427222a06749bf52d7a5ae2b62a78c5e314ed361e49a867f023a24ec3a588f1123a361c35554efa9b624d2a60d4c11271536e536829715d55306a608af8a0c324f48308afe96bb265c5ae88e2a9830a5c53852d7852e29a2910c315150123de0b588f6a42306342428186888717e422151d7875635d28aec35115913b1601a92969d2b0d4455f49818e7e22f607393f8888722f44cb9429088622f44d3898126d23b1422188bd26d2012c08a8d71082e2bfc8eb8af8917b269c4c081c30886017c39b87310bda22f482294c10fb64b5c0d78d711f4a048c095842f08023a5403f899512fa26644c689910482148c3a6859d131642244cd83670e32061c28a810ea11319fc327922110ee484274acd71082e4114095811502c2012c844874b062a3a545408a89150a50b40df915d0a6620ec3ce880d10f604e41e1921129f6178401392eca113422454652d78e763e62844cafb0e9e06fc299883b0f3a045409c80f3059e03fc9a48ae70a2a142ca7748bda85226040508cc5082e22f44ca897d133226342ce92d71336193ca599482917b269c22189811d8a04540508cc5082e012c2f688bd23ae4b5c8444ec58142331420081c30e7e4cec8e9949704da05f41168ec4a1132b5c544859d21114b5e4d3836725ad42263a58afd29b6422245ec9810142331420b81c30886012c39f873b15f61d3c889811502364cec0a7814d0cee3e6445e54af848201fa4c0d42913014f860ac93e0a853071c05094aea6533afc3058ebc9303110c02594f113024da44cb94e315162be456c942913b13e6611694fe9303110c4c0904506061cec11193e709692606a78874b134e3e644ca897d131a53742ce84250a6620ec43d86a90c9619444c092d726560d8c4ae898b131e4ca4a79c5091325536617e82270601525e03c94d4a5af1cdc398871527121c627ccc44325ae43141168f98a5af110ca78805f0e76105c06380c929b243141168223292e12d49f392d729e603ec9b389d6a9e32beca7894dd15fe110c4cc8afb00961cec3a794fd0606411456d84250a6620ec3ce8139022a53fe11182fea9fb1d3c8a3842515b544768898af8878344741e054fb8bc65022a7cc0eb0ced53de786860b1e1553be57d94ef133153d61ef8d98a9e729e407d89caa9e32a344cc80fb13b553be0df8b0315ea53b62f191e4a9d7178c84e54e989ee5332645d4e90c26182c64554e99912183c64954d7a9ae2a2aa73c0a1081d53965458ac706a22762a71c74d15f1538604e8048a9bf4b1c1b092f684f30c5413c54dd837606fc4ae54db8bc62bf2a6cc73f0c55535e580835d13b153562e98252a9a715c4a5254d184a6533e00982bea99b1d3c847539d83464e72a65c09d024e0122a64c00f000e07cc7d280488887110c0674e8f85923a3aa63cec11ae60b347424443885e110aa62c97d12ba0d744cd52d7a5ae2a22a61cafb15120c544ca4443934e12d40e980cf0e76028420280cb0346128c221838b29390ad69a182b4a98322e44698315114d52fe45c88d30c9e23524c0c981133152f64ca81b713ad52ee18e94b984420c02a5ac7370e62142438c54ad84da0d1c12952d78e9a2a045458a79137a167496b455f82023652225c7370e76157c324844b00313d5e7ab83ad1e89526e31e9038a8931cdc398907709061c62a01c73f04fa09fca0154318e7e526ca3b8fe8a7ff174c12753db8552465a7e1c0790365113622684a29bcf137c53749a7819a18144d385f9280d26064be899b04f225724b1c963020226024d3cfc30bf2379c9ff89a711a206d4a5d949c934f4ffc25b80cd0bf218147e193db21be144c9c5949b019a52b44d353ff8bf203346f3860528622bfc54593db13b24ffc57c5431a8923f0ca188731038e143c9c654499bce17e4066860515fe2a2c9ed89d915ca0d6427e940b0f520b763f082dc9f8717e40668de7286218143988b0115fe2a2c9ed8fc306b65124a5c94b528c22be2a5ac1c3296952e65458b0106b62bfc3a28ae50bd220949e4544996020d6c57f87451f8651244ec54ada86206d429a911f279652a67b38fa8a94f4314067549f86be2a3aa49c74509ea42c26b8c1a31ae151ee471828f12f550c630280cd0bf2) (q (ReplayFast.packedGroup 6 0x3b2260ccc8f182630642318c20991f4dd42378465191d4dd663c846718e14cde25184b09cb741d4233846f1ca130e6317865a986f30dc7279337186930de61c9337075230da61cce5b18714cde1d883b71c954c8e27b910b8376442a973c29512f547d657c829514e122ae45588d1052a22ca737d1f5187239bc1dc8e4ea3eb47d41da83bb186947d661d83b71ca93b7e76f8c3b186e0eac61a4edfa3ea0ecc1dc8e4a98ab3b1c62a83b91dbd4afe2878542a4ef365c1db8c1ca4eb49d46328c5d076a318293ad27507760ee477a52759df60edc78551e184fa4ffa7fcc02708de3fe2795c6472a21396e1d68e5a9cc306ec3914df387ae0fa47264def9bde3cac72a83a91cc137be7278e5b075639ba134cdef04c2391a12ec25d04d237ca856d0ad12e546be3a792ca9bcf379c20f841b15ad44360dd910ca2573b4c1da83af1d851c8e3a78722a1df5374a5e50c9a3be114a391c41f0bce1c8a844d41b0b3a4b2a83ec59d0c3536b66d684631b293f5e0a484e1264d37c66f88d5c9e570ebc1da8e4a9a4b0eb46924edd8e9e1c8a762d0c10a59379e9e98ad8888b12dc22284b49b0f08ec0a88361069134b636a81471a0743bc37f47f581ca1922196d1270fea0cb2666c5831d8926de1b3900c919f1a0418488cd8e9a46ba451c74d26fa4c8a442d53f127d21e6a81835d2a0d20d639f85d304a6525c03a81b285cf0b9c0cc832a8f4f142438943c983820f22341c64d09e2468a247cd2d1e5622141fc83f51e5d11ce8228cf88887421466644379a063b741f28eee8793022c86442dd892e04b216dc93f06ba24720b8c89f2535013e2fc804e829b00d40f5404f8886269c39f87370e6205c48308b5d029a0b6c1b3804f298207142898717031e3e2c7e0848705b9013e1b381bd040e1d342109445107620dc411887b105e53ec18a848f0d06233c4668ae50ca203fc95f84ef0d5248149d091470e4a19f423a84730332045c08c804f0ad210dc2d28fa3109e2bcc3af83c909811a0e18a874d24ea03fc341448f8e6e1cc428a8717090e063a16dc14d088605c45ae906105b653ec24787a72a06193c3a28315106a2b9496b805328a920d60de84a525ae53bc02987e1823a3f5c8f047a7a9f6418414b950314ce1e9c93a80ff29f6540c327874b062a4b5c029859d02811e9e3a585ed094a4b5ca77859d2111123e0e289a70e6e05441b09055068e061c28880e305b90b6e221817116ba053483094c105b6540ca7d93690c9e123ca8b94608d07481496b448f8886269c0b88b5d029a53eca60906105b6540c9b4937529fe1cdc1b08151068e0acc7c081d329390b9624284b685b71d340de8737052e10aca819445107620e443d885b29f60c5432793b729464784354872524ea536c30586f9269e379a0a6c731134e05c42218737091e0d9c16d94c1038a144c0c6818f0e2e121c0a682dd83a2043a16dc4431276110c39889a702e24184a85848f0f4e24b45ae94fd123a1a0ca7f8367040e1cdc2f6873b122a228c16d818f0e2e3e4c97c94bb05f90b6e0df841f288a20dc4179015107621ec41184d90a2a143416d8933126e194407f8475257e052c36b86a927420b742b484c1033a046419383c705c91e9e3988b5d123a0d9c39b8151068e0a9c20f871905b706fca22883b0fc21454499865101fe0b6a341c41f26cd123e22189a702e2542c247834d06c224ec830891d127e193ca7e85ed125a1b5434186fb0c16183ca9546838c9e223c43d912a891f110c49d817108864184a85848f298245c448e893f0d0624b41a9893f126e193c2f184e92a32513a341c1710886269c830950b091e53048b881c5123a24fc327873723a2090482a85d30a2219c41e985e31bc9123e48e949316b905c6221906116ba05c4a7d8683091e01ac57295070f4e03ec04584fd2a6221e23d3c3152982538c8a280b92881123e0b88443091e2d74a83868320c220d4a7d844316ba03ec8308315134e54a4252834d06c653bc3d38ac6906b53eca8380fb062a5304a71883515e626dc2109436936f0d34a5a4835837a13840a49337107620e43ce9009027a02cc0b7468388862d740b8848f29f60a5ca8380fb0d0620d403592750846255e04584fd10f3329429a8ca8906b53ec2218b5d01f6418418a89a72a520d341b184a514ce53bc3d3c527136d1a0e07d90610e960c54a60842b228e02cca80448f88862d740b881bd20c253ec18a848f2a06535c3a2864f2a0e03eca9e92792982536c252806b0ce2523c572448f96ba4184a7d8315037a1d2ca8195070c9e0d7407d92792a7a536ca6084a500d619c4a47927482e3110c49d844302e22474a858b5d2a464184478848f0f4e24b40a3883512660b743d484fd0d0520d62218b5d02e2542c478891d01f6123c41a9061094a54646c34835a9d253023d3c8f116ba247407d950b20c2269c1b187a72a5201ac49986511b16534ca4847a7934e0d8c478906129fa53044ab87a71265123e4788b5d123a03eca859061069a20d4a94806b1266194483e9533091e21e4895d5190d51123e49984fd2a464024410816f08ea0fac247507d8e6e1cc4895483591e20d3407d906129fa53043d38933228a13cc83e86511076208c43d84750d520ee449847a791e2548ca7e94b52a6624dc2709337106e20e4417900902de24dc27094fd0bda) (ReplayFast.packedGroup 6 0x3f0e03a8fc29af30a5c2f8874f2a9610ac96544c5898a1142610cc211af157262aa855b057e4442a00d4011a92347c1f48d3cab070c8c17f43ef8d1a1a5c25943ed87de0fb468e54e381ba560aa00d40107d60fdc7b854019e9e0fc479d53f9a7f20fac1fb8f6ca7f33d2c1f88f36a41f35143508d48875f3bec77a83af1de143362d885b70ac12f3ea0081b287cf0fa41f3456d8ada15a42b78f7a979315542a785ba97830dec09193f9177b1a3417e4bb9a2aa061a5cad0810c452e2e6898535091d2d660e58031026a483a59ccb59172a2cf45c5820b041a2f2459c4b8ba9c62e2c5e78b95219a4d7c3e487bb167a4aec5dc95c9177a0fc41ff8bc0a9c72f3c1bc837d24b2538a5e4d0c5179157361618a8aa9c7538c5de55cb8026002408555c987ca2f3aa71c3e516b1433659e827117150f9e44583eb07ce350a2d3c6c121990ab67e0935881ab538c64c816919a5000e2be82e10422169c4278fb501aa07ac00182acab8f0734037875eab8b0c1ca7f55c3816649faae0c41f2b0127ae3a489eaab7f036c233843d8c5e10f20f4c1e9046d0b9e18482a90d021b54a9087e50fda0b9aadec0ab263956ee0a981c50a0e062aadcc4e5110d43ce02981388b8b139c2e290f3110d56de07f81bf027556d633486610ac156ce1be86030e81056e0e1818c82af056c0ab5187862a461aad8c7590eaa19c2ad7c0fb153156b62418b1cab5756642b083cb09a956a62909206ab4f05743748346ab4b2f842328bd0ab4715c4336415782ae00627ecc30f1fb15686a8b8740ab3f1034207873b035e128aacec1ab09ad566e36e84d6a203057488055998dc21b942b055978142104a85bc56f216d565603d83d2ab27028466255918b0e1a3c2b0558f892611dc261935d0ab6114295ed2bd172d207640e8870ab1b09bc928531b80564c6a940c2d3250154462fc9510ab1356241f583e916e5562e23f906ea16f118c1c890b708771494293862f087556265ad83f117a10e562938394ab0f00ac033558580660e5aac1c635055956063a7839aaaff434c2a690e6aafb197c332949caaf70dec346874085d319e439d82e903c60a22970c1bd00a24b82959c07d256555e62d985ad0ac1382e34586ce9c073df41024c299c06382c1d98c28aaef350469183ab1a3155d647d805312d155ce4bf8051123d55c602b805511c155be52b8a350c9e29528ddc339237555b62aa854f0b8155ae89882ba87b736d46cc83db1b4955a600780a304063f3aa39c64d28e5559e321863f0e8155961359563845e043285cc6cd2171558631c86370e81557e0dc835f011205caaaec5750ce9556e36f834aaab31b4c27286f8aaaf041c08480a6aaab1d5c7f851a18e9213c432986d5234214aaaa9d07d0e521aaaaa8c6890d0e15828cac4352329430e21685f90eb618a2803d0c3200d46f60de91bcaa971d3caa5554f879a1052aa6c7510e25552e0e0842b0a6555262fc87530c4d551e24f8045074d550eaa18a18aa4b54944994a239446287aaa2c5910e8152069ab85ba944b5204512550da43e2b7296bd2d712613b66a868ed8a9f753ec48e554394020a5c47e526b9f461b749358712aa8343647024a2f8032029c01d8288944b2a345128653145d50761a98ac0a0fb1d2c83e53d1a83a1bea6cecd9d1b4d31ee2ab85ba94a74f444858c7b14a54f9652193e515c936ee6dd8f4ca7c729349f18afeaa7f2904a9eca8106b62b72a26ca8b053a2472728d44d1ca639f42378d5e973711ac7284a23944a16745114b99972a2e645cd55359ca639d42328d5eaa67199ca98c5150e3554ae39b872d0c4554a639b872d2a26188a844c74b084a4222a91ce311c6e0fcc71d4e41962e3902a8cc5b70b623d82a8bc5b30b5a3d82a89c5af0b6a3d82a88c7570c51541e2c485bea4ff00cc3058565043215ec1d9927eaa03036c06c8e9ea9fb161492954e382ce05ac6a94d9d9b220eac6ce54db935628741ab8a0ca9af1d3c3a48b00a3eb47d450b54d39cf2397c1d58e52a6f7168430b512b8c2a4dec3514ed39da644ac76683a91da93f9e0118fe6a57f1d5495f54bd837a548aa5dc74b29c5504636e9410a50b1a3494244478dc2111a86ec6dd21b94f9e34b93e6a63b165498e51c786ca471a960c74525811d9e08d8766a79b33fc67b83ab19e946be71c8e31075638ca695c03d2799163e8d7941a861b283c56d830d1551085e2c782169a2734ac1ecc3d907d20fc41eb8d12a947528ca5ad4b507d20fc467a54b599f60fdc76354a39dc23b3c1f58d00a933071c2a15493837e5262698c00b0022019a1eccd3107b20fac7974d319a3a0f546985491941e2b6414a8a68a91f129c927545587520ed4781544f8076323a83ac4eb09ee2c727bac0250125396e20f90c09a2f119c68b4dbb9eea11946dd4df19cb637c483a544da89a35942348d54a89b11b42358e58a1831d3c8609418a88b163c0ff4ec58e9e3b129b2c5d304d936fe3a79365073530c66188e39042636faa21c585288315cc2df53fd837603f49fe5437837e510aa04cbf7077233d29e9ce391c620ee4618537d80ae04fa5fecbfd075630127aec3b9075a3d72591c5a30b422c8a9bac3f51cf135e66ba8d8108c635e283cc0db08ca41e2772cc8507aa0fa46434c8f8b1e080251cc21314713086610846f08ca3b92610ced108ce))))) (q (q (q (ReplayFast.packedGroup 6 0x133ab14c8c5296222e2b13c553001a0782b12c74f029203ecafa44cf87120e2c2675623a1f6449ab10c08b02e522ee1c3838b0d0219fc45d929b118d466e8cd88c8ac3f141c8cd521986ae4862b0dc6052c35587645f86d322022322b0dc387071202ac20a5619870e0e242fc8414ac2f08c485756158bf21032b09c46108ba304a8cdc153233558467a28c731e430ecc79043e387120f8ab07c389091d5836055871cac174b6444f80eb02254e963a88625274a188ab04c54d0aae16b45ca56078c861142b02c41f0bc63b12aded5bd0f81580e18b899aac031af43ae55ff82fa123aafec741099657eeab38456a1430d84850459185fe164434b924eabf310c431254af82b252baafbc74f0b3a0f02afac1bb09c2421aaf9c5a30781279e26e84f709de279a5edc3f707be2f6a7b2c5910d16493a796cf2d07ee3d92af8c4cb0915561e01e9586abdf0c1c50555edabda3ee28f1c11b061e478aaf6c2d7134e3a6a4e3c653138d27ae4f58a8aabd725ac14f88e293d7247414f8a04938f13c44f54965938e25940808982a4db1cb432450fd8a9e49b27f6c685023a3fb487e55e99566265c1838a8aabcf197c3328560954b2a942108924a787579c30993c2abcf3cdc3078f4aab8b071c06855c393360d4c4c555a194362bfc14f893caa330a7c50854f786ba2b2a58bcb1729ed510e13593caa877093c12585d7068d4cfe116922ca36b4fe46a293f9236a34e295cd5c516b946d69fc83e91a3541be261851ca05329ac14a8ae4a00f29ac14989328f6f156c3db4ea7835e0a22420c84114e60a4c49d4ea18bf6013a74dc09f0511381601580629bef02842fc8431082127f62d0874f084a401a4b3c7532145097621191b4800718c4163800284af0d3412f825704b9242e066862291f3242c4b388f900ae237a4b3c05500a6259a485c9fd121601444ba4df58d2e50ea6e4c4c31e551fc67418ce504c237d23e9c2430f931b9c1a547b7847e2262370c353055246a43f891968a7b477c26184772192579424b855b0a7911f623e95e68d931f243e982a4800b0fdc1f28e9b000a1b2403e8df70f6e1b8462291d91c463a9c1118dc88f6f0fdc3db8e990d9200d40198dc9188a088c8ec46e187ee00143db8e990dc2388a364c3f71c4638146e483e51d360fe47508805000a0fc474e82a31bee176499684030d910a8e106860b04ce577c3e487d305453a9e10695df04e21f243dd933e9c0b00141f283f71d360fc474e83ff1d32388c3708c450f9b088c98846e1803a570a29ed32d036500161fb83e51d360fc474e80051b923a8c201858b044a14f4007807d04021f0430f94428a7b0fdc75180051b920f9474d83f11d3a08941fc8ea1167214f43e684010dc23f24402c5d5098e0f4a370c4310b8514f61fb8ea3000a37241f28e9b07e23a741ff822507f23a84201858b1672080410188050986131c26486e1253614f420085732052420a29ec389167214f406481b300563e9229ec0cb273a14f45de84b48f9b0fdc0028dc91d4608943e683f7000a37241f28e9b07f23a841f88e9d1d46162c1c48b3903fe20142638401079614d421a86210e82455c2d99550900b4acc85d47cd87ee00146e48047008600ec1f28e9b07e23a7475184030b160e2459c94c90dc20f4c2a785d52ada4ae45de46e187ee0f9474d83f91d420fc474e8ea3000a37242c584c7080214d421a86212af6455a002c3f707e23a741f28e9b08060fdc0f180051bee0f9474d83f91d42176403e92b3098e4cb4364ce0524b2093c1358346800b0fdc1f88e9d07ca3a6c20087b71d3200d42c1838103961b846b580231d462ce41fc8ea100de1b243108e232bbe1f344048005073a035ca80848d09862012364c06f07ee0fc474e83e51d3610043db8e99006a160c1c081cb0dc235ac0118ea316720fe47508e232bbe09c43e687c9101200143dd839d01ae540495d848d0986081c10484590b863a1c3649566900b559c22c47b787ee0fc474e83e507fe3a6a370c3f71d461b843db83f707e23a741fc85351d411ede1fb8dc907e23a7459c83f91d420f9474d87b7098e10047e488049d3f155c2a885ba8f6f1edc402d5e9096d1ede1fc83f71d4257a428c81850a2e1d443db87350d5e1c523dbc3f707ca3a6c1fc8ea1167257a41f88e9d0802145c3a8906f1d3e0e149598df70b9601bc130851902c2072c1c487410baa1c141e98ea707fe003c2b5862f1d325684a8c8583086a1edc05688050efe311400e8092a0df559c83746e187ee3a8c1fb83e51d360fe47508b3907e23a742c595e9044a57ac2b986e0abd70fdc1f88e9d07f2492475046e18b7e188430f86e10baa1764abd82030fa200fc3e046e18c3e18842c583892aa21584ad087410dc210b428b55e987ee0fe42428ea0abcf18ecaf2c4c308ad578e0f6828882e7051c1ab817282e305c47f255a18ea2187cad055e1943a0a7c49f55df84e24d7aaeec9bd2a722732aedc27125f9576626184809d0b0aa474255d78aae15442e04699892a1a62aeac4f52139574e89882c09707116c0358e50832f04ac34b8fe5060207b419140c58c5e036c5c140bf817e065c06254ed883e53b2ae8d0b108ea208441c4831873620c426043c988420f22a9dc7472a752eae2b483b91755573e2a685570ce90b9e1a982e6a2b31d3c8ac52cb8496) (ReplayFast.packedGroup 6 0x2b3623584651dc52ae634485968dc32c1c5668b0f160a1b8455c46298eae1b343145091801a1b8c373957889cf139c27f84f31655035606a9090a1630d5c5474fad837613dc210808b1f59210642095429ffb135c26886dd0a41393609586971065336666c8e4d07ee39aa7eccae52a3224ca7ebd5eb132d31966328c5d07663bea632c3ad075631927c7c56f07213e061d98ec29e63070c9084e138eae428a6fbccff075633da6f1c7570c453756a348de307663752629cc530756315a6f2c3ad07723b526bbc4351a2534ce27994b099bb1d5c2dc90a298fb145c24748d58906123a469c68d1f31234670584ae899f0b1c26748cb8772384a464c68d05fd231e3a490b0918b37946998f3107ca347a411c74b1045230e68a8d3508c634f245fcc7318fa0eac64848bb8eaa549a45cc0fb1fad22ce3a98622916306fc9d048ab9d42188a454c86b1871229e1d58d54914b0d64a054887a3ae35da439c311062e2a32422c09f2bc5208e2ce8fd88fbf545441c47b1a2b2219a3c3c7510cce1b7c38a476f886a160605084148abf12e428e455da20214722a9c5f11d89133e2b7863129c61f7c4399288887f1a3417d43e382a20d0a1c5c5270a4a10fa1c4c421038244a208fc11f085616021c3c225040505362c1814c82231b3c00bc7350e2900561d68d20801b58bc46580151152230c00b800d09ee0e2c45c8387099e231428c8111071a157a1c3c38707c602841c484150bda3ff4468962f1196005445481bb1186586c4699089009e22aa267d6270f62235426788bf06c60f8c1c380a10712105439b8f8f0cce1c52267d62f1196005445481bb0aa6105c27b852d0716232445c8149107240241a891b9114d0e2eb1788cb002a22a40dd8553082e13dc296883920121ec446a83890716440426785092c5222fa295c5f105221c8a00ac553082e58bc46583e30f622354b0d88b3070e0e2486e88c91ffa23442f884dd002a22c42f390c0802b586c4598377070e0f8c7fe88d10be258bc465874f07121ec446a90dd1192154c26e84170a5620dc29180a1082a005445f86d7108a22ec469873706ce50943d888d506ce0f8cb0d80a1070e0e2420a8015117e4374464962f1196154c26e84171ffa23443a7852b106e20bc39d8017001a0e2c4628887118e128c0d4810f13fd00560e18017002a1574006914b0ede093c28a810f21411dbe1b2815102b5154e1f183870712539a1f1c8a50f6223543b788cb0f0e0f8c289882287c7586c2a98f8107c51e1e3d888d50ede232cb1588c92c36154c7c0838907161e1c66c84bb19b91e1e3b788cb0f0e586c2a98f8119bd1e1e3d888d52c562324b0d85531f02234445988a501321364289850f1152231421181b9029203043c3900902de040445c476f8aa62344452961b1166583c26c91c1114a1ec446a838b0ede23247d188228edf22946fb84b92c3622cc2a988d1114a13648178837202a09d411a85290f62235428c876f229622fa6fbc7b111aa1454411c08b1151154e3d888d52c3622cc45280992c1e1364b1688cb03825854b0c81ab034a06bc461852d107a3eac4118553118a1454454808b1bed208e1c4838b2b35154e3d888d511961364b0a81c10a5a20ec411838d2336116c1c3838b119214642a98187258a03cc39a8471094610e446345538a321ec446a8553001a0d9c0f052c58f6241dc46a519b88b613641c4838b0c961c14388847509ae03cc9624df7ac6202f23d8d6211152587c8cd8df72c1e1ec428588c50ca622e23d8d2e5070e1ec47fe94828f6352fcb0d88b3114a02643d854bfa9064b923d8c8c92c1e4b94b0f919b1bee567c46587492c4222a4376961b11660ddcb0c81ab034a145c2f488b124220d84a5f88bf094e052c46387b1114d466eacf88cb2c4222a426c84df2335587eacf88cb070e0e2420b961529ce2292b0ac417085658544684df79bee583ab0ec25304d9520e2f188d09bef37dc972959f11961d24b0e86ed2c3600542ae83890716145c2f491011162520c129883904da216c1a686fc9bef4b941c485e311a2587c6fb88a4ac3f4b94b1088a90bc62344acf88cb0e9258740e0839b1072216cb1986fca5cb4b94468961f082e5852b0fd59f119613d497288d10e925884454961d2c3e520c41c885b0dfe0d347c59618ac2b0e1c1c49614ac3f1bb4acf961f0972145cb1a9483ab3e520c4655635ab3e232c27a92e511a21d24b1088a92c3a20e442d86ff2c670d34b0c81ab034a4842b18c053114d587e464959f119613d43a4961d0a5620e442d86ff07160e2488088bf06a622e2972d59f1196583c26c961f2c62586c45985f10e92148cb0e8377114e06fcac0909d106e20e4422885b11761be445c88d30ca60b5416888c525ca129c46350c185224302b18c3870712105ca73561fac3622cc2f88607114a3e040e0842b1d89567eb1696211152583c28888c52c3e23241c38389071623442f185352b3e539c46388a50872108c7b4561d87120e2c36a961cac430e1cb1096311ffa2342b10d62f119606ec3a4850102c21bb41c4838b114a1084247839b0a3a20e488090092c4222fab18d62f119606ec3a4850102c21bb4b0d88b3070e0e241c585f10bc6107cae08dbf1072216c4619219117e440428e8f5907563d1ab17c389171558b61c383890bf210b4206562b8a0a)) (q (ReplayFast.packedGroup 6 0x4662b26cd0d2c9a341265eccbd2cfb08948cc4cbd84c609946a29199197a597413282631a3a088c0f68c07077259ee5408aa9060e263265ec26304ca08bc110822d1a3a351465e83b9180d59e67f284b4acef4874a07567594ca0a3c4935673861e2652a2ac29114c94e6e6278eb7075a3ae284bcbf719ea0eb467b4f5b8cee480c03f4f0b99f60ed467a4f018e661cfc31143af875e515478583ab1e0126264c494069903425c0824c2da7c20d22615c3a5096930a67ad939b18ee0eac64048cb985230b44658c2a985b0eac1d68c2cace359c41338d0d07723412b38cf1707723bf2937d26f13193c0ea4186ce98cb31947818ef0a86b50d467d5409a81233fa001c6a10ace000ab29cf6713fd32d665e966f196a594c1338f170b4a3bf2b37cc6704ce2fe2b29cd0d0b4a341265ec26504c6301c6a28cbd1a3a1696b2982910b4932d665a82671ba559b6a8b921cacd7153410156698ea6188c0da89a72102197ca8b520f84c609949078d4905a22a32907c26504c6483ab2ed65d04ca098c6805667abd2599414e8927060e2472b32c8e3053a265ab2eccf304ce3afa4c4d65d13113ff67fe8518acc70c5492f5661976e099c621565da4be0a44b2e565f8ea21c52b2ec30f14c9596e0088a2eacb3129c86c565789321d02309c7350e5a1b3a1afc35f139d02e630980b912755956498842115ad594e2d2829d1471594609681b2ac9f283c14c89309e073c0c1dc8c5eac9b0ee45fc564b856e1582630cf0118c20eb477a5649a90640aa9ccd5610ac10d7e1af8adc8b4b00c42be8219004215a42d248f5801658ca2d2c7b90b4a0a3c9cc48ef884e2a22470c0e300311bde37886f71c91236e47a88ef11c2040446d48ef81fa03fc47748f591ce248407d88f4ac8f070c0a88188ac8b4b6415d81232c6d092615882490031590e7d384a2ac8301ec0d9563f82ae134ab1ec2430bb558ee073812cac731554129563791920bfc2c385baac6b0a4c5315633a2620af2266c4cd27410d061a08252ac630a4c53655f386f242443a0461d913e18748104e6b8e821c4c1bc836c9ccf05640aa80189be7399c6f98e6b07aa395aadec589120156763a681c100aa57ca742c3071d091b961e586e52b3a1052853c0ef0c8e4a727d8c5671f612e862b790a68ff30b345d0479788de1fe43cb8f8e9b63085cade931c9b5b00a43154d939b5a36dc6d884691b2536de22e845f1b3536b66d68db6ac5f4c7492883191fc931ee0d991550c5519b63368c7b0c6e18e430f86210e8131ee63d866c926b0a4c49a4c4daace3132b16c255246158ae2ab85510b7d57d60a495f4ac5315442de481b8c620b845d0881b2501589e0288920ac43155c339561f863212d2401c20d0772200c43e55df80de073401895de920702cc481561b96ba03fca92561984e2182c36455dfa2fe577a8c9c00723255856016848922dd583e0038200ac1312149ac56058ae6089481243878b160e1aaf8c307156157ae50783111319579e014810aab6b162c2df49b18b3a16844d855ab8d9a0c8a458c11d1161567e26395f0ab3747548408626ab331d2488a406180120182a94c5732a51031616981350189564627a84e9153d470e04491c2ab130fe472b425d8e8e178c12e557f8856228a30dc74f0c3555f6255810eaabf4024aaf55798ae219d29a3c045268d435e3a790d6aaaf13d4ae0512182ba4482aa8d1550311551603e85d9049d550e05480188d0707043414831829206ec4185071885607048385529845e4092364c2590d924d7aa93c6dd0e29546631195178e761cc436750bf89ea581283ec1bd00a642fc83e52bb86ce063a2d5c58b0b5315c435d8fdd2ac2175c2b045458b5615142d4458d8b1a5512428c583006a09c41ce88512575003600695e6aa2b0034b04519d801a46723dbc00d0f6d433600690ccaa270034ada54fd801a56aaa7cc00d2b31539e0069590972b00345ca4157801a055a5dcc00d177128be0068a2ea9c70034a9454c9801a555a8aac00d22a952fe0069512a93b0034a8b5483801a5542881c00d220551a6006957ca2b700348ad53e1801a4f823edc00d0fb550fe00694c8a8730034a7c5431801a527290ac00d242946260069188a40700349015213801a484a823c00d208d420600690809133003444c502b801a40aa80bc00d202d064600681909ec300347b04fa5801a3e927d3c00d1f4d19de00686768033003400c4561801a1582a12c59d0836508e30a87290d45502e362866ea807044c1b653a1835a1d02699c1bb1a650f9e20b83e693fb06fc4fe47a78dba1e9a9b3c57129f94b16a0192c4898b190c2624d2d844655fa5e1d58917852d96ac48b6497bf56245ef40a7801a029a1abc3571a59421e0dd9086a60306eca1c52e5837e508a960c1bf25811d9e0e78766a58b174ca1842b58d220ad283fc35d20fd28de0db8a36a5131084a1f5107884e441a83ac4fd20e9475e18a9366a22f1d2488b4ce99d4a00146744f91831a3e4424751c1814210428cdc42d21bd45666fa84b4a2531d2429950ddaab60da2860c14707913b8e6fa84b2963303ec028813c8e3f41ec1804703838a14440c447018e061c7c38047f3836e1fcc9004b0f875a0b841ccc14d0f7e20241cc4b0789264362069c0a101a52c1635886bd0e81096e12d930089db2c644f084ed1629) (q (ReplayFast.packedGroup 6 0xa6c12a80b705ae561c8e680c9013e0df40ee941f23b246ec17b81b3066e414c38e429ba89a02dc12a82d7013e0df40ee939d28221d4419c93c523321e2c38e92c300fa414c2ec93af23760cc42f38ea720ca0a6c18d95e92326003435943398ea20df4346836906620ce4180827d0e81504612a80b705ae027c06581c703ba50441b48323066259e2a26c25506e2077217bc12b134e57b425a82f70a7e1d02a0fc25520ce57b2a08c32110ca091c9e253d78f164662961c2671851483e3a8957aa3c707640ed80072cd50a6e502829b1515453e34b84b49dd306fcaea4ea7a0ca080a746cd111a360ecc5fd40b7816e42ea6cfc46b1b25339e6c9846f1ee532f60788018996b2a24af8899498bf1b8c2b04c15800e596a5f8d1350d2615824e3c19b1f5902deb4080b691a3234425b4967837e271a341d2a9091602e624a84b4816f02e44b380b919ba02da297c1c10d061c9429740b78172077412a90a30eb60dc41b58331182a08cc8c681e304f64dac8228247208a24c405b8bf0982b088418e8fcf035e0c0439790a298132ac4b398afa97e32aa456b8adb283e263224ec1bf11c50a762598541093a06ca122d567091502e612a80b9053a09145f8967f23060954b338c0897e34db414ec02b04460a140da81e0848b095405c837d03ba0da41b886df2cfe460c11981f117e243543e0944d03560d2c12287512c66038cb33829c848b09549f182451813091c5294bf1934e17fc55ec00d2a2d21de37385608b4b30542d2826710ee3dea2d2cd1f1a8e1694604429d996a091c14e48779bd63d3c2d28c968fd334a468f83ad18111c7ea7c92c2861336e46cc83b9183d0b766558bf10772327a123d40904ce4f5a122c3091979075623c8b748173317c12a81dd05ba02e41b29053233208840f6966719f102e68cc81dd04aa0dac19c8337048e0cc462f887705ba5994a2681e3044207c40f681ef04f6599c122802d03aa32d42b080ff27ca1c0c05c94830cc2192455e8477059a3a243788e8c848b09140ee8331289a09541be81e1003215d48e486b399ce2af216ecc5f04aa07741b483710662091c19b83390e3e001c005802b03aa367c11987e9063a1acc16e47e9a3e20d7c4d38ea706010b761be831d04c6520c13f9047265619243f482dd0365367e38f81d504aa317c0ee83690672091c198837106fa078c0f881ed04fa3ba46cf93988e3f095462f81dd06d20ce419b833103c215d40da8ee9233a0044031825503c206d42ba8ee9051206bc8ce855103ba0dc4119871f01e20df4131831d0602065c83d84770962114493994108e3f0a240d781dd04aa0dc41be826321321c7c18e4ee983ba09541b8944d03c608840f68d9f2cce1c4c55e909919cf32d41668e8d04ce339a62fc255013e317c9b58ee904aa027c62f837d03ba0da412391e3005a0754b3f823303e207b413e85612c92411465a904503ba09541b48337266a453c9598cf8a3c709540ee8369048a3ba404f8c5f03c215d40da8e9b044207bc00c80cb038e077412a8369066e4e74198920f01e2524c224847723c5524e0ee825506d20cdc9ce8331241e03c422284af0ea2382a907c0e503ba09541b483372132044c8f1d2b3091d3ba612a809f1b4a317e015822318be07826d2c09f03ba09549b583709a7f11942378d3e9b3f1d443aa80b89b1b559c48dd1df20b502e6b32825527c6246c05c8cbc994f327c6578463194d32fe3878740995b53d46d24ca3993e32b41ee8ca2996b326c1338d7e982b37ac1338cbe8fd3060c29c81c8817347b43f487a1196a02e48f149a1934211ac2368ed093433b2c2378ee891e711a46bd48e591ca365c60e83ad1b3d239647283b907563052472cc13076636321afc6950d22158214ec35f11ca03ec4f1829d11e52396472829d134113560ab84d4a36f156c16046b38ea21accad9800ca15317543a04877927e0a7458040b9a3da1f9443b94bb196a4e0c05c941e996b32d457c4771a1da1dc48db4ef1a9264ec235fc6b30d7e1d02700c3ab1a51349e009812c997b249c14e8ab2996b0a7449c4923883e248a630c0f1014d0d7e54a829d123d0a3618e82638d721b2c3a041dd84aa098c1af81dd2036002470093ff049e092c2eb956d06f23f220eec35f04aa098c700828d005607742a791d9049d0a361af82632d0a0a321afc25504c6043412a826306be32f46308cb5211a5a0cb274cb584aa098c65e8c6106be32d265ec35f04c64c4465e966f2ce257e4b274cbd86be098c65ad68327890d7e1af919898c300ac0ee81b5233a0a2400890a898bf06d4144435f84c609547e68c5f21461d4ca9e82632c9e4db41af4c5f84c64f14988953c84cb31841328c5f07523172132c3b1076e3bc2131c255197a3804aa2966104aa32f47008cb50ae60784004824b06f2093c2eb855527fe001c117965d223e48c413282631a3a301c65682cf15020edc1d68d3b1a4e3f2c1d386212cad32d612a8cbd1c02551465a802b045a0784b2e8575036a59841328263241e352490e82d12d0f2a2c1488a62996b32d4b42d53d2d0759c4b37553d84ca098c68e8c070772351265ac255197a3804aa28cb5045a54f265ac255197a3804aa28cb5044254f6b308cbd04aa4f24b34953c997b59f465e96818446466265ed67f2cba32f4b3782332ce207b4b3d567f8442) (ReplayFast.packedGroup 6 0x419659e9064a75b4eb44b9541fac8e0daa927d24f13195046159831aa80f06340c7802922a94ffe0ab84d0a7e706a403f8fa4a793436c4de407b802601ec988435586aa26f29e2c37b1f4a00640d980eb06014ebe69381b28a3f1474255851ea72b055caca52e382364b8a85ac74921694c46809965090e721cc988831313314c469888a8c8d271a4c2cb5311862e25f2965c5fb289d4b0e1bc81b293e7003438a44db89b627ca62acc5525860eec1db8ecca58731441da8c56a4fb393425a525f83b607642a6960e9ea73d4c79c83ab1ed9031600f80c4a49f0c5c56d524ba99600627c6c37b0ac20d7c898911098873e346215247801e07f27c6c3e51f1947b677e8c6707723c5a8edc0b7119609846145167aa4e1482134c3b91879097e7228c33077238fa12bc25700ca09a412f4cd799c233541d58cd6a1b70d641ad89dc914f35844538d5689db476c276508da4064daa3f8c0650fe137b603289b99bda38ec1308cd0934f0d7c17e49898236492c8f649799e92436c6c84959835e3f1c14446b3828e421a032c25500ca1aca0eec35f06010196032967d12b2077493e495980ca59f44ac4245aac209124acc25500ca16e44d389590eb610b4313495983ba5224a43841903ba51ec03285b9248e089412a9563290e12d44b893e72ce921de2c5944083bb09540ee86b3821a0192355c74b0d550dbe4dc8959020225e2133c5710e0e520212cc34b0dc621da0eec0652cfa1acc032822513120954918939d03ba558c46493c90866033c050936b06de101412c82669313019412a9231273a15ccab193c92c6e16ec4c4858904cd0dbe2db86b50b6240ac7e4836f0dc61b9c8664fffa65640aa7f4c3790e82317e7ff8c5e9c371b8c1a54d298e6a459a359c6b3086310c40674267a12e099c395cecf18b20eb476b46b3ac5a0192148c4b527ce4112069cfe925950196069806504aa3f320dad193236101960698291036a189420b822d044600ac12a8cc12cda269c311872f00ca491c3ad948701a6012c0328a6128f6440c7b19674852357e40dac25500ca06d4a074259a80e1cacb4341b581a6096406380c9285242343598065280e077412a822325e215342a781b50aea184c14887510e26483c46886cf0a2a1cf47b2836927c210540d995451c360d2a148c0652d0e034c06380c9082e0a449e4804b03ba0954a6b836b06e2474c08a890122263bc418382d301fe34a4aa2944b249e10fc555524f894e493c20a42599ae2423403286b32792501c0698255044623249789687036a1cac12c511d8e220dc2785d0950d9e1a34102429195f20a4453846b384aa0194a079429211a034c02e805f04aa269c069804b00ca0774a0393c92d0e598c961931125e2497c2a8857515fe52ec12c84170192031c88e8115036631ec19986b284b34c4403282551e1609641338dfd2a8a4702988ccff04ce3baa961cb5304ce2ec292fc59d24bd459e2ed835ea11b034c12a93ca9c37039cb194e178dd24e52694cd291c2e0eac6a382591c35385e70782591a3d34a669482591c2d24660aa81b301ce0d2a069c91901a640e63a9828e81a724640698e8d8eae0a3e2fc862281a7095448c89a700ca034c311875b290e491c312841728f64ecc41c885b1d1a0a3ca378a769d1b2474a23893e9a4f003c69342479fca4362069c919048e070c0694e199512193c57d4da595ba332e540864f15b5305660a9632848f24640ee8255048e4fcc6d245a58eae5462219c1a70362032a123c9190c0e01940ee8255040e033c9ce8f670866369439d8737036a269c2fb85f50d360dc41b486ed03c24204b34800d001218b41108319080a4ffc1238ccb069616942a28ff70ace214c2518857095e116c32a4da58c461d4c1b8424b84960934004854f03c13496ab09038999734946658d449a4b09641338e18997f4d1c1d349199d1a0dec032927d019e4f2448c81dd048e349465f823321b210141ff86970672123a65fd27d1ece4e74067891903ba09541108319134e369465f83689b4b0dec6d2955b05de0ce4833c3ff091d36966d2833123fa37d41d34e8d80ca49f406793c91232077412a8d25048e49441198cbf06d20de436f840505193696003800f22ce0782692c065279249f406781dd04aa091c1b88cbf880e4daa60ac2f505de08ca5fec735066a0c02395d5e9060e515238ecff71e810ce63848cbe80cb019485d43378e6a0cd417e42f786fa0a143e0803f1d4d0a6e01f82028533003c60a4247a58602de7468bfd07723492032c2470536428c3ab872f0bf602dc03282f7016e091c034827b016e091c14d862521461d5c03287530eb60df40ee8255019212d40958337036501962fd837d03ba0954833802b0e560a2484681a500c9091e123829b21461d5c39785fb016e0a6417bc289035e560a14cc0b70672091c14d90a30ea60a643ad862506fa077412a827b2c9e1c741ff90d9091e04ac17b836f0fd3148428e847722010bde0c182f68e3b17ec851875b0eae1cb41be92c3275e4ac425a91e71c9a1fa43789576848f0ce414d90a30eae02dc1234299943a0a6449f4337866e0daa123c32110ca091cb2743398536428c3a98da48537466405b825505ae027c14d931126d50bde8e981b320a657fa14dc0b704aa0774a26829b05ee1d448ec91bb233209f4abd906c85ef)))) (q (q (ReplayFast.packedGroup 6 0xdec03084af0256556c66c896f2d6e4cb201dc03b26f1133626695ec85835b1486282c09d030324063837b0d1a4ed4b64955a85830184698958900d20324063802b1f9a434c03392fb0a9e154401e803923324cec15e831b0c26545c20a83d3058225bc99685090a164b72715cd611d020b34715533b86f61a349da933b2d930ccc15f833b04d95b1e29a896ead8b120c4b756c39f2a18f4961c0eb01ce4b0c15d5589ab120c7cb5fc87320755aee1fb8e7eab13018466c90ab92de0ffca334f6ba1520f4a7a9cd511c7a0b3470f4cdf9aaa32641fb8d6292df25bc66a95891ca525be4b783f307ea338a4b7ce7b07ee337a182c311060a261a030d0d30aea00ac824896f10e60c0ca8b90cb2b0e5a34acb806092df434c2ba85510a9e3f3401590492196561cb5d8d132d1a012ca51888b1ed646d4a00832306361a34b5f8d710142571466291d91a62565c97d83d326ba1814af387310602128c8fa897929220afc2578f531b3a1e9c305896f052a03ec16a90ab06c60eba855d2e721550a56545829514c55b063a886ce9523267454880fb13bd5aeeb4680692d76432cac391cd292210648fa56bfab0e473442050a98ba242a2b5ad6b51ca142aea6b90ab132d5af606690d51f715aee05095c4ad7303ec09e56b78ba2175413156b5898637c2b59c4c308a55ac63628f9ea15703ec85556af819a0a647dc55eb83864282855c13d037e42aaa10d5eb150121ce439896b2842286ab56d20f06353a9eabd8ea6ad57199481546bf8bae174c35f56a98622263a160c26d24b6389c160955aa447168c9118afead4f488c50c4f038ea23c0a799c3f507e64f02190d45f06411c5e3a887169c4f4664b4b49799c4e276222fc9791e66117c79d525d8a1a063a160c33b24ba0b02b49c23f2d255a9685d90532c195a7eb4f89faad473f946e4929aad4301f413653d994324f6457f569f94760c2c4b95029a0522842b4ed1d91a6228bca48569b82a23cf2b4cc4152d2f4accad39258ac531cec39b86492861519e29a927ca0d7155cb144a2b94222aac185898e93ef38c46a884651c690186030906b145e21024d8c1a7030d26be4d889f70b4626ba514c55708b125be5148a2d1456519c4b75695a862104a927d04705113ae675c8ebd07563ada912d24f141d488e2d0859d1435389e4d5829513750a1e7278e271ce61e5c6ad403ba44a00ec911809f050d5a4e0fc8560ad230d7c881506b801641aab47c73b06015a362188068acdb482c88155f38346061aacec7572be552562dc966c90370b4c40d40c588ce0312418c4e1106151763a2945c8e4701943914c1b80ca306a86dd0db29294cbe213959c8f2f009c3cb4e6180ca3982485c06512151ede2a787b69eff019499742a180ca0a82152c06505492dc60168f7e96672ccc5b854938c8a524a79ac1bb1e691b962fe86e4a1d3048c87454cf86621544135854f299e0942832c1e320c95a2e2c9874096b3007c5ac545d861e51728f9c74b23e54a5e03292968f0f0d8c3c355f7884a57da4b2c45b12c917161a885c4a3430d4c8d0526b8a1a49aa3dcc2130f71033603280ccad130c5c49e4be3803205560aa8be2ad0f09c41c085830c622132b42d13d2041401e8038a10a78b24c41498a68a76b4ed49e25683828e46e2b3ec99515120c4450b56798622266ab3ad0e3000e4122b38cfa505f9599eb338a16a62f263407d89ce9eff4c5c97b4f43805a3dfa6cfc4611b3e3d0a865d67119c6432c66d5671ace259ce72783f71ce159c61f883eb1cad59be2b99082acd7431431256699856165ab33c995062e2beab32ca8315d20d744e84e1998c6390c10c8f129b7b386457e4d9b8c9e03ec657cdbd195e0fdc6cd566388023362222c4b5088a4a6ab30c31515cd59766fc8ec3199a372a96ec26b25b9596e120834aabf317d42fb8abcaa7315cc8404be3aa720d22599cb3d041e08245994b71967a2e4c1058b36886357e42184b6996722da41f983f516e12da65f183f716d1595e5ce8b4d87ee2d32afcd0c52bf159465d88b3907ee2d4ab27d5132aed23d647a81dea607004c0ac9302ac973af47178219189d096e018857d04b5592662883f718b130c68ec8d3100ce12d48098d2b23ba057a611cc231861334671883eb19a1591e4eb8a8906a22b126eacdd5184958b61e9848eac1f09c436455ff8e36549c28c46a58e8a193c352515da2ba2a32a9cc2432c960d1a858d0b114f953dea9c94f6856f09041a382b70ced44de0e1850b0319445e02f86771f4e477c2514f7389ea445a643d49d0d8641da5ffcc8717fe0f746034c8787ee0f7c6434cd999b244da79ec07904a5339e7b98ce71e7a364a370c6e115212a6e54d851cabe3100424755eda3be57eaaeac4f509ee277266cccd907ba0f9466a513799b244dc67155158e921f7c1cd4f01a97e1d0243ac5b90ea63c0490595152cda21d40064a3d92ea28f452855958eb63f4a666c271199928f652a89711479560e5248419148155de31e955caab7032406381b2aa7b18f48884bf197e21d02a8cc7572a295256a4a8a4e9303260415c54f58bf65112a49c335057531b61eb8c6ca91313d452754878a3a123aa3dcedf148151beab09240a8ab52743609076a89f3c3468483f71de9513623784671ded437686e8370895b1a5c2565447898e145aa20c1e303fe) (ReplayFast.packedGroup 6 0x232409189069fe70fac7b484651b513fc697688fc98b331640544fcfa08a4f9c2594c5998b2528a783d4bf1fdd390e24a95fc82bf02a4216815e9a9b02cc6394c8380ca25ca62cc5352769057e0af80a90eb6189c7f8804f2195310692c826c82bf02a4aeb875b2a72189a054c15f1d1a02a2477c8ef1239308e20181b29843116c82d8c2097271c1c5824b338906063a51ec39f095d25c69fa8eef0dea3b9a3efc7490fbe231a375c33d0dd5057e054815f06f610fc464868d024617e4483c7572b3a4cf20afc0a90b7210c40af8305120d057e05485b9060a057c30f94a282bf02a42dc86b5147a0c144b886c10b6616b43ab84310c4e3f2481584172926057c47e8a0f140a25ac0298c5b1882285c50e82cd0e92451a51ec0a90b720c1481d415fa5be31641fb815e92e302a42dc83052946187c2d987570b721ad43a0959d03b6412413680090bae4664129490796660df45c98b3726ba4cec47e41299c92391c3788e42809304a402448df9dea3c1c1ee8f0c84c3019413043a98752320a122c4a7048a467a148cce107722fd2054c291015109866b18d4d04c232620afcbf7041632ca054c431015208cc611815f23324d7447e896b1436014cb248fce82bf4f4c50740a991be095451e84b5091a09aca5180a9040e33e481d83ff12e24e5c483815f07ee32cc67b8ff3198525c681d84310c0e24c44b8909707ee1caa054ca3d11be09ac2b982550c0e17042c493b5207602a484b872b2c920fdc05989709f9f4dfc50b4a3d91be09b42b994a30c42187c25a919919f21764959925929ce3fea054c4b5086255b42e0935d29ce16247e781af10650126054804885b70b6c47849a19c722a024b8d2df2cb923ce4d08d7511e6360246fc4312946105c46f80652075237eb4e84b527ce28f446f8cf920760ffc483d0970166592246fc8df122224344b88906ad3b10c447c968dac922fdaa8ac4f52a293e067668f8118a13a1e1668e86ad1301dc1e9568787ee3b0a9f9c1af27e54ed69da8d019a020fd41fb8ee69a0334041f98cfcac3b023404888f0abe71b7c1b455ef831e4b3438d55ed936a022c4844d059a16341477e83f91df157962428520ab9315440f04d6785960b546b3522f85aa48baac4c7350b2d55e65028a0d06a628729e6c3a100314f16331866b0ac14ed67678ecb07f233d29aed3c5141d4cee029896aa5f7559c22852edad12238a973c2430ac1316662c8dcf041638ea96fce3118a2082c6e54305860a4b7a917c6f325d91bae2eb86eaa2e745cc20a52238e22148265fc589197d133626681b28827104c05490e2a3b34d5c2b0512d86be0bfa852d12d0ac119761af82fa8caf44443e845478cba151c32b47b18bce38ea185c7b10c2d0c16182897d061629e283ad0e30022572235dc6bb0d5e40acab095789def17c476e4ed5917a0afa491c42312453ae6241852089b7139c27884da9d170fac77e4e3995ba0d744e74dfb95b6167c56c488b95ba2b5c26f8ad487db118477b43e791160f9c1f68f4707e234626e6c23f06bd367e83a89e89b2752bc00c4d319a6234640b48c9e9a6305ac0b28d949a5306a4af9417d830605f40d9406180c238e267fc0fb0529339e0ab84d6986310c47dc80cd1d3528bea7c84d28c131cec69445638a9a4292160c96b25ce265a033c8bd003101863048e3a807743140308069085e00ec0148a2f0ac6018403480c9018e00ec01482c12d1a476469880672bce00e4b5791d31862121c91795172ab60a640bc90d304da153c1294c319b9a158e01d80290ac628be698810e8ac721cc191806100d20324063803b00520b04ac3968d1a624bec03395e70072474c86990af16e2158c2a7847b096a34ac39d873d1d365a74aad8f3d18611e1e6738d9308da367a01dc03b00c210bc034403ba18a48b401d8061096e34c48ec92a9095e01a416095872d1a1e1c7dc802b21a633fc7d3854f0aa20c6c25186cf1dd6115c3a8955b02a64fb41b6961c8f0f00ec25b8d3123b201a40158cff145e0c6ca8b42a18faa0a8201dd22d0075057e7618df91fe6372a01dd0c500c200ec6fd8d3123b23a2cb4682c100d2032406395870c26545c2538ed51f72434c2a785511dd64c4475c87510f0e1e9c38a836702bd3ae615e8fb91d725a641364eb9857a3ee41358eb91c2e1164245932d08293bae39e87330d9d3b5601d8dfb1a62545c8ec802b145d3ae61b6817d02a6467a745c06919fe00ea740c153267537ee01d8dcd80d20c6c67fcd3123b201840158fcd21a64bec7d285511d010a5614a8a04910f1afca89403b80d201842178061096a34c48ec83232d1a170c03480c90582561c439802b1f9a434c91692fb0ac6153c2a893e7057a00eca488887186209ac1298eb9214225e40b293cc986335f467f8ed51b9a37ec7458eed2d0e3baa01dd1d900c212d40158fa71f9a34c4064958706fa00ec517826b04761cec6188833031d35f691196a6910f221c6be533b8a163ea2656c3112bdd328e6518b99995a0f941fb8d8e945707e455c42c1a3b20b04698960912dd0b06160958900c21b1436086bd0d6233644b7903b07fe2014a10840117321d0222ecd5508ba3572160cd3105824cec9da8a2b1be2394466c935d0ab65792515ca2b20754ed618d933b858256240348061267633644b783ff2d46493299dc0612d8e)) (q (ReplayFast.packedGroup 6 0xfdc7a2520da41a34be6978f2d87ca3cb2a01c6f318510d3e1a78354a36f481ca014a9f866246dca25455d8aba2a7a6fdc2071afa37ea54fc9c509d62a7a716c52909ee577a603cc07037a24e23cbce571d0638b43cb8d62ac6b58d448e4e918a16063a745ceff1d220b346c14c07893a26525dacbb51d150fa61f48c06ab131c54ac490a498db31b463b4e8b9d16343a786cd3b1b5205947864db99c1a01bc68e4cab9b720fdc6554da387e60f746d156a380ca2932af1c0cd2bc6503aa4fc1ed23314f26a4f93c8ad170334a07837d0e8158ce64c8ce5059a333a24ec1c10939540ea819632ab2301945214e299c5239f24facbf5042632c24e3c4611d91137626e89f48793271c1e45445852629d281ed03d06d94ebe00694832b653cf61838ab6997b1d1437c4aa3a2aa32f2401c56910051376ac884dd154524d67d6819b112d245e49a89168f9707fca2287cb2d1501d61298f3d00ea4ebab4ac7410b2e53e2b1ad635140951de087923328ed591603b9694abbf275c26e89d4a63f0ac498f52dfa7e6232212dc20b04b5200e01088029b1701946c5513784225a8a515c6c125bd180e3018a2a9e7f054c89b46938c021a4a2e9c5d91e7d09fe2e9827ea84b13641f3411f8e9e047a60ac72f18290a7614e92a8a45318f4b2242b7856e0d227adc05f1eb541f63a5942491eb48a447a425b8c16096a133c70d04cd19b62b8866c900715f44014ccd803a577a4f9c42920f927b60328ccc89cb1d444f944db93da136c2724e53811202fa714ce531abe1e5c7144ef9835206bc77c41699ae605ac0b48c9a9a9b353468c56c5a2aa06321a7c359069e2732145d391035e0a2ab5bcf13029e4842b57c109020e00626b9cd731d76059c679540da81a292aa3bc0df09450d5653e83551465296e0328a32921f4664aa2427f84fe51da486c90d083e1084487490d921a108c52d56a783da4f9ab51c6a11f615a762ab86912221597682387c0ac930a5c496473d8e5e1cf26a9d06505fd2c3e1078b0e9aa3354c6a854c7811626ea6b4cd69298d589e15e8155057558463a586149c3f38bc71e82cb1c3d35960fa82fe9aa7354c6b282cf1c91354e16882d31aa5581e830831516b935467178e3d05aa3542aeec8bd057106c60d8873f0821270e0a7807e8abb137427b89c2889315741b640f1802603c422483d283fb1e2cb0681fcabaf08ec858531f9f0a00624a6c67f023a4c7c2484943929a250aaced5e1160139d673a8d5f08ce39f26b6c1ef1ad956560f79188a547002c94e8557254555f60bf8179202555b629f875caa8720d420a5541805255f29eac00b27a9133624b8495099954e617783350e81540e1bc82b8a9ef08f46c24b0d838a061a585cb0b0b3e2c32156c2ad030d539e24d84b485230a4466a54998eaa52628e5d0bb24a1311e1d58c46991b32348e583b5076e32529e7d503127d390e721818ea4c702acaa050f9913243e46c24da79b22369c1dc8c16a33f12948cf46338c6609d2787d3cf09153a4e159929897c7496403e8be29303466492c4281a4c655ac14089809b0b029c1414d6d84fa46224a2cd6d1b0a3c3c1668e9292872514211841f128521e629a878685b753ec43c82da9d63283c7588930a11b42ec959960c973754d42308b9a9c87043c070818c952b3d9c84689fe93cf0394721499d952a2272271c9e709c62672a5fca8315820d444e84eb1853e2b623fac02d24aa1fd26d5c02d22dd35b66d58d6d05aa3ac26d5c2c9059636aaa0ed66521620d143c353f58d961d7294cd2991b654fb61af8c3ea72f145495d476d8eda4d3261fd2c72086037c1804c2f981630d46178797187d077687e81dd0639318614181ab035e318297dc1ab034a061a846c107021242323fac28511320a0c39d8737014e038c3fa52ed814e1f02973cf13021e3e940718300a48b1d1497051eb8e5e4b428e5cc7907763d32858d0b129ee57720fed31d03fa511401f8414a16342c4aee4fe18be221227b7c0a52a8532367b78f3b07723232349c39f0d25308e9968c229f433e3c2b791ca952b06040bd81b2923f2a54211891e9e2700249224ef980fe3e9a19fc1b3067e3b526d9cfa5060134c624992fa98071b74b034aa798062a9c69883b91b6605946a04d9f80224a8a16ec16902d60b72631d56720bd2a9e6318ef907723c4a516d1eb1459287e7f08fa093e35074574499d93ce367a321c99d143e01444a04345a27a3cac1a283430c864fb2271c4e309fa27c24fad591154d13964fa84e513e14b0e2cf91f2a3871b7cab54a09ac4e28227aec08b017d1cf639a873b0e7a2fc2552d2c30579248e4918aa49e7f01f419e82529de7298c53a831512f5211e4238c7707f22fea6ddc2d3140536be6dd8f3f1b5e118c6cb4a0394063d7479383b31e99135ea7c84d69a7f0e348034d17830a41ea653cca71a7e345c68f43d787d20f5c7794e9785a62312697cd2f07ba346a6c5c1c1238535a66c582d3058e35a26c5cd8b058a3a5a6f2d13325ce379296fc487248142967b08714a0574d1c0d9807500313e060328a409bcb44cc8524c5981c64cf20afcc29016e0fe41fb96108153057c11980a918b2057c3ad86231bca545cafc84ab060a55dc21f4de590e63162629cf811bca314a0afc15f0d6a316496f861f20554b7eaca80a8a05716e4182837b087e) (q (ReplayFast.packedGroup 6 0x3c661128231015119b6360866c9dff0b349bb40458936011269fcd3f26b93b8eb518a4914763d8c4b94de9a11a491c1e9416f8372022c0b7491b8bd2246a613cc271bd131a66348eff07723c62682d477095d096ea70825a89af016482c929e84b7096c77184d721321c6c6824ee384b6135c110826d258e389c84c848e89af135c12d8f6720860394ae590990d961ae48db8f6b091d39ee397926c94bb1d3452e487190e22a22134c2691cad31fe08d81b70e9650ba26bc4d7019d310e0e392be89af096c26b94e100d5135e88784d704b60c741108a95258e45625ffc50f0e35135e12d8f67273a31fc26b825b005a07842a78221273a572c9638bff049e3a6cb47831c97ff096c96384d71ece437226bd39d1ece096c771822104da00b40e984d700d63c4c919916f038606349b68e2717fe310c28b91eb13c9310e0e18f670a6a063226bca9520864b1c73d84d718863d1226bc26d1c4e039454a939d1ece0c748fe84d7290d39ee13692c71c4e4e7418e91fd27da39ec12191429dc7096c898806b063a0d849348f1304423d0c7715131a73a3d9c12d8c7f04420c7461f93df22cd3dde67283f71cb131fe63f936b01365aba7a2cc3f06393c76b638c491d5e0ee474e4f0f86aa03ec6414e7b8eaa429252ec74f14b939ae0328a489c834b2413882a10f79096e117825a9ac31ca43064d0b8ea252ac8e1965e97fb2ff45244c33a0f655349684bfd883e292a022c04502592c2e06d86829237179c5804871837e25f2436cd111e3a0f9479242a58c160a9230ec48b092618723bacfa514bd0d5603289b4869f0d3c7bb83548def125c48d46eb8dea1bdc74145679cf61bcc73e444da2621bac3a0428d9ac2355212dc28d12de1134146848b0ace1c6c54a8221091e4664056877521b65514685825a8eeb46649ce80cf03a6074413695f12d2e0ffc2e980ef182a0284a49428d889a159c3ba828d040e0884056845b18662a5486d94ab1d365b34aa2825710d90a363ba844d0ace09b40678cd9051a4aca3bac44d0ace1dd403296cd10db033c54a83ff161629023bac567019e14d42268a950eea1474436828d8a6a567c20083ff051a098c93e486d8fd2450a3bac0cf0a6a09b423b8a9508b6142495986ed044210c48cc826d03a2074c9ce8e41176e278c65188c51502007c90683b90eea1a6c18c965f0a8e1b6436f8871057653943ca95010c16041442cc1651a391dd621884b5063a2a340248df529a2167498f94e48acf53842b34683870200cc3ba41e984e200d40f44655a5ba0dc22b3c44d273a3d9c06782210ace071c255853f0a6a032c18e96cf0916026c04e916703a2006407783008acf11349ce8f67019e159c32a896f091608841b8826b26f20db434184a706323fdc3e48e171c3617262e484588d070db4218831d2ada013c3418bfd1cd51956110856706e20db40e980cf0caa1ae4365885907fe1fa242cc51d0fd21004b4a46558442159c1b680cf273a10c418e95df096a2ff493e8499080a1d02316c04f19b117ae2be81ea8acf11342b383690dbe17acaa6848b096a124c4b780651f025b2c61480b70c163d122f5c3690dbe033cb4c8263019a598a2b3c44d04aa074c1358f0f0d361ae436587a70ace553499586db048a1726009962c8acf1bb422d80cf0672100420294310c5a336446289e3241a159c32a886b10e221b43b0880110b24a9443e8f250b9217aa787c363089a4e747b38221063a5a648b38f0ead330c7406784b524fa12642028338a9c3070ca50444d889a3d9c9ce9426a9a31c5485286db0db21b7ca6891fca927538420a859717c5459e39a82ef20f64b72226d6d10d961ae418c8221089a033c8b3871b2926341686d8d04a927033c21780cf22ce12bc83380cf233252840d2826d273a128c7fb95f12d31459e29a9166889b5b44067844d06e20da436f826308025af2226d6d10632033c9ce8f670442074c135842f0d72113425786931ffe0db412c8ff72926128c2028262889b14d425785190a420ce4202844d28615b4688784b6ad9f0c741b4837117fa1c4ab66ce4114b63362b65c4311495459e8b38518ad7b4cd465156398d8237ea9f8c6c11e4537ee83592409afb37ec6be8a0e9c8323145db82d519452c5e58b8e40a74316341d34e459c8a2a02791ce9f24812ffead3963909ad279682e96392149278e5ff93f0935f36bc10c8c188bd73c8c2f58f24899f0b84267434180f24e842eb8340935b26bc4d689e50b3e278a591cf4f192e0eb47af4b0b91ca319450180b702ca0b544de46a98b3a1aa2511ca2316462c2ab10c4312d7957ce21885c2ab930ae415d93c980165722235c70b0e0a4e821f6c46b07d93b2e7658acd1af53cb638995f30e353ace2a696209d2b23941678c649bff1cf42514dc1a4c64232676ceb31e5a33b22b6c56d1b823d342b58f4a9b8315946e0425b84b63bf26e0c5671e9d30ce6198dc1006237fa6e8cdd11b31391674a89ce9bff38fc6198bab1c8937a673f8c93041637a26b0cd610772302a6e8c2d51e9d096e77d8c5d1ba2096c6ff50dba1b64f22b63d6c718960ed462256c787760edc751501f8042407aaefc53b0eb94f269e48a32a28742c45db4f77947e0d444da4c438e5e1cd48a184890e292ede6218bb69a833ddc68d8d4507e635027bbcf451e960fd47bb4f4587f2) (ReplayFast.packedGroup 6 0x1fae1c994fb2c0e20a2090c601081a0e7c25a8601081a0e7c1d185890b2a0e4c8e08fbd29de048409dce0504650486a6092d706061b1418c94fb29fe2d7424e812121fe3fb4416804b0fd61e8c8cb813b059a323295fd4fb29de4b5c18192bf04c61b1418c84ab29fe2d74a9290ff191a20b432987eb0f464f3c9ed926d0dbe24b295fd4fb105353bc830867f16ba12cc90492bf105254849e7562990825446a888fd10eb612d29b2c57326c93f2e7b08fcaac4f368c31248ab8eb622aaafdd5c312f903c607780f08e3f4f54b04468f8d1e1c7a26fc6d309be42d2af8c18f1369577e243938500d60a745b646f78c761bda93dc1af05fa0a6a724d0b1047653ea375d0e30151159eb14841489db073c93d42f989da38da094c1290dd6159a093c12705f138867108e49058e38ba70fce1f05860b4467855b78d42286aadac31d0646568e11092e6a51b2764a8288f09d831cbc39a873b1d1d2e9637a82d1151d2e3e39f87330c46368c59e81e306f6431494680a88f732cf41bc837b06fa53fca7d87b904e22e445c38b8f0c160aa456347b986f60df4a7f8b3d1d760aa459a8ba7174a159430587b89d770de41be8a6695732ae42b0497192e23b0475d86f11d7d55265478367137954ce1d98219052e1a0aa72c23d04fa1cec0e89102a49311dc9244cb19b8e32c41fb8dc2a9ab388c6aa82cd1cb1103e93191cc84ff103413f840ea96b3d047a784671b3152ce12d832290b321646cc525b82ae115a033d25b00fa019a6c9c8bd28ee364c76a5477917a0bccb208018a89f399c82b5093a12634ca9dfc7112d812ed65da944ea77315cc862926aa2bf349c7e1486fa2be21ba32cc62f0cb118269f9860905fd2e862378ba0a73304d44b95365844a56d2929c57124a54cde23d905ea4d7170c84180a8845708ac01d525d8d1a5b028ecd0d91fca472a8e7c2252ce93ad6117904899e33ad40028cf0a337130c95950b98ae608bc85c5131845a00ea86fc4312bd1434e116825aa0d730c4a1e5027940632347c9c3ff11893c663a982d69d5b15c436084831e32568a6c0cf6b002657ea677c2210645053e0a78cef1b0252d49da8cf90a2a1c1438584010aea5944747c741160a45b40c84d8199de053c5d88ecf1a02528c67c85150e0a1c2c2008b052ac245926b3cfa307a533be0068367002e5b045d14ced9ad226de6b38e8f1b011b3e9f3931d02e1053e00683670d9e41143a8814f02210ca653e90eb150d053e1b386cf208a197c332814f0aaa1b6cb1391c70ea21c6426c83051f260a7465a88752bd21d3c291800d04da4ccc6898417176e33644db82c310e229f45318a7907360dcc19485f105c6409a4dbcced0c163ab467783df1d49053e3678305208a3e4c1b39533029e1b7c38289b69be710d46f949b7831e26dc136414f8d9e41143a883670cca197c2b09065001a0c14119953320d6053c78989ff14c141ae36790450ea20d9c13686650cbe1584832800d060a08cc7c98253238e05447cb8f9513fe4f527c9c65f0cca1d441b392131f1609b4382823f275d1b3e36783672a62121c9cb46cf853a12dc00683670ea21a34367866520d61c147b08f9303ea42bc95d4f939f262322835c00d0ea21a34367865f0cca0deca188740a01b263cb308a829e47411ca6a41ada95622ca006c367001a06b47918f918ea216c42db90a49e470d9c0d68ba3aa6228ae14e84b6936352cc9d946afac3653ea0d6c6c117463a7c0d68a2b257506b628a8f22802f1cbc00b400d8ae600341b395331746170a006d04b17464124005800d2a0e3e42006c367001a06b44d8400d974637ec3578367031e1c14385874126ae4d940064f9186ce3e443a8801706ce34a492e8ba3053a58ac9dc4f9186ce34a492e8ba3053a16f4835858708ae4cda78cc70b0e0a55848ec4c87a39e41da5d1ceb306ce368c97d83671d6617e495d85152a922e8c2b985c10b121054999826c974715cc3a9921d293a321cb2f913121a62e8c0544eb3a096368e1178f18936f3c4c1294513a93a54aa14ed19b053a144c86f92bb085e123c4db90bb2a01363e759857527312e4e48e93bf11c50f8638d94e50e310f6e1ed8da31b2a0f846c74b69863a50fc19149e78e26524c36d86d9219926de3aa92b3201a26dc1b29052853b437c2a087550a260a7438c86db1f210a76289836712de03345b4947717161d5414e8fa313ce49aa14ec17928ee2e2c3aa90df0a2656dc83d8b9308060a72adbc54108063dac0049178a8ef041c2898b8b090e11ec7d187550e261ce483d947706ce05e425290df0a82100c7b5919b085e06cc007812d26de567eaf1896eaa03503c4b754e59d6615d47b054d18866096aa49c6130e2551de289871aa85f1b148e25173835e45caa15ca490122275a9f6cf6726fb1f6c01d4d9f8aa215346cf929ca3673fdc90391b2a6f31c6c8dd954c9fa710b47e95377819a59da96ec1e3167a5aaa964c4d90e014ae63469184990318c406c8c80a53f046c18395b6a4db04748de49f3813217c414b89f2a48f10bcacb51eb823a4df286ec24f21b9470e01d80cea05b0bec31e856097b710c457c4b6197b640b45b051678d16590a2c1d103208900d62c180351c8145669c793b483d3160c0f451318c3e3f74a375059886223f27b1d2b929f53d1632694b328553d0e3a082ef2ad5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38346dc8c7701660074049877f1f6a576c6ee8d9f1d4a44fc7a08ff309d9041601d8b0b1d4a036468e80231f4a3d2c63b81cf04d6076c0ec854f0aa2516c004800b04a20b341928eff0fba1e544048fdf020a3d0422d8ee920b5073e63b8b0b1d4a03640e78d1d00463e947a58e0d1b72395c03282190166024c3bf8fb52bb6377411b826f263a15266148f92846f3d2c72b8e0d1f6a576c6ee87c700ca008c11b85492b8e3fce0198db11e492c2e68e8fa51fe64f2c0ed94cf1c1a36e472b806516153fce68e8fa504aa09ac72b8e0d1b7200ec585c1cd00463d2c63b82190166024c3bf8fb52bb6377485390191e8230a45858f249fdb3d1c77e8f4f0e36374437a89c89fa73d04a5a838501b61e427dbc9a92ca623ea7d8c4b51c9a0c7a7d2c22f2b553e4e3418f249e23124c7884f3f9f265002757c2131f613126b638eaf07725b1c6244f1188ee5acc009958e9903007c6404ee9891a124c1ba8f24945b28b45104e398046007c0138bfa9b7f51347884da794ee2874149893e89af0ecc01984d691ef1bd447b465b8c6215a432d41b19b4e49dc6d383bb0361340e11791568cb7196c84d887c982b33e44f181351945301e0df858e9733319450182d511c92c6623c84b695ab410c96380df177909de2f88276952b3d8438c4a3780164a724c4cfb703c9246646385210a3212dc95487510672549a463c4831d721c2c38292a90e8113b61c284ec912f0de448c433f8e720cfa414c7551fa51dd627888c68d771cec8b9468f814a553a0acc1592cb5127624e8c0683bb4c840ee4645869a507208fc1c1023d183e2b886ba8b8b41d43e845318e763052268c571245112461fb8ff281d703acb6442b78dc60ada22fc87908bd0d5e1888b18861f0c3c4c44281a4ca0a0219fc645067d0abe2ab868e811f1344a1485c509a226342188ad900ca2904a488ad70e9e023c56e8f85139e0abc36e8357157e2a04722931721262b442848531244253a21d1d31715010d5e03284d10862290415785c5227a569ca48808f15ba3e144e7898d15ae06fc56c874f1bce13dc1cd883b0f3a0d5c12082b10566090c0e981d106be456c7d2920307450d5e5408aa922424a7c2848ad0855f1344218949100ca29040478add1f0a273c56a814915ae138456c874f055e2a0472293171bce421a157c4d1086252440328a41011e2b747c28a81262e273c56a814915ae2b643a785c51bce225c05082af034247fc82e92b3258e2e62157c1d10dbe0de4a5080d127c230b415b955b20ba09043ba408f89a210c42e28065148252441578abf011e070caf5905503a20d5c9778a95020e19dc120826c86af3cfc8b795a6828b13e43a781490da657d43078d02811f2a04268898d08622b5c4e7827915b613e498b86ed1c7206fc56c874f14d217c46f385e32aae28dc8438dbf213a259c41d808f010a06640a2872509222b42157c4d1131a10c456b81bf15b21d3c54082af082e183cac989cf262e13e41ab42af8dda0c94a868a8109a226340df85c508622b6415791a1139e2b4479f94ed15a91716268942909a210c456c8065148217141b38add0bc60d8455f86d5069a263456b8de71dd117161a684d1131a10c456c80651482273c0db882915ba0d8c5408abf262e051c87d91b9201220e4ae08ad71fda1c44287850515a201ac56a85c5195e2b4c32884a915b543ee4e7882915ba43ec27b8ad6a1ff199caa650fb89b23fb626888c1885e5262414c9cf0a0213442188ad90e8e1bb44c689cf036e0d3453485f10bc62a0498b8fed28e21c0437f8ad11b4a1c942558ad71bce555c51b90871b7e20ec047808503320514248c79d10562304253882915a654cc2484fed89a226340db843115b2224c41f95c128522b5a7e9c6dd2a1d3e160e1814f045a52827c1c7db1ecd332e9a1801892b316e443a86c52749134696b84d115ae1d6e3ad8fd289a3332c56d89311f024b5c29481c108423e0c4e7895915ba134455488cf15013e0e5408931011613dc6658adb08424b944c64f359e6a43ec55f4ccba5ae4d742dac5f9243913463768ccb1f060d342688a810b6a54327c1cf811f061b5455f836109a216d45404f8395ae24c40e084f5234516d67c182b31f024d747c285af83a24c7a268c6ed15b64b5c9ae8ea1150224c456b8da503824884268834d2a1a0544899959b082e228c56986970c4616d42d78fe889a324c456b81c10dda2b6c2978ad109a2222c9e344d192622b5c0e08adb26ba4b5c0a984470a16566c20b88a315a61104a2f83ff09a13e169ae92d70e5e1d6c9a1830315ae4b5c3ab8adb131a1d4c9ae8add20fe273c0a8836122ee3fb420b8f849fdb18948ea85af0ac13e169ae83611f063e14397815122ee26348eb8aa905660ac40e88f6f00323e941d1c1d31f3215841d1943e92b3003481c48c7837e231a126c24d04a225647e14fbdac8a0f4a6bdc1b70372238a12dc25b063535ce131832299fb29f4a9d8a8e82d305a46b98cfd02ca35ea416d20724b24ffa414d41502711fae6d9831c8d5f027c927440d8ea24ebc78143b5813e484a0d8cc1d076a304a090c601081a0e7c2c491c11f7a58a4300840d073e04842c495108243180420881a5081a0e7c1d185890b2a0e4c8e081b11f7a0484a7787eb09562d74357813b06060c64a7f90ff105a1e8c09e804b257d) (ReplayFast.packedGroup 6 0x69e59e837b06fa082417094ff1b46282a0b5c22f251d036694180d9173a2ce494180d91699044eb2b8b38820b26249af40d981d6469459c837f167a0dec1be85732a52447c81290c504d6368ca7f94fb020a02d406c82e1170e2cd413880b31229036659e8b9f1712036459b4105967a4a545a740eba18a10ca06cc2ab199902d659e904d174d029e29a8483095e10141ff85350906124c24d8499073e029c7fe93890d8202d4a138b052a5610d205ac483270a4e247fe837d06f6069c1bc8739255a1c440a784e516fe176ca1d8f13030d029e23592ae81271c14385906480e7162c32b4071a10217ecb4e94f4809b026c33b803a803f3e947a580a701b201c400f804d012609541f18e0d1a3a36e401d831b18ee0b7c17580731bb9024e053809301b23bf47d28f4b1f9a45ac6e88112803f007c026c04d0126366406c80a71dfa0b246e88ea52456002c96c404d82d631dc06c8fa51e96395c10c8a04803f036401d80931b3201c406c80a71dfa3e947a58c7710b2007c4ad8955059237441098ea5245608e451b8ddc803f024c0538efd10b201c46dc81051b3231dc00f8e0d039a036407586c505aa02d47f689a9138211dc0268fd2820b036419140eb81b240dc7a740b588b60d14a5a409381b24dbc03880a704d901ce0b08325003a4d343df87bd10121e0c7d9809300e602d47978f3907fe4a94792407181b2029c77e8fa51e9634740388f2f00fa05ac63b80eb005a40942a8945b1cae08640598a0505963a946cf8f9d11c2377416f802f0afa07ac3df8dab090a0412075c16b01b2029c7d28f4b01d6044e77e885918ee347472b821901663eda075cd9900e23cbc2ec807d01b2029c77e82d505923744a2d8ea522d61b1431e942f03964c8423c80eb02260f4a0b5c0d9007501c668e807102d6395c06c803b18ee3e947a58219141d05ae89880d91a3a029c77e8fa51e9630a40e78d9926de409412a854d28b6240411b816102d642647a3423798ee347472b80b30432154400e8b3901261dfc7da823705963a946cf8f9d1bba0b7c9504237935223ec7b39426839f31dc68e8e57016634740538efd02ca03cc63b80d91f4a3d2c10c90591f6e0b541648dd128b63a948b586c5285e4c849cb89ac820b13b47a340d9854238340e7822d18ee041400f80f31f4a3d2c1108ddd0afa00c472b8065040e029c77e8d1d10b2036402c87730ef21ddc7da87930f0246fc04982df00e23cbc4878e272566074c7fb91b31e824adc7a781cb890650ba06cc0f31dfa216468e8c77003e3d2c2be8031039630a41dd8f39046e1dfc7da91bf05be0ffc797838300e21d7c06c80db0e3a3a9211bc09300e208da150c1cf045a31dc082801f1f4a3d2c1108ddd0afa00c472b8065040e09c4aed92970f7e1ef49e1877b1f6601642e68c29046f0ffc79741cf845a31dc72b80b31a3904166cc810503a6073c59c802d0d8a121c76095b4839f36641168c771cae029c77e8b391e9e434c68e80b3039e42647a3871b11ed073e1168c771b32347400e8e5701660414053826d005a08846ee8031039601940b081cf0e3654c49998f2f070601c404992870efd073e1168c771cae366459c90d31a3a02cc0538f4f1dfa073c75282cb1239073e1168c771672434c68e801d1cae02cc08280a704da3e942b68f4f005a3d2c1038efd039e135c7928dab01c62ce449f86f51e8e06040bd850b268e40ac95988e1035e0bb4a5782b8839f038c08280a71672434c1368235045a31dc72b8d1d01663e942b68f4f005a3d2c1108ddd0afa00c40e582071dfa2f445e6869d0d3e44fc6d58f41090a0e143178f47143e1bd4276894b0f7e1ed425e84bb25fa17cc2e7884a820b00b472b8065045a31dc11080a71dfa2ce47d2911f259a1544a2d90d31a3a02cc48282cb1d4a3e740718531063230fc48892e70c9e54c448940a7820a0584053826b039e088411b8d99223e4b34a67837106d21b7c9ef904301be30ca11bc0a704d63474082816102ce3d1c88e80a7288631dc68e81cf1cae02cc032826b020a058459c8f4f21a6241416692d31d49073e053944318ee09ac59c8fa51e964dbc0ed81d922d236642a7945b299e002413782511d4a46ec1928eff0fb21eec97e8ddd23c235ca053c0a7226231da053cd1d003a012c70681cd1b7204140b08fa51e96073c6ee82211cae086405980a7213e4c741758c291e4a3a9434180d901ba36647a08217805a3eba053cfa51e96073c6ee8e570432088468e80b3003a012c6dc810504de029c11b82a1042e30a2150ce57016600747f98058846f0a843bb40a79e96395c10c804b1c1a073486a87c1046e366401680a701ae36c42a4423791f603ec46e41cf9a3a3e9472b8f4b042615f40188e0d01663902082c105045a31dc1108ddd0062395c03282071f4a3d2c11b8f4f25261b1468e8f470166073c13589b51982002427687bf25fa09bc125824f06ca43f2276c01d0ef601646149067284908de68e8b39020a192c8698e5700ca08b463b82211bba081c7d28f4b0166073c13580cd120a26d4450823700da01c48dd8f2f04c6414c48883650c9e244a11bc01d0afa00c40e580930efe3ed43af92fd237e035c13782df05562a7c75241cf803a02cc0328e0d1b72576c9c38092820b3e947a58d1d020a36649b7802d204a0954135803b1cae)) (q (ReplayFast.packedGroup 6 0x2a0c2188ae50e9e01944c78ad1084a4ec441d87c315be28442d080570622087a56fc43115ca2b44212898f0e9e14a404f8bf515be012c9b54adfa6e24e9c56f928515552fd64c7830715564a1425749f1813e10c45728a83131e2fd4571874f181a105c56893b11072216c61189d126d6070c734804b0076017402f937d15823e14482955103662ba44f884d9022a1b54a32904105a63bc2611c98f08622b943a793b110761e749d18aab182e284418c8548982f015c18896b8981f0d44b414c0d88622b9404f8a83198a2744035933515c61d3c4c78ad1084a4e8c55584af250a284401d8057182d2fd604f843115ca2b4420d842f198a12a4794806b266a498c8628d9c881f12a4217840e97e701942f28ec48bbb1774a094bf1a54a00cc9854b319bf61d4c59844619cea11846db8d5c97db051c195446d936a06e448442998532018a230ce7508c211b473b4be792de4ccc66c425b81f60c6a05ac0b504b5093605a824c918f02d44634919816a246237bc0b50ded2f3e05a8ec0979b02d4a134bb1816a457a5d7c0b528ed01ee05a807a974f02d46c94b9f816a52ca5cec0b51f952e4605a957c971f02d47e14b89816a363a5c3c0b51d1d2dee05a90d296c302d47564b59816a3602336c0b50cd92d4e05a8d0a969f02d47a14b4d816a4e82226c0b508992d2605a8ffe910f02d44434b43816a577259fc0b52a711f2e05a87ca80eb02d403a44cd816a1332156c0b505592cf605a8c62933b02d44ce4b39816a34c259bc0b51845241e05a8906966b02d462c4245816a0912598c0b528dd183e05a860e965b02d476a4b1f816a32fa2d4c0b50b512c2e05a8f6a917b02d445e417d816a05f235fc0b50d7d2c1605a90a8953f02d47534a39816a445a51bc0b52ab5287e05a8bf0941702d49884339816a0ce2133c0b504cd27d605a8d248a6302d429849ad816a3df24d4c0b518f5262605a8dac92b702d462645ab816a16aa2c6c0b50b19255605a8b04929702d4ab54913816a57f2488c0b5179d241605a917891f702d4ae948f7816a44d229ec0b50a79237605a90c8914302d499e489b816a5202437c0b52acd216605a9560909b02d4701484b816a4642404c0b526ad1f6605a92b08f8f02d48e447bb816a477a3dcc0b520251ed605a889a8f2b02d480b4793816a3f72315c0b50c551e0605a8fc08e8302d43a041b3816a06ca3bfc0b51b191dde05a87530dba4d5a2dcc6250b7200ec31295550b721dda3bcc05113191dde36686eba092001c37544e7816a09f42d544db89b647bc2738b1f09f22c723b9c651195d1cfe1a8831a8e7306f488c4733844a043238eca032806319237ad04721a91b2634f8cf105aa35ac60683b91add1a7e16482cb195d1a7605a8fc88d071cd462f4657a11216742128d608be70d9ca9844ed801213b22e7c09f045a4daa2e6c22103a607441554263816a098a2a4d18303da539474d45438a22063a276c01329ed135eaca919c897b015c60744bb8b3a26c2235d20b016a1d4c78086228867002c15896708827421437d4383816a4d5c832823286ff42c40f590da81a702d4962828901a5084e92c9542841b081c01d8213041a0dfc1fb8c26841b084c10682190416376a106c21318ea0834612437f86fe084c1c1820d17e50e0e602837f9976084e1098ce104260e0cb5d903e84270e0c81f821306fe371a0eac63b03a90f8e5fa8c3d07ee30d21c1cc3b186a30f41bfc3f713e90dee00c824103c10b0e1108d9f03bd041672795df259a3b1c082826b1a2a3bd41bd8c6f019e02cc1bf8e9d058624721bfd0af259a00b42ba863d25ee0df47cb4105a15e081c70381051a2a3ce41bf8c6f203a02ccb0786c91bae09bcb028f3724fe3c7c92883832c2a0f9a1c1c0b5005a15d42438ec11e2659c21bfc231262a3cdc1518dd6820b381c76390af040e345479c93c3227208c46eb8c6f006209c408282df05c23e5c74e437da2b607cc11b437b9c9e42bc118822d22c64f0c763837b2b9a3a721bdd315215e08b4966802d0aea18f497b82371f2d0de6927884084ff4734aa2827e868717e48e68412864b02a4420431b9b1232741fb8d8281d7129c07542ab847643e205dc1b9017605d2150d5b10a8508e618a91ac846f090c120969084130ddc7f041eb84760d0c0d5886e839f07bc6c241a79c3e38820b5c0b521a608ca089c5f9086903ae24983ff0a6a029c30996c1255903666bd94bd12b902d6089837d06f202d492c8b61167102d60b5843101d603642cc837b034e57a4822860b1dd64a2c59e837b06fa2e4405a8b48834f05ac05680eb01b22cf41068b8916a658645d8416b81d605ac06c8b39171e069c1d5837b06fa38147b1803d175d069e1be808e82d703642cc8b3d03c60df411980a908662102075c0d916720df489880eb16620ee404740eba2621cfc39980d90b32188c59e82710afa2ce42b4837f06f20dec1be843329f63aeca7f82a901d62cb459f8b3525222132075c73f0e6603642cc862316722cf451c83b901662d0c3dc40d981d6036459c837906fa31045b040eb9672595c5f380eb039d036608980d925062ce41bf8b3d0e7e1ccc1bd80eb02d6069c0e7826b03d62d0c94583f72a0643145bd8bed167e2e4406b82d308de01bc5ac41eb969e00145d341cf967a078c1be906b1b46503a0b5c16b2ca1) (q (ReplayFast.packedGroup 6 0x2c541c695ac81bb0374193c34500b20f7c1fb8bdc81bb037421d42e5853a01aa06ec00503120ffcaec82e500b20d141fb8bd917c22ea406e8819100e0e5c61f8b410f9a2e12172c189000a3e5c1c28395064e0b92231c9550ce10c9e00295d90a4a149c29183ff25362c44589850700d50b960c480051f2e4be41c285250a4e0c9c90382e516210c9e0028395064d10ee02c834507ee2f921cac48700090e160028487070a001402c818925f218f47cb916f00520e5421d86750dbe1004907443b800a15c45f483b916810e5631e924107170ffc614438580b20fdc1a24327890218f40718f9720be1a5c20089130a7e1af48ee42e587fe4a6a0c4c2e50689039629b938880b30d140728bd117860d1402c8189188210c40028523064e2cec015933f20e62eb45c0837517960e145cb82a3171a01f4200966d085a48746044385a45a00121bacda324590c9e0028bc3064e2f2c6d1861f0c4221645b085550b4d0c9e5e183b307fe2eea0c4c345031231045e1842f000a1004241938912aa1c14a234189a4c22f0a0b2c50702a607140c44059868a03945e18535064e00142418523000a01645bc834513c205949118bb2864f01645bc8bc30a4a148c1ba8535162a142c5848523133e03fc549405997860d141ba832700b10dd61a280e5978e0fe45e8405997760dd400280592c2e2cea02cc005003a00cc072880b0efa2e5c0598059040e42ba1bacbcb0af60e543b0884f17a20dd495e8b3a86eb2f2c1ca8761109e15ec5e58005262a15945cb4345868a2d6a06ec63501ba0e2a1a2c00516ca2dcc1f98b6b0a6a0f745b18345168a121c2918375071a2b5a1a2cb5b068a0e142418004870b0e145b58b7307e62d6a1c2cb5b070a11945b38b650a6a001431d8b7307ba2d8c23e84c324e6004c28b84950e162c2a1c2cb5b16e60f745b1837596ca001429285230a6a2c74263938908022552193c0a7000903962939584800b03941938005068b2dcc1f98b6a864f00145ad40e5800a2d6c0728b45000a2dcc0138b7708de0f745b183750a6a0ffc5af8bef16de0c9c5b390b7075a431459743278a4a148c23b84c31639039600280e516ce00141c28b7708c610ec40b886b0ed21ffc0028b730ad61bcc61c82d105962d545a8952901c62dbc43e9609165d0396002847f01ca0c9c2338b62864f00145ab847f06ea149429184c323363724ac5840116960d145a8886f064e14ec5674467800a0f745b94385a7be2d5a1bacb65000b0014172c2e517bd0396072935a85cb0fdc5e14005986a0fdc172800516ee30d42b585250a4e148c5df8467178a0e14317843b103e20643b487cf100e1f641ff8bbb187e2e041ba92b311b22c945c6929b0b964d7c2a5826f0aee15ec0ff822517950dd61728bbf0fb22ddc61a846707fe1004201800507f22f1c26486e5079a0dd4284853c86eb0fe45e385270a46177c2858375165227bc2f1808b164e10c44a4437597762f1421d881710d62064403862f0a4e4a6c25388d7034637fc242857316f22f2c9408375175a2cec116831e91af30fc5c08527135a06cc1c38fa7179600ac1ba8b3a8bbf2f1421d8819100e2eec61f8b810ed218bc1c2856b0a4e148c29088d716362c8494d86f30bbe17a45d9854b14b209ac0c185770f8221323eccc3507f214d45e34467986a119c1fc8bc688cf0b945df80050a4a148c261853508ee2c72172c3e51869001622d8b77186a1f645ed8c4d000a2f1423382e516f114f67d1891885cb30d429a800518820ffc200924d05ca4aa448c84a3024a14f403e88fa8a7b06145d9929b188214942918b8d0a7a2cac1e688fb805a459a29ec5250a461d44286914b11f6309c56740058a6a14942918c41098637248cd84030a2e146400291c7171a14f45678183064e2eca626c3f7186930fe29393ee97b730fc5ed8c348fb330fc61a87d917b70fdc5e347d98a6a30d4376845b0a2e313420084c70a6a148c3ec84350bc62f6a626cc3518830f941fb8bbe987f0fe461acbd1186a2f641ef83ff17b930d661f8be9186a0eb48628b40986b00945bb83df216e2f745f08c3517cb0fd45f24c358a4a148c61a4c3f804a2ddc292852307562fbc1ef90b708d22f745f08be5186b14d42618b1497df0eac7c78feb07292f5650b829314e12dde5bb8bee8acb1594106925696ef2f545bb43978a4e00cc1d6839697ab0fdc5ea433f8e6a0cfc17e478980a61ce43c481389867474c5964c27864e0012612c50921192cc65988670984734bc7b6440fa052103c7ec413f80a606f441d883d0f3a3eac09f819d0e7127a62cc820c9347268cad789e8855b070c3ed82ac981b22f400c4bf58d8a02d256fc74721e127c648280290195173e21890c529a2170a25eca6b081f103c2e789d100d64cd44c7843115ca2b9c8068ad10b3a31fc555949f14220c8c01d84bc8b9f103c4f88a4315ce403404f843115ca2a0c9b5803b218a2b442e78f850b3a19c4574864f1dd927c6573900d08622b944c7806513e22b8c0df865715a127c64f8806515ce10c45728a83053a19c4574864f0bca3a0a4f8c06508622b9403593350bce358a207c43115ca2a0c4f88a4315be2744035933506b20c6c1b88369081e2b8c20f843115ca2b8c3a786df131e2fd490793a315552fd62188ae50bda398256fcadf081e2b8a56fc9f11486) (ReplayFast.packedGroup 6 0x12d487f84ae812711f4388870d0e0e11fc032848f07ce024c1b180cd2af62cfc8ac4093812611f431e8333057e039c1bc8a37221e0ffc222447f8e2225ba049c47d0e221c3431e809306c60afcb05801308fe0bbc249447f8c7a024c1b182bf0016039c008847d0e1a1c1c2ba81df08fe1284464889b0275128631e870d01260d8c15f80130e22582c23e82f509272c2c247448198e6584c6384093812611f4006836905621c34383863d0aea4bc48b5838308fe50c41ca8b9d0a6111fe6d18b94812700341b4847d0e221c340498b3e88fb18f415e800b16fe0d8c66044678a820722229c403091d0fb6832820086f31c3438394692af509265228a49149a2424abf8a4a84130fb418d418d96d2165c124856082f700247a8400d831a00348b5817a831b06341bc896e800b001410440b1800a02c20cfc005033d1146002876a887700143d9440d800a21221cac70d0e0e1d020ecca4d0cae29020c6c17b072a199c0068065271e07640c693e30c960a744868a531492292c25d897283b307646d188b2872b0de40ec800d02f615d4af7870d0e0e2e1a1bcc1d902f61c2c38285150aea2e1a0ecc17b03b215c4a3482618bf252920ecc00d02f618042fe93c503b2024c789800d019a1cc439d850d161633620ecc17b03b218f42ba943083b305ec130860128d21814006873b0aea4bc40f0800703b21ed496842619a521c449a441d98c0a180439d817b03b208cc3888d290f6907660bd8575001a4b3406687370e621cec9c5934925e633041c18233000e002c96c82fd0f6a17fc2068191a08a40ea049c0cd12dd00360a7817b03b214545ba800d03a208840c881d902f61c2c31b865f10b2013c2768260801b05ec2ba81d90e0a06440068367031a409413692fb01260e5419140938e16155c0498b9506f10e5635f84e483b305ec0ec857524aa4aea0ecc1d906ce41a47c5828883b30d9c0ec826c84c318f432f87ea83b30634006836720d222cc0c8884103a205ec0ec96a1091d07661b3848f031e176491a8d66832306440bd81d906ce00b491a826d1f464aca0edc14f0d8a05ea0ecc00d2072063414e8df28323053c1b3817b1a524e5c2ba86c5064647148b6831d04420644180417b872a09840c681db02f6503c0c69051219505ee0bd81d910ea098428a8a2a84c306340ed82612a010f7e4709670870b5abc2584365807a08ca130c36503b1076e0ed81d904c20d96a718fee84c305ec0a7818d053a09841b29194850f1d444f342618e36076e0ed8d13266642ea0edc1db03b20634828824da9c641da0edc60506721c24387850d217646648468dc1094211f20bdc17b0ea60764117828e82f7063414e843503b208bc116817b031a0a744a181db1ce6356c7278e6f1ce211bc1f98e6d0a2a2b420edc1d90442076c0c6829d049a0d9ca9884b6849b4664a0741db8d9a07643a8829d03b60d9c0e99531295642941108a3d2b11076e3a8824d03b20c640bd818d053a1bb40b0822d0442076cae4932b243a09849bb8287086a39ba143ce510ada38a4617879707e6355472c8e2329aa3202130d32b050a0a240519378849b1b7ca3c41db8d72076418c875102f6063414e95c903b60194066890b14b6243421a83391289076e0ec83192b921454286822d0ea205ec0c6829d02c2076c1268493051e250c76f8435050d076e28a817b031a076a126c453279211420edcdf1150624ccb19808d070905ee12681d903b60d9c0e9826d04421c6ca98802d030205ec6d596b72b6a1d448cc89e4849b345c00b41db83b206340ed8751049a0984a9894ab2cbe549c0d68f130dbe1b6c12883d319b2503c7df828484c307640ed8185265648740c2818d053a10d41f3424d9f2216dc2d886b7030a2d220edcba303b206140ed8f0703b2076c1148185265605fc1b2818d04c22f241264261850a54020edc185265641ec1b281d9031a22cc88f8fbf0aa24bdc18e8301035e567a0ecc39526de0e5408683df0876119c3a8839506ca01940ec81db0012153c1288c1b04c21fc49388323137111f613d817d0e25119e21d83df08ce1c24032896e88cf0e5421d80650e2614340ec81db0012153c1e98cd888bb144c34e443b87be0d941ca81d903b60434004854f04a227ec10690bb24bd0f7ea5583df25f61f04a988395031a0a745f382d7035a515425b43df872a45a412b810d24be08344fd4397913e37c21cac367001a1c6c0d68367031a0a7413693331aed0e166f88a42868b2e6c22e9534831b070ca508345031a061428a95930076031c156418d83860e147c5818d26fa4daa1c2c96f068a03ccac9841703860a741b38179179a528408a804b00ca10c47358c831de21d3c525424bad02092a1a2c34527da3ea21a2c51503860a74a5090c50076017c02e8bb90e221c3c5bd88d0836f4aa419c413d80ca24242188c8301fa06dc1a2830300ca39ac279852d107620e4525879d2012533409e804b1ece05841a6845b019a019486d8a5b1a6628fc82e86df0566483c8b28b9e868b0c0c0328c831cd64fec9fe43279a72182c69d418988f22d1a06ec2eb288101666d185ba800b062400285350875001621d8059031200141938401118d016621d83850a16143406e818900b20d14002852307be0fdc5ee8b7d07fe130c5ec95a516120eac3368be8870b016400285250a46)))) (q (q (ReplayFast.packedGroup 6 0x8947e3820302564ed4a51848524990436112858b0086080c17990e31f8e06bc825810d02fe26dc6b4826b217a4d920bfc1af0ae6139c021817f21c5139e825858b0086080c17990e31f8e06bc3be84e70bf658e23bec573021a26dc6b4826b0f8242f49b144e78b16183c598417fa10615c427386612cb905e60bc817f03651dce822831d27691dae2aa854f00b104ee09d8f548ed306fc3a68533107620ac904879d0cfe43841d9860c8ec31a7440480588e631d443d344458d8e1ad4222418fa83e063a386c6cd1b460c8a35fd5712ae91ade34e805887db0fb4106466da8be2192314c87324ba0c12310d52520c253ecb0d8772866b1d0419a88a08bbf070caa845c1ad5a0c8a02cc0590b81169e4c185e31309167e6528d9107ee36a2278c4f11afd094619e82508b07162429dd2531b46169a278cd7507ee326a1d4c671144a01ac65742d78ca632ba0fdd5150e4a4b020a5c065029610c4525814b007601940fd910f149107ee03289fb190606fc3a783a9082e506c41d879d05ae07ec0a584311f7209bc25e8c831862588413d803b00ca3e0402b936b228a26d20fdc06513f607ec64184a7148a47ac7c042d780ca4ea20fdc1fb1cd60b5c20f814b086211b60328a4a85af052c21880651496019416b89fa8753470c0a542d780ca052c2188c8326e607ec73596a3037e167ca0d92c3107620342e18c8300763e0402b939f28c507ee0a5803b221d052e0a581fb2cde4664a1e414b82963c6448582d683f7052c78c82d7019a1174311414b88da052cac88f81287a129c931803b05ae1d5c066806523324234b52868f0dd207ecabd82632d3e314a0a5c46d0752105c0328a4f13f6242429d8a490e920704278839b10761e747c0814b14764d2c4b9414b80ca24244fd805503821d241d4841709e20e6c41b882f05ae1d5c066957b0da2160c2cc85b30b5a42441e094f9147e0e4c52395b9029612fca368a448b0703346f182d68a7701944848a4f07523e0427d838d007614d46a6446d80ca25cc0328a4d08da293c326890913f60ea420b831700a200ec29d8a491362168c7c0453b8a6e193422d83a9082e3e041c684fb0b463d243368c7488db564403293730a7626d42368a4f12e601944fd890900a229343a283a9082e3e042d18fdb148a12945248a7b146514ee03289fb00ca23e47c0816126e656441d484172d46168c29b8745115e22b4484897325c229142528a492226451c4d8937f022e0464327802301061e4229bc065149d0ea616b80cd075218a419183a985ae50f4aaa83a9246212862b9926a8753189416b4333884a506a0ffc1ff04190ac631882cd1ff10a4629b853b12bd07f66f481fc82770ccc1db83a8811b0a440468621060601cca959045056204ec0b883610482474209dc08d0562004c18180732416177c310813b208a4d0c91084312a1607440e982910d7e003420283ff094209ac1bd8bb713c6014cafd42b1801a0c0c03985df0c420a4404690451fca526c905934303a21afc4708019056205c41ff920d194649c479f4365860607441118582827701cc90586210bbe0c0c218813a852318842ef830300e610c41488365241622ac35b813b82764d0c822413ba0e604ea35bcedf24410d9631084b4852343641b2408d8d6e177c181807324164d0c0468431060604ea046c62106061adc039938f00ca10c4a8585df2416446c696808d0522488235fc0730c491ade3109044882744a43a484128c6b14d4956462180e63a322efc30300e600344398757241654642d290a30c460c142fa85cbac9e4442039cda300e621ca2ddd603143901ce2e585b30eae3acc6d1803b060602a42c5800d0bbe1a342dd957b29f201cc310844d177a09ac69446218d1a16cc2c58da30f8249ec913890680e71a342c58da3040201cc01f86208b7716cc1818da3007602a42fd85bb191d188634685b30eae162c6d1957b29f211343e096748bbf368c18245cb9b4600ec18187330151171646483048b77001c0ef457b8e0a1c2c3a045778386063c08496c48997132c5ac45659efe0d6c81891e88a972f5449c445588aa4f9c7fb453d8c2655ea29dc0fd020225fa29bc0fd01fe26fa292c03b1875148e2188523218a4e747b38bcd08021b3429290c5091e42644628cf9182a328c169897c8a4f01ac0e189f08a4b10c49b345238ae65292286cffd091d07ee2d985ad0eae1a7435a84a7212253e46e087cb03f6438a20ac1ff0b8a3e320fdc03f03f6111420a44c38e6a1a2c5a644a19ede10544e193cc86cb368c2188365027511fe3db969088fb496424744458e8253e458543b18eb612d21a4c09326410cce79d8f27076231e2014c02923622e4408542ef8cca197c823920e85db511450d42bf940a26ac1a88a0c831b15d4049863d031a1b7c15f93090016004c357912f034b09b40f0418d831a4bd4067418d81260d2417784450c7a1d447c4831d05620c8c398872f05da06840d18a37038e0694117833306f60634660824318561582199c75105da071c004833285df0d2431e82bf05764c2400982ef0d5e3c8c92c837986f21d021a4c2ed0342024c31e834904da0afc00581e0888b072c38c42ed8c7a024c05096c3165a0bb436f81b306763d9c616803a86f31c2c2474333863a0ac41918677019e18f4339831d0396123c1ff938081cf) (ReplayFast.packedGroup 6 0x349c0d943339ca213146f8428b8d1a440a11cce871da1059e3a481330dda08e4029842722fa47ec0b39301107a0c0c9c793a9136a3eac51d87390d1a067404c8ef1146203cc302939103da0a2c69492d5087d08e60df813306664ea41838a3b121208e421285e3217e3bdc2f6884514610cce0df813304720ccc212883d1212218c2f190bf26f63bdc39385ed13f628c4a8a88450c96034405a8e3a8473292c218890882cf109c09f91fa8267065c3278315026651840328197026609e44da81bf04720c543278745069a242421391fb240a5664a8488cd106e03cc07f81990e4a20bc5218e9102ce291c3ef83e5098104ce0328133149108e621880651496065c18a864f00ca04cc25d8a48826704cc032938f032e1d1432784c3047229142528a43149603fc2ce81410096014c88789088473065c327874500ca04cc9c780cd0472253444083930f4249b49238908832f5a8c099c527032e12ac0a580cd026613ec90e93e48267149c0cb84ab02960334099921d08d904ce303841b0bc604cc9f24527832e034488741978a4e39ac2d4819703860344a5045a98e92052c0668065015a45f451d83190d1a46149bb452780ca26d407d835d0a4e1bb4735837120fe0c6c181830715aa28ea293c065136a03ec1ae86ed06e2404418d44c38f2e052a128c14b0f2e01944ba8251011a55bc52a806514a2295ca9f946084a301944da8a5514ae28d40a5897504f21e5c52842498296527c18e40a3849204f40a580a327c6320c18c87b5023639ac181806514961d3c88a8a52849304f40cbc0651211028e09e8e6b060601943d98a5b014614dc00689b514a6320c07d92051211028e34d86ed0eba04f41818249027a052c066831d2bc607b40cb869701460a143a085d704a1092634d8e6b00ca193c48481c1049104f67c0814b019a3a6c110814b019a211474d908b01a2052c066884500ca04f48568c5318aa071e1ff8cf8827b03440a5813d019a3a6c0f881ef21aa027c0e3827f0ea2003462984c311ca4b3484c8f2c898701949cc427f8ea2436426192dd1c15071e006806504fe1ab42938c1d038e307a13fc6670e624acc4f1413d827a320c06687b71d36078c7c0843100ca292c4468a4c827b320c09e84ab027a052c0668e9b03e2435413f85a9110e53422d4c14b019a3a6c422908b027a09fc3db8065094e2904931917b18a509fe2d480cd1d3604f486a965904fd16a63db841708620194735804b0236535c8bd9112827b027c293813c81971e0433b80ca827b04f47c041c78c165b2a09ec0d104de12f40e387b7013e4dac032843117fa02b44da80fd027a01948bd84f0838f09bc25e838d0296033474d81f121aa071c2d4842f00ca4f0cb6541c784de12f43ac81c7019a435404f84a90efe498c43c827e8f6f03340a588450f6b019451d47b38e96292a3cbcda311550cae36a82a906a60caa37dc03b00ba4c6a352c5e30e8e193c3528c110c2a1c9437d46a58c9e1ca439393d10d491bee81886fa8977109425d416781e613640b395f08ae315c402c477d8c7a024c33a404188ee48ec2ab8901247201044ce4775805a44fa3b6c0a92a0d1bfe3b6887c8da315cc30bc58900b116feb398cda822714d408944e58c2e402c7ae4413a66a0c6a1bfc06b09e20a461488a9084974234047410d80d60432089c523022503462df8065279650a401d84311bce092c4388a891516179c77b8e3b14c6527c6718091137a03441bf424b886250a46f385bf04961dd4272424ba85243149e585bf00ca1b4471d84311bce39c467186ff1cfe167406480c701221dd487789892856276c76e8d6304961c9c16782d3082627723bac5bf00ca50a49e586d10076017c71d84311bce39c41568cc11d060b4c6b1818512dd1bfe01d8431131a2b6456b967b037e527c2958a688da310c448d800d1bce179c272d0ef086227644cb917515f1092e2df803b218a4f2c02e805f04960da47338a370ea200ec97892f30446153c2a88e0b24ba466452f8d2721b9092e12b92f1049615342a786df09c916fe9e5942908622ff43ba877d12e628cc01d804b0862292c3a785bf001a26d407d93a31de228ec08a88d28b7f06fc2188a4b283620e442d874f1482017402f804b149e52242f19301136a16fc1838a3b0d1a1e5ca768701104a1bfc52382d314861b4428594b72c7d1e5e02582cf1de204547cc45bf8b7e3b823bed42914911dd6a148a49285210c45fe93cb009629749c78973037e444c299811510762034b658a41149a012c2ce95f70c1a0f0c1c9867910663402098c19902624c9a2dfc04b2226451c08a80fb146e1f6c4da42ad8fb6031c79882ac89cf14448d540d181a2070c05089f086ff0dfca148cb486ff0c147c18fa909b227fc1a680d11506003454784312bd225f40df8775107220f442d8863151e178c20f8cfd216a57ac3938f7f146503460068a8f086257a41829045095632d443880d11f063a044ff8a87069a53b2068d045095632d421895e9001a2a3c3a3897d14f2046c07981070212480c0e1936b01a2012c20b8ef084570b441678cae830f263c5418307155505fe7658acd138d043699a84f080e33f1c11293b90b16010c112820305e63f1c0bf8733034606bc115812b21c604340d485730b7e48dc03890bd08ba09ac0c3837f27362a020bfc58b0086)) (q (ReplayFast.packedGroup 6 0xdd6386853b0b160dd24bac00d0a3125b607d84f09293162c2b98058845308a4ad5489d8022116c44e8c208c4f189c4a49161239d01ce039807092bf32147728c6c86eb0dd40544793a93a1e4a313c95f0d9a25243a986270bee340a4afd0c5015125264a48da300761c3405449499252368cb37493580e20bf2494c61f08b9244e1b1913a91ff51a41ca48e18382109c9d888e11de123ae0478065190623a60b38a4e83e307c48cc48e79f0e386a1aec03d16990d3e1a786df21b5096e1ae825a91531b6c36c90cd0c2504463a88f91022120661b1905c8efb1b14a6846438c861df402b805511cd1df647f805312d91c7e1fa808e8c93023c2df42378aea55dc3be8cc1179e3e5496c9343046e513a308c611188e312a308c3ad07723aa2300cff7113e4f9cb4245c78ca61b541a991a689cf13e440c446d8d0e19220fbc007001e07dc88143f59bde01360268c6b00561f3431283e714c2466438f91311da60fd4998857509062f3c8818f6287eb31ac3e691990c4a3b4c02694fb05a636749dd841d1275013623683f5009911b663586fb2b2e18042fe95932a2e2af4a148eb907cd0ebe46490de809b11b463587cd0b8e4f9c2598c4318d6571402684e721d242c41b683ae8b8f4114769446d9da60f9c93e904487eb44c463542e1a30a37348c142b78ab60acc12942998532109c21489a4853323ac21288e880534f5401442739bbe383c68f82a31e9907a66a383f71e99058e305846c81a73a0c03290c500561f3401d822d1dde07a4066829901a6018ca0793770072482c7cc90ac81a71f340158e8303d2033414c808f007608b403290c5009610c402e8a4b2a5e3dc406380c91a92034c735952d07ea3d3a069ce8300ca28c474180650862292ca978f7b0b3a320cb5186130c22034c1a6965f0a6e065c52d40d39d0637ac1388e1d04e6320c9d8883910b620dc0df8d4900ca2fac78d80d3022a3bc422880f302c626d40069551259214da0f4c03b045a43143e6802b1226545c0f482999d360a620f4c9130d3600ec11690c50f9a08347418deb1ef615f401582b71c3a09c40f482df051623240f38a6127e635c47da83ff109e3d3c8278f5e83d33a0c3e68deb056e3874138803b045a431448985a51dde3d8caf4952f1ee2031c064826d03d20d845a18cf105c229920f4c2b71c3a3a0c01d822d218a244c2d28eef1ec657a4a978f711a9201bc13680c9018e01743e68deb04e2184c0e9820d131232bc45484a7122e0db43bf870f1e062d342e381e91ebd245e9f0889714150ade862803b045a244c30985a52a2e3bbc741826b1e36597c48b8f632bd254bc7b882ad018e032485893e1056e2a941a3491784d6074c116802b0f9a0a2c9f3957b087e0df453080790eb242c479884ae9227244c01d81d3045a3bbc74190c51ef61f34015904527ce12d43cb93690b3a54bc5468f7108fe10bcb03447fa30608f423f49138f9a3a0c486d199011d242e0d987bb24b50b0621882c119fe25e2460c431132e276407d8a8a82f305e48c940e7a76a242c2418735208a1a5c46080e692172424287907a921312d434b904485870b0c00392a287d32fec1f4900291f73eac7ae48f9801a26d2470c19d20c5237e54b89c115322a743698749106121264248d688fe306e404587f091530dbc53543d79b463a8423543d591be0f5c78483d51df9056e454800d02b613ec50e415b9422287427a8a17143a056c25588e1094a286c4b58a1311fa06f43a28a050c9e1f840298a0e91c312ac43945bb833a023488a415b943a056c27a8a1682b710c40ad85bb11c223e427d8a2291f310c451645bb8b76286c470c8a9038613643ac938c8b77056c2dd84fb142116ee0ad8a270b76288434d8431071a170c8fb415b943a22a425584d9086213a46be8a150956054c0ad8431141e286420d8a1b10e61a94502415b869a056a454c9ab0eee140450e477791c2285c26c88c1135613f4508896b09b226ac27e84eb0eee23e23afc75f115123e62558a0f094a284c47e80531432036450d8d7d0e9621cc7ed4777942a2844216877691c313dc4d5451b8e0a146a46cc6c10a76158c2c385850729235e4628ca319f249c490648c79f3200ea457ca37092e49322e2c5c510e51fd613587f4915b2a34a9b8b02915753ec2df489b8d3e0b3418d488d908216fa443c1d31e0521f672a8d551cb2370c40d8e22884315ccab1926a80f7108403d486b8dce58f21a1cda306851a0e3968682839f001c0e74849845626da273c1c509cd1cc633387308867004c21941af88f206ba157c551055d20ce0328ee2904b2e9c55241bb97c655120a2c1bb028901ee045893480ef01dc03d477f8ea2524a0f4c06503d11bdeb188916899b13343bf46918d223a4a0d7c1af0ded133e72e8dc51cca133c71247778dba17e48c78fef07964f143bb8624903f068c0d78b2c9033362c893819b2abe20e2405c4f529d5202635f9573140d1ffea088e1a86d30dac00683688fe3178c56f47eb9252109449547df837a265a3eccc6b0a6a057a3e4c7c91c2e0f4a3e7c4350b7d091e123843e8f970c8c3dbc6cd1c251ece9ef83e68d87176468946ad823602c2307c22929a21b0c2b8831d0ac606348fe40a38146503a2ebc735066e2cd417e45a98b62183a293c06b03862412262d4ab21ed130e9968b0b2d12) (q (ReplayFast.packedGroup 6 0x19c3e68283045a4114019807104e229d203ac3ab1bee0fdc76b4067885e039c01d805d00be031c064807500ce01f495985d9272a0064065884b0f76049425784b51d0206bc263846d01a24acc01d805d0192031c02f806700fa17649ca81af098e084c0e992130baa5a5a0d7c0c70076017c02e80190192212c09287bb105a134c39681ae80eb084c01d805d00be01d47c18157290d01d621881f10ede039c01d90c500ea2deca8b4075807610c40f8876f2c1a01d4027896e80eb10c40f8876f0e6e5834157821300762a6c31a8f3100ea129c31640758bfa039c01d80c9218a12d4a8b80d12c3e0d8403a41f1946e0abc10980e70076017402f80c70192431448094e7093615342aa859503e228f41a08485089601d45d887e92bd6093a225d61f087e184c54d8bb904d6512a1a0c48b1222587c21f911f258e09aca0342af81ce00ec02e805f018e032486284310f7619dc03c8b8f097e125c50584b52c3e545c309876f09aa127a109c0e70076031c06484310df20abc92c82130f7619dc03c8b8f097e125c99590c712b6127c3aa876e84271be41579259001a084c5c592a9254e496428694970681084e37c82af24b2031c064800d0076262407390c5091614d4109844b0d762decb60444b8df20abc92c803b00ba017c0648a37106a1564229421381ce031c064800d007603444c4848b0a6a074c37c82af24b212d42258a37171e084ca1c849929b20c74239444b896a539c0958b430acd0abe06380c9001a00ec068898901ce017402f823d003222f43dd82af03a6122c90985091cf6112c36c88f71b810abe06480c70076017c02e80d1047a00643dd88bd04de00344c480e7097a074c43c87872426146415784ae8df3034401d805d00be031c06493e110320904606449faa8e127c51444bf88ee22ba144c98f27ee2b8a0d7c0e7018e431439a873705124c4c97540e78f9a12fc0d780e7007608b42ba853b276917561b693e10ca912fe0738f9f035f431435886bd035e120c247840107fe2c14a8987cd0b2d06be068803b0d621af4073805d00be032421895cf097e055c51b81af1202175436981d3145d1b4e01d80c7019249341e68a388bab2e2c24786350e6e1dba25fc4bf171631f225fc40110b25572229c431291e1dba1f7ccd51a36182c68e43b7acf6071e047903a81cf039c3a881c70e220edc24786b116090ede07381c70cca520c47f42a1a66a13c4453967a838f031c064803b00be039c3e6866525e2197c35781c700ba09b4150837b04824f8412188bd29590a86073866525e209b432f87cd0d5e199c06380c9001a262492c96bc838f1c1436f8707091e260413640e7807608b40c9866b0cc600ec06380c900ba017c0689213038e1f34073826d2d2e2352073c711276a411407382fa838f0d2459688bd06f609b20c9c42f096d044e22d802d00d6043c8b7800d01be4f3c1508193022653bc08e81c728a6023a0e3c303177a3d8a089c2a108b601ac00693cf005a044c789916f22ce12a4b1794c11bea53fc7b192e283270a8422d806b001a4f3c3298193093a06f449d81c70e8e136428389370bc61b4c37c88930fee12fc21c84a929dd0a8622d806b001a4f3c3299061054212740de893b038e136428389370da6178c65e888f1122023c43d886320f90a8622d806b001a4f3c8308745005a45bc07f945d291a53fca778fe519de37d20e6c2a1279e00340e642a18dda03fc32984fb1b6a0a84a60849d29ae57441c0c3f719510a860e381cda51a505c04741c7801a4f3c07f81c7011e0e3427d8d94838f116c01681c5120a00349e78653038e114c15041c7a81e00b40e28e4306c202148b7884119e20aa4a7f83ef1e2649a4ad183de83071b7c1b1965e822700b4919408594ce592456340719bf2330c1fb8dfc806732cc6e783f71b95007600e8cf5212e2fdc1db81c719f5007600e83f729463b6c1ff872a803b314400e93b51c620194038814b019a368c525841b1d8e3b3c76d85e10bc60ffc76183750a6a0e040198ed1086a100c9b5813d12320d54aa2845b090a11dc0428df909e23b240e68f0f01b61d7a038c113015201c42c58627276a528c76d861f0a6a1b9426385d52566147459b818304d91b962b986b6822738c49da8ecf29463b6c1ff8375022614d4768843508064dac48c848508ee13c47648fe71d6e1b94384870f184a1a743b082c112924d52372c53502260ffc28e84c70dca1a742e1956d096a074c50f42d781fe0b5a4b1c23b1c2d236654196a914210a5614a84312c691a7e745869f19e20b546b5485d937a25743b9c30713950c564de895d062a276a29dd32121fa14ea212d67b084a32d207ec96301fa03fc4e246c190ba3eea307c02d0c551616a609061114653ba2c1c14d261a499a0bfc17f09e114ee32e904489a326ac14988f086eb0dd426886c10862170c862939d0c1d134646c837508621b0429d85850ed6155c5b0858b0b0e158c2c1913b09a20bec3b945838d82160c29d85850ed6155c5b0837508624fc425a91e7208a4ed21bac8d90a761614360876b0aae2d841f3897f0a761614360876b0aae2d842c5854106ea46644c195010d8214ec2c2876b0aae2d842c5858727e2158c252913b09a20bec03a826c93071b041ba822f0b8525fe4bf8375086925fe29d85850d821dac2ab8b6107cd) (ReplayFast.packedGroup 6 0xcca5041298cb2207421e41258a46545a082d6931d35039e29a952281ab014c47040c9801a01aa03bc47b2a2e382c59e406f80de45fc9af407580ee032403a91990ae64d94aaa86168197561c98e832480ef01d4064807721723b1a03bc0c900ea43142b9830300ee4c743b6407780ea032c03a8da300ed01d631285bf278601d479b80d52cfe01d40648f3724c6035476396a72bd1035606485bf2b0e286410c8c6e80ef01dc455407581ce16fc9e1807700ea3bd468a80d518de02cc49d407580ea039c2df807729f6074c0928ec7020a364416a82c91e763a740e583e6820b04141f38f3b05962f5c74e412585a20b3c79d81051b2103262df91cd0192049479b86252786286410c89e91a5a31ba092c5bf00ee47340648841024a1b340648322824b032401d80a9239a473a073c0771119035603a85bf1a5a08c41358dd71e723cdc68a82a31c0d03260648da3045e3b1c8e680770b7e53ec065c3751e760b4c16882c71b223bd474e80e3290a0f9a064d1cd018f1c7c2df407f91fa4cec5074077819e16fc86293c31e6e00ec1118dd700ea074c37d8ec71e7234546b882a31c0e1b0c89690de80eb01dc2df814b044a16fc0a5807500ef01dc79c4075846201fc03a8f3880ff31bc6eb85bf019a381c14282710b7e019468a94a7120501d603b822500e901de2df8f370c4a058a03ac90f1a2501c685882ab05b501b66a880d502522722033c08f05f1017e21290de80bb24d417d404581320a5c83840338076039c5bd8032806b01940478c831cd6059c29b40338f9a032c07390c50076017c06380c90066241402e898900ce5abc4e183ff090a545c3e0804512de00ec0338207218a02b40478f3300da0fe46ee8e15006a3c92036ccc707de32dc4f68d10808b019c862896f011e350402283ab1c223d646f082a31a4501167048f471bb20a8c68c40338196055c063806701ce4314a8b87c10076017402f8207019202b402284a700ee05843ed8a3701a2095403a88bd2c7619dc7ad82df175e01b41ff807f2076023c7f1803300e215f413881e70f7e1ef43c187d5054a4f047ba8ece80ff01fc16980d303d23ddc047827307ee380203fc07f1962229c1cc8d5680ff023c03f8cab075636841fb8ca080ff327c6a58d991a9e58646cb407582ae039c03a83ff19f23a5c651407580ee00ec0658067008a031c07390c52a2e1f040ab87cd087e017c02e83b70bbe11dc26c842f0d36105c218876f00fe0f1403a8cb52bd25064092883919d2204c163827307f501de06580e7218a01142538157018e019ca8b87c10c2600ec34d805d019201dc3a8925d2d82005c785835d122e2d0c1b488872a9a176c26c8477078a01fc047817b00eb13c47f18075047105ee063806701ce431406595170f82023c0ab842f21de105c0258431196a57a4a0d883b1072203440981250786182c1fd4125824a4e4c65583f705a6034a092c60b0756034c1638eaa80ff3d4ca6a8e2b2cf60eac267407781ce4314253842f0c2600ec033805d00be031c064817b117a19dc0928077175e01fc245889f0c02084c1b8407f88ee01fc28e41258192031c01d80e7218a184c0bd88bd00ce06447ad8b430352234a03fc3cd19cd0116065842f01ce43144688751008a148425792a900ce00ec02e805f018e03243ed82ad02fa1e5403f849b0da6145a022c0cb02ae10bc07390c511a21d4425786130076017402f80c7019255440bd81f10f0e011409241f1892e191c485417b8076039c2ea8848824b56441b88d50808b0494218803b00be017486280c92aa22b94065842f01ce23443a88067018e545c3e0861300960db49f08897042628dc02281150542023c0c3828882af25f421780d1019607c4127806701ce4314a8b86130076105c4388157001a1d44b6088d10d0e1a240e985610f4e176c2ae83c5151214b441b882f0651055e01d80cb10e207c412780c700ce039c86295170f82017402f80c9082e012c21882af0506055c51b81151512444c29995e9107e2a3c53e8a6314f21b5400286790d0a0b8c54287f3094e126c77c8fa7137a1b4c0bd42af8862535c54442838076032c0f8824f00ce0abc51b8f8305050abe06581f1049e019c1418a8900760ab41a6811510e207c420b804b0862444caf48a8f0bc6137c543428386da09b2127c0c700ce039c86295170c2600ec02f80c9082e4f841a58897122e064455295031fee12a425383c50aa21d4429392f1214256a4290878711bd07c606880cb03e2084e01d90c50192031c5e0867701ce184ca8b806727c20d2c0c88a3705660bcc1e783ff03a62ae20f8c0cb024a0d3401d80e7218a184ca8b957b0eb21d0c06480c7178219dc9078067082e0db43ed89c3146e0f1409584af0f9a10fc5968447151221c42188533106e20e4417885b09ba33f453f90eb154106be4eb80fb15110646033803b018e03249f088971eb5032e3e681af063a06bc0658190835f0344065803b045a074c033803b00be42ac304412580ce09b2065c0cb01a2039c01d805d00be031c06490c5045a1f340e98125085e12d434981af07fe24044d488d6835f123401d80670f9a08b41039045006601c44288cf72d0e3b5a092c0c700ce0a0c01d805f0c120ffc862843128ce4ed46a0808f0b3a4da2065c03b045a1f3406593e7085e12d2065c03b018e))))) (q (q (q (ReplayFast.packedGroup 6 0x50b41ee857f077903c604889bd09ee10bc87784311516570441b882f082e1bb422d8a8112fa22dc45a8167151a1cc419483c5006610dc07894d107ba281402b8c78835f151c3178ff481e302444de84f7085e43bc2188a8b2b8220dc41784170dda116c540897d116e22d40b38a8d0e620ca41e280331dde325c59194d100ae101415f80f0832f0e3c2f0801f1d9d059e41d887b0d5216740b392e8831f4d0c2d78fe482cf47cc33d867d0ad6177207ec74f0d6503c601994d10b822edc384848e81230244006842f01db06bc4ca40e9803a314a048c09101d204f427840e98122003401a842f006602d45cf868d0ea203f40c1964702ce03a4b31957a81d31cc43a887370db61c240bb824509160f6c07480ed01e105deae5849282cf1c6cb2f831b2b9620145db40fd812200cc5cf873129a2003401a842f086247d407e8363098903f6217843123ea591c5448995158a275c578814709d646e43d287ed21da08d485d4091885e003401a803301fa2e7c3a895ff04d60034217803301fa53440488431217647d2048c00d085e01ac571800d1706024428c96b51ab104f624293b481fb01ac278809181fa268a01ac42f006a29242188af90bce0764a15813d19c500d601a8177019205dc0b389730862265c2f3874f006a105c00680f312fa25cc4ae835909ee02446a195f529e505de0b389730862265c2f3897d027a10bc019841702ee0764877895d09ee072c134931682ef25cc21889970bce04f46b1416782ce07644de8a3308622a2c0df813d0066105c2f384f71cae30f40e583b91501059e01a800d032e00d43a881f109b23cb40c7868d0cce01ac99a81fb072a17b40bb8167037e1c8a0fdc719069e0c6a0f8c197031e00d40f8834d069e597ca34920e83e305dc0c7819702ce06fc01a81f10dba084c90741f1882e06fc0bb9581106e1fb40c781970d1a059c01a842f03e242640fd82070672084e2f68722840f04f401a965f06361b7c07d89d5139a400444d85e71d0507ee33392db082507c634680350ea23cb43338fd5266a23fc18d4177837e105c218817715e60764a0689d91172138488441d9801a00d20bbc035001a10c40cb80350e622b940b381bf082e27642798176832f059c01a84170862065c9b48aff276620ec41c879d20120034a0689d9012227e20cbc167037e00d420b941b107240240cb81d903e206fc20b941b10761e7409e80350cae5ae400689da83b306fc20b941b107240240c78167006a065c295872303b229a42f68845064507c60df8417283620e4804818f02ce04f401a8057032e195c50d852b0e46081c53a4197801a514418a418f82ce105c218818f063a3e6c0cb81d9827a1ec20cbcaff23ae2aca0c7c03317ea063c0b381bf006a105c2188197001a0c1c3b995e91556506c2798839201222920cbc1d90069063e0b380350e62063c20b8431001a0c1c3b995e9155e0d64b12418f806a199c3a8813d001a38ec796909909e2179c4604167806a105c2188a4b0e9e059c51d93a311f1059e2188a4b037e04f401a8417031e1a34a0d88392012065c51885f10b1e16640b381e9063227ec4fe8a4083d35b0433381d9801a04320b3c59906060034b6089b50cce199432f8a431a6628fc36f943102cd065e0c78033032e4ea48f885231089065e0c78431149604f401984171482065c2f68523180e47c42d089fa832f29042188a4b037e105ca0d883b0f8604f442289fb275a168410f418f8862292c0df813d271e076209ec035085e00cc20b843100ca052c0668a5b149604f4641800d1cd606fc1aa8f0f0e9e13dc1cd88392012303c51f86df02ce423c1a68f6720ae4174aa28cf9031a53420b3d38f060e483c51d4035806a2a3c01a8167031e00cc9b681f0831f10bc438841708622a245458a6309ea17c45f94167946600d62178167027a00d20b3c16703d2065c218891b1c75059e0f481672cf210bc20b843112362bf450e8b01133606fc1838ab71dba10c458085ed0be2211453b4167885e10c40b3967d196a2be40c785ed0be22114538418f83f610c4217816715f21d1ca618cb50d1a59f40cb934303d20d6c2f4841720661864578886710be1eb442d947115c6129c0c789d70a0222920c7c4470a1615dc1b59207266e063a0b3c1fb03d20d6c2f48417086213d40df896703e2439489491e502ce1c9c36a883917e6216c9b48af3158e1c04223850b094e481c16993371b6907ee0f4835b0bd210bc20b8431132a265c0fd87271ee507ee4ca84f50bd2396a0f4c42f148225cc4748a48832f558c0fd81e90d3629040cb821319b1065e52d8537032e320a109c0330efa0ffc0a5947a83f707c40abc1c302ad07c6218891b00ca0dc486d8e4683d30c0c0198431173e192c0f4891b060600cc5cf864b03e207ec217841708622a2457c8afb06b61a942ce8ad683f701942188213049e2a2c0fd897c849f105ca3f821389ea105c2188a8d13322bfc1ad81bf0aca1c9c40541f1842607c45814213885e2bf2103c5ed108907c6218899b160212ec56e41e9885e10c452581e903e2293c5268a4912e607ee27a92c10e52396a0f8c42f082e5a8c29b8e6b190606fc0fd41e988624c3a0f3d6591dbd072e03285e70615064630290f682fb178c581417b92ba26ec4fe89ce82cf10c457285530979058e253902082af) (ReplayFast.packedGroup 6 0xbfc96381f904a60cc4036829512f20b040b4822b0635059e01988e505823b7a033c03501e2155c136809106da019c70b920723661bd4019939d02ce11e433a4171863235920b3c557012210bc019843102c6077c003943107fe3fec9fa82ff21c64ed40af942082c753446b2406781e200d413680a100660f4c00495cb03be019ca688163006653441a68f67012216c408286130ca9058e048836d00664e7421784310eba0e0c9da83372089019e05083d32b96024407885570dea19bc048803504da0db4019939d085e10c41ba96010d8a019c19b8d5280cf0244217803302c608cc928815f2cf6019a0b1c30509e20516160903a81e3028401a80331ece02442b080f10c7628bc959903d04d903c605080350ac200cc7b3809101e24014959826d06da09644d992c7091503c605080f081fb100413140f180d600d42b083c500663d9c048842f082e03c40b1826d0c8a0db412c89b32b521e1c26d88df01fa051471b4163806a1584078806b00663d9c048826b00da059c858816282cf01ac048842f0dc60d1c4d995a90f0e599407e40f180663d9c048803529a203c4135816321621b8ca08834682c701ac20940f184da1ffc1b640a1812210bc21880a1091e4fd458240a1891e00d405080f103a200cc7b387d302c60f4490391b301de332a0b1c55b006a03c437380331ece1f4c8bb834d06c2537c048842f08622c143ae85d112aa0416082896e828b39f41698d5e820b03f40b1848a81fb024421784311e561e1c5728ae315d24cd44e8814515c103c601a80331ece4e7404880f104da2f341b640f18bb2123a050c54f204a153c0488035006652a40ef80a106da123c2ec826c8143002c003855b0a9e15540198f67273a00d412187d30dea462c15e40918122028436280a106460c74048818d006603c49ce94b881e3028418e842f229d028604880350862053c05080f110e60414086866b01fa161c2de40fd81e210bc25a81050862028407e8091006a053c0788873021a19ac39e873b085e00cc24c8c530ede0f2c1254105814203c44398035029e024408281670af648540864167814203c409ec8732769049650c82bf2651041607880a1006a053c048819301fa21cc160848709e103f605096bf01e30244a3480910d6200d40a780910cce197c3328751014210bc1ca874104da1b7436f851b08fa3a6c08285ab060a07a2050c091085e03f433380f1014212ba078c5230b51028601980f101fa028411981250946024433386650ea251a42c084cb170d049620283a1073e09fa07ec09106ea02840198091085e08cc2ba84b501fa0ffc202933906f103f6078842f1632128a078c0332739028621780f11212024401a814f01e20284278872f006a00cc39a83830c6e10bc2b884b504661a5c2ba83b524a2314c1d140f18d620242050c091006a053c7ea4091814210bc25a80a1012200d4439830301e200347f293e7258e07d40f9894903a63d840e880fd06c64c7c38a40fd82e20ffc46b40a181220c0c07880a1024a483c454925d094e1cc4019939d1b82473c2e240f1814202440068303006a10bc01984170862411442e95e9196a0c140c18731094e0a1c45484f721ae20dc41781252cf63704242869d04664944472876f14060f141698328814303c400680a081e30244006806b060600d4019836301e24114806939d01fa41ec9f5878681fb02440788035208a0c0c439854900664e748068363001a01ac21784ad06720bf4027839681e303c40488303085e04940db40f181220c0c2178431095e03c4143830481e31dfc9f3828710ed024621780330122003403580f1021a02d45cf868d01fa553436e84e3266a36d41c08d9481fb01ac01983390802148c3028405266a23940478d5881e3003404880a1885e1c6ca558918812300d42f9845b01221bb401a803301e20d8c36f81830e36005c38a8b9f09b2142424284f10746230420b842f21de14b4050897d116e22d40b38a8c81430e8c4608035085e12d40c890ef082e02844ed895d02f6475c4d5818f1395028620b852d106e20bc41d880d01f626644c9859d029218348f980a10e4a1302078c091082e10c4078813d139e2afc56c8e45262e13dc07e413d81e20244019813d035e065c0e58eef192e3d3c5cf83b90d9a3dea09ec0f1085e43bc0488033082e10c434d94bb173e12d4299813d107620dc278887b0fda2304354859d05aa0b3430693830e4a06fc07d8bed131506fe4e689cb20023f940b889d507fe142430e419781e210bc87780910066105c0d781cb03b206fc29688c101f620ec41b880d105e065c1e280a1086e1684a6889aa83b310bc8778417086226644cb895d13161cc43a795c106a2051c4c988390dae402441883e52649072e21790ef082e10c40e58999132e25744c587310e9e57041a88147132620dc84386d72165072e21790ef082e14b441b87ed037e0b5407d82cd13b62734800873113a906fe20b842f21de14b441c9009286e04740df8c0f13b6129c4e941bf9592129c56141af9c5a13dc39889da832f276c4e6873121d62752050c0a1082e0f141ee8d2f077a148c8a840f1885e43bc22d80910dda105c2188a8112fa22dc45a89bd14fa2a2c27b83730e9e570441d8837107e20344178167151a1cc454383290e421b5c1e3819701e206bc2cd85ef081a)) (q (ReplayFast.packedGroup 6 0x7ac89196c30e2902464988abf009a046c554407783a2074c0f6847e80cf023c6d185fb00ce22cc0478cdd04a1019e047949f011e368c709879715ae023c2fd8da308d6384ca958625082e019c6c394dd15ba2a0455488cf15b5019e56e8abf15022aa41738ada809b03ec1a880b0806b36fc18d4033800a01d401790c5000a1f342df8d710df600d4019809b09da5714662808f009a16448228d13009a3d9403e83e704da4efc1e6851c806b0014a514033807619dc06b86fb000a35c42df87cd218a10c48da83e71a2615a44029199006616442048035071a3c4482295e9030e1a6c7b289550c161214b6094011ed24eec16981292b2612e428f4035800a1922019c005018d00be067800580ce001435a8067000a161c39d8735006a00bc0e986b6805f57cc002c0670e761cd40488035000a055c04e80770066028401790f702b200b4085902501c2153c05c403380ee055c00280670e761cd43978091006a00cc34680b5060a027c106944121ee0db4858964a813f01dc01980670d1a02d40028305013a055c39d8091006a10c4502809f21ee0db409281a6813f00d404f81d70a9e019c346809d02ae1cd404880ad2b96042c07080b98caa52b2056c005060a00cc03b80b5013a055c27882c11ea5027e03b803300ce1a3405a8005060a02740ab873b0e6a1cbc04881df204a001c7b38a9f0caa08346768a04813b0014033873b0e5e024404e89f50aea1a3447a409d806a055c963800500ce1cec3978033005e1a3405a8305129613c487b8144805f055c002802f00ce1cec0488035085e00cc1918873014213c487b82c1021a4f4c71e8e311c6a122c5d087fb102e157cadf4005805e019c39a872f006a10bc01981d100ee53440b5838301b600140e1936b26da4e747b3809b013a21347858aa30d2e0e12002c0db0066019c03b94d10862001404f80ad09e202e476682391c6248f476740db8066019c39a872f00ee53441c1816b006a074c32082f50a620ed45e940b98066019c39a872f00ee53441c1803503a61cec04880b9069a42c47b38de48173019c03b803329a2001404f80670e6a02440198f670caa3afc1fb8cf2815b019c01a81d103a601dc01987350e5e53441c18005013e0244963810b01c219540aa90b119e63afc1fb8eb6813f10bc4844005885e43bc01980670e6a1cbc03b94d1070605ac01a81d30cf2024420b84310d0e1a341da820524a2464c04f95e9196a535c299883f015a280c4728c2905a62a3c377800514c502b6033868d2cf6027e033872f0e761a34019807702d600d40e98687076a1cd4a688383040a0044a81919324a2314c0478f53150101de033873b0e6a1cbc048895513e900be033863f0e761cd43978091006a00cc0568077013e4db487b87c11d360db4858823f0b2615842ba81d30ae60284346868b153e02d4182889d005e3af46278eb72c962eaa050c09121620db40198431173e21cc0c68e2e80ef019c24a8077017210bc0508033173e21cc2588477276902e6050803300ee2e7c03387350e5e10bc1c1914f0c7e1a6203bc0b9014200d40198f6700ce18fc397868d0d161a2405a80770466074c785801120b6116423b94fc80ef028405c803300ce1a3405a872f00ee1a2c31f830501b611dc9398cf881b713c401994a90582548a05cc0670d6a019c21780b88143024403384790e761cd4231406780665384033406d8aae162c967406780ce02442178033086202840368521080214741ff906f08b612e426387410eba1a6c07e869d11ca02dc61489550d960fdc501856d18a60b4c2d3813518e2036c09440fd80da100405080fd011e0e8c66f40fd812200d487b83a301e30db4858831a81df298c4bd80fb137501b60338091085e01b40338091085e1482036c47700d9028684c806680db147422491012285019e24780331ece4e745e680a100663d9c9ce8091006a019c2a6855101e203f42b9806d04da0db40b180ef2a2e184c86a834b258e04141e991b305fe4c740b39421038d0416007918b260503be01980f1016a3d9c05080670a9a03f4036803504da058c048836d069a075c85d83ff080204141e987c9236e03bc6cf924a820b00cc9ce800f2b961a3c10081050601058e0198b9f027901b6019939d085e4acc03684b5096e11041ff84a280db00d413592b300ce15cc07e8091085e00cc03686e921620ffc6328a0f15ae575470c406d806a09ac95980670ae603c407e80331ece4e7404884d300da4d44858889f02c60ffc6328a0f2842098cb254163806609f4a8b8301016901b695980331ece134c01a826b00fa019c2b981d701e203f4050939d04a652b47fb915b00da532c204816280db4b1c04882eb263a01b40b3808e82c7098c17f40fd83a600d2078c57500cf03c4033807d256603f40b1816902e205ea0c6d64b024905c604880a100664e7401a89a705fe4b1c2c581f90b2a059c13589a12842592c50741698122155ca0541638aae024433780a100663d9c9ce8035076a05c40b440fd80ce4acc03e80f10aae02840198f67273a024401a80fd076a058c0b4c25323661ba432a95a681fb019c959807d01e202840198169016a2e7c0c681f904a61ba407e418d806603c4033807d02d22e7c05a8557273a1abc18085d301f905a60b4817b860a4ed20b4c0a100664e740488431134e) (q (ReplayFast.packedGroup 6 0x193c06c93e8829b00cc9a280270056018c01c87cd2982535c0a693e7119212d20a6c03316ba012c7b193a729fd05169469525010a040439f413590ea0f5a094ce5110fa335c9ba83ab1b8a355c732881b1c4904960928c5c800b0014930412597f20fdc6334105819e2b62075c68b01d5040ea9583ec81fb3fbca958513129103963088ea31d320ecc62240e1819a092452d8e6b116623aa02dc0cf00b601a40268a0f1262263402883e281a3022c4ef40cf818a031c06785b51b461894a9584b724422b5c21889310382369456d841711462b4c5408add009a034406d834d134247449a792b319b1036ea3e8ada81a313640ca888a819f16d40638da515022b7456d8431126248846d18abf2a1a1b540628ad70a5e070456886252a56105cb1188a3139e2b4c9a7888b08864492063cda3207103166d190c28173250c3e740b5800a10d204dc34911923e52033c59f08de500202fd365119100ce068803300ce1bec66886fb000a00ec6b890c500be0fd4b3d88d32441017e3e680d1000a35c4019859100bd016e00280b4808f3c5c77d83f71a1901061ff8c64804f10c40348da31d1a10c40348da3241600ac53087cd2206189420b802700960104023883312dd010621880691b460a3c3a98041011a016c02390da8083009c21880691b4618940208417009612d467c903b07fe3934023883280b7009c21880691b460a3c3a180410096023418a94c30792542a023c4311b462984013920b2c4e0104015836500c612d46959249276901068628e8c806323cc5a3817e804f10b4b3540038c4a43140018fa50043368c3754003a18a15cc6d195550e1a49aa000c0010b7e000c063401b8906039400ad16d1711000e00180018002490c00a40018ae6005497a8c01004232e401883751a7a3ad400d9529194a000468a82df004e0b5468495650b7e3324105827103ca1efc3bd805b075a42e46904027804232e400a857325ea30041178001013625a2010cd15002a54a465283751a7a11bc75a80070002035c1c38ceb05be18c41668102802b009c3e683751a7a009c0108ca519f6345460080151a6a16fc10a80b91a42011c91c4027804e0dd469e4027997200846528cfb0ae6345402082df218a30040138d210b1256f44648058808332e402090c51801010668a800119f60084652804119d600547fb8d34817311bc2b783ad203e499a020c2d327b9005667d8021194a0b4c68a856f0002031483c869b0029009e10783ad0b05008667d8d15218a30041ba8d3d0042116c46184691a6e0104690960519722c3c22a8cea804300041f38485131d000605c80010d360084aef87751186009c19140b98002008434d80b9215e4ee4a1a40b98b7e000434d8d1501723004063804d002b1b4400a40c7a866013205cc231018e0132010cca507ce345401080b9019e009c0ea84651a69033e01080b906ea33ec09a8003180102e60008d151a7a11bc0138cfb286a04d41188c00804f3454116822f0442300469c85bf100632e2010c0010d36345401d8c01026a33ec18f82df004234f4237802719d6035c65c86ff1a7242e469083ad17421fec7da814d0137082c2df40279a2a34f423780010d36300409a8cfb063e0b7c01382cd0ff21f744008f8f2866173c35f40218076300409a8cfb00021a6c68a84830aea45ac0ea9293238a00cc69a8d0919d611941648a08800300041ba80210007031c04d40018042431401091311a72345469e856f004233ec01587cd1972084406391370006213c42a885319d63ed44008857174232940719359227e116c05c8391060e00042f540c787ea00f42df80671c0902e669e8d3511864bfa010cd151802008405c8d3d018e34ec0678d392866036c65287751a6a230c3178fa10de61bc468493df1a6d036e68a8ba105621ff467587651d5e32e406bc2210585033e7d280c7980233ec09a8ca5018e02e46008cfb026a329469e83e7260a3424168802d227e230c54140c7890a0f9a05ccc0106ea15d4a1980b919f604d4652802d090e45bc7898bcf2ce259ea05ccd1506ea34e42b49433180200843628a8d2bbe329407f83910ffa1d942df8d3904320c9c2a240b580ce16fa058cda3214502b6045831481430234af2409d917e3d5c1dc8f20813701342df40919b4608ca047c7eb084e10a455d405fa852017a033c0670066013420d808f000a35c406786fb0f9a0ebca51408f8122023c002843126d2528a048c0050df6033a047c0670066106c0264067800a0344067404d809a001404780cf0f9a4662026c04d00ce023c3e58931009a019c048922500d2283c4c680512d190246026808f0eae428c047804d012217ec2d685b30d3a11743418add013602344988ad71e6a273a04dc04d011e17ec34e85b30b5a53e422e80910136129c6e0409b8a2e4ed2048c75b009b0274554804d15b6294c0478a8101420274026898d150249bc529808f001a026c04889ce81432b741739181157d0136758890d0442028455f809d155224c44c6811b015a273c540967b009902b60068add015a2b5c2558ad1013a24340508abf09f607143ac898d15522a04a86967b05020aa407f8e851d12061427840ad81422afc0068add0daa24c44c681bd15b210ac90f880a8143023c8c08a52813f0c6403b409d9d62527c047409ba6320d8c36f81a10356) (ReplayFast.packedGroup 6 0x13c2012c03f2a2e184c003814b00860834142823b004a09acb2f95788087001c01f804324ba0924a8b868d03ee052c15481cb0076075c16b840f2cb242ec026826b1731010e01f95170c261e2c021802d00e6037417b87c10e5e1d64a648d0481bb010c0398305000e0034124814b04f64094135854d12e2080c7e28485133901ce0a5803f0c26545c021802d00e60374003814b04d6597c0da90b101c7086401240dd8f820a6c2a6902480e7361c11d919325da399c071834a808700fca8b86130296010c11d90f503560a6c1a5854d0aae489c15e4043800e072c0a580431092017613590ba80870ae415d8011256900fe8cc9365000f1d5c2dc8e8d125200fc35a85b32a32187c34e94f902961edc86280a9008611341ba800704d6412c4248a048087187c7f490bd24f6489c450403f8b723a3430f90c50b6654643ab86cd0d6a3fa420a80a8800f1d5c02e8e130206001c915814b00ba384ca9587570206188c2fa820d008600fc03980dd02160a5498e951921ce0aca085c011001e001c0bc810b04da5a6ca5642b3809a280c158c0e5059a2392157c8e5009907fe034829312f501ce3ab805d0c4617d4a8c8e1303fe482c2d295f90b9501763ab85b90c3e1b3449485b32a321ad486280a91fd2077c003800b070e241c5de805d00e608541b690b102490086862802083ff546470981fe80ff21cc191803b1afa170c03f8c56804b28641358b17008e182c77e8d0f004a00ac09291ed01662edc1ff8bf11e0908660928219008d0ab61bb809908750aae689927307cd0aa6016918900260f7a152c3e907d6400a151c375036105660ac80351b5e306472283b90776117a0accbb512be39144c7805302b10a8613d92128533108c0b3428ba66a52fc18d402f805e06ba0aac41d083605520a2c197049608440d78d9b032500be0178144817300bc05c4289805e595203fc02f00fd032e01780ca822700bc0894283805e1342042c02f0109073601781cc850300bc2c24071805e01c213fc02f1011028e01780a2805300bc014427d805e0a62047c02f011d09ce017862084d300bc2334263805e152a129c02f0c85036601780d884a300bc6d3424f805e3922125c02f25190926017959c848b00bc69f4243805e2e4a11cc02f1ec508de017849c846300bcb45422f805e1bda10fc02f27a9084e0179606842300bc9e7420f805e247a105c02f1245081e01788ee840b00bcaf64201805e58720fdc02f1fe107e6017888483e300bc80341b5805e06d20f5c02f11b507a6017961a83cb00bcad041d9805e503a0ebc02f1fad072e01789ea839300bcaf041c7805e4f8a0e1c02f108106fe01794bc836f00bca9241af805e53ea0d3c02f2a15068601794ee832f00bc5ae4195805e53020c9c02f20c10646017921a831f00bc0e4418d805e24820c4c02f1239061601788fc82f700bc4974171805e24b20b5c02f11d905a6017891482cf00bc4a04163805e24c20acc02f1265055e017893a82ab00bc4924151805e251a0a6c02f124d04a601788f0824f00bc4a840e7805e24aa04dc02f12a501a601788e280c700bc49c4061805e24f2025c02f129d00ce49f802f806600ba01ed4f114e500e63ab8b94806f1d3c181829f135610a4a82803113b616743068681293e272a018c319139645f44ae402b82520184025803100664d14013802b00c601a49ea87cd01ce02e401e8231235e15d401b80390a8212ac822853b067e049c04d88ba81cf00cc034823100c200c40158063007a05449ea812922824d148d787cd046e049c0738345030d039e01993450f9a00ac031812927aa01a4018803d00c208c411b8127235e062407384a9208904a6019804b01ce04a40188069046214d473c8e5507e639fa094c061006200cc9a2802b00c600f4034823114c21f340948e331cca0534145815129a6392c23480e70956061a0a6c03100664d1401380b9005600cc031803d025200c40a88e5f268a38cc73286a1009600dc01c853f0a82398c822833f0de21c4c581412980c200c401993450056018c0348a610f9a053414581510462184c1d58037007a00e47188e5929a604a471f8717174904a60bc81291ca23fdc245818682a3012c0188033268a009c29a80b8829b01841d5803100664d14015806300d208c401c803d006e38c472c86a1151a49c416888a702f238fa030c03100664d1401380b902a200cc9a2802b14c21f34030828b0062018c01b8039095259ec0a684ab038a49a43dc91d302a61b8446e89f6829b1f34019934500562984030828b029905460199345005629843e6806105160034073814dacf612ac1bf40e780664d140188027017101860199345004e00c405c8033009600c49a2922101cd012e0198069046200ac031803d07ea041401885bf268a012c9108060809700cc03482310056018c01e83f5020a00c42df934514c21f34145967b00c100c6015803300c600f40348231009a0fd43e6919900664d14013802b00c600e49ea87cd16ba53ec018800d2bce4a3407d84f11ec62324b03403180664d14013806929f62d7420b802b00c64f5453087cd279e053429a85410f72012c7b194ff02a241842559541095200c4a92415185ce461c04281512519012e01994fb16ba00dc01c802b00964f9c09388c9118e0ad4a77960720c219e4619811d0e8a)))) (q (q (ReplayFast.packedGroup 6 0x1542d0937b017e0fdc1e14077806e040c00689cf0252109c877800b0ea2189c70989bb0132031c4d5805501863eac41e852d09b2144c3894037800e031c0068129139e040c07189b521de00bc4ec824b006e1d3c00389cf025225748be80771395040e00689d681c700344eb800d0402003487787510016095479684d9139e04a4213852d107a3eac03280bf0193014c4ae402f801a00bc4de87510192002c12a800d1e5a13648778013069a2a24032852d107a06247d58089201e442a017ca33005e2a22064c4170416189c7e8402f80262a041b1834d00161bb4aa4802f2a9a13640c4820714fa00e6045910c805f1b7454384e102920624103808b2215005e04481028027002c009824d0072004c11680130072002c38d80171f22003484c965f0db61b7c18c8b530ea2549c37680c92bfe063c05a8de708b6129c2618075005e25146248c8d1846196c4af40c9802600e4005871b002e3e4400690992cbe1b6c36f87512a4e0c645ff84a90a6a14e460184c302b100e6009800b022100be72283d48027004c005871b0a6a321c009803b001a12ac03584a9000e002c29a85bf005e3544366965f1cde06b4568402f807601ac107827f01c6032c6054013800e002cb2f85130171002e1ba822f04061d4438c822f0ea2080c332865f152a1b14064821903be078401c802b03fa199c00687370dbe1b74017800b02fe300c59c84a9002632d4b3d885d09e602720bfc7370ea21b7c3628665045e080c32f8a95001a199c0fe802b007208640ef81e101921b74017800b02fe2174104967a805f135c22b802e84132a9c16e8208805f00bc1a240c98cce0322117c6b111fd086635888ff0ea2080c00486b10e321b7424941cd835e07340cb42038cbe1994a18870512a907f60fe946912a900e632f866521021e4c01c41ff828e485a0fec00d0cce1b7c383806b051507de25a961f03e2460ca7280cc83e30c6495c41e5805610820bcc72d02f1073e00881ce83af001c0f240b1a31a02c2069c0d3192d013e0278020838706f43c441b5849e436a0d6c45b066506ae3c581fc831b107c40541798e6e175a0b8c56b245d05be1af902c82d746d403a83b90549053664681b105aa49d20a0c70d0c4904f6364869f008e0ee4092410f8b3a0132085c5e3132d040e0a484e1221503fe0d782110c9e064a07ec2d30361038e57284290319037e21181628197259421481ea8027314c1bf400b8d2a002c00981df03ea440a039c25b0495012e0c48069060e0532021c02b046500fe31c86128043001c191804300960a4c14b8a19004200ac84f80a88043010c0258293052e2864010920b007e001c06588b3035a17dca24807281970134021804b05260a5c50c8021241600fc0038a1d0056037c065871c81bf158ca4d911080e715d4a9e86728043010c0258293052e008450c404b8076012c00384a08097001c0308185052a0c4c106931d1a5a0372021c1691402010c10681c30e1a0082021c1c3008600840e1870d0087010c00382ed0e9a070c3128417263a280401f804d051e01542d1875323f6094441d84f5101a5014535803b0e3a120c648404384c61d6c0e1403f852a001c0a5803f008600341b0804b052609440b8806105ce053403981c3000e0ec2025c14b008600fc1b0804a80e70c8c367404b801a05a400383231de60bb41288a6703fe193c3a282e700a206f453287e10d9e08ba021c1c3007e001c0218293009626ec176808b009a01542d1862701ae08349658c04809700fc0218293137600fc0218293000e29d401f8043069a001c128832301be08bc33f804b00e6220206fc29301be299432783131fca01cc15387e305b1037e189868100e622049db40738f420a4c1ab897a80970c4c9db404380d2001c0e1803f00e60184021804d182e1e7441d85f90eb6035c02584192765035e31388b280e7001c030803f03fe010c07d87450c9e00fc189804d0b46015c0a04043850605aa01fc1c3007e26ac006800714362874327887312d60d343ad946104c500fe01281c302c2001c50d834d007e098c3a6803b12d621cc13c80fb211e287427884d91faa03f4054403f800e286c012803f008628743a2864f02c225ac06c887301f649e42528a128087001c287813c807f070c0b080071436052c0f88651020200fc1b18a0d028e1ddc0f8824508ea416441387af02dd00fe00383a8804b0c8c003c0070386009436286cd000e052c01d81cb009a00fc25390bb24c608ec13580e314062e641658b7101c900fe0268025000e072c01d86c50d9a103c01f800d0492194c813403f800e103c0268025039600ec36286cd00d600fc50c89ab02020c2447291990c162c1c6d7403f809a08344d7902701ae2c1c15840258086009401f86610cd2411c4aa403f807e001c0eb81cb081e03fc03984f1005a45bc08780df177a4f5a039c007081e072c0eb803f0086009418883050d1a07dc177824900e6285c3ac84a9169901ce0c28a190296171c2158a7b141a361c4d5403f804a42bc02180250d621af4ad989550bfe001c0e581d72a26103c07f803f00e50376629804c8087010c8cc407380760aba021c043004a18e403991cd2cb25572039c0250086001c03986392ab901ce25580b4808700fc39b8735004a001c00692dd0cca199c99c8fd503ae072c99a8603195a) (q (ReplayFast.packedGroup 6 0x106c20e8651024d00be0118a8b0312108c01781891502005c011897d006e12ac028803914c606bc04c84a900bd01465418a8f1502008c545807b0bc60e3427d85071e8d00e65418a8f00462a2c4de933500d613fc078918114660dc486d85e51e2900de540802300b900c62ce874b006221a4441955280631e3c3d18739033a46f2017c02315162a34540859d031225f44f9882300a6298c53c949f0396170c2924023916a22dc0c4897d037a1d6c544802f02c20644540803700ee014c8fd806f09de0e341c4883b107a203443d8fab07861ce42cc80391d1a02345478a8d240a44543b480f70232008a017c75b151225f40c4802f151a1d345408053006100be3ad802f0bf21d6c5448a8f0e9225f40c4921d140a0144018407b951601ec5478189084625f40408a6301320974433878d0e722a02040ca8b151e178c03d90bb256606244be8a8100a602048cc8223187902060c4897d1502014c01d89e280f72a1c54784e91516178c3a38a5b035e42ec8c0823514fa01ec1a6877080f72a2c5478189035e296c8c08a7d0fe226f485d92b30c0a02ac2089199047a072c0d781ef14b6074400c915500f62c3405a407b8f0206042474077840e2a2401b8871116a22dc0c4897d00a647ec41d883d0f3a3eac018816100de02f40418087011a46f408c81170f22451a037c037031225f402985bb006306244de8fad006201ea02ec0b903120174029897c80bb06bc5458a89006e081c43880b5239a0e4c1e085990056322a01cc0d7002e17ec027403783121d343a48a8d002e2a3a011c02301061e443b186a71e8a0efc4038579073900c60188529031226f406c819b013203bc2fc83a3040e022c27b93230a5a20f47d58f5d00ca035c85d95d7146500c64de80d9151600dc02e819b006200e202ec189085613dcac0403795161d3c7d68188806306240ce883d1f562a2c3a7842b12fa444c30280950a522a2c02e8a5b217643d401881b5006d0176545818908563d7201bc36d006d00c60c4897d0396527c8228031074500e6545874f031210ac4be80ef035e0264882812f0a660ab44214037a1de03b44be8189116e22d454780f901ea00dc53e84f9205e00e4519811f01de011611d826c806f13e4817883910b6402441b87ed108610ac3a48373243248040a381730daa0cb404086fd0c621d9c156803708a100e6076803901f601a44cd84e7084e4c5a01cc06512fa062454780890e92441c5404037812e01ba00bc037001a005c255806b083a4cd44ae8957131d005e00b8037806200340058751006e12a4255805d082e09a429a803913a604744e8806b266a070c04a8099137618142668460807300dc02e8417095600c4029800d037e01140ce933500710116022803700ba105c25584a90062003402fca85266a04740e14045806e017420b84a9008a00c4029800b01f601dc1818307015e070c08a811d155a017c92e40af801a105c0df819d007300e409c40778062017420b80532d7200e647d879e806f00e401b405d806210742df4031806201163138e8c806300c40328053008a28cc00381d9019a07c43da811b001a06fc009875101f60c1c1b481370dbe1e6411887e501560ba2022c0310072014c00681bf00260d341b18045035e02140ca80fb06e6051c25481a1023a04e43cc879b08a24024057816c808b01740094031801a001c03289b500622564125801306c60d3400586ed105255244e689d500ee272c42e804522a501de04f8006808b1fbc8d44039807214a402240398a5200c4294802f000e109c029800d037e03ec03b96b90f3a20ec01c407780260d340058303050e1364296883b10721e7480481310271011601b801700a600c400690ef005e002c03b8627008a0c0ca4a83030c510116213813f007313dc2964037802e014c018802f083a00dc01c8a172cfa0d5c811879f01321f14538919903c608742cc85a11c262be201cc017083a00dc006818f005e00c407d805300720c0c8118095013229c48cc860f044e302a01cc017006e00bc01880fb00a6004c1a6800b050e136404580ba806f00bc01880fb00260d34032800714920d8c5628037063200e409a81948073001c94281f6806f2ac465a86ac802f26540188013084e030c00b8363084e004c1a6898f13161cc44c984e10071005e0228037084e030c018800d21de004c1a6800b0ea23cb426c852d107a3eac063873112e6005c4c940c79422290c02a8e52808b109c018800d21de00bc0058065018e13cc2968839201252c402240c7800e109c018802f018e320c4cb801306c60d343a780c913261cc48608ac08193552c41b87ed0e9e004c1b18007069a002cafa90cf131602cc80082c5059a034c01581d10c16316c75a8c94806f00c4009834d018e00dc4cb874f0791030e018800d21de00bc009834d09e6040429688392012022c0ba407780260d349a080fb01aa1d3c57284a70e622bac579811d0f5622e201bc053132e00bc009834d00161d44aa588370fda00dc38982870dbe1b7418c8993130e46a44c540378062004c1a6800b09b2434401b80459316060c4b9403789b2552c41c90090062004c1a681fe8063003401780130016038c4da8103139e04a4213803700ee2764aa5874f018626ac018828709b203244ec8129008a01744dd40c3907a218c7d5883b101a) (ReplayFast.packedGroup 6 0x4c63888256806f002401b866b12e900de00480050e0a1c2c4ba8663006e4f12004c7110016143c28292b322da0f4c0048575034900de2c68fbc8007000c01b412f8006073207fc00301fd04a600181448197000c065403d800600f2093c00315b1047e00196008227000c089411980060a02038c00300e1045e0018ae4822b000c50c4111800609f2047c003011d042e00187de820b000c9b44103800609ca07cc003049103de0018b9c81eb000c11c40ed80063a7a075c0031af903a6001821281cf000c10840e3800655b2070c003041d037600193d881b7000c13340d7800658da06ac00303d1034e00195e8819f000c0eb40c980060762063c0030341031600181968187000ca5d40bd8006064a05dc0030b8502e6001817a816b000c53940b18006055a057c00315fd02b600181268153000c073409b8006026a053c003132d028e0018aea8143000c58040978846167a044c06500450206011807b004b0094026407b80f602040448091800602d43d940898006020405c8003010201940428bfd01120236a00859f05a6528a044c003016a020600687550a1e3cb203dcbff00f60204042c00301450206006808104020812040cce519a60b541658c99258e333a03dc0810e3613645ff8013001a4c1c0018d5100ca320c0e38e6b136a2ff403d40818a121c6c0018829010a028c04040858e620214006808100ca320c4da938f042e25b2042c509240e0da2040c003105202e203fc00300fd007e00f88031ba5017e00181af00be084203bc003016901ce1c9894c80df000c085899a80d3000c1088073032d017e1a9808480b7000c05c4027800606da012c537190604cc52d400580060012011c003219625bc29a80b8802b216400a80132ab9000e00180270046009466c4003804e33e40378027004602a4001920d19b2001cb374003804e123c03780a900be000c20b80230b32086c02d83b3077221b405390d9118a03acadb405f804e01bc4f1402780de01a40548077004e0d0c20b805b004e162c034806f0bf2008c04087d12ad2017c2d980e900462192040c02300d2009c1a18403085a162c03785f9010242f4846807d00be16cca2f4081804e162c034806f0bf2008c871800f0ae6017e222926a804f17e401386228083121c59940278c4a009c20b805b08061d4c034806f0112430c2fc802318a602dc6148edf008200840a590bd21ea02340af83f72336536c0fc95e51d72409c10a808b00bd009e04086250806009c13590bc804f01bc04486250046008401340818102008c037814b28f602261ff862480d317e43868de30111015e0c2805700d1022638690c30282105c1ff806f0046016c7d8815e810f0a24041c419083a018a040c2550102020cab18624810701bc2fc8255004602040548625010e0792040c0810eae020c12a802300de02a42fc91e30e6645ac29e40878b16406c2b980090889020612a802303ca020c037808107fe37b48ed92208107020420b82552796558c1ff91db00b5020604092b307fe019481d82552ac610b40118e8d0641020612a905325661ba4216840107fe0204011866c81031a74746406f804600ea028c16315ba2b6c56992451319009e20b8edf00b5008e011967f004633740589045004e024403780230bf6368ca95962719f20144026406f804e01bc66c40278046009c1139198804700ac011808100df589c6d183ff00dd02060118cd880df181c76f810480bf304c0928c711c7205c2011c5b51b46589c015805f00460c741ff80cf28ce057a011c0c51b46008c02f848f1d4222cc6de96b11189008e0408da3018a08dc24784d900be0c0c75088b30056589c20b802300de020c9e3806113c6014c06d40838066278c02980ce80df368c06282372c4e105c75086230e8614cc41b87ed107620ac040805f063a22cc905952b069a01bc136822103a2074c11a80831606021c43592990d224c7c2b0859707260e949048aee810f0d3418190b1010e37d41808aef1a5203cc458408795960a9c44f92ab065e2bda041c06f03a6017c1108da30046031411b9627082e3a8431187430a6620ec43d831d060622cc1a98083115a341c3278ac302560774462408383a607441a68da30c46482c43592990d224c7cb34856080df017c062806e8103123c26c805f1d4203146418995018a08dcb1384171b46188c3a18533107621ec18e83031166482ca9580231332266c68393c713220d34a6295c304da0884120951b10d607440e982b722b615841d2859680bf368c0158091018a020406e8da3018a00ac75088b3012202040418089010e025cb13805f0d4249c454682d10806033c47280412bca12143e3935a812f280c02640879b4600ac06280910102021a044c01b010f057c0264083818a3a84247801b091e368c75088b319f2028446b40819b463a84459952b2c4e2c1c1ff848f014e4ab424288d680f70814972406f9b46033490e80e080bf368c312806f00be34bc6a083ff1d1a519c18e406f80be08b46d18607020a01bc614807787fe000a037cda32419017e6d1805f1a8a017c3038105004e368c69780b707fe589a02fcda3004e017c3038105241a0e2c9fc405f9b4634bc001802707fe0fdc30381051fc631d42008edf243a02cc0d3405d815a069a028c3ff18a6162c3724039884619440a8403782aa))) (q (ReplayFast.packedGroup 6 0x15401780232332011202ad6050056008c028c055009900ee011804d06ea00ac0288055000200ec7cf405580ee020c0b5403b805600ec3ec405187ce419c0af403b895200ea022c0270226031201dc4ab00d649a40e283a7005a241420584070242008a019c04d004500a601980288063531c0b440298052021c01d802901d602ec0228031016201540934031805200ec07580bb00620134028806e806300a401d80eb01760114018806115b6015602a806e806300a402b80632cce2b5c018899480af00a4061823701d614cc2c7883b0e5221ec355922500ae07ea037c0771911015e01480bb008a4cbc1c98094805300a402280510ef2058a028c04500aa015a014c0290067001c01140298132000405d80eb00a2033c581802900c22b6c57a8033071a01bc2748ae713b6144401d8c9080df02842f184e480a300ec0288045062e0c8cb46405181d602ec000806f192500ce01d8099008a028403a80a700a216841e18811101e20343c7887f10c2028c04c80a10002011401981c9017e0fe49bd40a38b421d1c2f1937b0c2a001c067829f0e5207ec35540518002011456e84fb15a2129425580eb00a1028620d80de8133000402280b10142049c02a80a30132045c1c684fb00ea00ec053c53518e5028e20e80b0813312ac05380b10216011409380550002028405780dd01d61d147ed84a50145011608a818501321a6c07580c1143a000450b800d1af2280404489fb01960d3402282be8197030450e8001142e061404c869b01d6045405d800d135602244fd874b008e0d8c8608a0c818303040c28115141e10a404c869b01d602ec0ad85e328d503060c28115141e10a404c869b01d602ec2f180771ed902660678022812f4eac4b9409580ee0fd2049c0fd1919017602e8c5281172124017406791ca314c16280e480bb36ec47240378ca600ba00bc26d03a607441bd4001800214d400b80370eaa004c1f04017802e01749898229012d017601b82e5233225bc01cc12f004d005e0458093006e1d5401c800b09520a1c00b88d88073024c01c80371f9d00e60338039050e252402e40398072024e01b829d0219022e01b82e4807300e4005904480cf00e4033800b0e0e036c3aa906d00161e2c3ec830d2769019e3aa87130db620a40d58039806e1d5401c812b0966002c3bf9095265615cc07b403980720bf404987550e2605e401b88291e56019c01d82fd01261e1c12988d92d19019e112805d800200ac04a40398d1a1a5c259803781160004065803906ea002c03380d10cd6198ca18904505c23bcc0d38105052e026414e80d9082e01740608785202a00da068c0cb0a1e4ed2065c0390cd64bd42878375012f000404ac48f12de0ffc3ec804c81170a740458065136a052c01c800b14b6320c064938f01f6527c18e80f88117143c4b740678a1e21cc19193b480731294287907b0eaa1e9c14e81770a1e1d5438986d90db61e9c2e4848a802f1c4c60187868003000428783e68007122c437919e8003019c0018001002e022ca00812700720382045c3e7000a0f64033c0671a2600141f34067853a01ac000806700e9000e000801700560a741c6807500d6000c06582a3195d0006015829d012a045c20d806b0202045c20d8001011625840299002812b045c14c829d000203440b34017853a025408b806b012e005c20d810183d6167a04bc11700d60a4404b8166812b0a74035800b105212a41f38d130a72025415588dd0ab65a2204acca7092201d41f894b4805304b456480af00c200a44ed87f116061414045802f012a2b9c27e810100d632a204ac02913b604b48ae802f00c2022c0dc8109094a2bb44cc811d01f605b43d4879d21e62b6a014c15302661c0c8b880951332018456d802900a6211a04ac99902661294576811d00c206f4057829d02fa2c0c0a98507038a04240968ac906e600bc456953b111e224c44488950fce067c3f682ad012a0cac53a81b3156a04c48cc82f110e63b9a099c0af053a05f4581850715ce13ec09a4109825a2b240a389db0a0e042409941358ce251cc7bc4133853a2c0c57384fb015e05f456d838d1e8d02ae0168605015646643c089ad23110426057812d1592051c4ed8999028606640cd8061084602245268adb0e0603cc0838109038602f430284d7019d04c62528aed293e466455a81e3208a47e2096c15d0dd202bc0968b0302fa008c06780bd2d4645344b193530262527c8d9413180c2276c045850329162b9ca398d48825b141448980891499046e29f80768103121c04040f989e200347ea807b00d500de13b81e3008500260048022802b14440e291490c0a135c016854280130034019899b0142039c07c8537293e42ec8cc8015156e08f40f78ae900125abc0b24015801a266c01981bd0142039c07c8537038a0584a4f80ab2332181455b81e303de046c00a800902a600dc581874b0d020c3ca3a80f32a92062a01bc1c50366116c3ac84cd09520134488812d071a014c10f84808013039c07c80090a6d005600680e701f214dca4f8ab70066266c0508507001301343eb882309522c0a002c00b0e221c2c3828005001200dc28483cd22da13242ba80150ce618f4302804f2d2e52b42df82572b0500de959871104da002c01b916d0a2a12249598009000a1c4409889b52b06000403a83f71e19) (q (ReplayFast.packedGroup 6 0x2846344003801600240118003001f00640474003804609ac0058fa503a200ac0048051000214fc2a0853506da55442478165001e0044044809526c2000a005c02f03a600ac004800b044a008c368804d002a0f9c09d801704ca0b4416a84f0802f00243688023009a00ac09d80590b0e0984076826b067202840304015801600240e9805904c203b400b826d0116005419e811b0ec1005e00481d300460894076826b00c2005c00cc36306c2027200bc225001203b40e9805900461dac01580150cba013400490450039002e017802b0016008c026809318a9002e017802b0046013402e83ff11ae0026014803300121b34003802f063248fc011802b0442002c6148b99016e09ac4658077002709c41fb8dd480170024110806b0056001c004802f063248fc01186cd002e004c0058026802f00ac0038009005e0c6491f80230d9a1ae400b806f004e00e40d884050671005e01586cd001712ac028400980160024015801c8017001c00484f101460024015968d27a6314ca0496590166090a004c00b0032005c017826d046a004c0058599044a07440048035010a012c0698047085209d42f88052806b09b4346910300fa2e2a004c017005e09b411a80130016166401a80850096034c0048633007900d60e88225002609b42db868d2206035c9f380790346001c257921100d2008a00bc00b002e0066112806a802f00bc00585b70b62005c015826b044a074400c875900021a3406b93e7087e4b7c0d481a302462c7c582833502de10042558c37000e009a00cc0850045005e017800b04d608940e88017010a016a00bc5b70b621a3406b843f25be048c3638b05066a1004041816f01220232005c0a3001600bc0158017095243640184017801600bc0e881d3005609b40518019013e015c043801700e6520c01f8741014600d4018c007006100d600990d92cb2113c0c38007023e08ac01a4019801600bc01580a300c600640224063810a563476f4045805e07440e9802b04da004c0518ad50062091c1be90b101e25964037825e801709ac03b802b005e028c00584a921b212ac76f83f5008a14d401c400b801609ac015802f0146018c00cc14f000e00642578fe52aee009c01140198056028c02881e68017063c0e881d304d600ac051806300320db4005925c80c702148e58ede80331a3421981f503e6006473382590132029441240479e7a266a016c6df0e0a00b4247401f80560494023860b003d009e013806305ae01d2051c043005101161378044807309bc01c405f84de017a034c26f00d1005e1508016814309bc07f409f813e005a04ec26f0251026e1378118813309bc473409584de040a047c5cd002d02260e78016810f25dc00b408584de03d2040cc61002d01fe13781ba80ef42ec00b407584de039a039cd6d002d01be13780d480db09bc064406ba332005a027c26f009d009e137802680c709bc06240619132005a02bc23f002d01560f6801680a74054360403d8be23eec30d8afc806f0214000802480633a546294021815a02a404d82e70171005e00b806114e9005e534802112f61e6c0b48037002e014c035402180aa13645348169016a108c00b8001007a00dc4098821004229ac1c694590062141c5378471087201aa02ac017000200f401b8a77095629ac00393bc80a706f40299456806f29a402a8a6b002e000453b8057006e018a02bc05514d60e3400b800114ee13ec0b480b5084600f40308a7501e6015c44987f7102a0ff40188165038a29bc8508a672b7201ae2548a6c80c701545358017000229dc27d80b5007a03cc3a395590e0229bc1a695bb06dd018602a8a6b016a005c0008a770e8e05a43268a690b3a10a401e806b09f632f43928727225501560108a7502d225ec0de80b5002e000453b8747094a29a4536859d00a63bcc7ed40218956005e5388017069a05a405a80570e9e015403083670041015602a8a7714e205a402b801700da0d844dd802f251225ea02aca7102d202d43a78057002e0d340ed802186c626ec8608a66802f29c403186ed00da0154010806f0d1a0c649a18433002e015a037ca7100c625ec01781690e9229948be8a6880c729c453b801300c501b653b8169016a070453386d52a3a0632035c89110c6223c43d859d0852508a031cef302d229d43a6897b001a03bc9028a6880c329dc02ac16914ea02d402a81c1085600bc77988cd0e5242fa02bc0891461015605a8057107621ec087805480af10ac0e0912880ab10ac3a486ed2a3e20f443180ff0dda1a8c394803d2c21008601080228077001c278402d84de496200ac587103e01b2004c111060e023a003c02d00aa1214003800907ce123c2a08056801301542428060800f01542428061002a018c02a8107001a1214017803b0056008c01684ab001201341f3848f00d6001c2b9904b0da2098426b80ff01d23b62035c02b2c0a0ffc6148a030de20272031c055010200ba00ac055005e0054040406180ee0f9a00ac015004600b475a802b00a1005602a8485091e0f9c0168541002a015e201862a802b008c02a804d094a12ac000802d1d6a0c0c01d802b0012005406280bd01fe031c3a2807314050056255832303a600ec3fa801480ab01540008023004a0154934802f004600b403581c522aa02ac0224007841a010c003807e80ab) (ReplayFast.packedGroup 4 0xa40018023006e000c0028375004603340178025000201ec25b88a90d3900160018023006e000c011806d19060194017804300aa001401d80fb136a00340124005812e000e01480070006002c00483e71a260014b584009882e008c007826d00160884181800306ea192c0e881d3005600240088001001a43bc035802d009e026c00d80490d2601fc247401180460134017800f04da002c110800306ea07440e9802b00122db4b5893210cde038c22d8041091e18dc4fa807100fa013c092964d003e36cc04780b30041003e001800b03aa08841ba81d103a600ac004826b069240d4040800f009a0f9c0088c291196004c05b400f8006002481a896e8017000c1ba802f00560024005800f009a00c400883e71a2600147cf4011801210141ff801b091d003e005800306ea00ac017803304be0a3416793d2801700bc001826b00120dd40e98349005608cc8ec80670065000e017802b00163e940018023009a053400580230012003c135802b00163e940018023005e013400483e70362323403b82cd009e028478e870f0e122d3a001c02f001608840018023009a09b47d281d30056002409e8b99002a038c008808f06760cf4027858d1bc90056000805080230134004806b00be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36173 : (runProg 6 (evenMask 217) (s36173,get4 s36173 0) p36173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6709 := (m.poolC false [53, 57] [30] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h70 h76 h82 h88 h90 h96 h98 h100 h102 h103 h108 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u103 (R u79 Z2447 79) 103) 127)
  have good : Claims4 f s36173 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z966 u81 81),(R (R Z5211 u32 32) u96 96),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u103 Z2006 103),(R Z6724 u70 70),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u127 (R u103 Z2849 103) 127),(R Z7442 u118 118),(R u127 (R u103 Z2849 103) 127),(R u127 (R u103 Z2849 103) 127)⟩⟩,⟨⟨Z249,Z3863,Z249,Z249⟩,⟨Z1174,(R (R (R (R Z5532 u32 32) u90 90) u96 96) u100 100),Z1174,Z1174⟩,⟨Z2172,(R Z6854 u118 118),Z2172,Z2172⟩,⟨(R u63 Z3025 63),(R Z7565 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z478,Z4781,Z478,Z478⟩,⟨Z1393,(R (R Z5751 u32 32) u96 96),Z1393,Z1393⟩,⟨(R u38 Z2368 38),(R (R Z6980 u70 70) u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3202,Z7698,Z3202,Z3202⟩⟩,⟨⟨Z710,(R (R Z4975 u76 76) u90 90),Z710,Z710⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6255 u98 98),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2609 49),Z7117,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z998 82),(R Z5276 u100 100),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u38 Z2045 38),Z6747,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2902,(R Z7490 u88 88),Z2902,Z2902⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z3987,(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,⟨(R Z1203 u32 32),(R Z5578 u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2235,(R Z6892 u70 70),Z2235,Z2235⟩,⟨Z3086,(R Z7593 u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z531 15),(R Z4819 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1445 u76 76) u96 96),Z5849,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R Z2400 u102 102),(R Z7002 u70 70),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3233 63),(R Z7737 u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5018 u76 76) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u103 Z1809 103),(R Z6410 u98 98),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2666,(R Z7143 u118 118),Z2666,Z2666⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1057,(R (R (R Z5363 u32 32) u96 96) u100 100),Z1057,Z1057⟩,⟨Z2110,Z6806,Z2110,Z2110⟩,⟨(R u113 Z2953 113),(R Z7515 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z377,(R (R (R Z4513 u32 32) u96 96) u100 100),Z377,Z377⟩,⟨(R Z1287 u81 81),(R (R Z5656 u32 32) u96 96),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2319,(R (R Z6932 u70 70) u88 88),Z2319,Z2319⟩,⟨(R u108 Z3111 108),Z7642,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4861 u100 100),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1493,(R Z6023 u118 118),Z1493,Z1493⟩,⟨(R u108 Z2498 108),(R Z7031 u70 70),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7757 u98 98) u118 118),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z5108 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1843 u44 44),(R Z6542 u98 98),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z2697 u100 100),(R Z7309 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3506⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3828,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1086,Z5417,Z1086,Z1086⟩,⟨Z2143,Z6832,Z2143,Z2143⟩,⟨Z2994,(R Z7536 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4737 u76 76) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,(R (R Z5733 u32 32) u96 96),Z1343,Z1343⟩,⟨Z2352,(R (R Z6956 u70 70) u88 88),Z2352,Z2352⟩,⟨(R u127 Z3162 127),(R Z7671 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z671,(R Z4914 u76 76),Z671,Z671⟩,⟨Z1534,(R Z6070 u70 70),Z1534,Z1534⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7092 u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3318,(R Z7801 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R Z5153 u100 100),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R u38 Z1932 38),(R Z6667 u118 118),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u38 Z2765 38),Z7366,(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z975,(R Z5228 u90 90),Z975,Z975⟩,⟨(R u103 Z2015 103),(R Z6730 u70 70),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2871,(R Z7449 u98 98),Z2871,Z2871⟩⟩,⟨⟨Z261,Z3873,Z261,Z261⟩,⟨(R Z1180 u88 88),(R (R (R Z5538 u32 32) u90 90) u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2181,Z6866,Z2181,Z2181⟩,⟨(R u127 Z3049 127),Z7574,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z503,(R (R Z4788 u32 32) u96 96),Z503,Z503⟩,⟨Z1398,(R Z5770 u100 100),Z1398,Z1398⟩,⟨Z2380,(R Z6985 u70 70),Z2380,Z2380⟩,⟨Z3213,(R Z7710 u118 118),Z3213,Z3213⟩⟩,⟨⟨(R Z719 u70 70),(R Z4988 u76 76),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6302,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),(R Z7126 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1005,Z5300,Z1005,Z1005⟩,⟨Z2049,(R Z6783 u98 98),Z2049,Z2049⟩,⟨(R Z2910 u88 88),(R Z7497 u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R (R Z4148 u32 32) u96 96),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1236,(R (R (R Z5598 u32 32) u96 96) u100 100),Z1236,Z1236⟩,⟨(R u108 Z2274 108),(R Z6897 u70 70),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3095 u44 44),Z7602,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),Z4834,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1454,Z5859,Z1454,Z1454⟩,⟨Z2454,(R Z7008 u70 70),Z2454,Z2454⟩,⟨(R u63 Z3241 63),(R Z7741 u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z5059 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1819,(R Z6443 u118 118),Z1819,Z1819⟩,⟨Z2672,(R Z7156 u118 118),Z2672,Z2672⟩,Z3454⟩⟩,⟨⟨⟨Z139,Z3771,Z139,Z139⟩,⟨Z1069,(R (R Z5369 u32 32) u96 96),Z1069,Z1069⟩,⟨Z2116,Z6811,Z2116,Z2116⟩,⟨Z2961,(R Z7521 u88 88),Z2961,Z2961⟩⟩,⟨⟨Z397,(R (R Z4536 u32 32) u96 96),Z397,Z397⟩,⟨Z1294,(R (R Z5661 u32 32) u96 96),Z1294,Z1294⟩,⟨Z2330,(R Z6939 u70 70),Z2330,Z2330⟩,⟨Z3115,(R Z7646 u98 98),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z622 15),Z4890,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1497,(R Z6042 u70 70),Z1497,Z1497⟩,⟨(R u49 Z2519 49),(R (R Z7036 u70 70) u118 118),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3267 63),(R Z7765 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5114 u90 90),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u38 Z1880 38),(R Z6558 u98 98),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u49 Z2706 49),(R Z7322 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3519⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3832,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1096,(R (R (R Z5454 u32 32) u96 96) u100 100),Z1096,Z1096⟩,⟨Z2153,Z6838,Z2153,Z2153⟩,⟨Z3005,(R Z7542 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u65 Z447 65),(R Z4747 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1366,(R (R Z5737 u32 32) u96 96),Z1366,Z1366⟩,⟨(R u38 Z2356 38),(R (R Z6961 u70 70) u98 98),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3166 127),Z7684,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z690,(R (R Z4923 u76 76) u90 90),Z690,Z690⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z6086 u70 70),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2544 49),Z7096,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3324,(R Z7821 u118 118),Z3324,Z3324⟩⟩,⟨⟨Z940,Z5174,Z940,Z940⟩,⟨(R u38 Z1936 38),(R Z6703 u118 118),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u38 Z2773 38),(R Z7395 u118 118),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3660,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z979,(R (R Z5261 u32 32) u96 96),Z979,Z979⟩,⟨(R (R u103 Z2027 103) u111 111),Z6737,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2877,Z7457,Z2877,Z2877⟩⟩,⟨⟨(R u38 Z267 38),Z3877,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1186,(R (R Z5544 u90 90) u100 100),Z1186,Z1186⟩,⟨(R Z2214 u44 44),Z6878,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3057 127),(R Z7578 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4797,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1408,(R Z5774 u100 100),Z1408,Z1408⟩,⟨Z2387,(R (R Z6992 u70 70) u98 98),Z2387,Z2387⟩,⟨Z3222,Z7722,Z3222,Z3222⟩⟩,⟨⟨(R Z723 u70 70),(R (R (R Z5006 u32 32) u76 76) u96 96),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1736,(R Z6342 u118 118),Z1736,Z1736⟩,⟨(R u113 Z2634 113),(R Z7130 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u82 Z1012 82),(R (R Z5316 u32 32) u96 96),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u103 Z2066 103),(R Z6794 u88 88),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u49 Z2921 49),(R (R Z7502 u88 88) u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z359,(R (R Z4272 u32 32) u96 96),Z359,Z359⟩,⟨Z1273,(R (R Z5604 u32 32) u96 96),Z1273,Z1273⟩,⟨(R u108 (R Z2291 u76 76) 108),(R (R Z6918 u70 70) u88 88),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u108 Z3100 108),Z7617,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z568,(R (R (R Z4849 u32 32) u96 96) u100 100),Z568,Z568⟩,⟨Z1478,Z5970,Z1478,Z1478⟩,⟨Z2478,(R (R Z7014 u70 70) u118 118),Z2478,Z2478⟩,⟨(R u127 Z3250 127),(R Z7747 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z754 79),Z5071,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1825,(R Z6486 u118 118),Z1825,Z1825⟩,⟨Z2682,Z7162,Z2682,Z2682⟩,Z3460⟩⟩,⟨⟨⟨Z158,Z3794,Z158,Z158⟩,⟨(R Z1074 u81 81),(R Z5378 u100 100),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2130,(R Z6819 u98 98),Z2130,Z2130⟩,⟨Z2981,(R (R Z7525 u88 88) u98 98),Z2981,Z2981⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z4544 u32 32) u96 96),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1301,(R (R (R Z5710 u32 32) u96 96) u100 100),Z1301,Z1301⟩,⟨(R Z2343 u111 111),(R (R Z6947 u70 70) u88 88),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3124,(R Z7651 u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z647 79),Z4901,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1506,(R Z6051 u70 70),Z1506,Z1506⟩,⟨(R u113 Z2527 113),(R Z7083 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3291 127),Z7779,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u82 Z902 82),(R (R Z5141 u32 32) u96 96),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1917,(R (R Z6563 u98 98) u118 118),Z1917,Z1917⟩,⟨(R u113 Z2738 113),(R Z7343 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3848,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1130,(R (R Z5460 u32 32) u96 96),Z1130,Z1130⟩,⟨(R Z2158 u44 44),(R Z6842 u98 98),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3014 u90 90),(R (R Z7550 u88 88) u118 118),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z455,(R (R Z4757 u32 32) u96 96),Z455,Z455⟩,⟨Z1375,(R (R Z5743 u32 32) u96 96),Z1375,Z1375⟩,⟨Z2360,(R Z6970 u70 70),Z2360,Z2360⟩,⟨Z3194,(R Z7688 u98 98),Z3194,Z3194⟩⟩,⟨⟨Z694,(R (R Z4938 u76 76) u90 90),Z694,Z694⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z6094 u70 70) u118 118),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2569 113),Z7106,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3341,(R Z7832 u118 118),Z3341,Z3341⟩⟩,⟨⟨Z950,Z5183,Z950,Z950⟩,⟨(R u38 Z1940 38),(R Z6713 u70 70),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u63 Z2815 63),(R Z7408 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3699,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z989,(R (R Z5265 u32 32) u96 96),Z989,Z989⟩,⟨(R u38 Z2041 38),Z6742,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2883,(R Z7486 u118 118),Z2883,Z2883⟩⟩,⟨⟨(R u15 Z308 15),Z3881,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1194,(R Z5568 u90 90),Z1194,Z1194⟩,⟨(R u108 Z2223 108),(R (R Z6887 u70 70) u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3068,(R Z7588 u98 98),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z517 15),Z4810,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1429,(R Z5785 u100 100),Z1429,Z1429⟩,⟨(R Z2396 u102 102),(R (R Z6997 u70 70) u98 98),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R Z3227 u118 118),Z7731,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5010 u32 32) u76 76) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1788 u39 39),(R Z6366 u88 88),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2647,(R (R Z7135 u98 98) u118 118),Z2647,Z2647⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1048,(R Z5337 u90 90),Z1048,Z1048⟩,⟨Z2084,(R Z6799 u88 88),Z2084,Z2084⟩,⟨(R u113 Z2943 113),(R Z7509 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z372,(R (R (R Z4380 u32 32) u90 90) u96 96),Z372,Z372⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5610 u100 100),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2295,(R Z6925 u70 70),Z2295,Z2295⟩,⟨(R u108 Z3107 108),Z7634,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4855 u32 32) u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1482,(R Z5990 u98 98),Z1482,Z1482⟩,⟨(R u108 Z2493 108),(R Z7019 u70 70),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3256 127),(R (R Z7752 u98 98) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z5088 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1834,(R Z6534 u98 98),Z1834,Z1834⟩,⟨Z2691,(R Z7170 u118 118),Z2691,Z2691⟩,Z3498⟩⟩,⟨⟨⟨Z164,Z3813,Z164,Z164⟩,⟨Z1079,Z5399,Z1079,Z1079⟩,⟨Z2135,(R Z6827 u118 118),Z2135,Z2135⟩,⟨Z2989,(R (R Z7530 u88 88) u98 98),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z414 1),Z4693,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1310 u18 18),(R (R (R Z5714 u32 32) u96 96) u100 100),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2348,(R (R Z6951 u70 70) u88 88),Z2348,Z2348⟩,⟨(R u127 Z3151 127),Z7659,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4906 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1517,(R (R Z6062 u70 70) u98 98),Z1517,Z1517⟩,⟨(R u113 Z2532 113),(R Z7087 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3296 127),(R Z7792 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R Z5145 u32 32) u96 96),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨(R u38 Z1928 38),(R Z6595 u118 118),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2745 113),(R Z7358 u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3859,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1155,(R (R (R Z5510 u32 32) u90 90) u96 96),Z1155,Z1155⟩,⟨(R u108 Z2165 108),(R Z6847 u98 98),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3018,(R Z7561 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z470,Z4768,Z470,Z470⟩,⟨Z1388,(R (R Z5747 u32 32) u96 96),Z1388,Z1388⟩,⟨Z2364,(R Z6974 u70 70),Z2364,Z2364⟩,⟨Z3198,(R Z7693 u98 98),Z3198,Z3198⟩⟩,⟨⟨Z703,(R (R Z4952 u76 76) u90 90),Z703,Z703⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6131 u98 98),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2596 49),Z7112,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3355,(R Z7851 u118 118),Z3355,Z3355⟩⟩,⟨⟨Z961,(R Z5194 u90 90),Z961,Z961⟩,⟨(R u38 Z1944 38),(R Z6720 u70 70),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 (R u103 Z2840 103) 127),(R Z7424 u98 98),(R u127 (R u103 Z2840 103) 127),(R u127 (R u103 Z2840 103) 127)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z967 u81 81),Z5219,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u103 Z2007 103),(R Z6727 u70 70),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u127 Z2850 127),(R Z7444 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u38 Z251 38),Z3864,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R Z1176 u88 88),(R (R (R Z5535 u32 32) u90 90) u96 96),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2174 108),Z6855,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3031 63),(R (R Z7566 u88 88) u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z483,Z4784,Z483,Z483⟩,⟨Z1394,(R (R Z5752 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2375,(R Z6981 u70 70),Z2375,Z2375⟩,⟨Z3203,Z7702,Z3203,Z3203⟩⟩,⟨⟨Z713,(R (R Z4976 u76 76) u90 90),Z713,Z713⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6286 u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),(R Z7118 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z999 82),Z5295,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u38 Z2046 38),Z6767,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z7491 u88 88) u98 98),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4007 u32 32) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1204 u32 32),(R Z5580 u90 90),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R Z2241 u111 111),(R Z6893 u70 70),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3092 u44 44),(R Z7594 u98 98),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4822 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z5850,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7005 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3234 63),(R Z7738 u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5038 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u103 Z1810 103),Z6414,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2667,Z7148,Z2667,Z2667⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1058,(R (R Z5366 u32 32) u96 96),Z1058,Z1058⟩,⟨Z2112,Z6807,Z2112,Z2112⟩,⟨(R u113 Z2955 113),(R Z7518 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z378,(R (R (R Z4516 u32 32) u96 96) u100 100),Z378,Z378⟩,⟨Z1289,(R (R Z5657 u32 32) u96 96),Z1289,Z1289⟩,⟨Z2326,(R Z6934 u70 70),Z2326,Z2326⟩,⟨Z3112,(R Z7643 u98 98),Z3112,Z3112⟩⟩,⟨⟨Z618,(R Z4864 u100 100),Z618,Z618⟩,⟨Z1494,(R Z6030 u70 70),Z1494,Z1494⟩,⟨(R Z2504 u111 111),(R (R Z7032 u70 70) u118 118),(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3264,(R Z7758 u98 98),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z786 79),(R Z5110 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1844 u44 44),(R Z6543 u98 98),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2698 u100 100),(R (R Z7310 u88 88) u98 98),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3510⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3829,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1090,(R (R (R Z5420 u32 32) u90 90) u96 96),Z1090,Z1090⟩,⟨Z2144,Z6835,Z2144,Z2144⟩,⟨Z2997,(R (R Z7537 u88 88) u118 118),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4740 u32 32) u76 76) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1345,(R (R Z5734 u32 32) u96 96),Z1345,Z1345⟩,⟨(R u38 Z2353 38),(R (R (R Z6957 u70 70) u88 88) u118 118),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3163 127),Z7674,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z676,(R Z4917 u76 76),Z676,Z676⟩,⟨Z1535,(R Z6071 u70 70),Z1535,Z1535⟩,⟨Z2541,(R (R Z7093 u88 88) u118 118),Z2541,Z2541⟩,⟨Z3319,(R Z7813 u118 118),Z3319,Z3319⟩⟩,⟨⟨Z917,(R Z5154 u100 100),Z917,Z917⟩,⟨(R u38 Z1933 38),(R Z6694 u118 118),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u38 Z2767 38),Z7367,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z976,(R (R Z5236 u32 32) u96 96),Z976,Z976⟩,⟨(R u103 Z2016 103),(R Z6734 u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2872,(R Z7450 u98 98),Z2872,Z2872⟩⟩,⟨⟨(R u38 Z262 38),Z3874,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1181,(R (R (R Z5539 u32 32) u90 90) u96 96),Z1181,Z1181⟩,⟨(R Z2187 u98 98),(R Z6867 u118 118),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u127 Z3050 127),Z7575,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4789 u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1402,(R Z5771 u100 100),Z1402,Z1402⟩,⟨Z2381,(R Z6988 u70 70),Z2381,Z2381⟩,⟨Z3215,Z7715,Z3215,Z3215⟩⟩,⟨⟨Z720,(R (R (R Z4991 u32 32) u76 76) u96 96),Z720,Z720⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6310 u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),Z7127,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3719,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1006,Z5307,Z1006,Z1006⟩,⟨Z2050,Z6784,Z2050,Z2050⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z7498 u88 88),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R (R Z4212 u32 32) u96 96),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1238,(R (R Z5601 u32 32) u96 96),Z1238,Z1238⟩,⟨(R u108 Z2280 108),(R Z6898 u70 70),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z3096 u44 44),(R Z7603 u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),Z4835,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1470,Z5865,Z1470,Z1470⟩,⟨(R Z2475 u44 44),(R Z7009 u70 70),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3247 63),(R Z7744 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5062 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1821,(R Z6454 u98 98),Z1821,Z1821⟩,⟨Z2673,Z7157,Z2673,Z2673⟩,Z3455⟩⟩,⟨⟨⟨Z141,Z3773,Z141,Z141⟩,⟨(R Z1070 u81 81),(R (R Z5370 u32 32) u96 96),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2119,Z6815,Z2119,Z2119⟩,⟨Z2965,(R (R Z7522 u88 88) u98 98),Z2965,Z2965⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z4540 u32 32) u96 96),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1295,(R (R Z5662 u32 32) u96 96),Z1295,Z1295⟩,⟨Z2338,(R Z6943 u70 70),Z2338,Z2338⟩,⟨(R u108 Z3116 108),(R Z7648 u98 98),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z634 15),Z4897,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1499,(R Z6043 u70 70),Z1499,Z1499⟩,⟨(R u49 Z2524 49),(R Z7058 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),(R (R Z7766 u98 98) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5116 u32 32) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u103 Z1911 103),(R Z6559 u98 98),(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨(R u49 Z2707 49),(R Z7333 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3521⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3842,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u82 Z1107 82),(R (R Z5457 u32 32) u96 96),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2154,(R Z6839 u98 98),Z2154,Z2154⟩,⟨Z3008,(R (R Z7544 u88 88) u118 118),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z449 65),(R Z4748 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1369,(R (R Z5740 u32 32) u96 96),Z1369,Z1369⟩,⟨(R u38 Z2357 38),(R Z6964 u70 70),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3175,(R Z7685 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z691,(R (R (R Z4926 u32 32) u76 76) u96 96),Z691,Z691⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6087 u70 70),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2546 49),(R Z7097 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,(R Z7828 u118 118),Z3325,Z3325⟩⟩,⟨⟨Z941,Z5175,Z941,Z941⟩,⟨(R u38 Z1937 38),(R Z6709 u118 118),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2775,(R Z7397 u118 118),Z2775,Z2775⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z980,(R (R Z5262 u32 32) u96 96),Z980,Z980⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z6738 u98 98),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2878,Z7458,Z2878,Z2878⟩⟩,⟨⟨Z268,Z3878,Z268,Z268⟩,⟨Z1188,(R (R Z5547 u90 90) u100 100),Z1188,Z1188⟩,⟨(R u108 Z2217 108),(R Z6881 u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3061 127),Z7581,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4798,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1409,(R Z5775 u100 100),Z1409,Z1409⟩,⟨Z2390,(R (R Z6993 u70 70) u98 98),Z2390,Z2390⟩,⟨(R Z3224 u118 118),Z7727,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,(R Z6354 u88 88),Z1765,Z1765⟩,⟨(R u113 Z2635 113),(R Z7131 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1021 u88 88),(R (R (R Z5329 u32 32) u90 90) u96 96),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2076,(R Z6795 u88 88),Z2076,Z2076⟩,⟨(R u49 Z2927 49),(R Z7503 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z365,(R (R Z4328 u32 32) u96 96),Z365,Z365⟩,⟨Z1274,(R (R Z5605 u32 32) u96 96),Z1274,Z1274⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6920 u70 70),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3101,(R Z7630 u118 118),Z3101,Z3101⟩⟩,⟨⟨Z573,(R (R Z4852 u32 32) u96 96),Z573,Z573⟩,⟨Z1479,(R Z5974 u88 88),Z1479,Z1479⟩,⟨(R Z2479 u44 44),(R Z7015 u70 70),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3252 127),(R Z7748 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5074 u90 90),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1828,(R Z6495 u98 98),Z1828,Z1828⟩,⟨Z2684,Z7167,Z2684,Z2684⟩,Z3463⟩⟩,⟨⟨⟨Z159,Z3797,Z159,Z159⟩,⟨(R Z1075 u81 81),(R Z5379 u100 100),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2131,Z6820,Z2131,Z2131⟩,⟨Z2984,(R (R Z7527 u88 88) u98 98),Z2984,Z2984⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4548 u32 32) u96 96),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1304,(R (R (R Z5711 u32 32) u96 96) u100 100),Z1304,Z1304⟩,⟨(R Z2344 u111 111),(R (R Z6948 u70 70) u88 88),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3127 63),Z7653,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4902,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1507,(R Z6054 u70 70),Z1507,Z1507⟩,⟨(R u113 Z2528 113),(R Z7084 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3292 127),(R Z7780 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u82 Z903 82),(R (R Z5142 u32 32) u96 96),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R Z1922 u102 102),(R Z6566 u98 98),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2739 113),(R Z7351 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3849,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1135,(R (R Z5461 u32 32) u96 96),Z1135,Z1135⟩,⟨(R Z2159 u44 44),(R Z6844 u98 98),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3015 u90 90),(R Z7551 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z459,(R Z4758 u100 100),Z459,Z459⟩,⟨Z1381,(R (R Z5744 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2361,(R Z6971 u70 70),Z2361,Z2361⟩,⟨Z3195,(R Z7689 u98 98),Z3195,Z3195⟩⟩,⟨⟨Z695,(R (R (R Z4941 u32 32) u76 76) u96 96),Z695,Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6095 u70 70) u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z7107,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3351,Z7839,Z3351,Z3351⟩⟩,⟨⟨Z951,Z5186,Z951,Z951⟩,⟨(R u38 Z1941 38),(R Z6715 u70 70),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u63 Z2821 63),(R (R Z7409 u88 88) u118 118),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨Z35,Z3703,Z35,Z35⟩,⟨Z990,(R (R Z5266 u32 32) u96 96),Z990,Z990⟩,⟨(R u38 Z2042 38),Z6744,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2884,Z7487,Z2884,Z2884⟩⟩,⟨⟨(R u79 Z328 79),Z3882,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1195,(R Z5569 u90 90),Z1195,Z1195⟩,⟨(R u108 Z2224 108),(R Z6889 u70 70),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3071,(R Z7589 u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z518 15),(R Z4813 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5839,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2397,(R (R Z6998 u70 70) u98 98),Z2397,Z2397⟩,⟨(R Z3228 u118 118),(R Z7732 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5011 u32 32) u76 76) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1789,(R Z6390 u88 88),Z1789,Z1789⟩,⟨Z2653,(R Z7136 u98 98),Z2653,Z2653⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1051,(R (R Z5341 u32 32) u96 96),Z1051,Z1051⟩,⟨Z2104,(R Z6803 u88 88),Z2104,Z2104⟩,⟨(R u113 Z2946 113),(R (R Z7510 u88 88) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z374,(R (R Z4428 u32 32) u96 96),Z374,Z374⟩,⟨(R (R Z1283 u81 81) u90 90),Z5647,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2300,(R Z6929 u70 70),Z2300,Z2300⟩,⟨Z3108,Z7639,Z3108,Z3108⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4856 u32 32) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1490,(R Z5991 u98 98),Z1490,Z1490⟩,⟨Z2494,(R (R Z7020 u70 70) u118 118),Z2494,Z2494⟩,⟨(R u127 Z3257 127),(R Z7753 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5091 u32 32) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1837,(R Z6535 u98 98),Z1837,Z1837⟩,⟨(R Z2694 u100 100),Z7171,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3500⟩⟩,⟨⟨⟨Z165,Z3823,Z165,Z165⟩,⟨Z1080,Z5412,Z1080,Z1080⟩,⟨Z2136,Z6828,Z2136,Z2136⟩,⟨Z2990,(R Z7532 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z415 1),(R Z4733 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1312 u18 18),(R (R (R Z5715 u32 32) u96 96) u100 100),(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨Z2349,(R (R Z6952 u70 70) u88 88),Z2349,Z2349⟩,⟨(R u127 Z3152 127),(R Z7665 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4907 u76 76) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1518,(R (R Z6063 u70 70) u98 98),Z1518,Z1518⟩,⟨(R u113 Z2534 113),(R Z7088 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3298 127),(R Z7794 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R Z5146 u32 32) u96 96),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨(R u38 Z1929 38),(R Z6622 u118 118),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2750 u118 118),(R Z7359 u98 98),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3860,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1167,(R Z5518 u90 90),Z1167,Z1167⟩,⟨(R u108 Z2166 108),Z6849,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3019 63),(R (R Z7562 u88 88) u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z471,(R Z4770 u90 90),Z471,Z471⟩,⟨Z1389,(R (R Z5748 u32 32) u96 96),Z1389,Z1389⟩,⟨(R u38 Z2365 38),(R Z6975 u70 70),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3199,(R Z7694 u98 98),Z3199,Z3199⟩⟩,⟨⟨Z704,(R (R (R Z4955 u32 32) u76 76) u96 96),Z704,Z704⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6162 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),Z7114,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3357,(R Z7852 u118 118),Z3357,Z3357⟩⟩,⟨⟨Z963,(R (R Z5197 u32 32) u96 96),Z963,Z963⟩,⟨(R u38 Z1945 38),(R (R Z6721 u70 70) u98 98),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u127 Z2841 127),Z7431,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z969 u81 81),(R (R (R Z5224 u32 32) u90 90) u96 96),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u103 Z2009 103),(R Z6728 u70 70),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u127 (R u103 Z2852 103) 127),(R Z7445 u98 98),(R u127 (R u103 Z2852 103) 127),(R u127 (R u103 Z2852 103) 127)⟩⟩,⟨⟨(R u38 Z256 38),Z3866,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R Z1177 u88 88),(R (R (R Z5536 u32 32) u90 90) u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2175 108),Z6856,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3037 63),Z7567,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z484,(R Z4785 u90 90),Z484,Z484⟩,⟨Z1396,(R Z5768 u100 100),Z1396,Z1396⟩,⟨Z2377,(R (R Z6982 u70 70) u98 98),Z2377,Z2377⟩,⟨Z3209,(R Z7703 u118 118),Z3209,Z3209⟩⟩,⟨⟨Z716,(R (R Z4978 u76 76) u90 90),Z716,Z716⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6287 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),Z7121,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z1000 82),Z5296,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2047,(R Z6769 u98 98),Z2047,Z2047⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z7492 u88 88),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R (R Z4008 u32 32) u96 96),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1205,(R Z5581 u90 90),Z1205,Z1205⟩,⟨(R u108 Z2269 108),(R Z6894 u70 70),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3093,(R (R Z7595 u98 98) u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z551 79),(R Z4823 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1447,Z5853,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7006 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),(R (R Z7739 u98 98) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5051 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1811,Z6438,Z1811,Z1811⟩,⟨Z2670,(R Z7150 u118 118),Z2670,Z2670⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1063,(R (R Z5367 u32 32) u96 96),Z1063,Z1063⟩,⟨Z2113,(R Z6808 u98 98),Z2113,Z2113⟩,⟨(R u113 Z2956 113),(R Z7519 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z379,(R (R Z4528 u32 32) u96 96),Z379,Z379⟩,⟨Z1291,(R (R Z5659 u32 32) u96 96),Z1291,Z1291⟩,⟨Z2327,(R Z6935 u70 70),Z2327,Z2327⟩,⟨(R u108 Z3113 108),(R Z7644 u98 98),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4865 u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1495,(R Z6031 u70 70),Z1495,Z1495⟩,⟨(R u49 Z2509 49),(R (R Z7034 u70 70) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3265 63),(R Z7763 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z5111 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1871,(R Z6547 u98 98),Z1871,Z1871⟩,⟨(R Z2699 u100 100),(R Z7311 u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3512⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3830,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1091,(R (R Z5432 u32 32) u96 96),Z1091,Z1091⟩,⟨Z2145,Z6836,Z2145,Z2145⟩,⟨Z3002,(R Z7538 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4741 u76 76) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,(R (R Z5735 u32 32) u96 96),Z1356,Z1356⟩,⟨Z2354,(R (R Z6958 u70 70) u88 88),Z2354,Z2354⟩,⟨(R u127 Z3164 127),Z7677,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z688,(R Z4918 u76 76),Z688,Z688⟩,⟨Z1536,(R Z6075 u70 70),Z1536,Z1536⟩,⟨(R u49 Z2542 49),(R Z7094 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,(R Z7815 u118 118),Z3320,Z3320⟩⟩,⟨⟨Z938,(R Z5155 u100 100),Z938,Z938⟩,⟨(R u38 Z1934 38),(R Z6695 u118 118),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2768,(R Z7375 u118 118),Z2768,Z2768⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z977,(R (R Z5247 u32 32) u96 96),Z977,Z977⟩,⟨(R (R u103 Z2024 103) u111 111),Z6735,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2874,(R (R Z7451 u98 98) u118 118),Z2874,Z2874⟩⟩,⟨⟨(R u38 Z263 38),Z3875,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1183,(R (R (R Z5540 u32 32) u90 90) u96 96),Z1183,Z1183⟩,⟨Z2189,Z6868,Z2189,Z2189⟩,⟨(R u127 Z3051 127),(R Z7576 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4795,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1403,(R Z5772 u100 100),Z1403,Z1403⟩,⟨Z2384,(R Z6989 u70 70),Z2384,Z2384⟩,⟨Z3216,(R Z7716 u118 118),Z3216,Z3216⟩⟩,⟨⟨(R Z721 u70 70),(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u38 Z1723 38),(R Z6311 u98 98),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2632 113),(R Z7128 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3724,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1010 82),Z5311,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u103 Z2064 103),Z6790,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2912,(R (R Z7499 u88 88) u118 118),Z2912,Z2912⟩⟩,⟨⟨Z353,(R (R Z4269 u32 32) u96 96),Z353,Z353⟩,⟨Z1259,(R (R Z5602 u32 32) u96 96),Z1259,Z1259⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z6899 u70 70) u118 118),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R Z3097 u44 44),(R Z7610 u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4838 u32 32) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1471,(R Z5954 u70 70),Z1471,Z1471⟩,⟨(R Z2476 u44 44),(R Z7012 u70 70),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3248 127),(R Z7745 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z5063 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1822,(R Z6455 u98 98),Z1822,Z1822⟩,⟨Z2678,Z7159,Z2678,Z2678⟩,Z3456⟩⟩,⟨⟨⟨Z149,Z3774,Z149,Z149⟩,⟨(R Z1071 u81 81),(R (R Z5371 u32 32) u96 96),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2121,(R Z6816 u118 118),Z2121,Z2121⟩,⟨Z2977,(R (R Z7523 u88 88) u98 98),Z2977,Z2977⟩⟩,⟨⟨(R Z401 u70 70),(R (R Z4541 u32 32) u96 96),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1298,(R Z5665 u100 100),Z1298,Z1298⟩,⟨Z2340,(R (R Z6944 u70 70) u118 118),Z2340,Z2340⟩,⟨(R u108 Z3117 108),(R Z7649 u98 98),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4898,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1500,(R (R Z6046 u70 70) u88 88),Z1500,Z1500⟩,⟨(R u113 Z2525 113),(R Z7068 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3270 63),(R Z7767 u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5127 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u103 Z1912 103),(R (R Z6561 u98 98) u118 118),(R u103 Z1912 103),(R u103 Z1912 103)⟩,⟨(R u49 Z2719 49),Z7340,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3524⟩⟩,⟨⟨⟨Z194,Z3845,Z194,Z194⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R Z5458 u32 32) u96 96),(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2155,(R Z6840 u98 98),Z2155,Z2155⟩,⟨Z3012,(R Z7548 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z450 65),Z4753,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1370,(R (R Z5741 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2358,(R Z6968 u70 70),Z2358,Z2358⟩,⟨Z3177,Z7686,Z3177,Z3177⟩⟩,⟨⟨Z692,(R Z4930 u76 76),Z692,Z692⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6090 u70 70),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2547 49),Z7100,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3328,(R Z7830 u118 118),Z3328,Z3328⟩⟩,⟨⟨Z948,Z5177,Z948,Z948⟩,⟨(R u38 Z1938 38),(R Z6710 u118 118),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2806,(R Z7399 u88 88),Z2806,Z2806⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3677,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z987,(R (R Z5263 u32 32) u96 96),Z987,Z987⟩,⟨(R (R u103 Z2029 103) u111 111),Z6739,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2880,(R Z7459 u118 118),Z2880,Z2880⟩⟩,⟨⟨Z300,Z3879,Z300,Z300⟩,⟨Z1189,(R (R Z5548 u90 90) u100 100),Z1189,Z1189⟩,⟨(R u108 Z2218 108),Z6882,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3062 127),(R Z7586 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z512,(R (R Z4802 u32 32) u96 96),Z512,Z512⟩,⟨Z1410,(R Z5779 u100 100),Z1410,Z1410⟩,⟨Z2393,(R (R Z6994 u70 70) u98 98),Z2393,Z2393⟩,⟨(R Z3225 u118 118),(R Z7728 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5008 u32 32) u76 76) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1786 u39 39),(R (R Z6362 u88 88) u98 98),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2636 113),(R Z7133 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1023,(R (R Z5330 u90 90) u100 100),Z1023,Z1023⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z6796 u88 88) u98 98),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u49 Z2932 49),(R Z7506 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z366,(R (R (R Z4377 u32 32) u90 90) u96 96),Z366,Z366⟩,⟨Z1277,(R (R Z5606 u32 32) u96 96),Z1277,Z1277⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6921 u70 70),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u108 Z3105 108),(R Z7632 u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z579,(R (R Z4853 u32 32) u96 96),Z579,Z579⟩,⟨Z1480,Z5978,Z1480,Z1480⟩,⟨(R u108 Z2491 108),(R Z7016 u70 70),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u127 Z3253 127),(R Z7750 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z758,(R (R Z5077 u32 32) u96 96),Z758,Z758⟩,⟨Z1830,(R Z6525 u118 118),Z1830,Z1830⟩,⟨Z2686,(R Z7168 u118 118),Z2686,Z2686⟩,Z3465⟩⟩,⟨⟨⟨Z160,Z3799,Z160,Z160⟩,⟨Z1076,(R Z5380 u100 100),Z1076,Z1076⟩,⟨Z2133,Z6822,Z2133,Z2133⟩,⟨Z2986,(R (R Z7528 u88 88) u98 98),Z2986,Z2986⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R Z4552 u32 32) u96 96),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1307,(R (R (R Z5712 u32 32) u96 96) u100 100),Z1307,Z1307⟩,⟨(R Z2345 u111 111),(R (R (R Z6949 u70 70) u88 88) u98 98),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3128 63),Z7657,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4904 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1508,(R Z6055 u70 70),Z1508,Z1508⟩,⟨(R u113 Z2530 113),(R (R Z7085 u88 88) u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3293 127),Z7781,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u82 Z906 82),(R (R Z5143 u32 32) u96 96),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u38 Z1925 38),(R Z6567 u98 98),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2743 113),(R Z7353 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3854,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1153,(R (R Z5462 u32 32) u96 96),Z1153,Z1153⟩,⟨(R Z2162 u44 44),(R Z6845 u98 98),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3016 u90 90),(R Z7553 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z460,Z4761,Z460,Z460⟩,⟨Z1382,(R (R Z5745 u32 32) u96 96),Z1382,Z1382⟩,⟨(R u38 Z2362 38),(R (R Z6972 u70 70) u98 98),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3196,(R Z7690 u98 98),Z3196,Z3196⟩⟩,⟨⟨Z696,(R (R Z4942 u76 76) u100 100),Z696,Z696⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6098 u70 70),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z7108 u98 98),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3352,Z7841,Z3352,Z3352⟩⟩,⟨⟨Z952,Z5189,Z952,Z952⟩,⟨(R u38 Z1942 38),(R (R Z6717 u70 70) u88 88),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2834 127),(R Z7410 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3704,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z995,(R (R Z5267 u32 32) u96 96),Z995,Z995⟩,⟨(R u38 Z2043 38),Z6745,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2885,(R Z7488 u118 118),Z2885,Z2885⟩⟩,⟨⟨(R u79 Z331 79),Z3885,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1198,(R Z5571 u90 90),Z1198,Z1198⟩,⟨(R u108 Z2225 108),(R Z6890 u70 70),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3073,(R Z7590 u98 98),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4815 u32 32) u90 90) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5843,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2398 u102 102),(R (R (R Z6999 u70 70) u98 98) u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R Z3229 u118 118),(R Z7733 u98 98),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5014 u76 76) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1791 u39 39),(R (R Z6394 u88 88) u118 118),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2664,Z7138,Z2664,Z2664⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1052,(R Z5342 u100 100),Z1052,Z1052⟩,⟨Z2108,(R (R Z6804 u88 88) u118 118),Z2108,Z2108⟩,⟨(R u113 Z2947 113),(R Z7511 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z375,Z4464,Z375,Z375⟩,⟨(R (R Z1285 u81 81) u90 90),Z5650,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2301,(R (R Z6930 u70 70) u118 118),Z2301,Z2301⟩,⟨(R u108 Z3109 108),Z7640,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4857 u32 32) u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1491,Z5994,Z1491,Z1491⟩,⟨Z2495,(R Z7021 u70 70),Z2495,Z2495⟩,⟨(R u127 Z3259 127),(R Z7755 u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5104 u32 32) u90 90) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1839 u44 44),(R Z6538 u98 98),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2695,(R Z7172 u118 118),Z2695,Z2695⟩,Z3501⟩⟩,⟨⟨⟨Z173,Z3826,Z173,Z173⟩,⟨Z1084,Z5415,Z1084,Z1084⟩,⟨Z2141,(R Z6829 u98 98),Z2141,Z2141⟩,⟨Z2991,(R Z7533 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u1 Z426 1),(R Z4734 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1314 u18 18),(R (R (R Z5716 u32 32) u96 96) u100 100),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u38 Z2350 38),(R (R Z6953 u70 70) u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3153 127),Z7666,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4910 u32 32) u76 76) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1519,(R Z6066 u70 70),Z1519,Z1519⟩,⟨(R u113 Z2535 113),(R Z7089 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R Z3316 u96 96),Z7795,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u82 (R Z913 u81 81) 82),(R (R Z5147 u32 32) u96 96),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R u38 Z1930 38),(R Z6623 u118 118),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u38 Z2756 38),(R (R Z7360 u98 98) u118 118),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3861,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1168,(R (R (R Z5521 u32 32) u90 90) u96 96),Z1168,Z1168⟩,⟨Z2168,Z6852,Z2168,Z2168⟩,⟨(R u63 Z3023 63),(R Z7563 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z472,(R (R Z4773 u32 32) u96 96),Z472,Z472⟩,⟨Z1390,(R (R Z5749 u32 32) u96 96),Z1390,Z1390⟩,⟨(R u38 Z2366 38),(R Z6978 u70 70),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3200,(R (R Z7695 u98 98) u118 118),Z3200,Z3200⟩⟩,⟨⟨Z707,(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),Z707,Z707⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6163 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2598 49),Z7115,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3359⟩,⟨⟨(R Z964 u81 81),(R Z5198 u100 100),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u38 Z1950 38),(R Z6722 u70 70),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u127 (R u103 Z2846 103) 127),(R Z7432 u118 118),(R u127 (R u103 Z2846 103) 127),(R u127 (R u103 Z2846 103) 127)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z970,(R (R Z5225 u90 90) u100 100),Z970,Z970⟩,⟨(R u103 Z2010 103),(R (R Z6729 u70 70) u118 118),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2859,(R Z7446 u98 98),Z2859,Z2859⟩⟩,⟨⟨(R u38 Z260 38),Z3868,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R Z1179 u88 88),(R (R (R Z5537 u32 32) u90 90) u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2178 108),(R Z6861 u118 118),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3045 127),(R Z7568 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z492,Z4786,Z492,Z492⟩,⟨Z1397,(R Z5769 u100 100),Z1397,Z1397⟩,⟨Z2378,(R Z6984 u70 70),Z2378,Z2378⟩,⟨Z3210,Z7705,Z3210,Z3210⟩⟩,⟨⟨(R Z718 u70 70),(R (R (R Z4980 u32 32) u76 76) u96 96),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6298,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),Z7125,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3715,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1004,Z5297,Z1004,Z1004⟩,⟨Z2048,(R Z6777 u118 118),Z2048,Z2048⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7494 u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4080 u32 32) u76 76) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1235,(R Z5583 u90 90),Z1235,Z1235⟩,⟨(R u108 Z2271 108),(R Z6895 u70 70),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3094 u44 44),(R Z7596 u98 98),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4827 u32 32) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1452,Z5857,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7007 u70 70) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),(R Z7740 u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z5054 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1815 u100 100),(R Z6442 u118 118),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2671,Z7155,Z2671,Z2671⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3769,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1064,(R (R Z5368 u32 32) u96 96),Z1064,Z1064⟩,⟨Z2115,Z6809,Z2115,Z2115⟩,⟨(R u113 Z2958 113),(R (R Z7520 u88 88) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z386,(R (R Z4532 u32 32) u96 96),Z386,Z386⟩,⟨Z1292,(R (R Z5660 u32 32) u96 96),Z1292,Z1292⟩,⟨Z2329,(R (R Z6936 u70 70) u98 98),Z2329,Z2329⟩,⟨(R u108 Z3114 108),(R Z7645 u98 98),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4866 u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1496,(R Z6038 u70 70),Z1496,Z1496⟩,⟨(R u49 Z2511 49),(R Z7035 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3266 63),(R (R Z7764 u98 98) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z793 79),(R Z5112 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1879 38),(R Z6555 u98 98),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2700,(R (R Z7318 u88 88) u118 118),Z2700,Z2700⟩,Z3517⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3831,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1092,(R (R Z5443 u32 32) u96 96),Z1092,Z1092⟩,⟨Z2146,(R Z6837 u118 118),Z2146,Z2146⟩,⟨Z3003,(R Z7539 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z446 65),(R Z4744 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1364,(R (R Z5736 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2355,(R Z6959 u70 70),Z2355,Z2355⟩,⟨(R u127 Z3165 127),(R Z7683 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z689,(R Z4921 u76 76),Z689,Z689⟩,⟨Z1546,(R Z6079 u70 70),Z1546,Z1546⟩,⟨(R u49 Z2543 49),Z7095,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3323,(R Z7817 u118 118),Z3323,Z3323⟩⟩,⟨⟨Z939,Z5173,Z939,Z939⟩,⟨(R u38 Z1935 38),(R Z6702 u118 118),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u38 Z2769 38),(R Z7381 u118 118),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3656,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z978,(R (R (R Z5258 u32 32) u96 96) u100 100),Z978,Z978⟩,⟨(R (R u103 Z2025 103) u111 111),Z6736,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2875,(R Z7452 u98 98),Z2875,Z2875⟩⟩,⟨⟨(R u38 Z265 38),Z3876,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1185,(R (R (R Z5541 u32 32) u90 90) u96 96),Z1185,Z1185⟩,⟨(R Z2212 u44 44),Z6873,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3056 127),Z7577,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4796,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1404,(R Z5773 u100 100),Z1404,Z1404⟩,⟨Z2386,(R (R Z6990 u70 70) u118 118),Z2386,Z2386⟩,⟨Z3219,Z7717,Z3219,Z3219⟩⟩,⟨⟨(R Z722 u70 70),(R (R (R Z5005 u32 32) u76 76) u96 96),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u38 Z1724 38),Z6338,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u113 Z2633 113),(R Z7129 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3399⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨(R u82 Z1011 82),Z5312,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u103 Z2065 103),(R Z6793 u88 88),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u49 Z2920 49),(R Z7501 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z356,(R (R Z4271 u32 32) u96 96),Z356,Z356⟩,⟨Z1260,(R (R Z5603 u32 32) u96 96),Z1260,Z1260⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6900 u70 70),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3099,Z7615,Z3099,Z3099⟩⟩,⟨⟨Z567,Z4846,Z567,Z567⟩,⟨Z1473,(R Z5955 u70 70),Z1473,Z1473⟩,⟨(R Z2477 u44 44),(R Z7013 u70 70),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3249 127),(R (R Z7746 u98 98) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z751 79),Z5070,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1824,Z6458,Z1824,Z1824⟩,⟨Z2680,Z7160,Z2680,Z2680⟩,Z3458⟩⟩,⟨⟨⟨Z152,Z3793,Z152,Z152⟩,⟨(R Z1072 u81 81),(R (R Z5372 u32 32) u96 96),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2125,Z6818,Z2125,Z2125⟩,⟨Z2978,(R (R Z7524 u88 88) u98 98),Z2978,Z2978⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z4543 u32 32) u96 96),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1300,Z5698,Z1300,Z1300⟩,⟨(R Z2342 u111 111),(R (R Z6946 u70 70) u88 88),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3119,(R (R Z7650 u98 98) u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z646 79),Z4900,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1505,(R Z6050 u70 70),Z1505,Z1505⟩,⟨(R u113 Z2526 113),(R Z7072 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3272 63),(R (R Z7768 u98 98) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5138 u32 32) u96 96) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u103 Z1913 103),(R (R Z6562 u98 98) u118 118),(R u103 Z1913 103),(R u103 Z1913 103)⟩,⟨Z2724,(R Z7341 u118 118),Z2724,Z2724⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3847,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1129,(R (R Z5459 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2156,(R Z6841 u98 98),Z2156,Z2156⟩,⟨(R Z3013 u90 90),(R Z7549 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4754 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1371,(R (R Z5742 u32 32) u96 96),Z1371,Z1371⟩,⟨(R u38 Z2359 38),(R (R Z6969 u70 70) u118 118),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3182,(R Z7687 u118 118),Z3182,Z3182⟩⟩,⟨⟨Z693,(R Z4934 u76 76),Z693,Z693⟩,⟨(R Z1550 u96 96),(R Z6091 u70 70),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2549 49),Z7104,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3335,Z7831,Z3335,Z3335⟩⟩,⟨⟨Z949,Z5179,Z949,Z949⟩,⟨(R u38 Z1939 38),(R Z6711 u118 118),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u63 Z2811 63),(R Z7400 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3697,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z988,(R (R Z5264 u32 32) u96 96),Z988,Z988⟩,⟨Z2030,Z6741,Z2030,Z2030⟩,⟨Z2882,Z7460,Z2882,Z2882⟩⟩,⟨⟨(R u15 Z305 15),Z3880,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1192,(R Z5567 u90 90),Z1192,Z1192⟩,⟨(R u108 Z2219 108),(R Z6883 u118 118),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3063 127),Z7587,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4807,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1414,(R Z5783 u100 100),Z1414,Z1414⟩,⟨(R Z2395 u102 102),(R (R Z6995 u70 70) u98 98),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3226,(R Z7730 u118 118),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5009 u32 32) u76 76) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1787 u39 39),(R (R Z6363 u88 88) u98 98),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2645,(R Z7134 u98 98),Z2645,Z2645⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1046,(R Z5333 u90 90),Z1046,Z1046⟩,⟨Z2083,(R Z6797 u88 88),Z2083,Z2083⟩,⟨(R u113 Z2940 113),(R Z7508 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z369,(R (R (R Z4379 u32 32) u90 90) u96 96),Z369,Z369⟩,⟨Z1280,(R (R Z5607 u32 32) u96 96),Z1280,Z1280⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R (R Z6922 u70 70) u98 98),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3106,(R Z7633 u98 98),Z3106,Z3106⟩⟩,⟨⟨Z586,(R (R Z4854 u32 32) u96 96),Z586,Z586⟩,⟨Z1481,Z5982,Z1481,Z1481⟩,⟨(R u108 Z2492 108),(R Z7018 u70 70),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3254 127),(R Z7751 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z759 15),Z5081,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1831,(R Z6527 u118 118),Z1831,Z1831⟩,⟨Z2688,Z7169,Z2688,Z2688⟩,Z3467⟩⟩,⟨⟨⟨Z161,Z3803,Z161,Z161⟩,⟨Z1078,(R Z5381 u100 100),Z1078,Z1078⟩,⟨Z2134,Z6826,Z2134,Z2134⟩,⟨Z2988,(R (R (R Z7529 u88 88) u98 98) u118 118),Z2988,Z2988⟩⟩,⟨⟨Z406,Z4657,Z406,Z406⟩,⟨(R Z1309 u18 18),(R (R (R Z5713 u32 32) u96 96) u100 100),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R Z2347 u111 111),(R (R Z6950 u70 70) u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3140 63),(R Z7658 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4905 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1510,(R Z6059 u70 70),Z1510,Z1510⟩,⟨(R u113 Z2531 113),(R Z7086 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3295 127),Z7791,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u82 Z909 82),(R (R Z5144 u32 32) u96 96),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u38 Z1927 38),(R Z6594 u118 118),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2744 113),(R Z7355 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3858,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1154,(R (R Z5463 u32 32) u96 96),Z1154,Z1154⟩,⟨(R u108 Z2163 108),(R (R Z6846 u98 98) u118 118),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3017 u90 90),(R Z7556 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z463,Z4767,Z463,Z463⟩,⟨Z1387,(R (R Z5746 u32 32) u96 96),Z1387,Z1387⟩,⟨(R u38 Z2363 38),(R Z6973 u70 70),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3197,(R Z7691 u98 98),Z3197,Z3197⟩⟩,⟨⟨Z697,(R Z4945 u76 76),Z697,Z697⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6099 u70 70),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,Z7109,Z2594,Z2594⟩,⟨Z3353,(R Z7849 u118 118),Z3353,Z3353⟩⟩,⟨⟨Z960,Z5190,Z960,Z960⟩,⟨(R u38 Z1943 38),(R Z6719 u70 70),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2837 127),(R Z7413 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3706,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z996 u18 18),(R Z5270 u100 100),(R Z996 u18 18),(R Z996 u18 18)⟩,⟨(R u38 Z2044 38),(R Z6746 u118 118),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2891,(R Z7489 u88 88),Z2891,Z2891⟩⟩,⟨⟨(R u79 Z334 79),Z3886,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1201,(R Z5577 u90 90),Z1201,Z1201⟩,⟨Z2230,(R (R Z6891 u70 70) u98 98),Z2230,Z2230⟩,⟨Z3082,(R Z7591 u98 98),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4816 u90 90) u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5846,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2399 u102 102),(R (R Z7000 u70 70) u98 98),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3232 63),(R Z7734 u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5017 u76 76) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u103 Z1808 103),Z6402,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2665,Z7142,Z2665,Z2665⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1053,(R (R Z5352 u32 32) u96 96),Z1053,Z1053⟩,⟨Z2109,(R Z6805 u88 88),Z2109,Z2109⟩,⟨(R u113 Z2952 113),(R (R Z7512 u88 88) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z376,(R (R Z4472 u32 32) u96 96),Z376,Z376⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R (R Z5653 u32 32) u96 96) u100 100),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2318,(R Z6931 u70 70),Z2318,Z2318⟩,⟨Z3110,(R Z7641 u118 118),Z3110,Z3110⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4858 u32 32) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1492,(R Z6022 u118 118),Z1492,Z1492⟩,⟨(R u108 Z2497 108),(R Z7026 u70 70),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3261 127),(R Z7756 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5105 u90 90) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1840 u44 44),(R Z6539 u98 98),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R Z2696 u100 100),(R Z7308 u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3505⟩⟩,⟨⟨⟨Z179,Z3827,Z179,Z179⟩,⟨Z1085,Z5416,Z1085,Z1085⟩,⟨Z2142,Z6830,Z2142,Z2142⟩,⟨Z2992,(R Z7535 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z434 65),(R Z4735 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R (R Z5732 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2351,(R (R Z6955 u70 70) u88 88),Z2351,Z2351⟩,⟨(R u127 Z3154 127),Z7670,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z669,(R (R Z4911 u76 76) u100 100),Z669,Z669⟩,⟨Z1520,(R Z6067 u70 70),Z1520,Z1520⟩,⟨(R u113 Z2537 113),(R Z7091 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,(R Z7796 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z5150 u100 100),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u38 Z1931 38),(R Z6647 u118 118),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u38 Z2761 38),(R Z7361 u98 98),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3561⟩⟩,⟨⟨⟨(R Z244 u70 70),Z3862,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1171,(R Z5529 u90 90),Z1171,Z1171⟩,⟨Z2169,Z6853,Z2169,Z2169⟩,⟨(R u63 Z3024 63),(R (R Z7564 u88 88) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z475,Z4777,Z475,Z475⟩,⟨Z1392,(R (R Z5750 u32 32) u96 96),Z1392,Z1392⟩,⟨Z2367,(R Z6979 u70 70),Z2367,Z2367⟩,⟨Z3201,(R Z7696 u98 98),Z3201,Z3201⟩⟩,⟨⟨Z709,(R (R (R Z4969 u76 76) u90 90) u100 100),Z709,Z709⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6254 u98 98),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2608 49),(R Z7116 u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3372⟩,⟨⟨(R Z965 u81 81),Z5205,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u103 Z2004 103),(R Z6723 u70 70),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u127 Z2847 127),(R Z7434 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3637⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36173 ok36173)
