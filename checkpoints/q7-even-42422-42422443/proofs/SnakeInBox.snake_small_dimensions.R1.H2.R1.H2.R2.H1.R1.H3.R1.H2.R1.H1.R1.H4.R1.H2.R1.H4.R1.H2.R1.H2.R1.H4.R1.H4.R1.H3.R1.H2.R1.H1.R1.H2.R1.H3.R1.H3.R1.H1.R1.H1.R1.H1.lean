import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s30990 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 111057922768944) (lf 57349)) (node (lf 319523) (lf 1135002771930857496) (lf 319523) (lf 319523)) (node (lf 1035941177349128326) (lf 8855301948771138011194) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781927) (lf 122607492759602) (lf 16577781927) (lf 16577781927))) (node (node (lf 92368641532036) (lf 3178869) (lf 92368641532036) (lf 92368641532036)) (node (lf 1540236) (lf 7895963154052764991516) (lf 1540236) (lf 1540236)) (node (lf 62127843434513) (lf 131955220676686) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225898279995991999184976) (lf 111059801817096) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 936828446616682632) (lf 1080969474624847936) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101717107859607) (lf 783718699239850024) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839052823) (lf 9150666042126304673878) (lf 5839052823) (lf 5839052823)) (node (lf 16980599027) (lf 9932505108) (lf 16980599027) (lf 16980599027))) (node (node (lf 15944730714125) (lf 837748701971038224) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107357) (lf 7822284274044454305838) (lf 12685107357) (lf 12685107357)) (node (lf 139103053766869) (lf 81371108990996) (lf 139103053766869) (lf 139103053766869)) (node (lf 3219847) (lf 115461874925636) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 3490127) (lf 882806689282687032) (lf 1204363)) (node (lf 127005338443943) (lf 105558217064472) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053962173196812426) (lf 1116994970223116346) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136904835899561) (lf 909835982755938374) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688745) (lf 8855256896282189807644) (lf 62125695688745) (lf 62125695688745)) (node (lf 102158438020456222141603906) (lf 136354072559706) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679251) (lf 828737105475076104) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161240211) (lf 981897979403911246) (lf 14161240211) (lf 14161240211)) (node (lf 35737953443865) (lf 105564391079976) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120967253) (lf 9127583752) (lf 8120967253) (lf 8120967253)) (node (lf 114852675792889672658288700) (lf 8117450179329202356244) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88521223348365) (lf 927820693310636048) (lf 88521223348365) (lf 88521223348365)) (node (lf 516143) (lf 1116988373153185838) (lf 516143) (lf 516143)) (node (lf 1827031) (lf 13289119814) (lf 1827031) (lf 1827031)) (node (lf 3424537) (lf 127557442535506) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221601413) (lf 3490139) (lf 909830486070214716) (lf 13221601413)) (node (lf 57727112241161) (lf 16643981336) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132727140365) (lf 981890277923455040) (lf 51132727140365) (lf 51132727140365)) (node (lf 15772246187) (lf 122609103437898) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301985295) (lf 95668450738200) (lf 5301985295) (lf 5301985295)) (node (lf 12550856883) (lf 10469605404) (lf 12550856883) (lf 12550856883)) (node (lf 8929206034056095482002) (lf 1135023662652096588) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 107761535320076) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691192343) (lf 981863889643962384) (lf 3691192343) (lf 3691192343)) (node (lf 1531963) (lf 981877083783921704) (lf 1531963) (lf 1531963)) (node (lf 138003542139083) (lf 9396019212) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105567) (lf 11408900138) (lf 2105567) (lf 2105567))) (node (node (lf 221199) (lf 837755296490422296) (lf 221199) (lf 221199)) (node (lf 1153027620231151776) (lf 9150422830154240180278) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876163) (lf 1564780) (lf 1876163) (lf 1876163)) (node (lf 3162411) (lf 7748569350945473429542) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355901063) (lf 3178857) (lf 107759925035076) (lf 13355901063)) (node (lf 1400875) (lf 1080981565829988376) (lf 1400875) (lf 1400875)) (node (lf 114912858300559) (lf 1116998268757999680) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194287) (lf 127558314983528) (lf 16175194287) (lf 16175194287))) (node (node (lf 44533509398537) (lf 963862690173468712) (lf 44533509398537) (lf 44533509398537)) (node (lf 12349489300) (lf 954848889352650780) (lf 12349489300) (lf 12349489300)) (node (lf 51132995510293) (lf 9150548944137946316878) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131113) (lf 8117396131735627300876) (lf 8121131113) (lf 8121131113))) (node (node (lf 3959660571) (lf 8855193839290336739344) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029098) (lf 1134999473396383784) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605909) (lf 1004393986301149204) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067521) (lf 11946328114) (lf 8658067521) (lf 8658067521))) (node (node (lf 8191210140627507527822) (lf 963862685005709336) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 125908377182341) (lf 100062001201206) (lf 125908377182341) (lf 125908377182341)) (node (lf 7852630117) (lf 122608163455024) (lf 7852630117) (lf 7852630117)) (node (lf 3309881) (lf 936849882931986480) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 155655) (lf 3342661) (lf 120953527566384) (lf 155655)) (node (lf 1400995) (lf 100060658843672) (lf 1400995) (lf 1400995)) (node (lf 50033081294923) (lf 12483035194) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642281) (lf 101162318291000) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5033271307) (lf 3309941) (lf 5033271307) (lf 5033271307)) (node (lf 91277957943850287122169894) (lf 9150341751067296202780) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192721) (lf 119860995244116) (lf 62128917192721) (lf 62128917192721)) (node (lf 111225898279995991730552880) (lf 9127690248) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1204243) (lf 1335372) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 9297942731852075089960) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 1117012562409160794) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315739) (lf 114359142055956) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129237020685) (lf 7822284257551779889168) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980123837) (lf 9150449847353957941294) (lf 16980123837) (lf 16980123837)) (node (lf 138553297944788) (lf 12819185706) (lf 138553297944788) (lf 138553297944788)) (node (lf 3178761) (lf 114362497499206) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3162451) (lf 909828287046959160) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 981890277923356696) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928820162635) (lf 9298276008120105762874) (lf 59928820162635) (lf 59928820162635)) (node (lf 1080992019110461608) (lf 1004418178912763974) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9887797112474035109892) (lf 3539327) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 35737416572945) (lf 7822257242551085383708) (lf 35737416572945) (lf 35737416572945)) (node (lf 120410953392339) (lf 16912449632) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880275) (lf 909801898767892488) (lf 16577880275) (lf 16577880275))) (node (node (lf 46731190542357) (lf 131952334995552) (lf 46731190542357) (lf 46731190542357)) (node (lf 11511308765289750265880) (lf 8855301938875533361192) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1549304248956272724) (lf 828737104602660872) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1153060609606779068) (lf 909808495837659156) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 121508719763613) (lf 927820694518611984) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564847) (lf 8855392014166615818286) (lf 1564847) (lf 1564847)) (node (lf 6510321697) (lf 13556768842) (lf 6510321697) (lf 6510321697)) (node (lf 3473693) (lf 14764834908) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1543577607) (lf 3375457) (lf 1044938474891575356) (lf 1543577607)) (node (lf 57728185999369) (lf 117653516156952) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551661581) (lf 1135012667535753280) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 122609506091088) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892722831) (lf 105557411520536) (lf 13892722831) (lf 13892722831)) (node (lf 16308986035) (lf 10469769244) (lf 16308986035) (lf 16308986035)) (node (lf 7852433491) (lf 1117010363385823308) (lf 7852433491) (lf 7852433491)) (node (lf 7986667575) (lf 127552744914956) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 1134986279256260624) (lf 14429642899) (lf 14429642899)) (node (lf 94902964506261946789871642) (lf 1134999473396219944) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 138003407790235) (lf 909832137485139980) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056415) (lf 12348489776) (lf 2056415) (lf 2056415))) (node (node (lf 1319063) (lf 954848888546885656) (lf 1319063) (lf 1319063)) (node (lf 614467) (lf 864791190456238134) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 950367) (lf 1892547) (lf 1892547)) (node (lf 3359023) (lf 936839989743452198) (lf 3359023) (lf 3359023)))) (node (node (node (lf 22541666230281) (lf 3178861) (lf 990902975944425546) (lf 22541666230281)) (node (lf 12550791339) (lf 131948912312344) (lf 12550791339) (lf 12550791339)) (node (lf 113813078204559) (lf 9298276011418640646208) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911023) (lf 630578717843881992) (lf 16040911023) (lf 16040911023))) (node (node (lf 82209907429036952849072140) (lf 1116988376039227438) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 31339772796967) (lf 9150548916650155622428) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330785941) (lf 8855401042256591503444) (lf 121510330785941) (lf 121510330785941)) (node (lf 113643749955258445950943288) (lf 8117450174931155845132) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6107389979) (lf 783705506442493968) (lf 6107389979) (lf 6107389979)) (node (lf 1548349) (lf 7084369475098456277038) (lf 1548349) (lf 1548349)) (node (lf 68725718605853) (lf 1004410478975811604) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657969249) (lf 111063023042616) (lf 8657969249) (lf 8657969249))) (node (node (lf 4362346525) (lf 1134999473395925016) (lf 4362346525) (lf 4362346525)) (node (lf 1026937276495052932) (lf 954863183003811894) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15571132612) (lf 122609103093808) (lf 15571132612) (lf 15571132612)) (node (lf 3506491) (lf 101162854842416) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 7674692309255023198258) (lf 1106053)) (node (lf 56628003282983) (lf 1135007169977434136) (lf 56628003282983) (lf 56628003282983)) (node (lf 99740291179273090748661770) (lf 963872580610654266) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196222757368004648) (lf 945863680263340100) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9597722763) (lf 3539321) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971431) (lf 783712103512260636) (lf 131403384971431) (lf 131403384971431)) (node (lf 16107839694) (lf 138552693194836) (lf 16107839694) (lf 16107839694)) (node (lf 1153054011731804368) (lf 882780298319101960) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5570453523) (lf 1335392) (lf 5570453523) (lf 5570453523)) (node (lf 9076653868811560468630) (lf 819747497601056808) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553853078) (lf 1135043453861691488) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846119099) (lf 828743699055116308) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280076) (lf 9664299024) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548445) (lf 117659421818926) (lf 1548445) (lf 1548445)) (node (lf 1135028616763703452) (lf 1826864) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3178765) (lf 127556905664586) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630585349) (lf 3342675) (lf 936849885348102200) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 1135012667535654936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 42336231399437) (lf 117660629778496) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 1004417079669555274) (lf 1925227) (lf 1925227))) (node (node (lf 86321394720901) (lf 837759150552727568) (lf 86321394720901) (lf 86321394720901)) (node (lf 11215908654132681310224) (lf 9297996768450533867548) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 120410819158163) (lf 954876376337989708) (lf 120410819158163) (lf 120410819158163)) (node (lf 16309182643) (lf 666609713886167052) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182981046451145187332) (lf 819734300642705424) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 106115288719529) (lf 113260972589096) (lf 106115288719529) (lf 106115288719529)) (node (lf 67626206978123) (lf 990866691188293640) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056879) (lf 101166210285606) (lf 1056879) (lf 1056879))) (node (node (lf 121508719730829) (lf 963849491537641488) (lf 121508719730829) (lf 121508719730829)) (node (lf 96716463925156082222497824) (lf 1116988373153349678) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 876647) (lf 14094426194) (lf 876647) (lf 876647)) (node (lf 3408159) (lf 950380) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 909834884653596740) (lf 4765048839)) (node (lf 128105521160359) (lf 136347495530520) (lf 128105521160359) (lf 128105521160359)) (node (lf 1695823) (lf 954868680561950784) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 115455969452114) (lf 1957999) (lf 1957999))) (node (node (lf 13892706439) (lf 1335320) (lf 13892706439) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 927827290380402716) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135158293) (lf 131948912312396) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130743) (lf 882782497342357516) (lf 16712130743) (lf 16712130743))) (node (node (lf 963870385950048390) (lf 85771570872336) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916399648939) (lf 8855392010868080934952) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029609626) (lf 1044957718492545036) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023615) (lf 13556596784) (lf 2023615) (lf 2023615))) (node (node (lf 1269911) (lf 1134992876326060056) (lf 1269911) (lf 1269911)) (node (lf 1663171) (lf 12214435894) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 1004410480183771174) (lf 1990851) (lf 1990851)) (node (lf 3309873) (lf 7674674290458467172394) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740061028098481635332) (lf 3309933) (lf 990906275016179792) (lf 9740061028098481635332)) (node (lf 15772115115) (lf 1135039055815114776) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092566125265038) (lf 14630469708) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856946281) (lf 630578721870413832) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114908697059469) (lf 100066497658934) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424633258023) (lf 1116978477548699676) (lf 65424633258023) (lf 65424633258023)) (node (lf 990909030104334484) (lf 1117009263874277460) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153058410315186360) (lf 8117477196528920117260) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14698127515) (lf 7084369458605781860368) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311901) (lf 9150404811357684154414) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725987057741) (lf 1004417076045676564) (lf 68725987057741) (lf 68725987057741)) (node (lf 17249050865) (lf 127555697705016) (lf 17249050865) (lf 17249050865))) (node (node (lf 6509830169) (lf 11677319192) (lf 6509830169) (lf 6509830169)) (node (lf 12027736546106338197510) (lf 1116992771199860790) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6912794663) (lf 120952655151152) (lf 6912794663) (lf 6912794663)) (node (lf 3375425) (lf 103361341259824) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 7453367412465659838520) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 1080966172666970136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129206509461643) (lf 9298113878533520130106) (lf 129206509461643) (lf 129206509461643)) (node (lf 132506789404841) (lf 1044942872669577284) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664227982) (lf 7084369465202851627036) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131955422773392) (lf 136353804124246) (lf 131955422773392) (lf 131955422773392)) (node (lf 1153054011731804368) (lf 74774038839304) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14161191059) (lf 16644333688) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023607) (lf 102265856147496) (lf 66524816023607) (lf 66524816023607)) (node (lf 5839167513) (lf 122608834625599) (lf 5839167513) (lf 5839167513)) (node (lf 68727329366077) (lf 81371645476884) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506572230805) (lf 9664462864) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564735) (lf 138550143057966) (lf 1564735) (lf 1564735)) (node (lf 778331) (lf 12819333180) (lf 778331) (lf 778331)) (node (lf 3178773) (lf 120960238452816) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9463472261) (lf 3277145) (lf 7453367414664683094076) (lf 9463472261)) (node (lf 26940786663433) (lf 14362001432) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132727140421) (lf 136352327729216) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040943819) (lf 1044957722653294666) (lf 16040943819) (lf 16040943819))) (node (node (lf 702640716170477700) (lf 1080953530431176720) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 63225610002451) (lf 864776896805077020) (lf 63225610002451) (lf 63225610002451)) (node (lf 133605361344659) (lf 981901273039798348) (lf 133605361344659) (lf 133605361344659)) (node (lf 13724918087124272316500) (lf 666609717912698892) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14295474325) (lf 79169937670160) (lf 14295474325) (lf 14295474325)) (node (lf 16711688377) (lf 11275075624) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608357357895706) (lf 74774039224328) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138689183988937637950) (lf 120957419880486) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414155484147122316) (lf 9150666003643397701648) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96718788228421268019740704) (lf 7084387493895012302902) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 106994141370981130044981282) (lf 14764728412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 7674674288259443916838) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3195235) (lf 8117513256112264724548) (lf 13355786375)) (node (lf 127555698237606) (lf 1117005965339246616) (lf 127555698237606) (lf 127555698237606)) (node (lf 100949364644900102929465358) (lf 963875879816708160) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 1044957723861254236) (lf 7449731119) (lf 7449731119))) (node (node (lf 26939175854093) (lf 10940022812) (lf 26939175854093) (lf 26939175854093)) (node (lf 12685090965) (lf 85768350040092) (lf 12685090965) (lf 12685090965)) (node (lf 7852433477) (lf 1135039055815114828) (lf 7852433477) (lf 7852433477)) (node (lf 16577781943) (lf 76973062094860) (lf 16577781943) (lf 16577781943))) (node (node (lf 3825475609) (lf 92368640737296) (lf 3825475609) (lf 3825475609)) (node (lf 102816351084699) (lf 981877084186689576) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555817037) (lf 122604942688268) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105473) (lf 15570108464) (lf 2105473) (lf 2105473))) (node (node (lf 1237135) (lf 864783491727163416) (lf 1237135) (lf 1237135)) (node (lf 11953868503918561476612) (lf 131953610063926) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1876069) (lf 1004400584847409194) (lf 1876069) (lf 1876069)) (node (lf 3326259) (lf 846777889042399280) (lf 3326259) (lf 3326259)))) (node (node (node (lf 79174032212100) (lf 3457393) (lf 1044956067077619804) (lf 79174032212100)) (node (lf 12684976269) (lf 7084306414808068325404) (lf 12684976269) (lf 12684976269)) (node (lf 62127843434573) (lf 16912449612) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722695729) (lf 91268592222216) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114909770817677) (lf 1080966176089964602) (lf 114909770817677) (lf 114909770817677)) (node (lf 93696104730989123407757334) (lf 9298275991627431346204) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120960574849172) (lf 9150566962934502342742) (lf 120960574849172) (lf 120960574849172)) (node (lf 140754200363192) (lf 936825695555420172) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 14698111115) (lf 9150404794865009737744) (lf 14698111115) (lf 14698111115)) (node (lf 139101174472891) (lf 837765194645454894) (lf 139101174472891) (lf 139101174472891)) (node (lf 51132995575837) (lf 990873288258060308) (lf 51132995575837) (lf 51132995575837)) (node (lf 17248952513) (lf 114361826410556) (lf 17248952513) (lf 17248952513))) (node (node (lf 10805813393) (lf 963865983540641816) (lf 10805813393) (lf 10805813393)) (node (lf 118211393151111) (lf 105565599039546) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257831) (lf 1004413779524010034) (lf 15638257831) (lf 15638257831)) (node (lf 3506497) (lf 107759387836464) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 990906273405468720) (lf 155653)) (node (lf 352291) (lf 837769590141796376) (lf 352291) (lf 352291)) (node (lf 1035945575395639430) (lf 9150449853951027707962) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 105015306780722) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 3195253) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 8043537106642709839900) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 136353267253326) (lf 62128917192781) (lf 62128917192781)) (node (lf 111225898279995991999184944) (lf 114358336749576) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 936836693155233932) (lf 1116998268757737507) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 135802102669479) (lf 7822203205952626606120) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 9298239994716249522262) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599019) (lf 101165002326036) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129237069845) (lf 105562780467216) (lf 51129237069845) (lf 51129237069845)) (node (lf 16980091067) (lf 8043645202929371578414) (lf 16980091067) (lf 16980091067)) (node (lf 121510733455517) (lf 122605479559188) (lf 121510733455517) (lf 121510733455517)) (node (lf 3285391) (lf 127556503011396) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335435) (lf 3539279) (lf 882806689819557944) (lf 1335435)) (node (lf 100616656707719) (lf 927847081589604376) (lf 100616656707719) (lf 100616656707719)) (node (lf 8634058124478159274122) (lf 1135009369001033786) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905372803241) (lf 1004413780866187334) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 35737416622097) (lf 9150404801462079504412) (lf 35737416622097) (lf 35737416622097)) (node (lf 102157552558725185994768402) (lf 138553095848026) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852679219) (lf 7453367386077380771848) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161436819) (lf 113260637192270) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023593) (lf 864783492532666408) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510256153) (lf 14966390792) (lf 6510256153) (lf 6510256153)) (node (lf 114852675792889672121417788) (lf 882786898073387028) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506840682645) (lf 79171280273424) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581247) (lf 927837187193028654) (lf 1581247) (lf 1581247)) (node (lf 1827023) (lf 13288333382) (lf 1827023) (lf 1827023)) (node (lf 3375389) (lf 14093746258) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3539291) (lf 8560226102284798001212) (lf 13221666949)) (node (lf 31339370061833) (lf 16912449560) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928820162573) (lf 105559559340096) (lf 59928820162573) (lf 59928820162573)) (node (lf 1126030764498567338) (lf 1004418179583852624) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 9731956875) (lf 95662008287256) (lf 9731956875) (lf 9731956875)) (node (lf 12282388627) (lf 116558702215196) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 981902372551442508) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 111060070252556) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838675991) (lf 79171279847440) (lf 5838675991) (lf 5838675991)) (node (lf 33539064487979) (lf 92365419806760) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733373595) (lf 14966423564) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105535) (lf 111062083518506) (lf 2105535) (lf 2105535))) (node (node (lf 188431) (lf 864776894657298456) (lf 188431) (lf 188431)) (node (lf 1153027620231119008) (lf 105565330604086) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876131) (lf 884831) (lf 1876131) (lf 1876131)) (node (lf 3244331) (lf 8117504232420335550502) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13356032135) (lf 3211625) (lf 936857581929496646) (lf 13356032135)) (node (lf 10994736881380318601250) (lf 1117010363385823256) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 131405666967751) (lf 1135012667535917120) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943823) (lf 12818743404) (lf 16040943823) (lf 16040943823))) (node (node (lf 82208726765350394861289480) (lf 92369916264488) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12617924756) (lf 9150539909450900865052) (lf 12617924756) (lf 12617924756)) (node (lf 64327672045589) (lf 1117005965339394126) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077753) (lf 828739304498331660) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107144219) (lf 7084333429808762830864) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150620029082) (lf 9150666016837537234984) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398294557) (lf 1004400583371014164) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034801) (lf 103366441533496) (lf 8658034801) (lf 8658034801))) (node (node (lf 1318945) (lf 92365419511832) (lf 1318945) (lf 1318945)) (node (lf 125358554259650) (lf 1080963973643862070) (lf 125358554259650) (lf 125358554259650)) (node (lf 7315693637) (lf 107758515421232) (lf 7315693637) (lf 7315693637)) (node (lf 3359035) (lf 990893079265738800) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 120954064437296) (lf 155659)) (node (lf 1466531) (lf 100062001020952) (lf 1466531) (lf 1466531)) (node (lf 58829979639883) (lf 131953878499386) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196226605860044900) (lf 1004418178241675324) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 2885804043) (lf 3342709) (lf 2885804043) (lf 2885804043)) (node (lf 91277957943850287122169870) (lf 9297915703657241051164) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396716473473078771788) (lf 14227865684) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 111225898279994892218925104) (lf 9127755784) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1543675923) (lf 14228414548) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 6863008542915004121128) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951430) (lf 9298276025712291807322) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315707) (lf 127553281785876) (lf 16846315707) (lf 16846315707))) (node (node (lf 85835946946058649289785356) (lf 864770299735310352) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12953559197) (lf 9298023799943902789678) (lf 12953559197) (lf 12953559197)) (node (lf 121510666338460) (lf 14966669354) (lf 121510666338460) (lf 121510666338460)) (node (lf 3211529) (lf 13288439878) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3195219) (lf 8117504242315940200504) (lf 1089541)) (node (lf 6715398561535624495238) (lf 105559559241752) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535388921869) (lf 12885524544) (lf 44535388921869) (lf 44535388921869)) (node (lf 1117020816129425576) (lf 990900776048754758) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 86321394720907) (lf 734172510832263184) (lf 86321394720907) (lf 86321394720907)) (node (lf 62126769446953) (lf 837755299040804892) (lf 62126769446953) (lf 62126769446953)) (node (lf 133605092925651) (lf 136355548954736) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880243) (lf 909801899304763400) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981046451145187346) (lf 1117024657037197347) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12953526455) (lf 9150449844055423057960) (lf 12953526455) (lf 12953526455)) (node (lf 1549291054145634328) (lf 891787499385962504) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1153060609606779068) (lf 8117513229723985657876) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 103914386137229) (lf 954842292282884112) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581121) (lf 963865984212058158) (lf 1581121) (lf 1581121)) (node (lf 106390194929471084095471648) (lf 14966931530) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3490077) (lf 14764900444) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 7674755369545411149892) (lf 2617319431)) (node (lf 10920940896786848227366) (lf 119852807847960) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 59929625468941) (lf 927847082797678656) (lf 59929625468941) (lf 59929625468941)) (node (lf 13429788193594314408036) (lf 990907373118521426) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11745222795) (lf 105564055535640) (lf 11745222795) (lf 11745222795)) (node (lf 16308920467) (lf 131951865233436) (lf 16308920467) (lf 16308920467)) (node (lf 5704933397) (lf 119853210615884) (lf 5704933397) (lf 5704933397)) (node (lf 16712130803) (lf 9396125708) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 6715317483540607893520) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550665770) (lf 927833888658145320) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029675210) (lf 1004413776973873164) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056383) (lf 12616958000) (lf 2056383) (lf 2056383))) (node (node (lf 1319055) (lf 85768349646872) (lf 1319055) (lf 1319055)) (node (lf 680003) (lf 8855301946572114755638) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 1826932) (lf 1892515) (lf 1892515)) (node (lf 3506479) (lf 936842186350526506) (lf 3506479) (lf 3506479)))) (node (node (node (lf 79790579942186610048679940) (lf 3195245) (lf 111058459918410) (lf 79790579942186610048679940)) (node (lf 11745452171) (lf 136347495694360) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092566125297862) (lf 13825065036) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040714415) (lf 6789032397843495747592) (lf 16040714415) (lf 16040714415))) (node (node (lf 82209907429036952849072136) (lf 1116988373153112110) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 31339772796951) (lf 981870487116922908) (lf 31339772796951) (lf 31339772796951)) (node (lf 117112149942421) (lf 981901273442500692) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775456441) (lf 882782500026875916) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537361555) (lf 8855220860888101011472) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026781) (lf 100067235512366) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555767885) (lf 891794096455729172) (lf 53332555767885) (lf 53332555767885)) (node (lf 8657969217) (lf 114361557975096) (lf 8657969217) (lf 8657969217))) (node (node (lf 6509830173) (lf 819750793317302296) (lf 6509830173) (lf 6509830173)) (node (lf 1630279) (lf 8855392018564662329398) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 122609505796144) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 936852081955274800) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 7231970454783723536440) (lf 1138821)) (node (lf 30239321546759) (lf 864793387331960856) (lf 30239321546759) (lf 30239321546759)) (node (lf 99740291233316286277107722) (lf 102261024456762) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13282196226605860044840) (lf 1004418178778546244) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 10403029131) (lf 3187075) (lf 10403029131) (lf 10403029131)) (node (lf 855780147877691534) (lf 8855220867485170778140) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027440272) (lf 119861129461846) (lf 14027440272) (lf 14027440272)) (node (lf 140753663541480) (lf 909801896485978120) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10134659219) (lf 1597536) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 9150404808059149271080) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 9298276037806919712880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298289549712696230074) (lf 882786895388868628) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663780156267462668) (lf 113259361976336) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2072765) (lf 11677728814) (lf 2072765) (lf 2072765)) (node (lf 138553297895580) (lf 12819251250) (lf 138553297895580) (lf 138553297895580)) (node (lf 3326221) (lf 13556875338) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409392645) (lf 3178841) (lf 945857084602859576) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 622616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59929625469003) (lf 119859653066816) (lf 59929625469003) (lf 59929625469003)) (node (lf 7315742795) (lf 945866978798223434) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731940485) (lf 864780748316999696) (lf 9731940485) (lf 9731940485)) (node (lf 11216124826914795094032) (lf 105563585773596) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 133605361377491) (lf 1080977167783411788) (lf 133605361377491) (lf 133605361377491)) (node (lf 1126035163082014898) (lf 7231790286609372577804) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 10537312403) (lf 837748699420622864) (lf 10537312403) (lf 10537312403)) (node (lf 136902151184567) (lf 116559507521576) (lf 136902151184567) (lf 136902151184567)) (node (lf 51133398212635) (lf 1004423672310235144) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007735) (lf 107763280150566) (lf 1007735) (lf 1007735))) (node (node (lf 6936696433977169445004) (lf 1080943082923098128) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 96718788228421268288241712) (lf 1135002771931267118) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 942183) (lf 14093639762) (lf 942183) (lf 942183)) (node (lf 3473695) (lf 828753594659766310) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 8117504248913009967172) (lf 9597689991)) (node (lf 128104447402121) (lf 138546787221528) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535523139655) (lf 8855392024062220468288) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211023) (lf 122609640243282) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892968591) (lf 1597464) (lf 13892968591) (lf 13892968591)) (node (lf 12685090995) (lf 954848888547278876) (lf 12685090995) (lf 12685090995)) (node (lf 6241820741) (lf 136347495694412) (lf 6241820741) (lf 6241820741)) (node (lf 16577880279) (lf 909804095509233676) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759285257) (lf 702640713149677584) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399648923) (lf 9298113868637915480104) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956382669815962) (lf 105012756578316) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958111) (lf 13959299120) (lf 1958111) (lf 1958111))) (node (node (lf 1269903) (lf 783718697226534936) (lf 1269903) (lf 1269903)) (node (lf 1728707) (lf 116560447045686) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 1004413778718703654) (lf 1990819) (lf 1990819)) (node (lf 3162419) (lf 7674692304856976687146) (lf 3162419) (lf 3162419)))) (node (node (node (lf 92918464454791) (lf 3342701) (lf 1044949470544724048) (lf 92918464454791)) (node (lf 15771984011) (lf 1135043453861691416) (lf 15771984011) (lf 15771984011)) (node (lf 8781650092016033906830) (lf 786508) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946257) (lf 81372987424776) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114908697059465) (lf 1116992774085738550) (lf 114908697059465) (lf 114908697059465)) (node (lf 93694038668630720082395158) (lf 1134992876326617116) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 120960574963860) (lf 1135023662652194900) (lf 120960574963860) (lf 120960574963860)) (node (lf 140754200477880) (lf 909804097791148044) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12550627475) (lf 100065222246416) (lf 12550627475) (lf 12550627475)) (node (lf 1423205656265465884) (lf 9297978763947629002798) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 53332555702301) (lf 945837291984273428) (lf 53332555702301) (lf 53332555702301)) (node (lf 17249050817) (lf 12348915768) (lf 17249050817) (lf 17249050817))) (node (node (lf 4362346513) (lf 95662612267032) (lf 4362346513) (lf 4362346513)) (node (lf 12027736550504384708614) (lf 9150666024534118629430) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040927463) (lf 14966226992) (lf 16040927463) (lf 16040927463)) (node (lf 3408193) (lf 909834881834975280) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 7674728341350577111096) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 1116994970222805016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053962173398212802) (lf 9150548933142830039098) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136904835915945) (lf 1044957722250641476) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476885643) (lf 3416479) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 100066027552796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16107839632) (lf 138552827412566) (lf 16107839632) (lf 16107839632)) (node (lf 140753663492304) (lf 7231952413996934955016) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 12013723795) (lf 16644595832) (lf 12013723795) (lf 12013723795)) (node (lf 31339772715033) (lf 7822257249148155150376) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120967255) (lf 630578720997998600) (lf 8120967255) (lf 8120967255)) (node (lf 68727329235005) (lf 7674674278363839266836) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914386186381) (lf 131951059927056) (lf 103914386186381) (lf 103914386186381)) (node (lf 532543) (lf 927837185985052718) (lf 532543) (lf 532543)) (node (lf 778327) (lf 13154902084) (lf 778327) (lf 778327)) (node (lf 3277077) (lf 127557308317776) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 8117450201319434911804) (lf 10000343173)) (node (lf 57727649128487) (lf 14630469656) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162629) (lf 138551351017536) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 111063493083210) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 1134996725959720976) (lf 1171471) (lf 1171471)) (node (lf 63225878437907) (lf 8855301932278463594524) (lf 63225878437907) (lf 63225878437907)) (node (lf 8043744303020015894674) (lf 116554675683404) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13724936101522781798484) (lf 91268860657676) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14295408773) (lf 927820693310210064) (lf 14295408773) (lf 14295408773)) (node (lf 16711622825) (lf 131952670539816) (lf 16711622825) (lf 16711622825)) (node (lf 121510733439179) (lf 666609717040283660) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105595) (lf 127554489745446) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615890572) (lf 756690501989793816) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557171361) (lf 102266795671606) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892581) (lf 14967079004) (lf 1892581) (lf 1892581)) (node (lf 3309863) (lf 8560118003799113007142) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3260771) (lf 945863681672626244) (lf 11208351879)) (node (lf 127554691580040) (lf 116554675683352) (lf 127554691580040) (lf 127554691580040)) (node (lf 100949364644900102929432590) (lf 9150548936441364922432) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194347) (lf 120953527591004) (lf 16175194347) (lf 16175194347))) (node (node (lf 26939175837705) (lf 927831143905607708) (lf 26939175837705) (lf 26939175837705)) (node (lf 103366442500244) (lf 1080949679992700956) (lf 103366442500244) (lf 103366442500244)) (node (lf 5704818709) (lf 1135043453861691468) (lf 5704818709) (lf 5704818709)) (node (lf 16577650871) (lf 7231952416195958210572) (lf 16577650871) (lf 16577650871))) (node (node (lf 3825410057) (lf 756683907336044560) (lf 3825410057) (lf 3825410057)) (node (lf 138001260109995) (lf 9298140890235679752232) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057755) (lf 12819005460) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067577) (lf 884784) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564823) (lf 11274616856) (lf 1564823) (lf 1564823)) (node (lf 11953940561512599404548) (lf 136351656640566) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315726437) (lf 1004418177033715754) (lf 7315726437) (lf 7315726437)) (node (lf 3359031) (lf 882806686598234160) (lf 3359031) (lf 3359031)))) (node (node (node (lf 756683911430455428) (lf 3482023) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12617859212) (lf 92369446043676) (lf 12617859212) (lf 12617859212)) (node (lf 44535523155985) (lf 116562057658446) (lf 44535523155985) (lf 44535523155985)) (node (lf 70926084186193) (lf 9127198728) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 114909770817673) (lf 12886237248) (lf 114909770817673) (lf 114909770817673)) (node (lf 101717107957927) (lf 6862972514117985091624) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 1080981565830070358) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 990868891083964428) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698373275) (lf 9297978747454954586128) (lf 14698373275) (lf 14698373275)) (node (lf 1548475) (lf 9150422825756193669166) (lf 1548475) (lf 1548475)) (node (lf 68725718556701) (lf 1004423673115541524) (lf 68725718556701) (lf 68725718556701)) (node (lf 1157563659344281792) (lf 12617351228) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 12953329821) (lf 95663954444312) (lf 12953329821) (lf 12953329821)) (node (lf 127007486173319) (lf 864793388137316410) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040911047) (lf 1004417078058942514) (lf 16040911047) (lf 16040911047)) (node (lf 3522881) (lf 107759924707376) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 286725) (lf 3260741) (lf 114356457701424) (lf 286725)) (node (lf 417827) (lf 864791188308672536) (lf 417827) (lf 417827)) (node (lf 8486466157489704943750) (lf 12482871354) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266164902) (lf 122607492825138) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1006739467) (lf 3228021) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349415) (lf 756690505747988508) (lf 26941189349415) (lf 26941189349415)) (node (lf 53331750395921) (lf 138552290541646) (lf 53331750395921) (lf 53331750395921)) (node (lf 111225344864161882050265136) (lf 120955406614536) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 936836693155233928) (lf 1116998271643877440) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 100617327796375) (lf 783718700582027304) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 9298276023513268551766) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599003) (lf 108861583835156) (lf 16980599003) (lf 16980599003))) (node (node (lf 18143888187405) (lf 864770298393133072) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581245) (lf 864786792409727022) (lf 1581245) (lf 1581245)) (node (lf 139103053766813) (lf 12819152934) (lf 139103053766813) (lf 139103053766813)) (node (lf 3318163) (lf 13154222148) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 3211601) (lf 7674755362948341383224) (lf 1597579)) (node (lf 127005875314855) (lf 954868679756480536) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535388921925) (lf 9150666026733141884986) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117024664621465828) (lf 1004417079401119814) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 42333143965709) (lf 3408255) (lf 42333143965709) (lf 42333143965709)) (node (lf 62126769446959) (lf 102265050841116) (lf 62126769446959) (lf 62126769446959)) (node (lf 102158438002440724053245970) (lf 16107044960) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255332403) (lf 882780301003620360) (lf 8255332403) (lf 8255332403))) (node (node (lf 7748434236364146507923) (lf 1080977171206242382) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023577) (lf 7822284270745919422504) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120868889) (lf 747672311309844488) (lf 8120868889) (lf 8120868889)) (node (lf 140754468946140) (lf 882786898610257940) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 103914654638221) (lf 1080943082922934288) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564859) (lf 9150512897748741242926) (lf 1564859) (lf 1564859)) (node (lf 6510321745) (lf 14966898758) (lf 6510321745) (lf 6510321745)) (node (lf 3391773) (lf 14093811794) (lf 3391773) (lf 3391773)))) (node (node (node (lf 882786900221427845) (lf 3277149) (lf 936852083834486844) (lf 882786900221427845)) (node (lf 57728186064937) (lf 113254932774936) (lf 57728186064937) (lf 57728186064937)) (node (lf 59929625468997) (lf 1080969471202000960) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727060930667) (lf 1044957723055947856) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9731956871) (lf 100066497314840) (lf 9731956871) (lf 9731956871)) (node (lf 16308953267) (lf 117658213859356) (lf 16308953267) (lf 16308953267)) (node (lf 6241820755) (lf 117654187327564) (lf 6241820755) (lf 6241820755)) (node (lf 7986896951) (lf 114358605185036) (lf 7986896951) (lf 7986896951))) (node (node (lf 5838921751) (lf 1080943082922508304) (lf 5838921751) (lf 5838921751)) (node (lf 32439015923739) (lf 1080956277062467624) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003407855819) (lf 1004400582834143244) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056439) (lf 114360618450986) (lf 2056439) (lf 2056439))) (node (node (lf 86441664369572614215221262) (lf 10469212184) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 565315) (lf 864791189114060854) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1826924) (lf 1925351) (lf 1925351)) (node (lf 3309867) (lf 8560226090190170095654) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7305658333200028598407) (lf 3260777) (lf 8117504252211544850506) (lf 7305658333200028598407)) (node (lf 10994736874783047434250) (lf 1117012562409111576) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912858267791) (lf 9150666030031676768320) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943791) (lf 14966227052) (lf 16040943791) (lf 16040943791))) (node (node (lf 82209907356971112272592904) (lf 11678277678) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12617973908) (lf 9298113862040845713436) (lf 12617973908) (lf 12617973908)) (node (lf 64327135043605) (lf 9150666037728258162766) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131065) (lf 7453367388276404027404) (lf 8121131065) (lf 8121131065))) (node (node (lf 3959644179) (lf 95667175669776) (lf 3959644179) (lf 3959644179)) (node (lf 9224227824150619963546) (lf 9298275998224501112872) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605901) (lf 828743701672427540) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658034785) (lf 107764488110136) (lf 8658034785) (lf 8658034785))) (node (node (lf 2214830105) (lf 1080956277062172696) (lf 2214830105) (lf 2214830105)) (node (lf 116561454579844) (lf 1116992771199696950) (lf 116561454579844) (lf 116561454579844)) (node (lf 7852564549) (lf 122608700391472) (lf 7852564549) (lf 7852564549)) (node (lf 3391803) (lf 1044936275599491120) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 127550597431344) (lf 286739)) (node (lf 1368103) (lf 1080963973643681816) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918146) (lf 136351925076026) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 108807751488355205487820840) (lf 1004411581708681284) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 2885902347) (lf 3252619) (lf 2885902347) (lf 2885902347)) (node (lf 91277957943850287122137102) (lf 7084333436405832597532) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12396644407632502292496) (lf 131955623329876) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 132507192074449) (lf 6789149491433807593480) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3422724115) (lf 14362632278) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925142) (lf 7084369471799921393704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999917328870719638) (lf 1117024657037197408) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250203) (lf 9932996628) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127537679366701088780) (lf 8855301925681393827856) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16980123837) (lf 11677564974) (lf 16980123837) (lf 16980123837)) (node (lf 1135028616763703452) (lf 1564720) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3293449) (lf 13288505414) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3277139) (lf 8560226100085774745656) (lf 872488965)) (node (lf 8486322024707362447522) (lf 1080969471201902616) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 51132458688581) (lf 113262583201856) (lf 51132458688581) (lf 51132458688581)) (node (lf 1117024664621465768) (lf 1004423676470984774) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 9731940491) (lf 756694357259911184) (lf 9731940491) (lf 9731940491)) (node (lf 62125695639569) (lf 8855274910680699322396) (lf 62125695639569) (lf 62125695639569)) (node (lf 118211795902611) (lf 138554572243056) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315731) (lf 936823497069035528) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182981044251920580612) (lf 702640708586242064) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416639145) (lf 9298023796645367906344) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 909801897895477256) (lf 1794139) (lf 1794139)) (node (lf 139104999932092) (lf 990873289667346452) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 121506572181645) (lf 8855391997673941401616) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738222010417) (lf 9150548926545760272430) (lf 35738222010417) (lf 35738222010417)) (node (lf 843877) (lf 13960208464) (lf 843877) (lf 843877)) (node (lf 3522845) (lf 15570141288) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764803079) (lf 3440993) (lf 8117477227315245695044) (lf 4764803079)) (node (lf 89464347826477860678582280) (lf 6443073560) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 100344827939109294114947084) (lf 9150512907644345892928) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429734148749317144652) (lf 1004423677276291154) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13892706443) (lf 105557613084696) (lf 13892706443) (lf 13892706443)) (node (lf 133602945163411) (lf 136349911810076) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135158341) (lf 1117012562409111628) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130791) (lf 9396191244) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642887) (lf 6862891436130552741904) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 7896161319033439420456) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8191345281055680184474) (lf 1004418175020449804) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023663) (lf 13153894448) (lf 2023663) (lf 2023663))) (node (node (lf 1564833) (lf 1080949679992307736) (lf 1564833) (lf 1564833)) (node (lf 1614019) (lf 9150449851752004452406) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 1004396186532397094) (lf 1990891) (lf 1990891)) (node (lf 3178801) (lf 7231952432688632627242) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9739988966106397196292) (lf 3244397) (lf 945870278742392912) (lf 9739988966106397196292)) (node (lf 15772016811) (lf 138546787385368) (lf 15772016811) (lf 15772016811)) (node (lf 8191291231262545068174) (lf 14227767372) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8855513644349823500462) (lf 7231754255613330292744) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 82209907429036952849055752) (lf 878307492667850806) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 65424767508531) (lf 9298140883638609985564) (lf 65424767508531) (lf 65424767508531)) (node (lf 121510330671253) (lf 9150566961834990714964) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303956185273) (lf 882782500563746828) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537361547) (lf 9150368766067990708240) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311931) (lf 819750794793762862) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057749) (lf 909808494965243924) (lf 68725987057749) (lf 68725987057749)) (node (lf 8657838145) (lf 115461069619256) (lf 8657838145) (lf 8657838145))) (node (node (lf 2214797329) (lf 837765192095219736) (lf 2214797329) (lf 2214797329)) (node (lf 12027736550504854511682) (lf 9150539923744552026166) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047274567) (lf 115455096930352) (lf 7047274567) (lf 7047274567)) (node (lf 3326269) (lf 990895278289027120) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 1204357) (lf 3260747) (lf 7674692312553558081592) (lf 1204357)) (node (lf 56628540137479) (lf 12482723864) (lf 56628540137479) (lf 56628540137479)) (node (lf 129207314800843) (lf 1116994970222952506) (lf 129207314800843) (lf 129207314800843)) (node (lf 13282196226605860028456) (lf 990899676537126980) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260774) (lf 9150368772665060474908) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 131955422773392) (lf 14362083414) (lf 131955422773392) (lf 131955422773392)) (node (lf 132507124957392) (lf 936823494652854280) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10403094675) (lf 16107462768) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558569) (lf 9297978760649094119464) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510272597) (lf 1564767) (lf 6510272597) (lf 6510272597)) (node (lf 2072701) (lf 936830091722620948) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736230924) (lf 116557896908816) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091037) (lf 131953073193006) (lf 16980091037) (lf 16980091037)) (node (lf 1826911) (lf 14966734898) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 13556940874) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630618117) (lf 3211609) (lf 990893080339775544) (lf 4630618117)) (node (lf 1384489) (lf 13825064984) (lf 1384489) (lf 1384489)) (node (lf 51132458688525) (lf 12885688384) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315742763) (lf 1004418179181199434) (lf 7315742763) (lf 7315742763))) (node (node (lf 10537279629) (lf 927831143100301328) (lf 10537279629) (lf 10537279629)) (node (lf 1466419) (lf 864776895462899740) (lf 1466419) (lf 1466419)) (node (lf 120410953375891) (lf 1117005965339246668) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867093) (lf 7453151215494289850380) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295408787) (lf 864770297587499024) (lf 14295408787) (lf 14295408787)) (node (lf 136901614297257) (lf 117659019165736) (lf 136901614297257) (lf 136901614297257)) (node (lf 50033349713947) (lf 1044909887320743944) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007727) (lf 111061815083046) (lf 1007727) (lf 1007727))) (node (node (lf 8117288054694580748428) (lf 1116971880478933008) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96718788228421268288241696) (lf 9150666020136072118318) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942187) (lf 14966997074) (lf 942187) (lf 942187)) (node (lf 3490079) (lf 936839987327270950) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3539297) (lf 936856481880997956) (lf 10134560903)) (node (lf 128105521160329) (lf 113256140750872) (lf 128105521160329) (lf 128105521160329)) (node (lf 61028197556295) (lf 9150539929242110165056) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584210991) (lf 122609640308818) (lf 7584210991) (lf 7584210991))) (node (node (lf 7600842263877932630150) (lf 5100822552) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416606357) (lf 963856087936237596) (lf 12416606357) (lf 12416606357)) (node (lf 7852499029) (lf 138546787385420) (lf 7852499029) (lf 7852499029)) (node (lf 16577880247) (lf 936825693676109836) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677893641) (lf 6420223621556246741008) (lf 1677893641) (lf 1677893641)) (node (lf 103916399583387) (lf 963862685677174824) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810525) (lf 76973062479884) (lf 1810525) (lf 1810525)) (node (lf 1958079) (lf 14093533232) (lf 1958079) (lf 1958079))) (node (node (lf 1564827) (lf 819747494782369816) (lf 1564827) (lf 1564827)) (node (lf 1613893) (lf 117659958689846) (lf 1613893) (lf 1613893)) (node (lf 1597603) (lf 1004423674323501094) (lf 1597603) (lf 1597603)) (node (lf 3227955) (lf 8117504234619358806058) (lf 3227955) (lf 3227955)))) (node (node (node (lf 92918464454789) (lf 3285391) (lf 114356994801744) (lf 92918464454789)) (node (lf 102816082649227) (lf 6420223628153316507676) (lf 102816082649227) (lf 102816082649227)) (node (lf 1712209) (lf 16107044940) (lf 1712209) (lf 1712209)) (node (lf 62129856946225) (lf 666607514862911496) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 88520417976457) (lf 927843788759089210) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407855654) (lf 9150666010240467468316) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 117112082825364) (lf 9150666041026793046100) (lf 117112082825364) (lf 117112082825364)) (node (lf 136905708339384) (lf 909804098328018956) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14698111123) (lf 7822239221555506102288) (lf 14698111123) (lf 14698111123)) (node (lf 12953559227) (lf 7084387489496965791790) (lf 12953559227) (lf 12953559227)) (node (lf 68725987057693) (lf 1004418175557320724) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249018097) (lf 12348981304) (lf 17249018097) (lf 17249018097))) (node (node (lf 6509830161) (lf 927837185984806936) (lf 6509830161) (lf 6509830161)) (node (lf 98531217821735768159698950) (lf 9298239977124063477814) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577798375) (lf 1004406082942500914) (lf 16577798375) (lf 16577798375)) (node (lf 3440961) (lf 936856480001851440) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335431) (lf 3408207) (lf 7748515317645549535288) (lf 1335431)) (node (lf 100617059377319) (lf 1135009369000722456) (lf 100617059377319) (lf 100617059377319)) (node (lf 981897982089117834) (lf 9150566947541339553850) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905372803301) (lf 122608700719172) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624369291) (lf 3506557) (lf 13624369291) (lf 13624369291)) (node (lf 35737416622121) (lf 819740899189112860) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728595) (lf 14630518874) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 7674674271766769500168) (lf 1990771) (lf 1990771))) (node (node (lf 14161207443) (lf 136347495530531) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136297) (lf 837761896110571560) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510272537) (lf 666607518017028104) (lf 6510272537) (lf 6510272537)) (node (lf 68726792364093) (lf 7453367392674450538516) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506572230797) (lf 136349106503696) (lf 121506572230797) (lf 121506572230797)) (node (lf 516155) (lf 95663954690094) (lf 516155) (lf 516155)) (node (lf 778319) (lf 13154115652) (lf 778319) (lf 778319)) (node (lf 3293461) (lf 13959528528) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 882808888305942588) (lf 13221568645)) (node (lf 31338833174537) (lf 786456) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535388872717) (lf 927847081589702720) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846250187) (lf 111057922941002) (lf 16846250187) (lf 16846250187))) (node (node (lf 3154255887) (lf 92369915805720) (lf 3154255887) (lf 3154255887)) (node (lf 11289920813158002606098) (lf 9150449837458353291292) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8929188018558074372242) (lf 1080980466318344268) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936103172250566740) (lf 9395634188) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 954848892909928580) (lf 954842291477086224) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136902151184553) (lf 136350717116456) (lf 136902151184553) (lf 136902151184553)) (node (lf 138003542139091) (lf 1004384090159480844) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105591) (lf 11140956198) (lf 2105591) (lf 2105591))) (node (node (lf 270363) (lf 783712100156669976) (lf 270363) (lf 270363)) (node (lf 869299194305118368) (lf 837769591349788726) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1925349) (lf 15570821224) (lf 1925349) (lf 1925349)) (node (lf 3457321) (lf 828753598149492774) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13355835527) (lf 3309923) (lf 990899677409542212) (lf 13355835527)) (node (lf 1044936279962468488) (lf 1080980466318344216) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912858300615) (lf 981890278326222912) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194343) (lf 122610311331932) (lf 16175194343) (lf 16175194343))) (node (node (lf 44531361882121) (lf 864783498371137576) (lf 44531361882121) (lf 44531361882121)) (node (lf 12617973938) (lf 1116978477548535836) (lf 12617973938) (lf 12617973938)) (node (lf 7852433429) (lf 963883576398102606) (lf 7852433429) (lf 7852433429)) (node (lf 9150697582724241866934) (lf 7453313345080875483148) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 84626873552489231146975240) (lf 7822176171160722800656) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001260044443) (lf 1080956277062631464) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555816989) (lf 9932890132) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067569) (lf 950320) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564815) (lf 92364077334552) (lf 1564815) (lf 1564815)) (node (lf 11953940565910645915652) (lf 138550679928886) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852597349) (lf 105014769909802) (lf 7852597349) (lf 7852597349)) (node (lf 3424567) (lf 891813885987192880) (lf 3424567) (lf 3424567)))) (node (node (node (lf 92368171745412) (lf 3506545) (lf 92368171745412) (lf 92368171745412)) (node (lf 1540266) (lf 756690504405811228) (lf 1540266) (lf 1540266)) (node (lf 62128917192783) (lf 117661569302606) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722499121) (lf 101164197019656) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 720655664502898824) (lf 954868685058244672) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101717107957911) (lf 7084333443002902364200) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839151175) (lf 1117010363385905238) (lf 5839151175) (lf 5839151175)) (node (lf 8389615675) (lf 76973599457292) (lf 8389615675) (lf 8389615675))) (node (node (lf 8043618171440365453450) (lf 102264245534736) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107357) (lf 105564793733166) (lf 12685107357) (lf 12685107357)) (node (lf 68725718491165) (lf 1044916484390510612) (lf 68725718491165) (lf 68725718491165)) (node (lf 3162371) (lf 111063828348996) (lf 3162371) (lf 3162371))) (node (node (lf 12953329809) (lf 1080959575597105176) (lf 12953329809) (lf 12953329809)) (node (lf 1035945575865442498) (lf 7822284280641524072506) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911015) (lf 1004418177570586674) (lf 16040911015) (lf 16040911015)) (node (lf 3547567) (lf 936859778536783920) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90119) (lf 3293509) (lf 114356994572336) (lf 90119)) (node (lf 1368227) (lf 12214255640) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 116560715481146) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1004413779926663224) (lf 1908841) (lf 1908841))) (node (node (lf 2885787659) (lf 3277173) (lf 2885787659) (lf 2885787659)) (node (lf 26941189349391) (lf 8855193845887406506012) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843418129) (lf 117661971955796) (lf 62127843418129) (lf 62127843418129)) (node (lf 111225898279995991998988336) (lf 127552476479496) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 936836693155217544) (lf 1116998268757762112) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 135801968418983) (lf 8855220874082240544808) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164759) (lf 1080983764853325914) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980598971) (lf 111060607123476) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129505521685) (lf 7600923328666862616592) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953559197) (lf 8855301942174068244526) (lf 12953559197) (lf 12953559197)) (node (lf 139103053717661) (lf 14966636582) (lf 139103053717661) (lf 139103053717661)) (node (lf 3326211) (lf 13154287684) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335443) (lf 3244369) (lf 8117477220718175928376) (lf 1335443)) (node (lf 100617059360903) (lf 963875879145439256) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132727140427) (lf 9298239979323086733370) (lf 51132727140427) (lf 51132727140427)) (node (lf 9150666052579048063144) (lf 945864779774967878) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9887797105876965343236) (lf 3506559) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 62125695688721) (lf 837755297698627612) (lf 62125695688721) (lf 62125695688721)) (node (lf 102158438020455122562727954) (lf 16643981408) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7718199347) (lf 891787500795248648) (lf 7718199347) (lf 7718199347))) (node (node (lf 1220629) (lf 1135020366734786638) (lf 1220629) (lf 1220629)) (node (lf 66524279021593) (lf 864783493874843688) (lf 66524279021593) (lf 66524279021593)) (node (lf 8120967193) (lf 74773166424072) (lf 8120967193) (lf 8120967193)) (node (lf 140754468946108) (lf 8117477200926966628372) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 121506840682637) (lf 1116971880478769168) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564855) (lf 954858784957300782) (lf 1564855) (lf 1564855)) (node (lf 8657838173) (lf 13557555274) (lf 8657838173) (lf 8657838173)) (node (lf 3440925) (lf 127558113624156) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1105927) (lf 3318163) (lf 990895279363031100) (lf 1105927)) (node (lf 57727649128457) (lf 116553870311448) (lf 57727649128457) (lf 57727649128457)) (node (lf 51132458639373) (lf 1116998268757835840) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727060930661) (lf 122609506025552) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11745239183) (lf 107214597963800) (lf 11745239183) (lf 11745239183)) (node (lf 12550824083) (lf 119857237147676) (lf 12550824083) (lf 12550824083)) (node (lf 5704933445) (lf 1080981565829988428) (lf 5704933445) (lf 5704933445)) (node (lf 7986798647) (lf 120955675049996) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159251) (lf 1116971880478343184) (lf 12282159251) (lf 12282159251)) (node (lf 67623924949035) (lf 1116985074618302504) (lf 67623924949035) (lf 67623924949035)) (node (lf 120410684874907) (lf 1004410478438940684) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056431) (lf 11945787440) (lf 2056431) (lf 2056431))) (node (node (lf 1319067) (lf 85767007469592) (lf 1319067) (lf 1319067)) (node (lf 581699) (lf 7822284278442500816950) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 1564788) (lf 1990887) (lf 1990887)) (node (lf 3326251) (lf 936839989206581286) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122313) (lf 3309929) (lf 936859780415881290) (lf 1122313)) (node (lf 10994736881380117200906) (lf 1135026961187029016) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405532717255) (lf 9298239982621621616704) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911055) (lf 76974940848136) (lf 16040911055) (lf 16040911055))) (node (node (lf 82209907429028706310520840) (lf 1116988373152940067) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1499191) (lf 963856088607408156) (lf 1499191) (lf 1499191)) (node (lf 121510330785989) (lf 963886874932985940) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121032761) (lf 7674728317161321299980) (lf 8121032761) (lf 8121032761))) (node (node (lf 3959644171) (lf 7822203192758487072784) (lf 3959644171) (lf 3959644171)) (node (lf 9224227823600260169882) (lf 6863008546213539004462) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398229021) (lf 1004403881905946644) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658034753) (lf 108863999754296) (lf 8658034753) (lf 8658034753))) (node (node (lf 2214830097) (lf 1116985074618007576) (lf 2214830097) (lf 2214830097)) (node (lf 125357547602052) (lf 1135007169977614390) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638241477) (lf 111057050353712) (lf 15638241477) (lf 15638241477)) (node (lf 3440955) (lf 101162317971504) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 127551134302256) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 1116992771199516696) (lf 30239724216359) (lf 30239724216359)) (node (lf 99739700883462732043010058) (lf 138550948364346) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282160193960349040680) (lf 1004413780731969604) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5033517067) (lf 3449251) (lf 5033517067) (lf 5033517067)) (node (lf 96218744414351) (lf 95667980976156) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178595473) (lf 136353669906516) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419314385) (lf 828737101985349640) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5570207763) (lf 14362894422) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 100066832859176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951382) (lf 1135039055815114848) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846250171) (lf 9933062164) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736280084) (lf 9150449830861283524624) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139101174472861) (lf 116559910174766) (lf 139101174472861) (lf 139101174472861)) (node (lf 138553297944732) (lf 778288) (lf 138553297944732) (lf 138553297944732)) (node (lf 3326217) (lf 114362765934666) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3293523) (lf 936849884811231288) (lf 1409359877)) (node (lf 8486285992611741450374) (lf 1116998268757737496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928551710789) (lf 116561118134336) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117024664621449384) (lf 122608835002438) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 10537246859) (lf 819744752043212816) (lf 10537246859) (lf 10537246859)) (node (lf 62126769446929) (lf 9150422815860589019164) (lf 62126769446929) (lf 62126769446929)) (node (lf 133605361361107) (lf 138555109113976) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315699) (lf 81373255860236) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182981046450943836164) (lf 783705503086870544) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711622839) (lf 11274911784) (lf 16711622839) (lf 16711622839)) (node (lf 51133398278219) (lf 945830694914506760) (lf 51133398278219) (lf 51133398278219)) (node (lf 140754468700348) (lf 11140464678) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 121508719730837) (lf 9298113855443775946768) (lf 121508719730837) (lf 121508719730837)) (node (lf 70922862534705) (lf 1080959575597514798) (lf 70922862534705) (lf 70922862534705)) (node (lf 876645) (lf 13959422032) (lf 876645) (lf 876645)) (node (lf 3359007) (lf 15570206824) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617368583) (lf 3473761) (lf 909834884116725828) (lf 2617368583)) (node (lf 101716168335497) (lf 131948912148504) (lf 101716168335497) (lf 101716168335497)) (node (lf 100344827939109294114897932) (lf 7896161332227578953792) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429788191944845590604) (lf 1044950569250971730) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11745222791) (lf 107215269134360) (lf 11745222791) (lf 11745222791)) (node (lf 133603213598867) (lf 138548935098396) (lf 133603213598867) (lf 133603213598867)) (node (lf 46734814781461) (lf 1135026961187029068) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 828739301008605196) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429905047) (lf 7084252365015470014480) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 954855486422417448) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675162) (lf 990868890211549196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023647) (lf 13288128560) (lf 2023647) (lf 2023647))) (node (node (lf 1826977) (lf 1116978477548142616) (lf 1826977) (lf 1826977)) (node (lf 1630403) (lf 9298023804341949300790) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 1004400584578973734) (lf 1925283) (lf 1925283)) (node (lf 3260721) (lf 7453313361573549899818) (lf 3260721) (lf 3260721)))) (node (node (node (lf 9740061023700435124228) (lf 3260781) (lf 990906274479308880) (lf 9740061023700435124228)) (node (lf 12550758539) (lf 1117024657037197336) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125297806) (lf 14362001484) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974385) (lf 7453115184498247565320) (lf 1974385) (lf 1974385))) (node (node (lf 79724190736521) (lf 927841589735833654) (lf 79724190736521) (lf 79724190736521)) (node (lf 30239992635415) (lf 1080949679992864796) (lf 30239992635415) (lf 30239992635415)) (node (lf 120960574963908) (lf 1080980466318442580) (lf 120960574963908) (lf 120960574963908)) (node (lf 140754200477928) (lf 7674755338759085572108) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 12550643867) (lf 6863008529720864587792) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860061) (lf 819750796135940142) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555767837) (lf 1004413777510744084) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050873) (lf 120958627840056) (lf 17249050873) (lf 17249050873))) (node (node (lf 4362346521) (lf 864786790262095896) (lf 4362346521) (lf 4362346521)) (node (lf 12027664488512300269574) (lf 1080963973644025910) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274535) (lf 122609640030256) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 1044938474622779440) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 846777892263657528) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 102259682131992) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416439435) (lf 954865382027067450) (lf 120410416439435) (lf 120410416439435)) (node (lf 136905372803303) (lf 1004423676336767044) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624254603) (lf 3375485) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260750) (lf 9297942725255005323292) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 131955422773392) (lf 131955757547606) (lf 131955422773392) (lf 131955422773392)) (node (lf 140753663541456) (lf 990866690986606600) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 12013707411) (lf 16643981347) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558553) (lf 7084387486198430908456) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120885333) (lf 122608700391487) (lf 8120885333) (lf 8120885333)) (node (lf 68727329366109) (lf 990873288056373268) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86322065875085) (lf 117657408552976) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980091037) (lf 136351119769646) (lf 16980091037) (lf 16980091037)) (node (lf 794719) (lf 12819300408) (lf 794719) (lf 794719)) (node (lf 3490065) (lf 115462680232016) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630683653) (lf 3227993) (lf 1044936275868319800) (lf 4630683653)) (node (lf 31339370061863) (lf 14227767320) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928551710733) (lf 131954281152576) (lf 59928551710733) (lf 59928551710733)) (node (lf 7181262891) (lf 1004423676739420234) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537246853) (lf 89619862126608) (lf 10537246853) (lf 10537246853)) (node (lf 63225878470707) (lf 7822284264148849655836) (lf 63225878470707) (lf 63225878470707)) (node (lf 133605092909203) (lf 963886874261880908) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434676557187077582389332) (lf 8117234002149041668108) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10537312389) (lf 9663873040) (lf 10537312389) (lf 10537312389)) (node (lf 12953526441) (lf 119858042454056) (lf 12953526441) (lf 12953526441)) (node (lf 104576584825608357357961242) (lf 1044957718224109576) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974959) (lf 114360350015526) (lf 974959) (lf 974959))) (node (node (lf 8117414157133615939732) (lf 1134986279256850448) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96718788228421268288176160) (lf 9298276001523035996206) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 876611) (lf 14765514844) (lf 876611) (lf 876611)) (node (lf 3522847) (lf 7231952430489609371686) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3162467) (lf 936856482417868868) (lf 11208302727)) (node (lf 101166412513416) (lf 1080977167783411736) (lf 101166412513416) (lf 101166412513416)) (node (lf 43435743043599) (lf 9298113881832055013440) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449927727) (lf 1044956066809110620) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187857) (lf 136350381572120) (lf 1187857) (lf 1187857)) (node (lf 12685041813) (lf 981870486714155036) (lf 12685041813) (lf 12685041813)) (node (lf 6241820693) (lf 1117024657037197388) (lf 6241820693) (lf 6241820693)) (node (lf 16577781975) (lf 990868890009862156) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825410069) (lf 7084306408210998558736) (lf 3825410069) (lf 3825410069)) (node (lf 138001394393259) (lf 9298122875837170237480) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555817045) (lf 122604942622732) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445859000902036996286) (lf 14764703792) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826971) (lf 837761893560287256) (lf 1826971) (lf 1826971)) (node (lf 11953940565911115702338) (lf 12214599734) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 8929278100447367282850) (lf 122606687518758) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309875) (lf 936846584397054000) (lf 3309875) (lf 3309875)))) (node (node (node (lf 756683911430455428) (lf 3375473) (lf 990907374527807570) (lf 756683911430455428)) (node (lf 8633913991695749628042) (lf 6862945485923151052828) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750412365) (lf 16643981388) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722695761) (lf 7674512142180183867400) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114908697043081) (lf 102265520914490) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730989123407855638) (lf 9298239962830412316700) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 990909030104334484) (lf 981902372954128470) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153058410315186360) (lf 8117504218126684389388) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12550627467) (lf 819734303461523472) (lf 12550627467) (lf 12550627467)) (node (lf 12953559227) (lf 102266258800686) (lf 12953559227) (lf 12953559227)) (node (lf 68725718556749) (lf 990896931314827284) (lf 68725718556749) (lf 68725718556749)) (node (lf 17249018049) (lf 111063291478076) (lf 17249018049) (lf 17249018049))) (node (node (lf 6510092321) (lf 954858784151683096) (lf 6510092321) (lf 6510092321)) (node (lf 127008023109831) (lf 9298276005921082507318) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257863) (lf 1004411580500721714) (lf 15638257863) (lf 15638257863)) (node (lf 3473729) (lf 990899676335603760) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597575) (lf 3457359) (lf 8117450199120411656248) (lf 1597575)) (node (lf 96218610196615) (lf 12885426200) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053955576127045770) (lf 1080966172667281466) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132506789388457) (lf 122608700784708) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13624500363) (lf 3539325) (lf 13624500363) (lf 13624500363)) (node (lf 26941189333009) (lf 819740900531290140) (lf 26941189333009) (lf 26941189333009)) (node (lf 50033618214931) (lf 131956025983066) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255348851) (lf 8560117987306438590472) (lf 8255348851) (lf 8255348851))) (node (node (lf 12013756563) (lf 136347495530563) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 9297996775047603634216) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120885273) (lf 12818907144) (lf 8120885273) (lf 8120885273)) (node (lf 114852675792889672658419772) (lf 7748515297854340235284) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121508719730843) (lf 138548129792016) (lf 121508719730843) (lf 121508719730843)) (node (lf 516151) (lf 1080959575597350958) (lf 516151) (lf 516151)) (node (lf 1827035) (lf 14966882372) (lf 1827035) (lf 1827035)) (node (lf 3326229) (lf 13959594064) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000375941) (lf 3440987) (lf 8117477222917199183932) (lf 10000375941)) (node (lf 57728185999399) (lf 16107044888) (lf 57728185999399) (lf 57728185999399)) (node (lf 59929625501773) (lf 963875879145537600) (lf 59929625501773) (lf 59929625501773)) (node (lf 16846250155) (lf 122609103372362) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301739535) (lf 95660598911000) (lf 5301739535) (lf 5301739535)) (node (lf 11289920815357025861650) (lf 9298023790048298139676) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8929206032956583854226) (lf 1117009263874179148) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2023543) (lf 101164465455116) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 963849490866044944) (lf 1237015) (lf 1237015)) (node (lf 1116998273120780456) (lf 138549740404776) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 121510733439131) (lf 12818939916) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105583) (lf 11141021734) (lf 2105583) (lf 2105583))) (node (node (lf 270351) (lf 819740897712504856) (lf 270351) (lf 270351)) (node (lf 1153027620231151800) (lf 8855274924974350483510) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990885) (lf 15570108511) (lf 1990885) (lf 1990885)) (node (lf 3506473) (lf 7674692302657953431590) (lf 3506473) (lf 3506473)))) (node (node (node (lf 11208417415) (lf 3342691) (lf 990899677946413124) (lf 11208417415)) (node (lf 127555698237576) (lf 1117009263874179096) (lf 127555698237576) (lf 127555698237576)) (node (lf 131405666967755) (lf 1080969471202164800) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194319) (lf 122610311397468) (lf 16175194319) (lf 16175194319))) (node (node (lf 44533509398541) (lf 11275624488) (lf 44533509398541) (lf 44533509398541)) (node (lf 103366442500244) (lf 1134992876326453276) (lf 103366442500244) (lf 103366442500244)) (node (lf 64327672045637) (lf 8855401038958056620110) (lf 64327672045637) (lf 64327672045637)) (node (lf 2039929) (lf 7674674273965792755724) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 756683908678221840) (lf 1269787) (lf 1269787)) (node (lf 7010609527555859234970) (lf 1116985074618466344) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398294605) (lf 14966489108) (lf 51133398294605) (lf 51133398294605)) (node (lf 8658067553) (lf 114361155321906) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826959) (lf 954855485616750616) (lf 1826959) (lf 1826959)) (node (lf 97926681115943859833552900) (lf 963870381587398710) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 122606955954218) (lf 7047258181) (lf 7047258181)) (node (lf 3178809) (lf 909828284765110320) (lf 3178809) (lf 3178809)))) (node (node (node (lf 92368641532038) (lf 3539313) (lf 92368641532038) (lf 92368641532038)) (node (lf 1392780) (lf 7822176177757792567324) (lf 1392780) (lf 1392780)) (node (lf 53331750412305) (lf 13825212494) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129454063665) (lf 107761266884616) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7674566190327676371080) (lf 105564055797824) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 135802102669491) (lf 95668786282536) (lf 135802102669491) (lf 135802102669491)) (node (lf 7986667591) (lf 1135024762163822678) (lf 7986667591) (lf 7986667591)) (node (lf 8255135803) (lf 91269397528596) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286173) (lf 7822257235954015617040) (lf 1286173) (lf 1286173)) (node (lf 16980091067) (lf 864786791067549742) (lf 16980091067) (lf 16980091067)) (node (lf 105181121531399715726983244) (lf 1044957719029415956) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3187075) (lf 114362363281476) (lf 3187075) (lf 3187075))) (node (node (lf 105563922071696) (lf 1116988373152940056) (lf 105563922071696) (lf 105563922071696)) (node (lf 963883583311200390) (lf 864793389479493690) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577781959) (lf 1004423675128807474) (lf 16577781959) (lf 16577781959)) (node (lf 3178821) (lf 1044946171204288560) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p30990 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x223c3d04297845608c42fe829680ef0a4c06780c700ed1ec63d881c4a32700dc1ee47dd911e1f728c8c05b03c142de85b82bca313462435c518f8cc21a4a8c6c0691d1d462e35c83dd2313201c4445187821a2c4a8c2c79d1111460e03186030809460606780cb00510f761e283dca09305dc8244f1f8992137426c8f1ea2bf46048af89db062e2c3a8afc32122bd460650f8bc306362c828bfc3a9018e42fa8bec1e906d645ee0b0818ea2f3030c0f0517783d621540c787ad8ffa1eb28bac5f90c5545ce32e865b0bad2c368b98b0d13b20c644ea4b0d864a0c7c5865173864e0c741918a04a2e317e43134ef5885e112477a516f9e4a132c82d513b8e7a1d143924b13878a00dc096913b07b9279e58989e6a2db1dc439345c987a219042eb401f8b92007c1184363874a0d8a595c635010e16e4132885f0f8f1fbc3e34b1396560c8418b8b1296572cac18d8bcc93cf283c4f38315145d45ae08c84bea2d30b44014827502ee0d928b3c0570461459630085fd0ead0d861348360857b081415e5163854e2e228b0c70706c543a63b890e8897b0f4c25e515f940e0c5450f515d8bda0134308807110ce1e36423878ca2b7081c2fc822ca2b302f41464365874a0d928abc3a50e0e0d928aac1f9016a040a14cc3a90531454e1d181fb0779454614a86698cd219942eb43d9878a0f628a6c51f0a3a329a778cef1229a3ba42178efaa29b3bc48a6842d1dd5453e2ef83dca29b10cc778cef31de21114772514b972e30e4151899c9cd739ac74780dd1d9d39ae06f80e11cd53c4678881551d1d45263a2873b0ded450e3ae87208f0b0f2431b87852285451e21a843120b9451601a9140a287080c0478266a283178c1ef513f8892178c31a83c50406021c01a82670f820f7a403c847100d1e76423879ca27b0c9c35c513b90121e7e3f7879ea27316f42df87129df3180c77c5137818e040a1c7c38f226b1dcc1e051338ec20ed2898c5970ed212242d5512f83fa0f02397c0b5015e1cbc02d8028a25b0f1421d85e307b544ae2f087190c9d1e6635184dd021a04b415e81070f3144a6885876f0ead449e1e785a30b421012892c6eb0dda1d5a891c15509ba04b23e9c08f04c9041e44987d28203041c0e5810092c70a841558962a243032407f511f84723cca82bd05720aa179483a50578bc2178c82b511d8246130217bc39f05ed1e2e3c58800a237145428e8a46a1df0e6c877511980620f6a166c029213a0b341865117812e107288ac17102da1072889c5a1213e00a40b581e08f93228c3e4511182aa3c02887c5970b560634886c84b0f4b226c3d2510b8e061c042eb510983fa441e0638104845f081c1175099812e107a77cc20721313bbe802842f1ff90f0e1d1877706660f0a773ceef20aa3b9c8254eef9dde10c42178ef89ddf419c2248eeea20b18f420f841b00461c242eb510387460f0a880c1c101d13b9e21b842f1dcd43fe32a82a10d1111be2d180d308dd43f604b8420895f1c24257854ea1f7161487cc3970e5943de87b9055088e3be287bc44508963b9a77bcef720de112482950f58b2e07dc87785ab21e71fe4428c85310a143c60fe8104a1df07dc1dc41c3873e083c32a828d03860be2876c03f217600a2875c3a50e1e43a632d875687cf167c1d287110ead06ee02183e6837306e40e381baa1cf1394086812ea1cb17c402883f2a1c7026c2e585c90b8a09dc0b980288f1722543c550e18cc21a5a86fc0f701711be624e84ee8deb1be439e86f4a1bb1dc439250db8efe1ffa86cc71709c61aea3cdc6350c991e0e40287830f3604ba86bc3db0c9e4356401886d911a21b2868c7190d751f0686887c0a1a71b6c0a7830c9027204c868c8930ffd0096012801307cd433e2f2803709ca0f7a866c4d1021e04ba865c6db029e143a864c8750f35431e40988930f21431602083e6a187197c34b50c18396072414c874d061d42fe330829881031c142a7407f8102004403f50bd87a242f234dc5f904a20c0402f82308d2b1a5439f869aa17b190404f841ea167056c3728946800b001400190b2a177045408981e0a173179c7d650b78fa6224c440446f8cd611ba85ac3a9052d42062d1866b08e51cbe0cb81a1015e078408990808e5b1cb439d872ea103081c05c8029032e068484050b38d460af2858c5a308dd204642388109017224c409477f8efe202a7a1c6350c663d0a857c8930f8142a631a90a8a15b1f7c194482d8f0620b2431c5ed07e11e063c08862901b1e0440650ab8dc21842854c8690c9d1e1620887850f89429e1e685e707cd0a4e1d48292a14b00c4016802b214a3b0440bc3cd07cd1e163c28816a14b3b042f38ec88f73224c3dc47c3911a1f0a851c5ef0c214286427879590f61e5284fc149029a00a284ec14b028e00a21e0c3a30781426e05e82a301d542660318230a12f1f8c4518896876f0e6c1db509580e601d401450938e861cfc135829694c7148c290851514c540de33f867d206d42465288cd30a3a3322847c16d02e21082846d08d2052112480c508d886e10c481050498e861cec13783649fdf412433e86771fdd41267f8867f209142268449085211731cc2448990a11331d4843cca5090a266a842c48308f231fa841c05b2103017c0f0496d854a0abc4b6507f80820fa283ec3c509b60f6283dc1f70769) (ReplayFast.packedGroup 6 0xdbc900513583fa44d23d9c7950f65207641e881ca4471cf43a2872aa44310c47fc521f8da61d5a90ec4092437196422c52198e160d8c355c6ab0ead485e0fd87790781485631f8276a4271c3c1b2521182c20dac0c8520f86e21d841db520d83ce482432bc36f0cad482e05e82a301d148262ba875f0b55481e134873b0e7e0d940e991e2a40b478c3a38364a4070584900c6fd069d47fe3b083b723fb1c8c8fdc8870fe547e610e830f03b242fa345c0bb03821a2a8fbc04107c9473e2d091ce8a731bfc2048538a3eb01d40598100a3e7427418751f18e22154a8f7c0b3015a00a2390c5530aa212a42c946578dfa05841ce85750ebe07ac2cb884910961f8c3d28887069e0d340c781910e461c8487b80870c6a1a8c08680a50c9a21a4857810710ae099415e86c70cae216a8f6c489055e46d28f5c2a3017a479a8f4c03f0171479e1db91bd01d1478632a82a523c1479606391e384d242d28f0d1c123bf21fc34351c58c921d742be81630df6102439191c50a714776391889f8f5a227a8edc1690dfe0d3a8ecc1690a71475e13b827ea3ab098413f51d3818e45528e8c057045d45a68b485aaa20344040c851cf8db61d5a8e6c5f9045d472e3018402a393058c2b491c78df614e28e2c7ef1139470e0bd87110aa11cc6094818e8d170d3c13090b48d0b1a2c3988684a38307a48dfc76b076d46f63cb87f8a377031c85a51b98eda0eda8dbc0c7234546d63b683b721e743cc2d551b390f21a228d4c76d235146c621d8ed0a35f1fe422187ab032121fe3fd887ea35b1df43ff51aba28a01ea8d4c3211081469e2d5887d90a221f28d2c0c704d2468e33090b4a34319ac85a519f8cb20a328cec5f920fd466e2fb862aa33309848cbc0a304fd460e2f383e28f531e543d4516f905a20128b4c723110e212a8acc2411eb1454640387b4a29f1e1c424514783f6440a8a2c05300aa07828a0d09d061921760e2885ca267197c23851238bca462a88fcf4d0bca3d7288cc6610529443e3f58854a20b028c08050f78e42178439150f5841645a2397c03f0e5d2cae1018b2a859b0e9c16650d7878a435a14bc207052d43a61d491508f3308143cc50e783d6443a0e1c2a10385436678f916ea183447c7a6509b805e448a83ec5e121b141ee1cd90f49def43dc77b49e7886e451a4b1c449228922a6018914e914f1c0c8744785811e1e12452c3a122b10d861d4836091472c344f348a1855a258a44dc39b226522661e29140912b0f1488c47d38c6e1f4a449c7790d2d22360e690c090c70f1c43143d187a2441243dc03721cd214e3b7872887730e6c1dc428b87420a2a131c20304c5099e101826684cb080c132484783e6426a2d5c5970b550fb61e383ec87e70f1c1f942f9873e0be210dc201043508661008218842f080410b428d87420a32208c3c908210bd61cf82f485e70e7c179434b873a0d2a144c3a105110afe10282be90830e6c83d43b587360ed21d9c39b07650ec61cd83b087b70f141ed47fd806e41f21ebc3c507ad0f7e1e283de894b0f2c25243ef878e0fba1f8c3c707e10fd61e383f489430f2c25044a38796128a29cc5990a7111662ce84588f5f1ff43d747fb8ffa1fea3f5c7fd0fd5071642981c48f57214c3d5482190a620823f7c85310811e5e4298796801f1fbc00747ed8fde1fb23c9c7ef0f251e3e3f7878e8fb31fbc3ec482f908e20ba43cc87b10f1207e43d881e8f7b21ec3de48879136226241ec89b1079206644d88188fcb226c3f2485b9146216a3c3c8a30f0d20ee451883a9037228c40d47e391461f8a3edc8a30fb521d643a8886908b21d4422483990ea20e2413c88d104d20d644a8834904b225441248579126215a3bec8930ef920a644988288e7322a439c485f914a1ce242ec8a70e71216e45087388b73216c2dc485990b216e242bc8570b711ede42f85b88f6b21742dc41c58f6a07123d9c7b303891ebe3db81c48f0f1ebc0e2400f8f0e003a3bec77d001d459e02184ed07d10d261ce8348869b0e741a6434f873a0d3a29bc5990a6d116e2ce845a881f0f2420744138792104a206c3c90819129e1e584a68103167c040507f840e459a1e6c3cd20fd172610485c8a2c30e948b0516b87a645aa898c1f5226143be3b690eea22b0f4488a511787a2445a88ec6b1223943f61e890fca19f0f14867509987a24262872c3c721c906ee1e681baa18b0f3486244af8b3e12ba85fc3a9217d0a561d4829485370ea414d44738b4611ca2a5c59f0a950f961e683e487d30f341f443e3879a0f8a211c3d1084510761e8841c88370f4420d446d8b4611b2235c5a308d511c62d1847086170e9c185430f874e0c3a188c3a706210d9e1d2836686bf0e941af4231840e08c2116c207045908ce103823289830f4c26044bb87a612ea115c2070455100e1e784028a27168428945118b421442287c5a10a1d0c261d38308861b0e9c18650938196424a168c20b05a109de1048276880b0f3c2024401879e10021fec3cf07f90ffe1e783fe883f0f4420f442187a2108225fc3d3097d142e2d0850a8a1b168428643bf87460efa1dec3a30779154e2cf85528a9f167c2a7454d8b3e15322a8c59f0aa1423e1e8908e8bab0f3c8c1401f8baa007a1c7c1fb071d432e2d090caa1a70e9c86951958082429a34dc2070d35223e44086b88f43)) (q (ReplayFast.packedGroup 6 0xc74972c12d230a1ae2971c6790c994b862d8860ca5bf17b402683f2a5bb17dc20152db8d4e044425252d98e861d4437952d7807a205a96ac3a707524b4e02b822aa267123c899485b873a1bf442d52d18fb61fc28f3c76b03e60abc8f352cd8b8e100496652cf8412081c14a52cd896e144a357c7750c461a4a355c6af0d554b2e37e8722a4a700a48c09252a59302940f38190a57f42d414c826d0442175a95ec1d10aa5486e060921aa56f1cf43a68692a5631dbc379526f8186031401451bda37a0ee28f1c16123bb1bf41a651578706455a8b8c559081211dc8324c1b87160f02364c6c9028a0be25f7c1fd067a306a00fc1fd018e007c95e90b495d315d40c8401f83fa34148349289018e08241308095256a4afc10692c315d245c405a80b304f248b41e083bd0e7a0cac00f8ef923ba34346878aef183e29a43f38beea3bb4774688864919a547768f18a6d23ba427c95b51e38c922b646098be1149a1f9e1b7920325661f743f351dda3ba29b28b8d28920d24ad457480b5245a09e40fe83c1077a031c95f832b1df2007c3a0873d1a0a08241d18f7b181245c402f91ef21da046c1715171a2e20dbc5368d1123bb144495b517193962bc428f851115cd44262be91dc95d307f468292c3018e41a495f8291256a028c9448ae924de07ac88489e913ca1d7c2ba917123ba478c4eb51718c922772884d10922e21da493781eb02fe49a4195831303fa341457480c720d24afc106826101464a2413c922d253a4ac45398a11143a294c3618161090616ac873884d024e1f7417a92c7856a0b8a958c6490c5e285a8b8d26f03d607f46828ae92586098483480a3251229c42ba922d0c5e2862884d26f03d607f46828ae92586031c83492bf0522028c944910914de29c43b2857523ba478c50c5109a4de07ac0bf81fd018e41a495f92b524d20cac6828ae92586028c94483a30ed20e141e08741245a4a7495886091f5a45c434d85f90b7e0784118907f02be006c88482d108ea0b8c09390e6a56329cc8ee8a1aa4df07f46828ae9258641a495a928924de4ac405a89d0a56302d44e692b1139e18243168faca56319244e3526f83fa34145749069256a02d44dd526983fa4ac2682c33918371ddc8814ae9a592149c682875f03e207f40639069012a4afc10692b504c2082405192c3016a02cc13c922d24d20f041de873d0656007c77c8c1b15ea2b745518483028216ac42687dd05f21b2495d8ae8983749a40f892c71836192460a862f82c20dbc3174c1b8ebe07c48ee8c15178249bc0a0884d0fba0be436492bb183547761b791dca58f30941b792c68c5f18bc90152c983fa0c4c95852c795ea30942ba920302c218ba962ce7d1ee2091c7a452c3870a48a2682d069258602d468252c383fa1d649474d0583fa031c95f820d1a0a0cac95852c1a13a00a4161830ca57f0a6495ec73f251d341683492b5018e07f41c283c10e7e0a6495e910907461d0401c801f0412025402b8029254a3be43bb873d2512149c28e850b1a094af695a80c703fa0e141e0873f05323be400f83bd06261ddc39e81f120d20254104928908ea02cc2938af917ee336c0a085730b5621343ee82f90d92341495dd09f0a2143b604a820921d94ae62de8624a56f147c67f52b583fa0cdc95852b3863e050436182f8a5630e141de51d982c20dbc37e91d8a55f28f48a68c94a5274a4c52052ad873a1bf4329885aa557053c28952a9a54e32642938a38a54f146c28e8a40a0d30e14140504d9de2279c826844920d14a96090811d03c14a8e258858e95db15c42b9855915d94a8601e807ca53f12a4285529da53a15c42ba89c6a53b294c2b989d0a53712a427a529988e6124294bc13903654a562918c8ea527148451b456b8ae215cc2b58ae4a52307f4947c3850781050e0a0814317bd4a36009801900f94a2e19b873f22054a261c49134a50f1cec34b5285931e11fc6264ce599ca3432941c66b01a611c2940c34f24ff1f943f951b983ee46e28ecc7e3069d1bfe37f91d8932711dc2428992a4fb49ec672ccd708ee339293dc48318ed495692a89b51372120c4d35255a4aa12142448cd6a4ab34342438cd28c5f49540c8462d8c5a16ec317510183ce1e5c3d59100a4f342840745277819e089c14c47b38f6603a293ac4a90a1d49ce025821aa4bb19ac92e527185260764188526f83d6120c904526da4aa063a935d26915e215f466952698aea15c456e5267807601e2932c1470611207e40f884ea4c7053c2885261817e02f45d251698ebe45a292fd18105311a2e328868aa4bb034c14c48238f5e208a92dc1450d92217292cc17503c11ea607587a9031d495e19891030e7a1cfc92652558f561fa28eec1610dfa47740c8525384d642d2928c39d0fc61e1c1a6813f056a0c32925c21d052a0a4c3a6924aa49f12a42a7524d843a0a64925c1d9061d492625490caa45b0ddc916524784d2468606991a0a48b029c3c98808a4871e044005219874a4862920c1d3020948fe01e83e4a47b17fc201523b8f4a06428dac1f7236948e60bd83629ddf3bbc7fa52378252063241ec83d109548d61db9233832248c63d587f8a45f1dc4870522da40e09a41e081c703964812915c74723c548a63bc912e82db05ac0b69094a22702c4889522784c248060b09200a44b05ac0b68028a403) (ReplayFast.packedGroup 6 0xba408882168d3f0adc17483130e860e9c3a88dc70de61b9450745b99b8e0c4c3a183a70ea213a46db86f30dca16945f84217857a041c44092ec82a7364c69f8153056e0ba46c68157074e0ea41d18a0513d60a8c49841539b260adc1748313041a0e9c10b80f71b1a347c12b823702a62752158c5b30579085e6c68dad1b260adc17487550e860e9c6e08697087619f45f1400b9b8e4d2469f92f31b62366c00591511ab6085c6c48ddd04f2369c6cc8dc121a210bc4448807219d085e6e092f31b621a849a48d3f1b36133400591511ab60e941d382d1002a0424010801b042e1aec35c8037056e434483e8d991b6e0b4c0d88d970172363411b80d7050a0ac4864812f025a079434f42b18f9e20141598649219d085e26686a1078a0adc100888110ea42bc41484a5094e13ec296821721fa369c9a587d2842f0adc10086310b8a16e420185f11b41002e6e085cd267e36249798db1099a1a8415b8635042e002c3f68d5b05ae366438c86bb110242bc9a58264842f173499f8d890c6a16fc2e392f31b62133435082171ab60b5c6cc87190d7621c4442882f10da129c9a6912a842f17349798db1099a1a841588889042e1aea158c6a1269d085e2e6933f1b120b2c2e892f31b62082c15b820d07521c6438b8d991b6e0b4c0d88d971b1a08dc14282b1042e00e468f825702a6274a158d33f1b1218d4350808304ca4d3c3e24217856e4cfc6c48285046e00dc26686a10052011c05c934f01ae1eec3e8821725ce0ac2438c3c5056e080443888890f6a192c35b85ef0cde1b7c3128dbca69f133c4178807094e433c9a6c52d085e43f46d3534b850a36329a4d3111b354be626592f8a68f0e44172530b80724c2a9a2c015004202e29a1c3df26834354326469fa5e60ad41d283a707460c7c1928bb9178e058427b855503221e8c3f1834d23c61a7c35d50d189a21a84868533f874a0ea498a4d858a5e104a1b9c5ed0cfe183a15cc2a7055e27ba15bcd85056e0ae41b98dc6a623178c6e052d597860c7c61c51878b9a09da31bc15b0c6d1fb6086810f1b264bcc6d84373a30e0e9c1d4915b046a094c98883731b3617946d08d1f1ab600c40a984e50c6e0eb63c583dc86e7461c6cd83a7075217e41198019008e00448ad823504a64b541b984df1b6d0dce2f28d1f00620f7499e880901ae1fb41b98d8d01b634fa1b9c0b902fe06ac6cc8d8d1b6e0eb438d8372a5ab17941d383a90bf208cc00d8019008e00448ad823504a2094c96a933f035a02e406b8d1f267b00c499e533f8bca363468f8d3f0062036c99ec3dd0f1601ba96ac4c3099a04f40d78db125e60b728c3c3a70752456c1288d968f831f041ed42b9856e0ae46de85df1b350ae615b82b91b0945461d283a71c07045c1684917855e0a9c5c048a9900a1a8c43a86b89023136c6ad478f89ca461a31bc04d00e10ae66cd8dc7262218dc6d08dc11b7a17b43518205078a0e941d383a91152347c02680310f1e08d4115822d0032171413b8d890c6a0ae43da8da71022245c20f478f8bda08141e2878f1b4e37746c486351c061ed2454c7550e861d4496a824f0d2636346cb86f10cf21b8c65546379b8e36f49888da11b26370497985ed078a0e941d383a91b621a842668637046617142e382d10042045c13b8d5b1b1200dc101863522a20f7231bc3c5074a0e9c1d480470032006c02b82d11a3e173445482770ffe36241018636a67709dc13e5315812a09da731c1b104f9245e22883f08577021c05342b98c6a0f1410283a5074e10bc04783db0ffe215c3be82bb05722ef23c7c0310bda013421783db0ffe2024400877f0f1e245a701c0310bda0134408878d100e0fcc038851907b937761d283a91aef190404f8276922f1e041f980710a3e184231bc5ed078e18da15bcd85262a17642f383a9074e16ec1168233074a16f400c85bf00360b440238011056e0f9231bc77f10ae218c31b863508a2107c71d42b7a6224cec3a881db0a2208d46d082b71b7a1b846e342b78e861d4437783a5074e326448b8c0d17b613f46de83c7074a0ea413b85ed0c2221843bf886308a2107c6bb8e031cc6377415b863510ad35de2f6861110ca21d46d88da71b82364c27584e708664c5c6bb533b8ea2076c2889331a66231ba99cc6e118ed4cbe9978a49266f149c66253358c6e1042999ca5126574cac5f2533194661474639532f89f6424428d851f14994cb62e2841ea6570c5c18f8c46a65308cc0088816a62b361498a8816a30b043498b9185213533de2938cf6a62f177498b532787e61294992c82d101d4c8e28e8d08a6431db42ac907aa63f036c859515d8bba1b848ae531d8b3a03040e2531b92620c6449a531982aa01c298ac3a707520044021803d046617e46ad93151a3d4c5e35192f6a62b1d0c3a886ef1b7a371c0aa86e11481264e4c98c7f08f62662989c2d105c14c461d383a9261f180c0318232a61b179c0dd530b80f24c2600c80b8a60f056c0385305808613b41f253038bda0fb2980c04307c94bfe29d90fca5fb016420152fb811e18dc20952f982ae04b297bc6e109ba1ae297ac6e10d714bce1d283a725e3048c35882d0a5df179c96b43cd8bce0f32976c6e50d714bae632831f17954ba62478104a5cf0c6418b92e4a27b1a8c08692e7057a1f5c083879d110244f409652e78636))) (q (q (ReplayFast.packedGroup 6 0x16842cf8e371cbe02242ee8cbf0986386c0388e17093e39341e9911d1bfe1a8c370918a893f38dc0448cbf0d4a397c70d86f900e31a9472f85dd0e821d3c91a8e4d0dde1b846bf83c90b42167c2d18e3909fa38b42ea92ab1baa34cc100804b0482184443088670efa1e3424f932300e138e62d0859f0b4633e467084091991386e2618d7f0002000c01a802d1c2e34cc91a92ab1c9a38b435084fd264d32fe71b84bb1c9a397421b8e5f0d4a1d043a786ef09921b8465f4d7f8b42168c2f785ed1baa17547164d5181fa125a2b1c59f0ac615bc6654d378f02182a3c1c78307b1210e2cf85a3222d1fae02885f107e11a9635287eb1c363e5473047eb8d4a167c2d188431c8a35fc6a891171c7239842198e5925c21fac69b909181ee124a6bfcd7f1c7210dc7304d7f8b3e168c8b0841b1cc216f422592d71cb21fac69b48438d4a210c6a884431cc1210e352859f0b46445c71c84291cc120fe2de92d68fd744c427681551afd1a963d791310b421a923d7c7410b421d3c37790908d4b147c99b400f8d461e7c2f283c510f6043435d86b903ca058c35282bf057a15a429b836f028220fc42187dd0fd61ebc959800f240533de2d0859f0a3e33da893c059224d4b863a487410b3e16242c581b10e4d4aae2d085a31b25490e21883dea46b13ac25d51fb8b42167c2d1841d083600842e684c0a397167c2d1809f0c82108a8d9c59f0e2a163a52cc5a314b144c62d191311c8a45ae83e8490a2c3167c2d1841d0836004c2de83e89f2b3e542178e38a2631d4c3a084750d2244c48a88a4d08f229a28a8c47708fa293a898c5a314aa295e522848314ad434643a86b694b3295428d8a588e3f47ec38f50c98b42167c6d04f8d888e0f7a753c139036d0896186830f058a08942eb4dc79b8e3a9c7c6487d90fa16aa84dc835100141f63a987410d253e562cf85a3222e35442248e609f1b168464b4f059b820ee2755c769091244c443ec87d0d113a9e2d085a308fa31f26e3c5a1192937068d987f69b6f130c26384bb1a9936c608c84c09b5b21d44324d458b42167c084810f021a35346a286b1098112ee2d0859f023212ea6d3cd4d1a8a36861e9911c9b3306bc2c64d9380b20ffa6c4c71102f60d926c2c37106de284a6adc5e5110222240838807000a0f726a9c6330bc64d0a352c6a50dfa0afa69fc20704b1345603191ca979b0dfc8b04bc78eea1bda307d2430c1d2dc62ee92f6956317e44314a0f811210d46c24a058bee10021f6c3ed07c527ae370852893ab1adc324860a9123171411747b78c8210821f6c041007a010c1f085e707da132c3db4085810a0712445c397050121c61238f5c8c974b84325486f84fe0a041bd82769023022421b80a68fb316242c981710aa51ede2648f0e87db004c3db83ed1ce63abc78685bd0fb23c3c784886f1e0a16e44088f0690df1a8463684371e0e108420f852d08a2222c407882d09fa12823e8c0890c661f421f6c5bd0bb2004c08783ed0d4221bc7448e67112220a444088709123129c296842110223a02437c5d910dd222e2f6804d07e121be350886f11124bda437c10f10dd21c635092f690df1e7484d486385f608c23f6c79f2135128e383872687db3b347d880130fda043c2de8c6d086e110c7558ead0842107c2dc852d08a23a9c2f684fd09460fb23f6c0130fd9204621b8c6c8fdb1f6408785bd18da3e7c21b8f950842107c2dc852d08a23e3427e804d10c6128e99284a28fb3110c63647d1886e10423e7d2030ec249fc1da47c78c9232323dbc7b71e151eee418879f02591ede51b81551d0d1a7e3a2873d0e4d18c636d92aa8b7316f42dd845d0802006420f439984de05dc1af42178a7645aa0b3c76d0b5505662178d5282a707a491a404f8ff62242005c00b1b3634fc0278d991b26054c6ad8dc70bca1a8c26c81591b12377499f8da71b8218c4217871922561aec43a886e82b3371c26c86a30bca00fc6cc874b074a1d0c1a18159000604240888db102ce1aec444880707be085c0d681390e52306210bcd9906861d2c1d28743027a13a46db8729156215cc6114167874a0e8c38d8db7035a13a4554837117f905661a186a3057e041c44086bb0e3237020a9c12705c5022e3b383b8809f002c6cd81531b2e0f1469f8d151b260adc100836902b2059c6d886a702220b646ad8dc7006e179413c8dc11b12363431a8285011641f4027880910621edc44c84a50bd617c421d842f09f636846d68da708ba0ff20b3c15905b2356c6e386a30bca00dc1b483c51a7e345415b820104f237046c48d8d0c6a0a14045907d1b6e013c40487b707be17c421d842f1b4236b46d3812f88ba025c29d841c809f043415b83990f3e1f1c3ec800f025e04b413182bd02c207940a0804e811718d401b810d078a0adc1cc88811112222c85781070f3a201c007826504c60af4097812d07be059c0a081e5088a013e3c387a30321003e100808b009e003a0acc2d91021054e0a984d91b8d054e9888d93056e0ba469f83a70746054c6ad869f02b22f1c1928d93056e0ba401f83131b8e0b7435186b90356220409e810702120af20accd9302a6356c34f82b705d20c4c3a183a70ea20e8c6e382171b621bcc372815b02b22f345f88d1f05ba1db41b485b907460e9c5e683a916e234fc6d680f723d625e210bc6a3056e) (ReplayFast.packedGroup 6 0xdc444d4193832606f40ca52d18e8e1cfc393415d82820572966c5751bc244340ca52bf8802033c14952b3a422018c3358d0aa52b34345378d018a3a3402949ca3318560c9463b528786a20b82931cc3717b20c5c51f525982e64252929c245046e3cea921d037205e19e48164fbb864e28b274fc05f04613a367dd8e9f04763a327ddc24704723eea73cc243046e39e291ac03d00f13e4e7c28ecb08623e4a81dd03b1f0a10f476551ed992e329428e8a3e99eb47b45378cf50a46343290ec51d192d4846031822ea41f39e411d8e86a41728fc904ccab0a4e3292901c52712894476065911ca2671d9c0f79132a3db47b4534852114b947b6293852519dd47ae2938caaa3c737fc94951e18cd612428cbc73f0e9a1bda8c5c6c3028221728b0c69b03c119fe33f867d22c119fe7d6867f1f39462623180630801458633c8f9aa2af013499e5133a5664b441da46f18e7e1d3431086f0a2631ffc3bf83f2a257046c0f0511d812a0a4a86fc1d901f9435e0fe9102a1a31cfc3a686eea16f117c85e406f806201ba83dc059140901be037878b112941ae0b78362a0c3031c149503f909e21e43404f7d852219b2761c1f902093b067618f7d086e3b02761c449085e3b0a81dc43b08863b0281cc1c703a603f277ed06120d610c477e4f9583f206ca7c6c03709ca1a8c8914e6180b21002307c60f07b5397e0fc80fc9cbb04343c448638b7e16ec17d886300360b42397c2070e5d396696792529c9b19a495f45d18e8e4a1a166c5d1059939162f190d69aa710bc6a94ae983d62ba271cc76b23c138de0f991ea9c5b13646bf4e1b806a490a70bc3a1263937fe29392948a73030490e416982d214e26f7c1f3241537ae0fa91ec99f3052c67c45638af2158a6f4c36f23c537960f4920e9bc307ac9044963878a258a3e9c2030fa5070e18e86c3038521063b688409bbf03248994dd5838e074c0814db18bbe22526d6d2c5048a3a1a6ccc0870c6a09926bfc5e507b935ee29d84209adf1b6c9314c1b8be617d43ab41fb83f6306a6a8c5831aa1358e1348d88903f025404890b488b716ac40f845a9aa312a40b8854e9a6f1d343a386b322e534ce00d81492599345e12a807e9a1717ec2004cfd80ba078267cc223061d33b6242848918e9092612182491eb131ee63d8523146933866548ccd9922148c5214cc383f203140f04cbf865e0cec11642198bde0862659c5a301920782650c1e903e607bc4964a658dbe4aba531c6df265d296652c8445085e40fa52cd03b086640e2507ca630a3233f2495c6630bad223e3b6907a90e702742a1842090d71dbc37748678b3e4962411c1e924211ebe18c831714d51eb6214845319651ea672091cb1bbd1e2635182bc8e73156c52946bd89fa4b6a322c05700f1175608686a3216e4c5a2dbc26922ad16c626d84dd1c3d16a60d987270b19169e01c809521bd14d608792f88a67134435c452f835a162a280c24f20fd13fe3dc8788897735d46d08d62893f1ae46d6860c88271b8435b440b8efe4392102c5591a1506d6322860a80e31eb439c402d805a472c8cb402d80e2357c10286a50ea61d0434984571b8a36d42ed802d000216846d58d911a4618cc21b867925564b8c6d285ed09fa06d467d4205840a37121e5c4530fd508166e580711abe08146d586a50bb6167c319843707961e4c439864f22564b8c38a8d991bc10f2e21b80890b3e02a40bf858a840b1a940388d5f098613b410285db0b6216dc3198de91c1e19e44b186e11a6e2002102c0711abe13b426186a50bb6115c1028e351bd2383c1e5867908924d044b142058e9e1d040388d5f0dde13b426187530d261a9422b85550146077c0e785a3079210dc2058d53040a19dc33c80671aa237aa205c5db1c26102c6f286a10dc24b8c33c88691256215a102c4370112176c1028d530ffe202440186770cf2202c3c9886d1bde1f442098811015244ac29a80bf03ce1ea222cc17f0e2a163222bc4e90975081621883da836b21a4435877f0f020fcc28d860a80e3028c0e781d700e235ec6b781b5086a360c35287410e9e1bbc370845915ba1574669407180e2115c10284350f5d11662cf8ccc840b01c41028457086a48d435286e10b3e39542978ccb0b42167c28d8cc288af1a9472084590dc2115a22cc7410e9e1bba22bc5a1194e4a9c64c445590461162205c5a10b4617bc2f68dd10baa3832102c0710d4a1d043a786ef040a383c70f86e108aa374420585a10b3e33e4684851d14c9102e2f782010dc213542ee83c90a5e384c35e840b0d3a115a22ace1f0dc2345c2d085a30baa1154706445790ae223a22ac5a10b2a167c2d18c83194e328464c845708aa16a42d385330a62140427f885c840b1d3c3a086ef00e21a946e586e1093e081237cc03b049e184602b807c893f00d42ef859f0b6617bc2f6849f0c22137c2778f8d19da33c4402855b21a1184601a84bb098646247c6449f8b42168c6eb85d51c5d081622380350bbe0f142d0859f093e39042698f8d0ffe202c30886f907a64474702820510ae3334205c5a10b46102c6718ce10a3a296237cc59f09de39542978cec8d7b16842cf8db08c2316842cf85b50d3a283c6d88e54893f00d42ef859f09be3e344028875093e13bc6768cf10ab61af224fc4df0bbe16842cf811909821a7435c40718d4a)) (q (ReplayFast.packedGroup 6 0x326432f94130d2a11d49cf81ef0e8e09fc14090bd06d20e4c1bd85e9280a149c9ee93c90ff215444108c9d18e62e4c29c8c7e993303dc34a8c838c3e4e7a60ec66d276a246c64c93c500e6197c68580750e9a2f6c61c8b97159a329c641839f028207bc2cb876d0182148c64794130d2a11d463b92af0ae64aec94f85ab04fe09bc60e914ea8274f1403a868d0c3e34ce69992ae9933197c32e874d01ee1a5430f891b1232329c64c9172a81f0d8ca078364a8230dac5bb439986f60b041cc540f841609bc1639094a11b1d543a9811b21194ed639f92e7276950361c88280a2f31d543a993ef27ba45e292cc17724b147668ec87f0a7bf1dac1da514184de0d448a053dd81364fba9e5c14f255d4ed69da920aa78349443f853b5a76a4ec429393dca76b4f7c90493df276a4f049714205840a4f2aa05c52712215026105811f2129501e28792ae913f227c957512b84fa44ac1049094a80b1d9c1da512b8eaa1d1c3a9827d22564fba9e8cab917fe0dbc63153cba4d63442102d26b19b649ac10253b3823204f2179c14105e54a561b68aa4a08b4f2c6154ba7854a2e9a680d2951a024ecc5344d018a4e147c67d4baba08a34045d593d12767146c5304d01a08a4ed468093dea08b41145d593d10a36289c15289f89757149c28f8baaa08b4ed49ef851d2765410e822867920853c8e2188f22a8070a945d953fba7f6154aa00c64922d14ffe064846ca7fb1d943b38c5ea7f715442588592a7f3031403244b989721aca9dfc74704f20d8c9f752eb941a0c645164bf397e64baa9aac05f275519b639f866d271a04049aa874d25ce4abc9b785110a1e4ec48f184ad27f24dfc9df85c307f247ba9fcd3e300c6096a336c66d015a02cc9aa849108c64abc3a68511257605342e1937f27c54fde0fb81eb03e2270a9faccf9258119b69aa874d21be19b423193f38a224aba9e4c5930b1e139c2a9466da79219b29f8c5250a3e321a28bca371472145c52053ef8c7609da9ded3bd15714fb66b792aea7d7179c9bf53e983f202d407e53e78bf60ff286fc1c921bd4f96062814b00c94f7e9ef8a6ea7c7096c12f832d27552dae1528b6aa7c3319c55d836f18014f7e51782a513fd4f7650f82a513e14f6e1528b7aa7a329a451582a513f54d569aa938d27a24aba9ecca3d064a329a9e8c6950c3e197c32d865d0e9a4dbc9b885111a1600742eb84ab23c628f49cf8ca6a6ab197c346865d26aa1d349e880b3015a096c10393d7a5764abe95492aea7ab0e4c8b642cd99f20b3295dd36f25754e360e4938ca7a728ac0f28ab8a7a30404346865b04fe0a0412d825f065a0dec9d5801904ed4f16104827e8cdb19b49df93c4a7672eb41528c5aa7634ecc61a4baba7622eaa9d9d3b319494f3e3b3876b19554f361528a8ea79731d41528b8ca79318ec13f53c78a362e429e2c5fd04b54b360f592cca7872e5c1528caaa7830a945cb53bda77a2bba9dfc7550e8e1d4c39f8c1b26fe16f433653bd854a2a4260ec16302c230729ddc57d0ad2332a037c5e300dd4eae3aa87470ea61cfc9d553b98c72107a9dbc0c909214ed66868c61054a2ec29d9c2a517254ec667d82a518b14ebe049809103c14eb602e8400a75745941195241838e49025e6c2c1179a4ea60e8830ca74f18e484c53a5a4ae13d26ffcdff194d30b661a8c2d185534ce32e865f020239843a691731a66144493781c902054e8e010813ca73f149c9cf53a183a60d9a9c5c1c92715425e84b92caa73f197432f874d0a4a29949b88913191624449cec4ab22e54e6e19b83bea54f147c5d551e180aa0542835c59d10b5326673091e3254e4d8c64c48ed8cc247821bec37d059241aa467c8cf063e23b2938c209040e082c938539984160c429cbc74d19f2434c0a78d0b24ae144a8c4c5fb23114e5600e8400a727081c12b539189661aca91cc2c924714e3e186830b029608ba9c6c1d902094e2e0ec8102a71312ac287408183a202029c3c2c106c54e16103820b06154e0e2bd93819bd20dbc0b0926ca6ff17cc312492b8cce24aa9bec2c906c54dee0b78bcca6f30cb410e9374a6ef00fc09e5375858a0c2a9b9c4ab26e3143c285814d08014dbe1e983cf0a15495e10583d30d62175a198c33124ae4db610e888ca6d70cdc8814389866e0e241df5369858a0c329b3c03900f94d96104820720c14d8e255850aa6470fac22d4dad9b5a090c9624b6581aa078222ac0c10812115244fc5112646142a40ecb610a4e2d920b4c169103a14e20c7c89f031d4d865198477146930b623b8c2ca6bf11dc22d535d8dfa0d2a9adc527168d4d662938b96a6af149c5d05355a312398412d53539f3608ec79b4f3b848e08e479d53518a4e2e22094c12903251bc619d86f0a69f268c2938938a69b197c249534b974211ec5d2534989261a529a1c31304bd4d0616090d2a66f053c1885217870e485a8bbd1770b554cbe10e8258a64f0b04171512b82e644ac1b14bf3864a0c5c5f9532583f232ca991c149097d4c761968258a62f0b045e652f985824be45e653119f36091c74152f983a20c4297bc52713b143ce3b690f310814bce2938bc8a5db30e461a8527143d4b9e19b90d699d3147467452e38a4e30e2846c11f03c13b768468ee31db610bc76e43f58be20fd296dc42f113142860a7830e837b4284072419583d2) (ReplayFast.packedGroup 6 0x25de16b804492db149c4e2495384d602b413f494da7ee07bc0f489ca928325041b6837115552506611836b15e50e06134816f07020d920c7c6fd02c2063a391c269070609f20c7c18f0e4524fe5518317139d24ee134837b04f924be6f0910f2401241e93a858e920b1ebc5f8490394360c5c5e048eb82ea4fea473c8e706da0dc455748e795f20dac61448cda4060b92464c31717ed230e2b885aa917f1d543a9863b04ee4f7404c81e08caf1604392421b9de241344f3844b088e413a072d09701ca14e410d44559dbe036c74e421b8e7e4bcc22a405180a2086a22ac4550cae4a9c22a865711d6316c32f8c4d11ce1d6c072912b0ca21d340f688bf17fe2ae4625839d06de058437e859d23162eb419692510f4627e49648c42917f07b4626839b064a0a8c5488b7917460dc40b086fd0b3a226c3fc87f1038a05045b7832d24a1195e0728c5b11ce1154895865f0cde1d949fb890312ee195c1518a231386284c46688c908fe483232bc9bd117e230c4f689f50aea195c23f85aa9207149c47348eb98c60a8c5d9445591ce316c32f84550ca21d348b188eb1316250c4b489b712a626044d48ca1064a253448281610dfa1674060889b065a4f02475d16311ce316c32f84550ca21d349fb8527125a24bc4a4893b0aea030428d8521127e24f449c84771282116c1f5929e91d335dc13f48e798b6197c3378455136a4d84474939722c6239c4b68de091cf240c15188eb11ce195c5bd49039206241c32b8c02a2c70394895c37b0501425e072940c8e6315ec398508d8fc6489a816c64925953f0e84b920098b7115439f92f3176925de50082a3146125064a4892f127624e44a089330aca05a2482c75b131626a44db8977130207bc2ce86c306da216c3f8940481cb1154072865f120a4d223adc7670eb5313605f80bd17452eb65e482a316dd26d68b189b4973700e405c49f9988615f463149f78afa30aa4d9cfd5050a3f0a4a6c36d06e22532072c0e508aa1cfc97989b2922f245c4fb8c52929f07bc0f2894e93ef0a8c5d442b985722622460d02d0dc240c215cc9ad054a259a0dec37b06c9039639f92f30572197c5d680e5090a11fc5cd82a3187903965d682b90cbe06f43a3873f01ca02dc05785270a36148446083970e56161c4fb82a3144923060fa86510e9a230415180bd119628c45108a23144e15c462648c183ea19443a688c1140227cc4fa89f90ae202fc626d2bb07d6116a072c1bd0a4e2eb415c890508aa07d432f8765014630749f1806701ca1e5442792e7253a16aa072c1f501ca149c05f80bd13e92eb60de845526350ae639f92f308aa06f429382b8974b42340144a958eaa1d4c9aa9191046525b6242847f196923a655e82a3152906f622a873f25e644ac39f92f326c211544b688e925ce4e5c3af865f24c207c4328874d037a02dc05792850a3a2e941518c4d188e4c8c62d4ba58ebe19443a68ba517422eb4991c57126464aea0dec73f25e611544b692e7272e1d7c32f926103e224140518c1d24d64f8c03381bd250b4a14151934a837b06f42d55397976e0a8c634536188aa267298dc527126d4c4e09184bea613264c4c849058e7e2414979c3852735320e641827ca4070dec989498f8e8e1d341bd897985824ea41b143f580a20fd24b8c03900f1241622a8bb5120a197c30f85f30e9a480c6ff92af273e4dbc9b888e92739241622a89051769251e4a3931b064a0c7c4b84947931e251c18b8978920b187c22a899d273e480a22dc75f08b523a648282a311d14b9e3a3873f07261c9a8a7c3f900c945061518a1e9373260c4dc899a936726cc8a082af25cd26ce8a789b2a40717cc22a8bb50c3e24dc32f874d255e4dbc9b89203254f28ac15189faa407478c468939ca25744ac4a3516397620a8c630512b945e0a8c4ff4bb592da2ed4463d12b118d450662f82a3175d2ed65da920313652ed64c189b9854a25924b6c9b912da31941518bb492db25b48b149b9a28226e215cd2a7057224d4152892ea5cf0a9c5c252a7945a251415189fca2f324dc51f82a713e1453e4b482a5131545064b6898e9bff478c6ff8525191544ae15782a716f934ce28e8bac9933149c9534c83812a02e2011c017004602e262ecb930546266260ec0112611231e5ca82a3186d115622a87fb816a5032336c39104f506ce1c88133036517069b08a3c88ab19b49da84550cbe196c32e85c10ff6215630f86948b83197c32d865d0b821fee1969397255d170607b93c501f601d43a685c1118e20841969141279645e222ad3b50ff60c4c336807327561cfc86b82590c3e1a3422a807514822154463836907260dec46789bf02c2307451583191415307632f876527ee4d8494e85ab10961e940c880a3278a34ca4dfc9c3063226fa467ca130632280a463c281015a03d4077912a90ab233c18c88c68ff71cfc97387fa904303dc13f47fb8cda4ed422a8a410cbe1d1c4698a3d11a2271450f8a330eca4fdc9b085730b5621543fd83b506d20dac50a9259281d14e61c9828088ab1cfc9738c1d08aa0c7c19292f288ab30749da84550b824e7a22ac66d276a307464186950cbe326429c847501f611549cf475b8eb6318a22ac7470ca209fc14090bd07260dec2f493dd22f24f2409f85510a4e317455c8bff18962e14621859902c607941ce84548a73)))) (q (q (q (ReplayFast.packedGroup 6 0x516e2ce8597091a516c1eb548181ea32caa3fc097005151f604a8028913316642cd84cd0d4251f444c457f8e2e15faa3ed16f094151ee4148832a8f320e440754778122025c858440d8b3a1664319840c8a57055429553038b3a166c981440f8112103aa3ac4c307c9059602683ee811b42bc046826702ca1df2353c6a705794c263b983bea1e71da42d54c6b83ee43ca4c9d309132631cc23f8c6aa8e70e9c36887568d7f1afc3a682f9041a0a623dbc09f0f6d51c62828cb2a8df123c06390bf28d7018ca35546d8c3a185c2eb5083a10608caa35c603080151a636b8510a8cf17142de862aa4db05849369200a2c3458485f5461a17a518420f54658d5a1aa43ab54638da61d5c3568512a8c3032c85a545f940a17dc9d68063217d51762fc8230a8b7209c401545984a245d2a2bc133026e4602a2ac77521c1467e060919ea8a71b3436585d6a8a30cec12f50c783e65142408c811218e1f42a28d1bd01d5513e3bb90d6a89b03248aa4b078a0a018420149618d9e14424aac5e707d1245e4aa8b0712c20a8c59442b9922e0ae2a24cf491eb208fc7974afd8bfe1d5a4dcd4490c59231e46389b892af3f8c7f387171fd125564ab82af054a25524abcafd054e255a9f3cd15053219ac9f3544ba59e00a48c0805705310a6e103829a81d346f4074544984ae17e431253958b964e52805c5c7275913862708ff72016139478b407b80f6014c02c8470a3cf12048f3544788060174858544580b201ea0d9c1cb03a602d47ca81b3026e49baa21c5870e5951063a3873b0d2550fe98a827c9fd73fbc7f551df87261cb21d9c61d0c2e442a098c6190c3e442a095c76b23be0eca001c131000604aa543c5f70c5121f63b481eb10f929d653a8a87054a29e2a1ec36d14ed50ee58c8a7b06d62c82505c321062a282a9e8ca79165a0dbc58b4af786da2bda4a0c94127a1341e3b4875f18cd2ebe6838d0f0ad22bba4eccbaf13b150e66548c3506e22b227bec63b1ef94f2e0d693ca8eb71d943ad494f83da253a9c4c6d327114ff63b193fca86f1c049ea43898ee60e229b4c6d526d14de636a9378a4731c4491c4e2d806238b21bec70b06f9428636d90a0a423180c9085435807201f402c805527e550ce01b8d52a56717f4959543188c6342aa0bcca5193e15745654b0185560a945804ef39fce3f6c2248ece9dcf50ac66b4ee59dce3bcc21d844308523b92528d41728622944623543186460c9c5104edfa8623b7c21d84431db53b7e76f8449203550c68179021087a3b8aa17d0d507ad50b62149018a85733442938a4ea01f1b94373900e94a30c84528542981ee1a52a13c015003601f29e9c5f30bce18a278cd3d309b2136c78c504f81ee0a02779cef3085610f48274ef39dd61094779542596762ce42418b2ea6a74d4c7a95423a7da0cfaa10c09b06b2047c0be5361802e007403e4ffb80b2342a674cce919dd2e569b08ffb172a0a7461b4ffb85420aac5be4b9f853a2e7a675c05727e1159e2b3857319d5138e04e854702f9102e20587fe89c3138478c84df1e25138627184e11ff52ea614e82ab1751507e346810094d70c8c535541d818e03f29d4c5fd045933a66748a5d14c314545304ce98a4633a28d3cbc9063628aa8accbcb063628b25d7d3a9053a0aac5d746878ed2469c3434f3b9e7645629cfcb21167a0c944ed49d9a73e2c9a4e9c9e513b20a944e94af395e62e8aa0dc51916a940fe3b4903f0b553df62fe8f7c84833a3c7f282411f655066590888f1671502e23c8ce2a66b13e45d651bf95e646fa5bdcb7b18e92bce43f8af2a41f023c99a44cb8996135c83b4f2b89ba13542648f2a996332f465d847d19613cee79d920ea1b32c0c59282a516a13c7e86c8f1f1f4b131c7d24cdfa8160cfa470c51d19bd22f645e88e10a3a238aa0bc9dd168e0c945915415821e133c589541385ca2a8c16e540f85ca502e17d82e2a2bb00bc0aa915ca7f7178c2ef8faca7e317f41174f8f9f3a10bc7c753e3a7c613942679032a7c7408c268901ca7bb002458953d39ff6137478953cb807e13a49d951599cf6456479751579e9e455c7a653c982aa3c5a9e0c6a10d754ed615089eea753317c1508b84a73f2d741528b04a73b1d34928539782460b8a9b0caff16420a9459d5355965e2cec23c8b30a6973254991c519147926fe1b589be97e32fc46395313921224442418914a5931da443e52a7967a2ce428d8b34a50b30ac1908a32a4f70cfc1699336a4c3198c87e93fea4a34f5c91bc91928162342913c4771901480e59e8b390a4e276a8c8cb3d1666148459c4ba584162e928c5c03709ca448a8b1c6b12625443e86992ae984710a421d8ff2929b25346115097864a2932826cc3718563bc62418c349bff27146e0c3171535316e3b58dc1238131362ae8cb897ef2fdc65549bf82c2054a49fc9bf127d308e9fb93d2937f0c944df4bf786320c945064a0fa4f632aa28bc51727e2283c6474bf1a10a3292482cac9104630223d7c7af120a0c945054bc183de07a44e24bbf977e0c5c50c4bada3c637fc51e4ba38ed60ee25bdc47d18d52dbe18c832514112bce3b586869237246c29389129557478c6394aa3822e04f24fcc1e5246d2316192831911891a0e3b5868313eb21fc8df49e7a7661aca4dac733069d08961969385044926a60e481d901fd) (ReplayFast.packedGroup 6 0x1b3c287453782c614da755c2ad1d554c1e3b8918e93ab1b6c99b489184da43a2430c04b047a4c1a35bc4210d6e224242cc2831b3120aea42915e8a8318f42a08420901b1874a2946b78f6e468420e43f3a17a09fa1e3c5c70b7e18920dac23122b6016c85a400d89fa17b41e386e109921a84415800d00120fcc407877f101a21d44308859036a1ada2dcc5b908ba205c0088013265a1002415c6a10bda178427e86e1094a20ac414878111022752a52c45d08011eee3dd84a6a1e714ec25f508d843a0a6243ec48310f91e8e2be883d0f46423413e483d82c20dbc0c8453783d61574879883d0a6d475e009803923ad085608382010d46043442b877d042a1e2290fc5a1243d528e2e385bf0c554b969008161125e1fa423a87ab0206028c5745151891e42f287bc6ab05a12cae1578481237d1b1e1bd827a8d8b1f8c2ba86fd02c248041b7885b259643dc57486c50d8e2caa6b1c4f91af613d2537c6a1021e4b921a9c35305a106fe1bd8d6281db2fcc53740e781ce06fc0764a5594ae29a4526847914a9295e8a88a56a9430adc68f82391b190d8e0e88362a5031d840b1856902a5479e05f91e6a3830dac8e081612501527e3bb833d070a0efa399c7330699526e1c2949b14be1ddca4ec339077d526e36f8baca9331de41df537d8e164df2984c38d2611525e0fe8d04a05b1d748164eeb8ef2435a220c441087e3baa353c1110d4d3ece14e8fb2a92b186c31085d6973f1d141b14b0196022c8c5bf82a118892c065808b9f1689524e2e585c30c493bee21d8efaa92310f42248f9c9f770c8c7dd548f94de0c8463246278b8a16f4313548d8b96170c313548b8b76100a95cc5c525710a6e104829aa91335bc90890a0a90f188c3ba83350ded5216368830ca9070b0c184519b8bce466aa3fd1730d2551ee22e907a9df70f5477b843d08723beaa2dc1ef03e6250a7d9c315041e3eca9d1cad3198215d465d52458b4603dc24b4895a48a2252848c5a321214af624190f2a463043c26884a78d42129a8fec041017105d60ba8124a3e31de4349516fa422034ca3547b3817a1eca8b3c6cf0a15426e0d9915488cf17dc1fe417982f2119a72dc03928fd38665e98319185d38268699163219535e60fe83bc9a771c242eb84150aa1346e0bd871106c51ba62fb92fc809f013c3744c7f90d21e6a413c66707ee11c23e3c4b30a1d1bb625484f28d6b32443e38c6c891713746be446782ea00a2207c4d51af103862ce859701c231fa1e9c4b30da64dc2070cc9d01c237242ca859708ea103c1e98827095212cc4888c8b1256119c28183f70e12175c20a90b103ba03243ab8999091632942438c72891716542cb88a70eea32a435a8ca688cf24ac2358471082a0764a3485d6881f166c2cb8c95193a11d472d840f0e9a1d1c23392bd0a1d103e23a8e5b07ee0f3c64e80e10b2e103c4888708881f327423a909b03b242c420b81491cb60fe41e7840f01c237243768e4f0916128441688051a36103c6e485971c3224442f283dd005600a2376c4751cb6426c284859503b61d5c64e81d92162105c0a483f907ee0f3c86580e11b92165c8b38029147a2f5c6398d1b1a76189465291290dda1ddc7788ca9062e382269dc7750ee2329c65486b5191604ec27a4d1b8b2e31cc51e83e30376431496b8d5113522b244cc80a51a76055468d51678b2e244284dc4751cb60fdc1e78c9d01c2165c28787450da6426c85884151222175a84dc1d308d2154a72dc50d0a1607643a684709ca347f41da4e4ba4620ed2704c6491c1132762cc85971939122e261848a9c7b074c2a94e3382f647c2708d3cb1c651c26384870d0bad37c632f90b09b1f03242384d8180860fa26a7c5e51c79209e2cd85971929209604e84208c17004c9d144cd8bea1b4c2eb448b9c9e0f8c2668e18881f37246e1840f0cee16742cd8597104a36043058d4f087e1b8426a848b104e14a26c0c59b0b2e384437084c91b0214a2305c8250c1520d602080970171182e0708dc90c16137426491671ae5182e6e486e11b8619dc2ee89eb107220d443288830c1616cc35c4d4f9c9613246c74825904a370c6e4840f1b3a370c221843f01c237c46a784e707c537c607090c4881f17742074837837613ca413c827106d363e4448e4a9b0351ec2504d7989ba35e2444c4a1105620d44f5448d905e2222070c0e10bce11d434a848d1b8619dc2cb8ca49aab006c09e4d319ca24f2c6c049eb8b36165c4f548258b2e31ca246c0e10bce36fa070c0e11b39103e21d859b0b2e136437083d7213614a210bc59d0b32103a070cdc9042e34c40708d21100220943ff880b0b7a17642ce8597006238f46e1843b081a123406e8d411b664bfc6d44d318bb2348401888951c7a44b46aa40e1900a21140708d391a6210ec26f857e81c3136440288450bb2370c21d857f28b603846f843ef900a20e429542179b92370c21d85bf0bb216742cd8e5b008e016426c83d70ffe20143bf880b105221141f7840d094215fc7138e211c56085c6c74e5b9cb6499c6c7421789d2085a6c7cdc3087616742cb8d5d219e2004412848b0cfa363a2bfc5990b2e15fa6aac4391aa938f62668e3c9cb7136472d4d55887a10946aa4e5b81ae1764a2d843b1b8538f61ee916f094135562de8e5b1aaa38f497f8e50894316642cd86a10941)) (q (ReplayFast.packedGroup 6 0x239414d84890902248a45acdeb236a11f623e88b4a9b315d48da54d786461824782429b81a619ac14d402380464f12a6ac4830ae646d2399c20904f90bde39982f6922f05ec48b538183ca15d40ab9380a77752f4830509b91a6426a974c66b277132d66698cb508fa33926adc5f904a641fa35cc6a31ab61ae282dc337070d416606492e8a08706b404b91e89fe732a49dd8ac89f87234c385870f28d92c8e26c84c920b1131626a84d3098a416a48bc20b04121c441b348a19142245a4d6ced31fe6112480049a5935a410c7e1895c89672c8c4d284b2a9a732841d84f058ed63c12828c775231d411e4c791e4a083181c37a503d8da20c3a77ec707070645b277ad2e70d2d3bb677e8ef520a210dc7764a5994b2410481e842d208d534697394a6a99f4b9c34954cd8cbe1a4aa43c1f9016a50729aec74d08e54236063908ca2f7098415a935ca28f0dec16082daa067087498e4d0b8ef2451a595c3250329246e1b7917a92270aac447490f8ca62caa469c8d3121e521c48948d39a16246c4694f259e4a13642639032a98f124424d94af819211caa54c28104fe0ddc13b46898ed60a943445499824e0b6aa43c51d11a551f636886f2a893075c3ab53e18da20c2a9b7c4532972204c3e84c7f8fa610bc8578c7ea6bf4b9c8dd53498eee0efa1b1c2c106160c243a28362a5cb1b44a4352b38bca4cf2943c7450e761bca93fc385293101462f88050a4f71d143935253a4a651220d7c1af09e9475e1b792e4a357028c41e51a9a0de414c8cec42f20c945be3bb935e984f0dbc613512b8ef24bca840c38d05013fee052883c9f2709844974f3f84d209ea760c36f259537563688bc69a171b3c9b74c5f81a6420260fc2c129092d1619983be87870ccc368830d03920f0a577c5bb0b8e185ca3f46878906192434349ab870a0caca4c47cf9df24972301d28705c9153e7608f928113314415489aa80fb01f40448b45183e022403e8aef22de3feca3590b100fe3fec3e786030d2e1cec8d1826d251a01649b38dd50842153c2548bac983f022403e8aef22de3be4a6387cf029e01fca379155245e241a5a2d46f00fd2bbe03e808924ba45fc83d934892d749fc0ca47cf9a2a49746c9460380fe1dd4a3790e0879f0cbc9a0407d80fa022483d91a124ba46742fb92fd0c5a0cbc86982c328fa0a041c283690a7250349a082610c061f3c1558c3518762acc1e78bf88f9f1f3c5658cad147e302c61b920124fe46a23e7c94d14d2317c6878c1f15de0c843e7460396762ce458c8a7b167e0f3e61380df8cfa24ba03ec059011201fc06383cf1df201f419780df240501f6044807f018e4f9c02c83cf1df2053ca3591a100fa00f413685e9295112ce9f08b44879f4974685829881bf037c02c93670a71037e06f8d151df2053ca63946b00fe01649b3807d007a509c94680892566180c8b783cf12d634540a794c70a1e51ac8d08603040e0ea495583cf01f60784a06826904da05f425985e90bad25ae081850f040e071c07d81f921621adc48384b30bd234ea483c9070b25037e04483a92556016492e8d0b0532074c0e580c7235600e401e896b1896125406f4089811201fa06fd35301be10f44c84791a8ca12fa2d7cb2105462bfa044d21100b2035ca57912b00fa4d9c015803d24f607f48eb84510192040c22e920312d6312c4c680890862029c3c887931e7e202c4048e1b0b5e10428ebd27b00b201f49b384010b8a0a041bb91d6a4f752bc93d54cb85820c42a64c48f0d29531e2ff86db25f949ee901805926ce44aca57921124a64abc19f86db24f60a02895d4af00b2519c9b3912b00f95316390858e9c7711242188e3aa98715d40f59168a97f17fc36792fc86af18fc1ab8276a95f530ca5f80fb1a0a2e52929d253295d3aee02c92a092d725ac75d54c380b252fca18848f0eea41ec34954bfa97e525c5ca54bf8eea1a5c7fdc65f1ff544ae89591d6a93b0b4416d535f870a5272060c0c10cb24d7a5b2d3af16c92e1e5c383c0a7c319bc59182af12b51b1e13486c69f870aac4c446f78ede1bda613c75f0aea3f0a57bc2d905012ab69f08af7155a0dc46134af786d62bdaa5ad25d277252fa4d2c2ab05522692591c985296a2c8aa60c1cb0e7e42d2812c42f204952fe85e8294a977148c67d53fb895a3e160a4932c96a34fec7c285db1f0526b64d694bb16a152f692e90bca9770aa46295043855a0abc5924a89950a2a2429389ba9fdf3fbc8215023895a13d280ed35b13b9128e3b984a29e4b407426490229e433c9426a8f20a97310f401a83daa8fb082402c83cf007251f210cc2850c6a086400382649e7f312c26c8f3f04763eba5d4c53b0b1d2e065d48b810542314a4b3c967053e0a744c4496797020aa44b352a38a7613d279ad2a30b253cce475858e857700d406f82ba98973ccc11d8f82931b3e4411d8f3488f711ec625478f8bca1e3a448c5cd112125ae11d8ec8914322844c6896aa96f240415688b2a96b0ab46224b8783960a624c6c29f053a26324b5c96b05522e1aa59c2c321a50e1e1c39152a9630324061841e8c1f177c2f7860ea9530f3c103860329523be2a57cf3104763dc2a56c52713b9182e057860aa9571984072549b8502025413e4a25a9362892a54d3690bad529e063829887db0fb41f253378192197c24790b0a65b) (ReplayFast.packedGroup 6 0x158c8ca8e1c8acf1d0401285630ace2bac71f842d1c392bae22284331c1d109e213843f086638c2213ce3f084e391a2b3c5bd0b9e17348ca910a8ac7158c6ab84351c7d158e22584331a9500962de859f0b46445c20e80250ac638742258d468ac711142238d568abf167c2b18ae115b2157c57545638b3e158c2b38cbaa3cf15c444751ad8ee21a5a8c0c74d0e7e1bca8bbd295156536166c289c106da270a8b9c57118d53bd63b88ef4a1370e4484d513385460aa45825101a42235ba51acc7d0a3a28d2854c10f099e129282cc44b1ff13fee2428571236933f636786f295fb1924579494183ce15f47fd49298952143248cd2fb101642a242ec3930e65008e42e802291e7018467e48d7814a44023d3c17b0e220dec9c347a18ae24af22a5c0d100510dfe1bf869e825b02dc0578a94810312a493a858101010026908846f28d500060008009025901962e585f90bee019401443438c3a3f0c384817c82bb065c08a8093024e028c30f861902ba4904347868d068609443d3803f248211d40e39059032e045404981d303a2057c09380a325860b64399827d0f4225340148261217a1a1c1388065121e4f540be83fd0a06152c2aa88f311ae30ea479c9411251235e3af90e715651e9e0e9834304a20c4c01f80a3024e024c08a819702ba4904346868f08ea071c82c86230c32187c0e8815f07561e9c4a682d90e6609f43d08029217a1a1c1388065121e4f540be85030a96155446b876111e631ac873929491e70eac4a0889b0ff21eac48248d799521db48738ace8f4f0ff448c93f900511e8604981d503a60744399827d0052175c3438065243e0ff2343c70906ba05f21a1c03f0146049c0498115032e0574920868d0d1e071c82c86230c3e4e4c014825728d6088c1a146158e0a1c9a1a1c115032e4ddc01f809303ae07540e892af27ae143426684a906860dec0be434384fa0b7413890f682bb188c0e8815f00ce095449f82531fae3bac18488fb11b20d0c399836903d2062c3d387a50f421fcca0288f302ba235a309c5710d0d06e61cb81b88b5b18542d6861295df00bc98c45fb8bf62bf2469c8d315dd44a6469925e901b234c406489191a62242889c8d32929396e4698e5a9a77234c69d470991a61c22266c8d30999442e469947e82f3234c0bc50f591a6512a876c8d3222543a646992248367234c0d9413191a604c21d9c8d30765431e4699452a163234ca2b509f91a647ca84ec8d328d92e964698ba4844b234c112509591a649620b6c8d302d9404646993f49faf234ca04492b91a624aa69bc8d31a6d39664698e589fa7234c9374e4d91a639327e5c8d325813efe46990ec8cd3234c3344fb591a647ba77dc8d322e536be46990f49a0f234c874472f91a61cba60fc8d322512d16469910a9647234c84e4a9591a6427a49fc8d3212900a646980288baf234c2eb42f78fea1fc43ee87e305ed24a66318ab924da2ffa493c6ad0a7a1302492c29104fd248e1058207065e4f82490c3c5297200d48d649199232244428d890c922f51c4502490f83aa512245ac5bf116923fe26a8b228d13195434448f98bc64dba15dc43d057523de1b8928091eb11d477d43d38b8e0f4a32bc7050cad23c604a93be859b174c16648af8d9622ba477c32f183d23963bb8b4486a7047c1a948dd8ef2438246dc1f728b523160a3948291771db468340e181c236ba45cc8d3050602ec8c0400f8b32003a0c7c36f031d22de0f59176916b171c9d248b3a4c2363a458c3ab127d1cc60f28730859b1b5416648af8b8e4dca2b3c5790acd132e26e84ca8bfb17f454a48ad862e44ca455cf2f1e9208f473d485d87221cca3c3c0c9216111f63038f04868f0cec16e4343918a0d0c47943458b86172c3144343862e0c6446b42f1890a0bae93c85aa85370cf49a440bb91ca081c10490610176239414d948d092d02ee472834701764d9423e88f108fe523445c40bb868e431c47283430416081c1049365259e446414988ad0e9a194439f8747117202ec0e981cb24e20d9c9b58769116607dc45888af0b2e2174178839311760bac1c888aa85d71bf40fb839f0b2e05846f08575109231ac3f1878705d60d32178c39f0416081c10490111fa60bc47df43438686431c472820704124b3c149873f03960d1494788dc868b23941a188fb259e0824103829303964a2a1a1c34703ea035c2cb88e50536081c10488db11ea0abc1a188b5116e4b3c149874d0ca202ec938834511dd0d0e47288db11ea0abc10582091fae0d0c7e548f5a91a245246dc8e5068e236c105820704124b3c88c82930e8e4e8447c48f18536081c10491191249236e0fa829b04160abc42e91b5116e23d448b89210aba156c46d937b124d22de8f3890f0896242242ec20906d209f21a3c8e50536248c86388e3291a24a4329859d0416081c1049365259e0a4c45b847d0e9a1cfc3a380bb03a6072c938836711e223dc1a2936b11fd0d161cf820b040e0824157876b03e63f5c7e58fb505e30d141a382ef05e22172a46c20704124462863c8e5040e082488c88e505364d94863948d08fa22e423f8924a91b239410482070526072c11a9353291a34144729365296e22e448082a91ea552de47293651ea60aaca5b50c791ca4d9449488b7055a11f47a94deb817e431a23ec8e5053637ac23e88b69bd7))) (q (q (ReplayFast.packedGroup 6 0x35143c14085810e02a40428201030a0602100c1d70bca00dc27283dd100a21d435d85b51c8906060128dbb0b3e1c5438c8c870722163a042c20103ae179401b84e507ba201443a88090f3e1ffc083837303be1654351878f021a1e2443d82ef057e1aec0f2839f042606049008921010a1fa20c2c1d70bca00dc27283dd0ffe20a4350941517aa42a2054c08703ae179401b84e507ba201443a88090f3e1ffc08385a301ba31f483d81df041e003c47c84051ab60b9c72e8c4d2396029e6ec8dda810f075c2f2803709ca0f74401886d10121e4c3ff81070efe42bc2d180dd18fa41ec3038373024e077c1ea80251b7616842ca859f0c6a021c89f879b1b3239141ce86fd0ce619ec05480a7050602f438a817f030a060475584810f5a163466e925b001e13d472e87eb2192373a211c1d703be10f421d88431aad0dce1b981d70ffa10260ef81d7087637121b9c3731b9510166e991cb1b990dce1b988010f02101400781d70bca1ffc1e280dd15ae371464d840904a6361c10085f08813075c56b918b0dbe1684953437390021e04202800f03ae17940ef86a506e63642202c1d70bca03748938059080a17ac85586a4801f34640eb84e50bca201443a88090f3e1ffc0838037041e38a48648df70d461e3c0078cf72315083e0eb84e5006e049c1ea80251b76167c24e90cd278213d422c41df83ae0f5406e87410b421d3c2cf85a31722102427e85df192616c43a481df1c021b7c3798255251a509c26085c70d3a17342df86292316108c337855e83bf075c1ea80251b7616c43a48457103603743a981df0b4234f46c184bb006a1a8c89186df0a361b946b38d1704aa356c5eb92a71ac2083c14c8b928b63206c0eb8d4d006a16c46ba89970a2a4c8a4cbc1d70e821d3c72a8e010dbe1bcc89186a31be916c60eb83d50b62049c27a899699272e4420484fd1c8610240eb80251b76115c8648e491bf635c4351878f17ab147c8c545df81ba1d4c3a08c930bbe1a4c92245df804a36ec64a84571abe1d043a786ef03ae1a942ef8bd5081132565c8840909fa36d2649cb91081213f40128dbb18fa357c01684571a9931f60eb86a51b961b847074bd5a29a348a5c8cda52556037240dd09101b910262d08c950b424abc3a0874f08121bca3d6c05704a64732204c32f0f5a102406e87410b421d3c3778d5b1c0a00943a981df0b421db40fb85ab10920a6440d921b17211eb62d085a318f91a461b88c6a881310242d08c6e881316842cf84091925075e5ea8d9301ba4aac3a085a10e9e4bbc35286ef0d2239247128e4703ae390c37085dd09fa003466441d797aa00946dd859f08ae139c97085890b160e540eb469197aa037497787410e9e1bbc3a98d930d221a942d187ad0cee39943708cb524fa502a3d6cbd501ba4bbc3a0874f0dde1d4c6c986910d4a4aac2d18ce50dc238bc73287ad1c8247ec6e384fd1ca9364e06e85a325de45aa68bc5a1065e4aba5eac0dd0e8216843a7859f0b46364c70692af0de61bbc12a8d17284e0cbc6ad8dd11c622f5451c8a0713b613f41078e131c3e27c2718c7410e9e168495786ef01ba1bcc1978d5b1ba20954a138d170b46364c706859f192a2f5c59c84fd041e384c5c98e1f898245fc70ec5c70b7e18a25eac32f0ea6077c2d0851d166a2f5410782991721215e5eb820f172517c62f8885681bb1d3c06e83130e821bcc7004e0f95ae462a691d4151c864324724878f1bf5037606e8d229c17003c67b4dfd82aa1e3a25dc5a10b3e12ea6fac0251b76115c16a8dfc9ad300946dd8db508ae357a643ce0b219237d23a4c0251b7616c43a48e1f1b06131c22b8e548e9316c40128dbb09b213246b484571c2503763a0874f0b5203743778e008b5316840e7d34b0a2a148c51c40dd8b52077c0e78e01190e028c06e80fd0e92266419d8a3d00d22ce23a4c0250b421d2406d888f1c0b0ce46cfcc310a3a287a3a4c5a10e91037605181df0b42073c23a80dc990f321c6a191951b3d321e70086df0062372c56b9122932f168407fcc8b190e147451b40dd81fe03744cc8749932e147449b45a98e8216843a786f3255d075e0128dbb0e921d040e781d70b3e16a2700c5a1255d37668648dd89a9700948d98dba9a8f015c558c25115612bbe8648e048f171e2c57744058b42168c2fb8404999f36847144cc18bf218a265ccca90ace290a541c55b15051e0e01b8782996f13f4872440b9b0e37146d28d9f1a8636d44b184fd08152b5e35086a315ae36d264dc6330c6a36ac8e58d8a989b16842cf8df91b4238d2575c5a10b3e38046d08e5295af43246ca4729a2ee2b3a2b3c51d1935157e70f8e652866390220dcdf91bf6114c6fb4025804a0e4c1c8855e804b00942aa81cf03ae106c753855e88371d243a08728804b106c2b3802495a70c5c5f04561a32a1bba2abcb490ab62d02012c0250b3e155c6658cd50ac232ea39cd11b1492148c65b45678aaa1d243a083950e51155e2b3856d0aae333a2b3ccc10ab632e22b1c7391495157e012859f084e3354665856915b1109e2138adf0ab62b5a213c55d0aea333a20dc0250b3e157c20d856f1899106e56b855715a50096213859f0b46009420d44278ac6168c24884268ac71d4c3a086931a8e168c2cf85670836158c8ca8aeb1c7d351e2d1859f0ace106c219842d20fa) (ReplayFast.packedGroup 6 0xf6268cc3f109e9345e148825699ef0b4c16c812499cb002c15d4cdd8db611625f5c5f728d106161d2817f030a2faa667c75103b61442664c6430999330e09a8028996b1d1465a4cb7815643b265ac6430db1326e85092ae992b1dc43494ad780322b5a649d0d31a29321e1f884bc83bb1dc4a6741cd839a077407e4c7d9e76480a62cc50908d204325d7c025175d314e0078402989f3134202817c989b03e4078810c9847016c11848038032200a60fc30f05a60c4237bc6d1065e1bda60dc28301760ea40bf82990db218041184bf38cc20a0c05d83a90eea431c0bf4b15862e2c524c4cd631759207640e89e892eb0804118496f83fe0cfc180810c926724cc18b896e927b262449e831712e92fae38585d6900700444014bc9a43e1b5c2eb4a25944a313c28e8c5088ff11fc61e40a7814e148c28c8c5893bf2f244ef8c608a0f141c0864bd587e213ca5c8c4f909ea163c25492ae95df1c249c845fb8bf62bba5b2cf231e512d367598eb9085e3ad2577c31f178929766298a5d062e2faa26bc4db09ba135c82f46d98db21b542eb4aed82f21542575c63d02fd2b5e0108150944f367c61a49e1986e2f6465588ad147d277e18f8a2a932f1ccc5a288428a1301842844969813203523aac7430eaa1a4a4b2d1970d5d24867e78fcd084a3f4247cd0391f2923ce85e8ee4914f210c3a286f690f71dc4968869290b30c5c5f14857841a0adc0868b2307b1210e3b787269037147c61c4809846243a4591810c9007006c87a47fd839606da3f5c1a7033a04323d4c527067630e23cfc2bf05c51e6e920937c8f270ea414885f90c4a1e4686381d68ee71dcc5c3478f89862eb23c4d31b13391e0e2dd82328eaf07f40814753865a4c3a3a7cb7d13e20c945cb4749840208ca08bc11700511d06a278eeb0c591c7639e874d0d2d03b65f992eb01d91c6e38e871b20e91cbe4b4829d13150d5613f835505011c3654a850c8d7b082c7eb893f0236043235dd4790a511aae41c85288d4f1b3c9b846a585560a845c54237846e3cda1a1c96513060a744ac401d8036007400c861706851a761ae82768cf718aca3382ef074a09da339c3a51f8605fa317c2d3050105de0bb817300511426284923c8bf70c5c1928be48be31a548ca92ef020117ae7778c23200210947fc45df891e430a2dac147024916ce3ba8623231d16c606680c3093101ee6c7807a8b53133495d45a3882a1c3471e847284eb09d40bb92048b43017c02d810c8b3f074c88a908f0cc611c22cac5dd214516362f291928abf065c086453587520e9c42b82b68a5f2f5c18f8a3c8a2b026c08644cf8c4612ee19d86f488b30cb4808445785224fba229c45302b6055478144539cfa055c739400f801e23ca213c00f0bf5108e0078b648837003c3c84411801e43da205c00f28c510260079160880b003c9d743f1801e51921ecc00f21050f2e007947286e7003c66142ef801e306a15fc00f0d550af60078fbe8577003c9524249801e4862109c00f2289083e00788a68403003c8b241e1801e1cba0efc00f2249075e0078c1e830b003c8754181801e42ea0bfc00f0ead043600781e081bb0c4c1248dad1cf502a60f4836b1c9645f2053ca2b0a2a289a043c087014e2d3c28e8b4c814f148ca0d408793be278428a89e2810b431c379402d801e23cc200402595da109a007c5a3004a36ec06e81d707aa077c0078085014600d4016907b1b8a357c6d2845711f216a48968dab08161ffc8e587ad215e21646c54085801e075c04280871b6e34f2043c087001e357a043c0251b76167c261852e810b350c0eb80850bc63712042c1d7010a1a94007840907ae201443a8d691b961a8497a40858b46037483d88430072003c0ef81d70ea602146ad87ad05ce10246d28dab1abe35a41eb84530ffe041c40586a7241e36546c58117012a43d2042c5a301ba41ec6c38da51086077c0eb84091b560f5c86d83ca801f075c00784cf006e021421183d90ffe42bc42191cb093a168c06e8c7d20f60f546c5840b1b8a350c6cc82830f5902160eb81df010a10ec2128e3e810b075c00784cf0b46037463e907b006e0f643ff88090efe20a43cf80851c4614d465b86bd1c0e374c6a38df8810b168c06e8c7d20f636940eb800f099e00dc1ec87ff1052202c3bf81df09fa114c05390a8801f04340eb803703be02a489687ff001e02147208e55010e2bba086c1d7006e077c054912d10121e4c007840710861ea46ac82bb1be502a60078e64810f04340ef800f0b46037463e907b1c5e114c3bf810710160f2c0538dd7010e0af2053c5b50b6602a2043c2e71ab502160ef81d708763992007c1df03ae061400784250846021c626400f801e02140438d94810b0ad4575400f83ae179401b84e507ba1ffc40585a301ba31f483d85a10b3e02140c2800f010e029c4218da6814f077c23a85a10b3e3134907841b08a6333a043c1d70bca00dc27283dd100a21d43ff810710121a8c3c7810d0f12462c1cf8e0a801f02140eb85e5006e13941ee880510ea20243cf87ff020e009400786a30f1e043443d82bf0d760794317400f830a075c2f2803709ca0f7440288750ffe202c3bf85a301ba31f483d81df014e472c6268633010e1aec2d9800f08a602a6208800707e1021e0c2808503ae13940128dbb0e32321c6a5817f0362)) (q (ReplayFast.packedGroup 6 0x21542f88619120e17242eb933704e2009461685c10a4e361c4738a589ac34abc666ca950a1d31fe5118280804b4abc5d68c7b0aaa0094254854c98f74bb4607cc6b0e520dc45bfc36b181d28d605980ad152a31349fc850d02423ed2511ca23018228a44938b7f232a02d416c8a3496ff02cc05694c9256e096c1038a6ba8d64f5a514c2552851288e0608a6b04aa0404247847521be40e4128917f0c3e1864311827f278a0da41898337281a0dec95490bd175a4e242eb863f0e42009463592e31452288c6b089ee94d729ac080848f21be249c0608abfa56e35a412d4a6b924e1a54a649441018209fc85e8337281a0b6423a836906264abc5d68a4706aa1c840128c6b25c6287a523cdf9298a13e251acb9123c5249e19d80c18182249c486c7331219232e39988ca93a303dc77a492787260302143c771050d2436944833f11fb0e4c0ee88cb876645b2457c8af1cde10bc73848af889210c475447399a8a3d5a2b5c56b1c8d140615d8fb486ab03dc96b827f06aa16ec2de809b0a0245fc13b45cf853a17aa2b3c92709f1030606083eba5860cfa060d2c307d61ccc1c883690182170c00b881726c2174c2e7820708ea0c4c16c837b11be3ceca50868d03be1c4c2b384f9199a197463588cb0a4623f22b3c5930a7a13d21f5d2c30eea234c1f581b301820f4c30e86eb0d1a22bc39c8555253a009432e8709199a159c487924e915f030434686eb0c3a1dd446983eb0366123c1d491b722fe387c6ab81df217a51745358709002200742c78817189a086a39cc0c107a60fac0d9868d0eea1bac469861d030a1ce4a4d827d050209dc05191950c7e002c0ef47398d1a1bac30e877511a6123c23a831306d20b646358739014603e407891950016077c384858f09f222bc468c2bb083522be9b88f1f14491ce6375861d0eea234c0e6827f03be42f41ab863f0e12004c00c909d0b1e205c5028e551a32086c39c46b186d6274232ec5710aea2b0222dc5710ae62afa0d9d3e9072206ca1f5c0c10eea0f4c30e86170dd61a340c280c101ee4a343468d5b22fe5034247907b062621bc13f863f03be076c4b08e4b1c090f4e3ba8287a1a21a4a060ce4901824d849ca938d12c2234428e890c81834b0c1e98e491cca030484d8695020230b49fb80ad2772187477d86610cb61d1c32886eb24824e347028e53115e143c483872107d633343588c7b004a116c4788b7f1faa0a1c80143d3a51a384c724907b1cca196c7298e05018339d408080b524824e3472483131cca1d1c33090d1018208249ca81bd12c2392a060c61d020202b49dc86610cba196c3a685f1016602d4920938d0eda07dc337909d146a16a49b888af07a6241c1f586b1276600944788c7b0182291c597829d1719030623b80c120ca415c7ea906f18fe414a73ace4906264a349b0909b1c264bbc30e907b1ab645fc732865b1df628d4729c61d0b522584059938a946b28d49dc8e4b14d60dec91c84771ca6163c8d44e658eea1a5a72ad37112c2076c1f84e4b946a392c535ca6b1465392e23b8e531c962cd2729d29d0ae2159a725c3ab18d6223c394829d2821384e3ba8e129c931dd42ef4e47a53a148c9d14e45826205fa721c21d22fd0ff6a3585f721420ff2720c2b51bd138fe3d690a10dd138f61628efa9c6b03ec079810c97932f240bf4e318766077a717c77511a538a67a48e7d04723cc2395c7710e55389633093a89c47027420e42379ed608dc7a94d459a8a3a1270fc68d28de355c2884e13a1a21a626cbc133026e00a2664c7451991347e15b8d97047a347a326c5e3285e193209ec03b284e04f2707c2e1002a1042100c20d045a0adc1004e0da20227526e7cdcf143e0c8c5204e0b967e2ce42ba8a7a9c0f0e9c5918029021a047c188482582f220925e7cb2d06362f3a588c9e3164e0c5c5884e0196ae27a428e8b609bf7060409e4df989f213d40cf853f0b1d37de3b389be81bb03749624df5891e371a205c40b28d2175a6f9c6d30309181636b86049a8f05246a341af8b1e06bc2c44ceb8cc233aa6edc33f24a537665c68b2f1f662f426ebc181057613d26b8cb23067d31be3088c6e948f13e478c93a31ae2291a6e9c32706422af26e8ca95164617d26e7c327064230e2637d28d1646307a535c51d18dd28ae40686f28d471a8c7cf47bd94d628aa126d203049a1efc3de87ef0fee0edc61a92e31462270c8e48a289b9b0cbc6ea4b359672276c28e8b349b9718542c94dc7a55e4fb4a3589d49b8b10441704dbb98e631e4560857518e646d46154db793aa4aba6dad46b27d936ae4518b21165e2cfc8b98b389b4f053c36d94ca924f249c27a45f58bea1b724e8cd8513a136969be85c89b2b36545208a070632287a6cfc2c7127d342607d80f70e6605b494b4ce3a56e2f1a0b4cd0919c630840b48bb09b3300947f94d95a5aa0c5c1928bda9b2751a41194d91806e3c026c5ca3318e6361e2938c769b0704e45d64d7584a650a26b8d3c91d2d28ee5218a1f138a23dc51d4d69a8d64fca6b3d3330bf62dbc51045fb8bf64caa6a1c0f51a85358651081691425357e0ab815b1ce9356628184f09aaf076434d82989a9b0b5c1e14d4b9a46095a6a3c4ad0a19351611c8f3893f727ec64c8bb097072c7437e8b6096ff2e0c8b88b7e9a8703bc0c0893e9a7b135c7964d238bf2) (q (ReplayFast.packedGroup 6 0x8cc1bd90bd0b8a438c13b810d15ae1c842c7821b1ace009246fc32506330c6450847af8f5e277a469c0c1046e217631189648f072b4c526424197ae28f418b8c34846f03047758241114608dc42e88fd046d18561c98842848308dc1208a290f0602d43b883a9236e48bc8d2917f04f203e4a2e85f91d3e006c30a8c4e8f0709048ad88d30f06030453548d3945203dc4694783848208dc30b861d0f060ea49b2866114b21e423c1c24122b6030411b8a2913a238a411b824111be1e0a514c539046d234e77a82368f070ecc9ea424183ba08de120823722fe517400d88d3236e09e48d28661075203043c1868f08220b723c1c8d3046e45fc77c93650f0602cc056871d27ad08de11b80c11dd61e0c451496b885e409a473d017202a10ec8094237846e239a490d035203e10ec81548e78f06480a11bc24122b6234c0608e2901ee4bbc11b8f651ee610ec060824122b63bac473479b823e04323c1c8d3016a09043ba86170c3a1e0c1d4866122fe296434b945d1d3e1e6c5f946b18642361435847839452291c120915b11a602d40608eeb1c52248413e8abf08ea25ac138878314f12afe3ba871d0de5248646980b501823bac1b4892108ea29e67058b3918d62c82490c8d304f21dd42ef824122b6465405680c11dd61a5c9dc88e712422bfa523c8d30eea03dc34b865b048203044b588d3015a1dd42ef80f70d2e4ee4120915b232a03047758279148e02ec4738921924217ac1428fb91f7a10ec7db4a4791a61dd406080f70d2e196c518824092d71ccc51848d3848225ac08081cd0d1e291c46985e7102e0a0413f91750c56004c8bf835705dd234e0608eeb12d609040808a471146519c2478475283e40e453c91b7234a521ca3088d3004b00946394a79848225ac52380c122b629ae714920294cb293450b8a53125e271a523c0c11dd6457c060824112d604049e2868f1456291c52cc26d236d291e14082410c3a25ac080868f283e0734060837b148e205c0dd8e0e948f09048ad80c11dd609fc46988e694631dd4515496b92d628a60608eeb22bd25ae12092ef12d526363ba86f292d709040608eeb04fe234c6ad917f11cd234e76f91511db909064698241285225aa120c241050125ae060892781ba480a486ca7b167e0dc4590424186f6090434a8475121a02d446980c11dd603743c18daa921b50a4120c8d301823bac45182408f3f3a6c2248ea084831e7c86f92b711a6030490182411df24fca3cfc0c11dd6234c451879e91cf3764615479fa992234c06088e725a633ac83f91b704da51842dd92d71dba362a120ce8d04811e0e3cf878291cf234c06092532405234e0608ce291a32f3c51846b186421ac450e4855962a27a23cfd3d106e20dac58f4783951650f453c475ba6a626342128c4a8e7315e42be8cf28b9f05cc7da41d5858e0d7a0b4c1e9023b1d8472840c183aa28d418980c103aa047431186190c3e05a405a80ad01660cdc2e7873304fa098465383d114ca2eb41388a950e3f4e242eb45cf82d203040ea811d04a202d419b83690626188c8bf80a306f632a451e8bd718e62b245c98ca7186a30241e88761115a15f414289be82d3075408e825504a245fc30f86190c46030408081cd21be507c23a848f0d1e09fc130828106d24f14189833705b20e441bd85cf2306205c0088013140a21bc473892902d1173e5d684f91a3213d42c785d70952239a1e8cca9159230d44b585ce823b04741e880b3015a1ccc0ea833b0e3e532442a471f83aa28a41e8c281023b075408e80ad016628a4a64825b040e0cec42a411d83aa047408090df091e0f4455f435586aa17142de932886ab21bc00980190f06205a102c7610e3e226a08ec3d103aa093c8bf836901820c4c19b82d907220dec34a8475091e03ec07994410eaa09fc13090bd023a4b5c1aa85bd021a21bc56b872102d305a43ad873882d3334c10281688e73253461a83b50fe21f8c65485cf95924804604411d975a37e427a8a47021a04748f043d1867607560ea83d112190fae39686150b150f461c981d58b9e1e7c1f581d50c3a1bac1e880b50eea030413e8739075219848bf8d5704da43845f9945d0f37007462647398e66187405687390d1a3bec3cd93ee8e731ccc3ba8673262a18fc0bf94a11671173e060891103aa0f4413c91b722b61e7c1f587750bbe465405680c10e721a342e74739816a1dd434b80f101f20b648ca861d0c2e1dd449381df0e12163c27c88d11e3e2d3c6798ae1197615f439c479f87d61dd42ef83d103aa465405680c11ab603dc8bf86970b9f4ee419c8c73186a2e4c2e78b388a6b002c3cf43d185020fac0ea861d0eea4f1446985df01820e4429a81cd283e077c38483d10b1e077c30e93c50eea0b6413f863f213a0fc427983e304363c7c65d453587d607543ba85df0182356c83d928d22fe09fc1ab837b27de077c0ed89610a6a2cd20eac3d307d5030606081d5146b0e4c0ee873302624f52511d3ef00324eaa493c0a30eaa465400541d5818231fc4938a2303a9239e2e6863f0bea05fa2f8cda51aed075613e8a29016602b405a92290e660c4c9578bad152a4e242f88475091e42f442a86190c3e09448ca868f0d1a175c31f8271004a31ec0ea815d121e15546ac8a3490ab4adc535825a8be32eb4957938924521ccc34a92410e3a) (ReplayFast.packedGroup 6 0x2bfc35c8f49250a2cba4b1d26900fd029e079896307a1021e26180a7010e0aac28cc51914c229a228cc519297528966748a250556021a5a7cb8121b120fe946942721ea2e5235cc83f0d720ce457f496388ea03ec6078c3b1566475c5fc48a99e9a0f7c7ae88a91e8d20fe13f828106f61ae436f896325de00f4868928d284e43d441f827692c7447c16982d91e323d3475e8f5b1eba3d1c4548962965b11cc58ac7b71a3635da35cc6b90501259e4b38aba96132e845ce852713e52c0e7e9875692571d1c359892a8d731ae4169848f11a51ae616c82d300fe007c19f8ae5007a1ae457fc4d7156d1a1e063887d0752529c60d830104521a1c71a4ae5a84e4a3443e90f50e9a31ba35cc2e709ae18b47a6911f1e323d647ae8f470dc21ae2569cb7b18e50f9e3bd83e695532aa45964ab7965e30ac1558c7495530a945844aa386e22fe24f3caa313cd2a4e66882ab188529be5548ae506da2ada535d00f1fca1b847f44a65925611c252cced100663c4a528c0351d79291e49c89a70a4e268a515cb2f18ee182463a4a29864a2d8a4efc30505c127466e7939e930b49dc72c496794ea0a74549492394ea0a8454649218aea29c247ec2290bad1936319864c91a70e1419f46738eea19ca462d2cf225122462de8890916b173445a489590fa39322d1c87d1a0d09d633185a28197032c13a487da6ca008a25fc53b09ce16f421080210b7e12fa42ec031112913462688a6e801b1774006408d840602323dec57310f91d261b7926c8e734e147e5447f930a11fc62144d7803a01fa269c56b0e722b8206ac0d502191096212843b204910968148425205d0a8e26982a28813135c790437386e624821a1d2f104e2495a151c4d91a7905764b38b2512ba0a8c58140c186860a7c1548b7c804b0aa4615401d803a00946e680c0803b0304012801d0296051c0ae89231f690576012801d01821dd40ec81c903a21d2434683cb02ba0e9c9e290df251a09fc14083570c7e1024515401d8182009400e8759865e52123a4c0c1004a1b4400e815d0c2e5154197938e8183009400e815d091e009406080b30e92007433092771cb20b8c09a8bac8e93030400e815d004a09e48db848f9c1a4aba205c44520050c36624857515690b362b98571159d08de166823685fb154c2a884e70b250306012801d1bea1a540608101091e009400e8dc681830304012848f081509362778516818300749c580250e3a057418885f923a2474c3038dc7003a4e2c012871d061a05741888ceb11260a041b486970eb246b4189820d00ce377c99b8d1500fa101c4a690cb175a12a4126401d85fa1d240608025074e1b4405a80f1015a082c0598b2301f2043408f8fb51b9a1dd4346801d02fd1d2601280c11b9a0bf401280c10da21dd410583a70d1a05fc15f909d0c7e09fa2efc27f06a209da17ec0c10eea082c01286950d2e187471e40c1818205746ef80252992123c38e933705fa177c90891a104d6018c1058749018205746ef80250cbe5324247871d266e224c17e919b020201f47a48a510f5b1eb476c91b11da91eb63d68ff5089240123d6c443087a3fe23a4c0b31f95177e2fb830f2142052c20142fd85f60bf492e8c1f299635dc13e40c1804a1eb406085de839b07347f0437386e610e421f90208bbf1eb401285df015a082c0598b23256e1d223d6c5df02ba009417d917f0f5a519c16082d3287d1eb601282fb0bbe0574a148c7c8e9336d4187435184fe0d4414045df804a36d4012862f1935102e83d93ec87fb0c8c19089fe859b1ef4190832718c108de5938b5f064a278a0aec025065a00940ae80b3015a08dc07b8d750e3a09769c2909e846f05740129393016602b416682370c3e3bec30c85d716460e9c22c82570e7a1d14183871d0446177c07c80f1189a3ed40c0817905b6445c13c8642846f02cc056939316460e9c34a825d256e3134111830d023e3ed20aec02525ca05749e280251c8609fc140837b1aee4cdc11b8db5263908de72187ad0c32187c462893f04e61b649ba85d682bb2174080848f004a097c060c3fd27d9009611b80250e92102c05680b301824e4ca1b825f1dea0e4c30c861f01f203c412b827d0bae3934138823310ae006c0ae949c8eab465412f4749804a2744205c53900490dce817901b088a40aa0e6cfe708763f6a012c0c1046e102c9c981cd015a02cc1b98a95004a187c30c8257041a0adc3a4873d0e9a1c7436985df01e23134726815d0466006c3aa817b1b891d5605680b3152a313407c84cd0e9a02d47118c4f04e233223a4c0b3015a333495d8063261e3ed406384b71c99102e11b8025039a465405980ad0146234c07b80f501de1c741b99237127e3394666437391a64aba0e6c7550202123c012827f217a098411b80c104ae51ac347847521be073481c941f2726187c46992af175a4fcc494840b0e8a2964138874900220dcc40b858f043631cc6c38a648eab009411b827f278a187c30c88d30eaa39849578bad1a8e24fc13985d7099a4d8a3aac07500e6187c30c93371bbe123c2e4809f08061c7449f84b719990d561f8850e804b08dc06080252852097a012c2370182097c34a92b7046e030469f88d300ea00948db826b28de4f5a012c8d301823bac11b94c90eaa510434a847500e601d407d80f3281a0964140827f06aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55478d485591a2284442a4c0f8c7e1c4a59bcb3f238a2cda5fecd1506c514262848472932700744c94bdb803a124a5bdc5f718a52d96a2e88aa96c711c45a6c0d1239922ae4558e791c51115673584551fc12c3e5978959090a2ce255bcab713b52c0e18d832717b52ade587831f1679241e90985d68a0713d427c8503120d2a1e6af8f10836b17e40da4687a16a46840ec805b275a1a1a537d29d23690c76503831d14811b760bf84270db9295600c817d0b4126be9c7915a80db00c4036498b82360b42355c8050dc21aaa4c3ce9f0a2125fe0c0937692eb07bc5d148f5809a4aca41fc13b19851d6e77c8e9f12c118068658ef90a1614343008e9e8d7352241159211045a0534a3446a38bce2a1a308cba307724ff468644099dda137453042a3854610222a3c6491d8114fe63c8c2b06e22b0223bc47714de315c1b78bfc899330ec61a855b186511ee77b835391ea0d4a23bca6f06e20dac60c444186f64c9a1e0c3c1090a11dc4c343c188f6262a1a9c44120ba110c774421382f2388a0d4c6a31ebd067e08d82e2827b3e1c2648f80810f40ec4ba407d858a0b8a03dc1a9033e043203bc07f00ee0ea41d1801d172a363403bc07700fa01fc07a8d05160501de03e807726ce00e403f835301ea084c0cb813d01ee01649b0928d09d61c34977861112fe434403d801d2662021c59a407780fe0f0493483c10a7e01dc03e803900fe00748c0883e878301f403f80f507824d9c02c8055003a14fc68289610d710f061a9807d00fe0b6407a807707821cf4a1a807c80ef01fc00e862d06a601f49b3853f01ea084c0cb80768a7f01f403f80f526ce015401c86110a7e151c682903d22be3d222a3c53f00fe3d2493489d08a7f01f49b38055007201fc1a9853f00b2258416c82d501de03dc00e8611251a151c51293310eb642642f5475b88da29d413e454780fa4d9c02a803900fe03d429f821300b2258407780f70c22295229fc35300fa4d9c01c807f05b203d402c928d135e2dec1e0435380fa4d9c02c835325de2c0c02a807f01ee007401c861112c2434459a933100f6021e043935280ef01fc03e801d01ee00e43088ab7172a418403b93bb04f21d6c59d943b1fdd146627c853f09e90d4e581835300fa01fc9b3805900aa258407a8d0500fe007435c4353960601f403f80f526ce084c03f801d00fa00e430880f701de4d9c02c805512c2295470e8a25016a1b7ca13928d1ea64cc4043846d250622cc6b183530a8e146252ac01d166a4cc47a69353087610e4043846d1b1e198c4399008810f2954842808717e12c0e4d7807f24d201fc03e936700b201549f693f30e7a2d8a4d7c07d26ce016401c807f0c2225fe00e862d27da376c90145199e3e3d4c4bf85190906339c7a784fd1ea90d4e1a9941304fa0cbc514435386a60b4c81e407780fa00e4134807692ff3d346c8842a834b26bc1b6897e833706940cd810c95d70e9c08d926493a706044e94a698e9a32d24fec3870171274e08d82da853b274c53489fd053a28b23cdc0290237046c3cd4a6985564ed2530cb4d16ca10dc2248f1c8a3314646744a599af61734879416b874e2c8c433810d02d6163a29fc53f0981277e4ef8ed120b23fda4efc9df088a111c76c49dfa012112476b49ad94c226b2313c6390c7a077c31349759efe524476248e1a54613e21bbc3771aed22fe31c8aea9153296401b80351d6109161228f9a90070f2c4ba46b9966a289c15591ec8d0f4fcc9f6873d0e8a25d2318c46d08d64a0c0e581d9117d135e33b8f5a8857447c454407d885601f497792a125ae4a342de90d1100621ba215c07f00fa3aec26b842b25424a3496b85bd00aa48fc318842112524aba318c0f3007a12449ae9250885701fc03e803d1d764bbc9b094270c224fb49018b031bb5029e2158631014e3b62318c44308523b4a215ced51ffa10dc80242cd9d9e110c7f340a788564002043c47711c101f61668a6900fe135c343944f172a01fc35c84d700fa4eec92e84911dc901f634382cd14d201fc35c892523ca503429c808700fa01fc8dd8aff04c2513c03f915f014d021ea06807f14d224948f291bb04da1ae403e8aff0c2200ec1d482cd0d0e513ca13928d09ae277c71a817d0922317c43985470c6213dc0434687859a29a403f84d724d22e5413f84d714d201f435c8aff0d0e2f3e92e84908d0f1ae4534807d04fe2bfc140837b04c214e4a06807f059a49a426b93610c2200ec34388a3014d1a1e13f862d0bd20b8416288fc859b29a403e928d00fe1ae426b82cd10de09fc320863b1dca03cc94c42cd8a721a1c19c8a6900fa1ae413f940d1276098457f831300fe029e05382cd07a12b962b98ace8d0f14e4834868709ae2e54534468780fe007c19f84d70c5a29a403e9427251a1ae42f4827f281a0a041368aff15ca00443bd84910cd61a1a5c0c73523fd2dee39e925094d329a435c4b63867e234c8974b5f8b264a6c2c74b29999e2f22508c321062a284257fd28311e529d6a5a8b1494c329849108ed894c310bc5304a699e9a3d6c2248ebc92cf3c047a38f8d1eb91f3e3e792829247259c49182ab14e9298621b8ed090ab21544684a2986b2461c16848fd84da23f24f2c6d10e71258e4b189e514522ca24b1cfbb291d1ae635c896314c128962e285bd0c51021e0438a2494c3) (ReplayFast.packedGroup 6 0x3ec2724cacb0afa32b2723d3b701f9390e3048ca49c7b3ed486f4e2f83d23c1259bc10d02361c3a598cb31167629ec59b8b2e9c073ed407e4b5d96ba2d0c3248b60824b076409280cc8ad315a42ba8b58928707944a14dc584e209f2650c0691d2903560118b2301aa0c4221cc4391ff1140e68c85029847430473f4b299d4a3a8c21b8e6c93431b847ae48a5843a4972003c007267914f68cf88a513410a568d18c230529140e28184f90a7a13d24e1cca113851ab646086ad16512be67a9824384863daa122cf53048a3daa36ed26b0dba336a514c59309623cca13dd09904f5038e0f991bd01c5282e1b688ac8dbb49ac57c85731a2114f62c7853d0db925a614789688477282c8d34219847608624f2cc1d1b891c3e04d8a288d0f0cbc4f2466780b6380a1fbc66707ed128e387868686f30de425145cb8b9638ba448c87d112131661968076822f082c08b49018046007448049158046007448a46c58ebe1b12404c2071011313e07c8c4e8f27081c3c9449f8bba127a48bc91725b9215e1038856877f1d4462c43bd877e53041de4e39874e473a71ac4d91f4938a60ab815b1ced388e10e90a08dab171c36a938e9c3f19a485a4cb59ace1ebc242894683c3083415b81e094cf156453348c18e7a32d2263c4c709a51b9e37388c087fb0ff45c446e78dca1b9c83941a3999a2a540d14d6984d635a2709ca71139a0dc451641b9837606e2707c291239938165648ac50a3a2712258c021024a12c421049cf9df2317c4e740d188de484406844ad895a33da701c28f045535d610f8d749beb087c72c4df3932230ac1578c748d5b1ab42854ddf896233da6edc371279a34322a9c1790aa5376613588b883471cf40d14dcd815a2a54a4048fb8176245415288fa9b8b008c9a28e5a9b77168c9874d3384a2330264cca11045d27fe3a9825a8b4746842d143ffa7ce033c06983fe8b47168ca3585bb257d27ee4fd8c99278e27fa64cc9fb193234ca6dac2391d0518c66bb86309b5703c494c47fd8b0e2eb22cfc4710b3e1ff26d2cd851d05361ea5e8d769b0b3dfc9598f9e90e33ebc4388e8a917322e41494d75852239626b4c21f005118161238e84890f181484384870906266213dd0bd04f52e6661d8cad054a2e626afcb8f1c723232687d25d294e12525bfcd0f16fe266c15589829ab346843db8c5e9aab30bc64682af132933ae6758c908f6706643d94d3d841a0adc104828f043e09ac3cd4bf19b1e2b4e5f88ad30906489a68fc0af016e00a2616c20d056e30b23a9c7532421343e4ac8b21055e2cea22dcd1521964c3a186c45b061911b6a018d0e88d71dac05440d188da11ac06893f081ab168418080d496ff0ab41548c368b474684a3585a320160a4a0dcc58703712a8e9888f528e531ca45bf8aa306820dbc3944d0d986e32b41b88aca939f484411593a900b611ca2a5ca730aea273a066c0cd0a9515e66158579158118168458c7487ef0fdc3024c7b90e631ea095c6550255068e65a850e8333068c0cc810c9a0f28bc5398371139d15e61b58c04898f131c2bd85791691131e545857714f9131626284c696ff2dfc61d4cc399862e8a675c55b191133a651b8b3300d22652271c73d09c5339e6288ae106e233ca47fc33f2196145a263c8ff20be131c83b4cd18c121a12667c60921fd15360b8854c89a7134c9d147b380223552271c7450e9a2f22090c12109c50e861d087b2999302940734cc390fe1a1265ac7450e9a1d445e44c9b8a7e36ea211c20d056e069c0ce85a1084529e603d85928847069c0ce8422920f241c34a45538e12154a483d4cd092520464868a78882b105436c450781b62042124c2490a0e241a62acb450e4d2ee6007810d005a033401445158ee24b4434b409981321452483c249120d0c7e18f8bb897db2fb418b8c5498ff04c486e4c7b88c204323c1c783188531be61d8a43062e2f72501ca0306420c6c5dc4a0394260c545014c0f86b6303a62bc14d18ad29d604f8a7498c306b48f44c5781a2453a629c695269a47c255ed3d918692a664ce8325126d22c64588a9913860c7c55e45af938a2b242938acc85bf0afc16f44478b5e314c22384492069314e77184451dc12fae621909719a525ae6298beb088a25aa629d021206a10b48144c4b803a008c6bb8df30b91250e0f38942950715d45414c1b84ae002260cc52719511e2e025878a924f311c62185271441002600492b7178e249a282c2d70501140e27a85050a052fae80f843320312afe20280b88b5f408480f844b1db5133600e8023168a4f52060c0c10b5d0d565f585d7099a0d52343c2710379141e13885d68013007401180091c5e141c55f868d0d0d203616e8e0305c91ae64558b348d0f1dd400e8023250e1bcc1e5880d183608b22d7c5af12b1141e0048775115633f459a4009a406347c9578bad24fe528ca33801d115617e435c86010cc224ec25484ad0d0e0a3c13580090d1e30641c983910e2607fc0be850702fd306617282dd02760b4436d8c1880131804254871d130e10840044c2d8266078260fc2d7293511fe1c8827c87830f0423f4c198cc249dc60c424384863a0a60dc26d0369261e6b7898698331ce40108e588957198446241cf895613d207fc1cf01fd119ea23846694ab0c1c16d4425884a4084a16901a9423006c52a48d19d3a)) (q (ReplayFast.packedGroup 6 0xd6442b8c7c8453011c00e801f067e503c5e7409d845e08a404e8047070a0dec00e827f1aee096c4d68a2b1eb1096e00e8b010a920a72117c229013a011c46982d304fe0dec6bb90df070a0e4c00e877b0922096c1f2822f102d096e1bd8d770022004c9f7886f06ae52bc2e2817f0db6100a117c5bb0b7a0f844378019045e275418884ad172108a604e804711a60e141c9837b05a6007443e895304fe40e486f877b04da08a402285e90db20c4422b88fd1c6a2612114c09d070a00741c9877b21be40e443e804711a6278492e866b060608a40bf82fd0b1e164c12d870885fb2eb402388d304fe09b44f0925d06060e1400e83930ef619ac0bf822921be40e443e825b17aa175a12dc39306f60f8489c8ddf1309027602388d3070a0e4c1698369016603c407c80ad013a17a412d8501008e164c70682fd1bf23132280c475008e007427c8b9509c229a212dc27910fa140c83091bb06061404334409d815a02cc02388d3070a0e4c1bd836904b647dc04e84e708cf432c95742fd86022c8c79d88bc813b011c04e921118f9027602390c50b8635c462685bd0b7603c400e82fd08ce05e49f283030c661dec04e4633a18a16f423a801d083e18cc4608f57171a3924332860918a215f46574665a01a10cc7ff4633803a2e52233c0f9003a43f464c94af1e762cc217ec74d27e5096e13c91a11c99011e19d804680cb12a46cc404785fa2bdc52b804704a20bf416a878f175a490413e919514ea02b49c68733007e04d441f8fd300ca4fe42338c5704b5119e00e8ad3098608d406b863284b70ffc4788466808f295c19b82fd05aa1e3c5d6924104b609f405a80ad0e6600fc11a801d01ae130c09a883f168a35a402388f11b1e2b4c6d284ed0e5a199252bc2fd0f1e295c12880f101f206043998bab1f692de65bc82a517fd2eae00e8bf10921295e17e82d50f1e096c07880f903021ccc01f80ad1f6a09f45a2821f162a00749ce8daa8f1f0b6417e46339d0636140258f3685fb0cec17e8a5705010bf617e8a57003a09f45d592b90e66094419682e31a8e18cc92e9315058e34f2319c2e304fa02d400e92b9078e4654399823515a642646b09315058e18cc7da43ad9fea3ff48038f15200a17ac1d64633808e035c3c78da4875b18cc1d64d619276529c168874725ce3cca6a3c2e3003a1ccc07880f90922046c69ecfb517e3315c9574bab85fa295c8ca80b50e5a28a25c8c74d295d295e1c9833b05fa094452b801d25720e444f0925d145221bc00990a694af0cec17e9195072228a65c88bac93c3393408048b3803a28fc2418a3c895b522c40b42fd895a040445982fd095a27824ffcccd0a2d278616980ad23ea0cec19689e113fe1a7c92849e1815a47d4105893b25e21a7c6b048b385fa082c19b833b095a426c4f089ff175a19969c68665271a040400e8f53255e2b4c49488b28ccb00740728d8f15a62eac494858f0cc9278612d820d0202082c84d82d3066e0cec196821f1f6a0b1c4f087291e9527863948fef13c1288e61b8acb193e23dc65648eb94ae149c93e46659b323e6217ec2e306d20cdc19d832d095a08d406b91f504b60e441c98101040e083405686650ea60bf42c984c311d62d44511867f13c123ae273870d255d0bf612d86650ea60b8c1068369066e0cec196823501ae0bf45a889e10cfe34f217ec25b0cca1d4c08080ad05c60e4c1c8924123ea08d417e88c10ea60cec00e80e517e10bf60808f530ea60cec0728d8f1f32366486285bd21320bf43a292508ccb0b8c0808279015a096c103938d07260e4492091f5043e140c8dd91a1005219949dc8a2911d636646af8f989a7b138451144ad866e12b2065c0cb0051288e8ab8e7a93c300744f044ad895a02cc07c825b003a124451191a104f234f41714a2386760cb425680f901e2096c1038753144602b405980b504b6081c1bd92af175a351c54a8929189d288e13e82e302362cdc02f8fb491833d647808e7b1eba45747a745038e8e09e48dd44ad8502288c0638e5f04b60cec86f9039003a09fc29c877b118234545d6829106760cb41038503271222541f084ad1ad10ace33c82b29183288c19d827f04da437c12d8207175a4fcc95788c11a8e17a41f08d689c6b0fc467b4a2384b61d4c196827f06f635dc51194af1c990f9e6bb87b707060f9a6e5c6cf10d5357e00e8ad2981f37a450c446d88da318a530c2bf181e05fa470c8e10f6d15262a4815514c12e9e5d38cee94d330bc35a8d5f1585105620a8a689b6b372c2c547579b6a3cda061c757018652a2532c5bd14c938be7bb84291ef52ca67f78fea827b38d409e4427884e100a454cc2f111e322a215c8a9135a10aa487c2ab156922be7c78f7e8a9322bc594450190fa0bec11385010d650276239809d0a92243a5c6cc77171a28ac6158c75158219541918e2e8d3b1c1c421409b8136243c31f869c98a329ec566860915952e9e5d38c509ca3046c1704e4d803a12426a5cd4b04bd237e65788df18750dd61ba82d0968b081c03180288a93152421048538e662d14429456f8ade22da6acc3ff1ab1381e9cc8e069c972b2c564848315810eb62f0864f21aa433a036c06d00620eb2142cf451e6e0a147a94e439672390c6534e47803a11d48908ad28bbb007472381008827177420946058c0a3e9a2edc5dd0bb6) (ReplayFast.packedGroup 6 0x4c3c6c9414b82960c222b0c5630ae2299a0edc1ad0e59002e051800b0ac200fc1f281db0ea213aca0345618e861d442b0479b80ee306a2b2c97100ae14022abc55716c215945a145578ab2155a3c7c3ff25051e0e73e8f6711ea3dd23bdc04704bd1dce0aa84d08eaf082c6ee809f0f351d2e3a58321064e300a3a5ca1b0646284a392cad701310cce3bb833328f90d8691583608a671a842994721983a0a022a9c553114d1c2e3b783ea8e07188c95746e9906e13ba271c4e30a151b66220833e8d7b186412f458d89ca1632037c44900dd1a9e12780768a0709442814689829e36ea334ca0504a246848e6466584a601da322c53b0f6d18ce37e836f2985167e70485168ad343e42c381b90dea2eb20d9c73303650e5e1cb8281072e510c8fb41b983720e5c3968539035a154c34f90fb28861ccc1719163015e02dc4ff45538e661dbc30d862118a9154646d83b88a3329d413e43ad8b3e42620dcc39704fa222c1cb872d035a43ec05a81b90a321edc1c787150936121c5bf83ac8a934c5c19f41b9a30646542f381b88a33007428c8493072e145228cc39705020e5c8b690f90b0e460c051800b034e0674057865f072e1ccc38387030a8214640868473025a2dea28cc0d3267514261d994408a07179c66044b78e4a12dc38187012225140612c80768973044c62644b7a2921c92248c23500ee037223cc779231d11c60ec8508858f203416e82c706b636ba20dc5110a1a1cf43a2855108350f9e07b80471ae231321e3c8a919d6322a1dfc0770c8a09621bbc66b08de1edc85a430fa4ba517a167c7571ea5099e5ed849083af0aac19083b8835f194c23c8afc82f301cc03b416d80ee0402061c0770209021631a8266804f01dc03a80c30c42205c03b80c317de02140138c2a82a30a944fa8688804f02149988085061e009c23a807701862fbc12982550c0e42840a8925d0f0605b40bc815906d2413a0bcc01d10b2293a0b6cb6d062e27ca0acc2a50d1221fc8dc408586ee009c07b80851b36377471d81591a91021603b80270186188412a816d0412007424886630e7e02120b6c07700ea01cc12980c30c361884013801d09220efc10480fb01ee095416786e9297e075c10d817902da245c2a981af1a1216220bcd2870b1e05e4390430f804e03dc03b80c30c42186c129807300ea09540a8830f06ee3b741dfc359216e0b3a1bbc821004d0b3e10494af013e19042e48d870f6e00a4863870b059e12e2187c15100ee094c0618bef04aa3d2400e925d2089054672680278186009c83d8151271609fc479896126610546187802720f601dc061861b04a609540a880ad06ed05466af83bf1ea601dc03a928701de03d46af92d912fe13a40c08073057a0f1c0a8873305ba396c5768da082a301dc07a80ef030201cc5f7801d05ae4f840a8840511f6350a1e3c4e90d9e4a7c9588fb51b3226cc05d43bfa5b21a9c07780f500ee01cc0c083bf04163ed21dfc0f501de060403b8073057a4f840a884051a860a1405d437781ea03bc051800b0d7a0b82187c0ef22a9009e03b825501862fbc187802700ea01cc1bb8029003a242447d89151222120c7a94377a30251da013c077019201cc18780f50042028c67280c300ea188401383771b1e3e1437443778e9a2e94495430f80ee030c12a918100ee030c1878d8f0dd20ddc25b8f8486ef188430d878706e7172413f430f80ee095406193c500ee24fc13f809f23021e1a061c37300ee094c00e80c30922497407d80f301ee524c1e3807300ea0954827827f06ee0efc22f809f0f6e377401488671ba20c3a1dfc501295d0dde03b8253003a030c248925d01ee0dcc977825528f63b7493485031e910dce03b8253003a030c248925d01ee4bbc95c825504fe0dcc1bb8e3f24d236521bbd25d295e1cfc07290d7135a15221b9c09f10dd0c3e1bb83e6818701dc12a801d061e030c5698f6a81870c3c977801d29264ae403b825300e601d412a925d019211c43748f4901ca1e1c41283730a060e8c6e680c286e73b7c1b980f5015a4bfc1df8ccc8a070074822447188e214060728f48861f01dc129807504aa181c280925d0192513428193ff08e21d34328873f01ca435c28c825d061e025c9c54519803a1ebc6b380ed0f7a22c2281c501019201dc129925d003a524c95c807304aa1ba471f8d950746030c0fe91031f6a1cfc0a4878710ce43f2280d2ef003a524c95c807704a601d412a907b0a0601dc039851904fe03bc07a909924d209fc7da8aeb015a02d413e8d67072614042c98f33107e1d2c72845198a32030c4798549a7da359a28cc07700e603bc07a8fb504f24cfc4e94503803a0f1c4a994a720c209a43a6873f04ba435c6b38aff04f22032280cd9512d512b682a904b0866414a22bc44523390e361c68772873f0e7c5428b6116aa12a42b4439f873e15d42ae8b5709522d6a1cfca81151612a454143598bee5292188c6230a2d0c0e066805908e50bf64f89141126d08be1cf839b178508a650f881b1861027604e80b5072223e204ec229013a0a02114c229045e4a24514422f815a02cc04e82290e66011c6b88c4d01661ccc0568d71067e03e4078801d05c6503c16282c305fe3cec703822f18ae1242117c519232108a604e82e3045218bc1718047016603c407c80ad218a09f42dd85bd262a))) (q (q (ReplayFast.packedGroup 6 0x20c4828829a906345bc25948199ab2099a3b2ccd7168e0aac1568c472512269a14dc0c105361d94895829b003a268c5a1829f17391d96060876522de206480e8527053600744f9829f1271206614d801d134e2d1c14f8ba08ecb030414d877927361cae1c280c08537030414d916f1dcd0a6e14d80c122de2c2214dc0c1070a1cac15382a112b6030414d8a468e5703043b2872b103245bc77382a126ae2e7240cc0c10eca1cac5a1916f26b51d9695a80c08e57293c4f982a113b9067e1d18733001603bc0cf46b586f637121bec0a328190b261bd8281293637142eb82c906fa47a417145dd803a0bf4a1b839310f614e43a2872b29363bf40dc934518c22e6c16d8257060e0b4217ec3a30ee23914349418d9d32063474a8c6d0876110c74891f71cd1063663682fd192211d464585711d2e164c2c4818d1d310e0606493e8831b32443af8c6d0ae21ad400e8995242e07d461785ab1ff6213c1b4836d0f2a301c423818d1a360d6c1c08b8e85fb0e8c23a8c6d04ce322c17e8e690eca007481c90df0bba323451b932503fa2b0c6178573111e5354293831706d6323c5e988ef180d1d9663689950936029445e8ac285fb31b440c91f71d22322c17e849b0e1e1d942228e988ecb0e8c40c8475014626540738795109e1dc40fa890b0b561d943b68c8f185e1a4c718930885fb0e8c6458c6d1032242c07880ff106232242ac8e970b161fac0a682fc906303fc40c826718da47dc748890b1d3211142178e971d2602cc056853b08ba1c3240cce9523ee31b4748843b1d311fb6012899088af08d403b8f3a885b115c833842d20dd1f6e2e68a3129451f0632f928316c5178e2f1842f0f821f4a10cd0af0f7208623ddc5e7218a0a020cfc0f5033e24fa3d4c0270201173e97491ba86cb09a485a8293043e1d1c79f85cf06c91e9e37e87610f460c4c08e47a3a596063c44b81270fc63904170435f84d20d7c0e983608ee7087c45c4753a9362e6c14047119ade4d043a98da689ff38645f68a5e80a313fc028470f9152126a27ec4fd14710ea643f894f13850e8e1d483a30182363237dc5f9135d1b561038efb0cc21b5471246c598e631b42918a328d7b52ac8f846b1803a18b404e410f821e1eea0dec033005e00dc73641a5837a175a044c089055206946354611985e2ccc15489948c073c240178e828bdb15cc57145d390ee070e3e487db03850a3632a828c874f0cbc81e420f874e1b6c107455f83760b9225fce8f1fb63f747f28db1009a17b489843e9897e139c1f48013002a296229bc4b926ed10a67c8843308523e9a27bc6e514e510a67c8842f08523e0a252c5870b0a458a214cf9108523e6c7c884371d9212947438dbd106d12969828f911e1610dc76484f70bb23ebc8fb84e71f421a8408784dd0a6e4abc27d84a48a6f47dc2738fa11f5e00bc36f877289ef10dc8628ec880db055403644b9822a12e49a244a5894a1fb4418400b8016350a0ebc1ef03ad115e21d8456837b174c0de42bd80160af20b4c3ab02d111c63a6847083ab05cc0ea44db83d6250a227c05b12d108c608f870e845708c42e382070b76387c115444d8342002c2af44078b2e1b120b5c01502d50e96877861084931ccc12442fd83f232da137c3ab0d6106f62e386bc80db136c2f193dd00d906360bd8711037903060b4818d187609bc38280c1003a4ec450f861525c509be0b480c1003a2e540c68c3b118e2acc61981632762157461b876905fa287c140904d0146439c09387a905c906360b487a317f21c540608a1f003a4ec40f88c370ed20bf45ca87fb05022acc0518575208a41342d5864910961e9440c844f089a0f54203826f1866163c0b186fb0a6e06344fc849d024e13dc617426f874a362468d87a7238638cc137859309d2011c30147a3818205a450f801d276207c417e87fb05022acc05187a320890bf61c8816905fa0e4c61d42fd82d22acc4fb8169185605a455980c1003a05a461b8a1f03ca0da41bd8bf9205a227442892bd276105a6060801d05fa05a49e18527276105a6060801d02d22e5447cc33b0726154a463c0b5111505a6060801d17324ec4822857111f21d8417e81ef11f62e5419d88c707220dec47e8c0b15961bf40b0891102d2498c9c082b505c25214093938b08ea22da0b4c571108231ac8d781689223007405180b3015a11649319233108123f624182a50c922a3c3198b76918f030400e8b95067623e417e88fb050202cc0568459118d23e606087fb018200746ed8b98918f3d8c931831716d51166368845885fb27c41528a3e8183231c06084cf05f923d62ba88c19bc224bc42582610f4a46ac13f42fd91820bf462e48f1865a451a17ed14b0a4e0bf2460d2ed0182133c46348bd83720772454c65f04cd229e01f81ab157d21fe0f281e703d224d243acc670aea2aea137c20904de367a2ffc0c711291006287850d0bfe1002420d3df10823292244ca3d126e122451f476790ea1d943b38c3490eb329c3b68c3890cb21943b5876119b12196622875d1891216619d82588c070b8430192f0906f03dc3a144af895e34ea410ca952439206e11a80768f7b009c03f47518ea215f42b88ac88ea32b94654474392e24c2c02980550fd50ade10682b7183a016c02f87ea8da7219443a84128d7b1b4c5774297a3460a5c35e82328ac7) (ReplayFast.packedGroup 6 0xbd4423801d09660514432829b06c2101c1ce851f03ca05841858bc517ce2f940a18bdf0dfa2cac2cd86c10ff21fc40e2885b0fc61a2a185c1750966211c00e814505ea05cc1b084070a3e079443280250536229410e94a70ca20c2c3f187e50fe20d2462383b5062622343b24349873a0d246248c3d187e1bf42ce86c110bd0d2619294048617211c14d8025043a529c3a6906104c2101c259801d028a0bd40b9817506c2147c0b08349056a0cb4185451f90ca009414d8adb156a2b7c54e8add15aa07bc4528325280a166c3608ad1255a1fc2203c36102ea211c012829b080e08748308269182a147c608440782e6211c012829b05da2ef21b0c173108e009414d836105da009414d887717790d8632984b302ea0d840b982f5108e00740a28865004a0a6c2038ab503de0ed454e87f1043a27543f1917b20c1101e32984b302ea0d840b98847080e17ea329c173028a009414d887717cd17ee0b984b3004a0a6c43b8bc4880f009414d81950fe21f8c900826120c208745f2852717c10d86012829b0626388c2fd417582e6211c00e84b3028a2194012829b138e293c5108a0914a60e6c452821d066a29148308a410b3a194c1308269142e1bf490087e30fca1fc442f81950d820c4c7118a4882e712cc4238173138e14840a28a5311aa288400e8a4f05ea2194012829b05060bb450b836114820cec39093df0ff21fc43f987ab02ea221c39b840714990d8600e8a4f05ce1b0c5b781750fe24f7a176c37b06c905d63f1829b240209848d091bb148a19448354173896630ac14d836104d609840128847062e0074259814510ca07bc17a83b50fea1f740b987f10fc605d443e833b05da0d9ca53820d043e0bcc15a82e1107e164c2b58f6e86cf00743358f7d1a2e009c12c43618536211c8dd9061124a0c5c423801d0966051443281ef05ea0ed43fa87dd0536418410682f3056a009410f91bb0e8e031c0a086bf02ea21f405980ad06761bc417085ff107e279a0b9c87d04d247948308747041a087c17982b506ce42540b98fb520710bd642384b3004a0a6c1b483650af105d618b81ef108e0074259814510ca0a6c1da87f10fc605d492e9061294e0984134865105ea1b0c63c82f9154e41ac56842f9a402301217acadd19b6480460a4175862e211c0a0801d0966051443281ef076a1fd43ee87f3110e1fe43d587f1041a22b417982f915ba336c15a8737123e0a6c063828306c230542038cd2828b211c2598025053621f4418857910f60e4c9af94d105020984106821f01463ed447c8145138e2ad44568adc828b0b9c6b3801d0fda293c5108a41142e14849ef86c302c21fd43fc87f110fe1f743d587e3027e051417a818b23b6292415a8127149612d40ba47ed85ce359c00e81e5028230ac45687ed182a225e0b0887e8fdb4f7c3f6487f8fea1fc43ee87e3136a0be243dc4b30536009442388310af20e4ca688281043a028c47c8d67177a2a745e28be503d250143fc87ab1046155439648478966211c6f94877865a388a423cd8b004a16cc14d483187060d92290c1e914410cd6012829b066a0874368888d23f21d9429044b38536007c14d8025066e12ca1b2c0c710fa0d923f6cbe3115a335a3b2c0c710fa492c10e8aeb04d6529c49f8d168e430a6c29080c7004a21f4390924b114a08744468aeb04d6099c49f91068e4328cc2908721062e2f42390c84705351a463fd85219be6009414d84b3a0b64bcc1c2909320d247a417244b1843a492c135825c860330b4a0642ed98262b649008cd4815300846ec407183d20e6c37e93830af602a48be82ed00e1033e6fa88c4804b033c18080250dbe18b403b8dad165d0c060678721053612cc063807727d221ec01286df067e0c4c43e887f0d22089c180847509620e4c418838d124d12c61d182811f6a03e40c0940e86031c84067829b0966031c03b93e9004a1b7c19f869105f60d842bc8227060221fc43e816d248202b47da8521234211bc13682791ef63de433e8a4f0a4632f441f84b08a430a6c01286df0e42033c259833f0d22031c03b93e905f60d842bc887f0a420e4c4758f7886c30dec1b04521819e1c8414d84b3018e01dc9f48765004a1b7c19f8691044e21f40b68fb524820c0443f852119ee3cd44758f988a431c84067829b0966031c03b93e90af2009436f8831067e1a44113887d02da3ed4051887f10f61484a078127026a32c49664691804a1b7c06786910c5a115a390c6910536007c067802528560ab49a740cf8fda033c93f41fb8bce45d2067c7ed0ef20a6c33086930fda1de414d8661004a1b7c0fd90bf24ba2e1c0678a0511a635bc53141fb8fda1de400e81fb004a1b7c4d588d30e4251723f6c01d0fda1a4601294ad16850e362ba8690804b2cbc43b8991004a45bc1c64831906231223b2c87f10f61d942ba883090f721ec53e487f95262d0a418ccd905562d223b2c30d188511e63679274871b11e414d8b47106206e43b2801d0cc2269c1548c47071a26aca2e8c1d210120c65a3829b10fe0a6c4d382ad0552335c6238779245a485c669883108ea4382418cadd182a336c48f891d241911e614d8831168e225c4d382ad0552335c23c8c46912f20c45a3829b10ff007466b82ab003e311a43dc90f15b520c64188877965e007414d8c750556211e00f8c2a9063)) (q (ReplayFast.packedGroup 6 0xfc0cb81a11005014e0299266806f10d40124035806a350401b804128ea00dc02083e5006e043c273812f1b9227ac419880b006e03840b285b91b52370c02a8db882cb372435d8da2825f00dc8ca8dbe821f04bc01b91951b9216640b282171afa393c0178155021d085e6e489eb106620a42508db282cb04bc27980e102ca0e8c697416581c23724250882911020e8c6e486a1025e00dc8ca8d3516e23472097c037232a36fc09780371b924c042618888825f36cc1f0803680ab10cc20640379b3a372426c803680a70154029844c806f00dc6dc8dc31b921794222812f108a20141eb412f888a15fa01bcd9d07d2085c6e4812f006e4f2c69080311a9e36ca01bc2751b9200dc0b28d2d07be35b201bc031006e34720b2c01d1b9213642cd85970862353c6bf8805107214a4372816507be122c6b98d6525fe011c313412f87d2085c13a812f1a5a410c0b2cd1d1b92136401b84311a6a03842cd85970b1a353c3ff88051a5e1dfc41c853b25fe14a488b85bd0dbe1b9422e8d291a560fd4a2c8d24825f03846e480311c5a0f7c3ff8d4f0efe05941f683ef1ada04bc6b943efa086384213acdc909b20fbc01883df04ea353c69843ef9a7210bc0128d2687db38848218d6a87d303841d1821687bf13942cd859707de38b213ac8fd10264b6a10bcd41006b03846e48dc304ea00d42248899122237246e1840f04ea00d42f0844907be2014422852b1b7237246e1840f04ea1784224821707d200946f343e98b3214ec638427589aa367413a849d07d2103c6e18597089613721f0c4eb260109d626a8da91b3a13542078dc31b92166c2cb85b90d5632741f68267082e09d4662844b07c238ac6e484f3261a1f421f0c59b0b2e160c2c0859c84eb099c13a83ed22ce48dc27183e10e190fb62cd9183247e0fb4727890f1a5d1f4635d8e568d57203c4168845094214ac1f4459d99fe2b9c32480a519f600744d844dd89ba32ea26ac40f1b92370c21b84d50d5513762cc859b0b2e33142548cca89ab16743e88815105a128421b84d51b66139c63644d5886e16743e88815108a15fc6dc440f9b92130c26a84dd09b2103c9808e1489bb372426c84dd260a367226ec4dd1ab924460128dec87eb16742cd83f4921f4b7c71344d589aa372235dc59b0b2e1b8435d9302921713ac6c0452b889615fa245c59b0b2e35f4245852a87d336a46dc83e91b651aae0128de28863166c2cb86aa842f10c410b88131c351aae3558d7e853f44cc593829f170905962ce859b02c923f6217840c907b290c1908c3a83670e440d94315803a456400e8321062a2832221c05f044620f2037cf6b1d7e110c7b9404d9e923afc73e80db1eca3d9c7b9804d00dd23ee15f82e081d307cc07448eb83be519a46ace6304fd11de5a789a5050611da15cc15d0c460ae2466c5931fc522fe70e86cb13192276a5586968fe7181c22b4547971e11de23b84ff018e01dc9f483930e162eb227fc0c708ee01dc9f488bf113a00743f98547191a28dc3b681d70ff2214427f8c908a8f1fcc1d5801d19de296c67382ab064232ec2c984d31fda0dec2a348bf88ee2cca3f9c1f703de296a27fc7a118d911de5c7889d075613fc1b483650ff611dc14094d1015a02cca09819f04a21dea2f6c21b00490d9e06394a706ce0a4a27fcb8f113a007441b87fb0fe6534410688f9075613fc4a68cf515564f7c3fc8851117e17b45f488ad19e117b629385ed257922fe52d89c90ae64af23f9c01d191a22745c788370fe628dc18b8bd28fe71fec1d5894d05da1fcc2a38c6c8fe71fec26945478ed64f7c3fc87f310a2221c95e8ae119e6151c60b48b98236060417048a98eba4422453c01d004e011c316489d985e007c5c74837818e08741969033294e0a4c0138d1689fb3a247c58f0d1f46055427e44cb89963cac78741899cce062474243a3874620da358c3a30d6112e61d184b8911b0e8c453487b8746262a43bc3a32649219e1d18dfa8e4b0e8c392429787460a5a3bdc3a30ef51d0e1d1874287cf0e8c1f340998746026220dc3a30835138e1d184e2808f0e8c02344278746109a432c3a312fd02761d1809c90bf0e8c53048478746352a06ac3a301a920f61d18b368f670e8c3d94831874629e20ccc3a3033120261d18c7a86ab0e8c1aa47eb87461faa401c3a317710b7e1d182de8fdb0e8c64347e5874628423c8c3a31bad046e1d1811a80f70e8c03d46278746189a0cdc3a303351c861d188be8de30e8c40146c1874638c235fc3a317911a961d18d188d230e8c627468b874625ba329c3a31a4518561d18c4c8bf70e8c3c845a1874616822d9c3a3101100b61d1802c801f0e8c00744118746104229bc3a3290110161d1840487e30e8c1f843d987460f6228fc3a3196512ce1d1886685df0e8c17742bf87460afa15dc3a30575077e1d181de83030e8c0c0417f874605fa086c3a302190f0600e877521860f0434a94550c4601dc00e8983164203046508a1e880f0e8c0cb8d970342003a0f5c57503d63784886883c873b004c9dc4361802a04ec46643498e0e185219ac6a515510c2e4c98ad285eb002c03b429b874614da0bac0c9018505ce0098021019d05164b8940c804b00946c540a9802602a20a1c26904f90096012833b0286009414d85b30d21050e0b98143066a2f420a1c17502e6) (q (ReplayFast.packedGroup 6 0x2bc05b812d02620b241c8813919ba0b8c81184108263188c957861f218a01bc39e868f24a249d40db83ef0bd501c6895862325da186430f90c5003a008c16485af09b64abc1d080a300de1d9c7ad81310ff201c440f91e9035a073c2eb41ad9122516410e81379b2a3d22098c01d004615441db83130bba1ca2038c5af0f561e5c09889bf00e23032098c573087e26646f78b9280e337dc0388904824b3abc78684371e0d01be0378137024a0c44128861f0c32007413f83e904a204c41878337018104c612886232956187c30c801d00464abc5d681310182355c448871e82631de444990810262099c2c78471125104dea068125826e01bc18881ad242e02dc31194ab024a006c06780c0824b02dc057801d004600a446a81b100fa187c8628619065a0b8c165834309ea172409241ad8c3e431409b806f062218640d6832d05c609f41a184cd09ea164a0d6c06f04a209e488c872a826f01bc188801d026e31840d3c2d9293504de57b806e8263007401182fd052e05fa03cc45d04cd01be0d3862300f252ac8d685d100de04c430f90c50622186409b81ad05ca0b8413c864324ad06b65d488e111a9069e3118079295646b403781310c3e431418884f5026f4d1c2c940798c4652ac00e80230bba01bc34781310c4652ac47d80788263007408a80531835049609887d880f30c44037813700f21a3c30f86232956186400e80230bae083c011819d034e06b446a80b7015e18fc136817f0e86374412b88470fd6108c17f8124826f1a3c30f86232956186400e802307e2175c09b819d0362069c0d688d50c7e09b40bf8743042e211a09bc62329561a3c03c8137003a008c30c861f07e2175c107c20f0c860a5e384858e841f007460e809504f218fc13685a718c205fc12b8217046504de00e80230bb901e63478623295600741d1809704ae0adc133846100f214ec6bd864507e2235414b93451752083c260407984ae025c2a0817f003a410c30f90c50c32008c03c827d0b921a9415f8db5026e2c5203cc01d056e008c0d88279052e105427a858a80df0a0413f83110c4652ac30f8619003a008c29c940d06f6164c03783d7113a099c1f08115027604d460d8d87060601e21f0c6a50b92153a1ebc01d0046186430f83110b1e1c242c9873d0d1e3b945d483e90b92045445a86b280df007401186190c3e14e4188940d0b1e1c242c990690c4652ac97790a70376139c00a82e107ae1a3c2338d9500dd0f5e0bf82ff07ad0c4618891830c3e46549778623003a008c63f86e907c20cdc13f80c104a2188ca55861f0c320074011826d1aae0c3c2eb86a927e5102e13f83e980460fa21f0c1bb003a102c7d58e851ede0f84859440b803a114c2058fb11d123b2c98f8f728817112c7668ebf0e2e13da188c3110c46102c5d68af709f1102e18882510c4652ac20582d905aa1464a4d801d004647a46cb84070266065c09c92af029a106a188c01d0816045460d831100a7014c98543118816045460d86232956187c30c847b04361a3ca3d83110dd20fc41b9431188f61a3c31194ab0c3e00740118311081a1734356440d8436187c30c8372881713e408c440184fa0e4498543a18c461cfc346865f07410fd6222843b1f310fbe04b858f083a11a43f543df87be09fa1f6c0b7008904c630f8619003a008c38481310b110fa61648d8687c33b1c06d8f5687bf172432085df0d650f5e1a884108743227434b93a70bd5078621684ac80b7016c22141198c462eb208ac623175a046408a86230c3e516409a813b04fe41a46ba80c11e91046608a86230c3e09fc09d8135050241a41bd8d75018235dc0dd89ad2525045638181e10c46187ca2c8253022a072c08c83a1012a0a5c60f90d2874300748f4411983c2007460e411583c200fc311861f28b2094c30c801d004604640e881d3022a024c4338b45005224a42d486b50fc9046601f801d0046168408c8091012a10140a782968233168454a811700520434869811907b2034c20041e1807e188c30f9459003a008c0d581a1032e168438181e1015e04b413e81192966068c1368562872f00947a4423984723bfa17fc2ff060e095a1cad0fd0f0d03a605e80e880e3149c50a4035806a01c21c7c03507410b1e01a885a84eb00d43d841c5806a071210bca5504ad076e6c88f4c836f06dc8028439201106de0db8ff5087e3fda0dbc43b081501f603e856883331dbc25b413785ca0b74858813703320afc14c90b500be0874163407d872e01f43fe807d266a360c03ec33b00f9063614785b281ab14241e5407d911622f41ca81db05c643e425281a70b0e15a403e88c7071e0e5c0dc80af04fa17a406a81b710861c1c43d92150cce06320dbc38f00fa0cfc2b4418d88ae509492e84971ea63c7c4d240d58b8e265c19f40cd99d2063203ec395118e008c10b827500fa0b940488395035a365c911805b04b901f613a82170122072c0e98395118e008c03e81ad02660b548589223019a035203ec32f04ea085c04881cb03a60e54463802305c601f40db82ff058616142c3802900ba227a13ac21703b2072c0e98395071e00fc171940f036e0b9425283a70b0e23fa10bc8c7004602bc05b90f916461faa0edc1ab03b5040e08181658192357a097c56b19522b242bd8c8a821f1fac2c740e1992636ea02ac0610036) (ReplayFast.packedGroup 6 0x1bc03b8c1b1df2072c147868f1be21edc924878e839701bc03b8275039600740fd80d3089e306a0fdc06f047609d412d90bf03f649fc16e827900de27449578bad1b1618042748446839700748d1827f04fa072c0ec888c84eb0b8412dc06f0cc2096c13a82950036517460d4295857e24ec168427580de1ef212dc06f0f7a306c037823b0cc207ec182830702fe0b0c4c2825b04ea0a0401f940e84eb09e44bb425b858608ec2d1827d0a220b5c2b385168477096c11d427182c207143f4834e84b7414433081df28aa096c31f91a104cd096e82886170c3a0074011866103be1c246ab94550eea0d5440c40cd80ee1844066423b84760926368898c8477414430e861700de198414a928704da2fca116d29d1aa21582115c37129b1085e273923e807b3dd401e82170b7208ac1cb4217842e0e5c7b98f69086e3afa115d23f09ce4bbc7b68f671ee200347b9403da5ae170c2dd8217247e4bbc27986f5007a03ec079807700e6140415d893f04564fb44a9823284572c1c04c827e807b4bbc01e83be806f3dbc75f8f69006e3d2210bd19501ee1592054c0a92969083e052802484030db48b941cf8c9200920d6c03f03022d120d3c1a7031a4d0c189818d003a069c95b81ad19f205120d6c1ad0626342c6ca41b7919e0c9418f41b59206300a0d6c18d0626338a0d3c313031a338c1898d0b13a1066e837871920e106360378313031a0e440cd81ad00ee503c60d418d840206b403780770626069c60d85f900fa06d410781cf044e06dc13583ed031906de3ba83cb036e17420e7c6d100de073c37d420f836a1874189806f00ee306c00e80231df60b1436a42018c3a01bc03b831318360074011807d039206d4a4281cf117e3bea0e7c6d10c3a1dd42fc801d00460f2c38485d110be06de016866c836b18743ba81ad062601bc03b8c1b0bf20074011822d1c4a06d4136839105be175a0d6c06f00ee0c4c1808c1a834f0e443dd419b86260e1c451419784762c420a5c2230295061691d827482df01bc34a415d853e1cbc4af41318456115a057c0e901f200740138093021e18b468282670cd6030407480f9003a009c049810f0c5a341405a894d25ce11d43288607015e326ca1c8d0d0ea24b22057c01d004e024c087862d0e7e1d3437980e904ce118c33580f9003a009c049810f0c5a341405a894d015a02cc1a292e708ea19443a683132576326c7028cb9144e0e3405740e9812603a4013801d2072437c133866308be19ac28f81fd021e18b470e86df074e21bc140837b00420b448c082d904b63c64215411993ae0c5c585409391da024c13386630232009c0239189040e17cc0988233003221ba098c02721be4da488993ec8127081c07c80930c2a168432981471f69024e08c8027008e46243a6809301664604928411991da007431685f3197e4602074c027003a03a208ac027021f011c12b40e9a7d64f4c0239180815f3294303868302a2316c3248a9103722eca030c41904cd01762b88b58805b00b40378965067600b602e802d0eea007401185cb19c61874346826714621f6c3cd80610e4218f423085c90da242d4100406188e6317c5a6405d87a60ce403b832f0eea007401180a30c2e18748ca868d03be1bac36081850e12018405780e9072209e42c8829505460ae402e40e984fa217c17140af807e0b6414d860b026609f461684ab2429018600e80230d82077c19c8077065e028c030803f05b204e46414061803a008c30e86170e121dd427c86a5213a18fc14a88d50182017673d9111147501663688200805b007402c8053007e0184037868d00ba00b402ac1a7017100b6030801d00b2185c01181a1032e015401684650302347a030c775003a016437780230d9a03a402a8c1c80b3172c02c8775003a008c3878267120e1abc232861d232a045402e86c103be13e427a8709160e043a02ec7751836263403187450de1016600e8059268a006c1c883d325ba4e5c7c2405980b21dd407486ef00b21dd4074943102fe017413c91f7003a008c23a806f0c2e18741d98709131a168c2c4831306720a8c0ae83c680bb01643ba80e928620074011805d0ce602bc20882e280bb1dd402c94310d250166030801d183a01743ba819b00b2018c8fb8c1b065e008c051870f04ce14d41fd82e3082205bc2518249213a17a208ac039288903a63a286cf084d02be368832f131901c65c980e9133101be03786231b1501be30f861900de01c4057811503761eb44d6811902621a3c92e8703189609fa098c07100de099c1f980a6823301c4037868d0cbe1eb4053839d214d02be30f86230c3200740118bad255e06b408c825100e201bc30f8619003a02bc347840b014d02be3118bad023202bc8538013255e0944189807100de187c00e80230d2e11d4133925d04fe0a04130835706d21afc138853920d2503497685af29a61fe43f887e3026215546cc84a90dd104c646b91b5136e48044c041198232187c3118619003a008c9578131035b1d3477d865f26e504c631192af023201c4037861f0c32007401180af25de429c12b801104fe04c434788fb0bae09b431f8e39046504c613f8a87255e007405388930f6e49247a98cb508aa24da057c07100de187c30c87ad135a1a3c352837280e3188c5d6861f218a01c403e8623255e0e8430c801d0046))))) (q (q (q (ReplayFast.packedGroup 6 0x97c04991bb04da01344188300809b097c124804d036a22c43d78161117615ba124c621218e144407f40e9818e0404124945d01d20a62124c6f5232105f6a42910e800f00fc01d830f0492001c140838516fe05f4060418f8af61d220bec21d04ad00d69a0837b17f9001e124830f0022005c0098d97007600fc00a831f22de0c143638035031e115419483ff0d9e07fc24c80d324ba3be412f8621000e225408687c702f90ca601f801100760c3c124831f22de0c143638035060e010c026418f802200ec1878249063e45bc182803f0d8e00d400b8013107e010c1948f75031e3d92194c01100760c3c124831f22de0c1401f86c7006a005c0098d97024e25f44a8898308d6266a183c235060d063e26f8994806b0044124831f22de005c0098d97075220fc01f812706520cac01a82af14ba14e40c7831715420d145fa418f939a0d145384035875e45bc1d4893d06a224c44a2892d0a7225242bd80350cea063a1a8d16f07520c5c4a5853912f60d162bd91d50e910cae0088017002620fc124831f22de35548b78a1f0a4630d2194d16f17f22efc15789328233280c08c8b16863f004400b8013107e2eb2180c30106b217b2124c30f0022005c009883f007600fc60d831105020b5c124830728ba338c8c84249a1a6092428b431180de097a187c03f15ed06962f481a4860f2d946d643059142097c12b85f904650c0e6a688e48527363c6af419f82ca0a4c0b9819e85270a4c1b4816515660074565876b138a29ec0eb87f910a22f04560827d04d21ca48ef8555257a2b22149c165156600745658a7b05563d2c1c98acf02ca2acc00e8acb0ed6271453d81d70ff221445e08ac90f422b020cfc0c715660c4c00e8acb17824f7c3fa87dd11b2067c1498279016602b42d190b520c21d34106821d15361b2495d8ac485270a4c128824f0ef50a4e55980c7062600745658bc127be1fc43f1876b24ba0a4ca53826104d2194455291db158e011c03a8303159e0cec163832d159a1b0c54d4303a94e1cfc32b8ac12776099c1f28ee4833f0a04056819f008d05ce1b483650e520cec9738281114e05cc0cf877a860311ec01242ff8da20dec4c782c106c625e48f286fb22910af6958876f072649ea07ec181057a24fc07e41f19eba3d2c38c8f5a82eb35e40b2c1fd02ea059419b80c388ea007406180c926a905960ba847503fa08d40b280c282eb07c417f875d02ea45bc65383370656007c59c8bd71726174c66742ff82ea4a2465441f182ea070e00e8ca482eb07c48b7928903fa00741c283370656007c14080b502ea290451f8a43138a276c50389f11bc2070c424417588ea05d42e041f1a51200748b781f1066e007c2938caf195631dc59e8b970caa0a84309423da17a19044044107804a3d4a002c23d02b61b9417483290fbe1f84083878d000a218217ec23500ee2a8a177c06315610b7e2fb829a85a338a446842c9862e25ca162c99d19560abc61c41bb97a22f642418bd6833322cc5194123927e03bc08d40db802a429c6ad80db1eea3d942f28f030212114c589411384f20b9206dc4c3002a255478193e302460b8203cc1cb239900ae2fc829a800f001c34d8f74800f017c089869b04a606ec9868207033200a401f8235005601bc2fc82c9160e3c947b686a105a21b7c31285d91eca39f434d8ebf01b601e400382c485a3448c7b242c98d36094c11a804c83334c340dd811300be07640e481d10bf20b2415e82d103320b7c1ec4199812e094c037805f0d36072410391a10332009424a842485bf0c1410e80c107864fb2168c6891a290b2698681bb04a61a6c1648ebf0f3e1a6c11a8253261a3afc0dd82c901b63d9403cc69b1d7e10f434d84d90f063dac03c8edc85933afc04182c59cfa3d9406d85e510b906ee34d8f4883333ed4a0e4189817e09c2035c5c50b7a0a6a001d36d0ec90006000868f0d1a01bc16485e7102e004c1f1919503961eec13f83570cf60f2c45f836080030b1416485e7102e005c009849b04ce02bc00086a3144a3304a5790c70006108201bc76f0cad000e1f192d7253e1ae2000c49b04ce032422880af01ae0b1436f82c90bce0f8c26188170056005c00892d70376465411a861b27d2095c86f903904fe0b4425781991b321edca6392dd271217fc11982e71f52000c7f180011e2d000e0018001006d000e7398f270a0e3ada000c15706521f843ce878d00060004035818885a3126c13f826105020da496b90df04ce03249f48bef07c6205c00b8013002206ec2aa84e7265a4a1c20194af0b92190436586b30bf60f7c926835109fa11d49988a2705a231ac1e842d1a4c6192463742c5858a0b262f3881700264654164829b28b217142f982d11a1e21ba168c7bb0bce0b2414d868f05de0074a2c88170026465413f835724ba124a164c5e7102e004c8ca828104fe0b240ef868d06764f4a164c74706ae08ec6998d0e858b179c96b89b8857330b4858829880bb155c5a0805d16b50ade214907885630ffc98a429fa5ae16ec97e4147828e38f214dc62b00de18920dac1b703690a5e0208c82852b4a0c31842758e2e3dea12dc50328b234dc2e881de83f71ee408382b124e5072e0378077183608ec0e5873d0bf2096c2d1806f00ee306c11d81cb0e7a17e412d81fb1759096e4c392ae83f701bc03b8c1b28d6) (ReplayFast.packedGroup 6 0x3962f680e5247e531c58384f2851f3d6c21b8f5083572eb40d5828084f703dc29c42278f6e09fa0fdcacb12a20abc55941b994e2054450041778bf20a6c01ac393006901e600e8c1d00f100d601a85bf0b7a4b4434f81b904a20a0413e949b02ee4c520dcc1fb0e5a0a0413e85bd006a4c54147949b0d3e4b442df81b902ee1a6c43182e3002e12e46308e590d2216043d94177901a49dc0bb41fb83f61cb496880350bce16f40dc91ad050209f4a4d805305ba0b8c9e58c61226a0bbc11387050b02210c47f422798c21edc1ac830b115d07ee34f80350b7e16f4431880d050209f4a4d9315044e05de13d80170e7100d63918383050217e416f90490e5a1c1c2de884325a20de477e862d018205dc01a81fa82ef081c24d80f901e202cc42b887302ee018ca6342df8e0e0e0c393403584a24c3c2a9828104fa01ac01a931484f70e4ca0740d58d1a0074011877100de035411d86c10f7a456c60d427783ea0baa138c75f0ae20bc20c2c16104e246640c2425d814a068212ac9671e99094e110925c83f704dc7a941d38c0a3d5a095cb2702562c120e3cb0f003a50920d8c5e705bd05764e78e9f1011047e0e981c70302047c17141138a4e2cf205cc269240e46841338698812b0ba40fd90ac80a7097413b831f00a601dc01c92ef004e09544fe809702ba02540d89152812b009c1c2875280a7097401c8277063e009c04a8f5300ee094c12a862100a611fc05c911d1769014e0298112812b199412e80270802097418f8277004e4bbc04a8279173609ec035805305364dfc2fb8743075a057213dc077004e097404a8b9b063e09dc13c92ef0c3609ec0ae80a90c82423c2f8427b804e1d0a12ec25d063e4bbc3de82531dca09fc479809f0c8249744374277804e121a12ec027090e009418f8f5282cf07a42ae816683c3004400c822704b905767a981e10049034603780d102ba08ec13b945f27da234a13bc0d102ba08ec035806f23424a0c237809f23360b644c440d1870e09ec32f806b01a201bca4d827d11264abc13b8711067d09ee1c3830b1ea60094035827b0502465445743878eea430c34b82810616196c8ca90991ea622bc012415d85a601bc1c2815d06220e1c3ba90c2870f36dc19f431180de4844188415d803a0e141b4806f00ee0c2c7a9802502ba0e1c189806f0c2e32fc1e082cf00ba31aa1c3c06f1b8e0cfa1bfc2d900ab015414042ef804a15e47a540d381a2099c11d827d01a609a4037925d28b2218c17140d38502526c00e80ff23d10346177925d04760a0403790e1240e1e3c06880d30e3a23743308d57003a143c1bf81210d150dfe6168cde85df1c7411d86611aae517c9f942979dea099c03e8281003a526c14b91e904fa232c03587711dfa0fac470931518be497417782e286eb007401186eb0ce50dce33b8caa86cb3f9c7ed8fe3088a12fa1b1ccab064a30da1b0c01d24150d661ca810086ab15f446b404f86461824a6b83b90e6e013a02ec35100fa01742bb8b3e80bb2ccc1a8855500ba04e43768b3486a32ce42b98a7a83570b642794131846a04c20a5c37b058223c41cc814b007e05dc5cf8738834315f40ca8371246504b67ad82471d11015607f803f00a903fe09c8bad03561ccc07f812d03561ccc0d08961080a101a1a2c23b01810cce2438f52865710ec30743298052087c462429388ea0a4a18fc0270935040e23a8102862301bc3e0430f8ec6333a183c0110ee50c160b2874081d303a403b41e583ca14820ebc76b03ad0c0e00e8daa82d700840b54301804a326a168c39f098d0afe1d583a4853310bc326412b854a04aa11cc2391e010926023833e845b2e048df42138ae25002105c75f1185077e3678080831f0dfc5e6414989363d4a09ec0250a79048e0918d8a8277048c0128a6b18ed04de23a813b0615048e37a919523064c3497780010bce048c09b873b0ede1dd409e802505a22934510855f06d246d41169330827b1ea4243413b9b1e121a09bccfd2661048e37a90a7002a4c342f3877723020b842af8333057e0dd2070c6491151002e01c809713ca009c077807301ee03d40748d3f04b200a400580e10f6e42f406684b302921e3a070c0e102464ba485a4123824617142e6885714ca084a091c029083e20946c785b50bf903a607a820b0245033613c8b1480772bd419289cc802f0c3c00b803f0a09005e01d80cd04ae001c074813b043a04dc01d80cd04ae00fc13f813b04da09a410e80e904be0c443108793002e001c13080130022049c41f8d97129a3d24637817d025e1d246ff8ab2827700ec066825f04ae17e400b8013002208cc869883f01fd03a601f9068819b00ec008818f01ba22ac8e6945d019a0c0c0e5862c819b00fc14082d7027600fc02180070076063c06e88ab002251748698f4904fe383c00a8dcf01d2033409e84bd0fda1dd470e418f807e0a041bd853920d2004400b80131b2e20fc13f8261000e049c7a489db166629ec59f8b1901d2253c0c7407980f2306a0becbf9142a0c5c5dd40e9807600fc14090df24d20b5c41589d0809b18ec31f81de800f0c3c00880170026365c41f803b008600fc0938007003a0a0486f82d7009a08d46d68307290a18b2026d269009a0302049c06b10dd0136140839306f60da4080847521be49a400e8283018e13fc0be80e904ae)) (q (ReplayFast.packedGroup 6 0x1fdc43c8b5d08ea4104342403d8386056c4a684750556017c0318321139628cc1b8803c80c70aac0198475025a330a02fc1c30c9231ca00cd2ed02b6070c00880190556480a00cc237129a11d400e80191c863c1200cc94d046e2e8c39a86510caa00645d891e52376308413091c115e1006665492030fee21e423a8cd1002b192418040118386056c4a6803308ea007400a8a6d18c600645d9846d0caa004406d8d1104be0c9423e40198066017a00ac1c30066005400c805f818a043c010c21f014100660ad89cb157225340198475003a2a449de865500322bc4a2880610c0e2a7c18b8f048033272c23a832515e6192456040158386056c02080330022031406d825f2726095c2fc80190466051c02f80150042337403180f101f212e40b584b3057613c42cf40638066097c303815b129a11d400e828106d203da02fc1c30022031406d801902220dec01993931f6a09fc6bb836902b62534020805f17d61d74324857d135a1e8c5bc405f9dba0e5a00cc03304be0064049803304ae088c3d7806300be097c0ad894d014603e430a80af00d6099c181880921fa255c0bd8b790243038401240db8066011a062c033106e1ebc02380178066095c10f825f106e21f44a980af175a005c41f80da802300cc19d939304ae00440e481d900be22e4701401180665144057833b04ae18840ad80a10022006c062821f00c6069430a830302420dec6e2817b21f9048630a80f9008200cc00e86910242150c37484c510ce296c5d38a86834b0a041bd80330676095c0508063043e514413f80af003a35dca6340a180c200cca2880af0676095c9c9861b0c42056c11980c7112a1b2c00b801505960b8409a928713cd005e0208033019e3ed400b804480c300cc19d8257272651443108041003a1b4411181470eb208941618fb52072039413980610141066e00e8d130a4e29c20aec2131581056e01981b2814316c405040e58d0e039402241518a6612342534125815e465a08bc31716e5027652189c5143e0e3451e404380ba223c4f18043169502560199289049101969988cb9144e11d48f3801d129a381404a857d06e208b4652405580ca04ba020c04100aa00cc023809d02ca0c4c13380c9000211d472f8117166a372c40841178066010486f82670192397c04e8055065e000402381650626115c04d8ef912c24cc45138e05012a14e465c409588ea0074324838d1949010604e8055065e00cc0238267000203e48fb8041218a16ec2de85c3022e21c422b809b0eb6057404a8cb90e2e074a08bc26700662cd49fd80fb8eb6315c7da409d80aa000401980fb013a4c04275846681f701540b280330491026e0968fac80ab00cc000825f00aa015e248920280ab000437a405188b6142c865850d0dae07441ec404383de06ba015c01d06ba026c38994a7006a1e4a002c0051efe03cc0159301098613b42758f79261a010c0288fc91f8e3f147e086e10bc21a842098883110a1e044368f530cf2192a028d30109da130c2758f7900864c343968f530d2a014483990750cf232b2028c0431f3617bc2ed86e11f2e19fc35086d30c19010e38d819a805700ac98084eb022d00ae01586f9008e0152015c04307ca010c02880fb167a00ac12f813500ae48d4088c7331f6a0a0207dc6df022100167bf800501f61b7c16c811180561b9a07dc0fb0221045e3008b3482234c042768f9902720e4c36e402b8bce00aa07dc04305b2014204ad13b214e21aa028d0a70de900160798f7f000a0b6437a86e704b22cf2002c2d905ae465497780511d063dac79b80051ebd014697785e70c0e40c47568fc91ec2429417480950dbe06c483180510c6d02560ad80950222242c83640f79a0208a40a889fa81e73dfc07980fb05b203da07dc0f31efe03ec17e80f70e660b542f3890b04b503ee7bf82fd25de0b3a07bcf53048a4bbc12140f381ee08d47bf881b15460b3c2f385f901e503de7bf82351e1203dc7cd92ef15f20b3c741860322b63e7c17382fb02aa1e647af40f78c0e1fcc55186a7048903ce314823b0535039600b8116813308643e6407582ca49a2039c02500e609fc78f82a30c8a1022039c07500e60094189828120d2503429c837b0c5e4f1413f8d770f6e42f46c3864111c20a0c2a380990676094c12881a50a2d026653f8b2516a62c6c4ae81e90113058412e407580e60094189828120d2503429c837b04fe35dc47082830a8e164c2698353011230ba039c54f004900f62be822c806703dc13f820900ee01cc03a80f701e603ec140837b00661d5c04f8d8701fa1a9c170403381ee039404c93050236049401380f700ee08d403a80e5102e026410b9305023606ac25d8033085219e41b040338bb23ec485c8ecb1f461b8401984d10a66055c441803d0f021a9c2ca8f3c83570a3c75e411b804e01dc25d8d8a81cb009c03b84bb01ca00947ae93391eb1039603b80f701f603cc03a807304f61fec04c811b04d603944d6411b841200a43c88592813301dc07b828106f60824039807501e603ec04c802901fa046c15d82e109e6132c35383e518da361c10d4099804e01dc25d87fb04f602640d58a6b0dba3d5a0d5c26b01ee039683480c0813303ec62c872500ee03dc14082d90d4e09ac04c809f004e12ec3fd827b003a099c1fb80e51eae366409784a90355) (ReplayFast.packedGroup 6 0x46d441b82a513d9006600c801f870a30ec009801f02b60e144a68369002211d4010c6fd042623d4560401f870a0dec5fc401982b60e144a6837b06d2004c008803308ea006400f838d0aea0c4c8da82a5118200ec0308257004227b418b8b66807711d400883690032007c2ba91b502b60e144a688c100260a9405d838d06260dec00a804100662bec08c86d103c2051c3ac82c31f6a254c072401f8032056c1c2894d06f60da40088013002a11d400f8a770dfa057200fc369002600440ad803308ea0ceca2882570c0e00840ac8a8e80330da400980150022056c019847500322a2c19d945104ae181c0108159152d00661b48013002200cc23a80190626007ca28806104ae181c0ac8021022e280200fc36900320dec1c2801100261da400a815b08ea215458f816113d2055c700851d21960b4445b4019802a004423a8c6b0ae62d2419d839680270054008815b08ea007459d92b5129a006400f836906f6004c030803d007632b201ec01d159500ee00e838d0aea23045df4013929a11d400e80130076066c47a801d1432149c612401388ea00f4009401f802a007459d80330e660a0407880f9016602b413e801f04be095c2fc804305da052c42b823105b9010e00a801d167600cc00f825704be17e414080ad016603e407880a30032004495a88bb02b6253423a8aad008616ac635884b0f4a013c076803b106e06440af8856809f4ad400e806124c5010e00a801d167600cc00f825704fa056c12f85f9002201042aa929d025e149c36e80610c420d1c1a184ee807b31ac29386dc803f005400e80db16750066008801d002a2cec95a815b129a11d46338a2d1576240443a88c11802007c19d8018803f0dec019828104fa03e405182ed0022007495a88bb08ea097c12b814b0ca6057c118949921cd0056008815b006611d400e803d003e00540218c67145a2aec6f0884d10921f743f1804f00aa30041bd826906be418415a82c1041a0bcc5e54055925e46640f5404f803e21f411a801d06260c544b186d103c2051c3ac88ef056a37a4600404380aa0054008801d007a007c45d815b129a00cc23a80430b5631ac42487e3009d015600a803d003e056c00e8aad11da4792027c01f10fa08d400e8313062a258c19086d103c2273453881470eb223bc15a8c0e80870054008815b003a010c00a803d003e00740ad8555009e00440208475002614742918c8d09de009402a85711a05013e00a8011003a00f400f88bb02b625340208475009e15545d781bf155a0edc94e812f0ff2147442884ef00aa340c1058cc6809f017c4474015809e056c01e801f129a004423a82670cd6479400a8f5b06021ca433887510c2646d461d4015807a099c92e804f003e08d4008815b08ea024c00a891300ca366409784a90c01005601e804f0022007400f88bb02b6253423a830d0b56213c43c8685002a018a049c03d04ce19ac8f2804f0022007400f88bb02b62534020803308ea024c18685ab109e21e434280630c920442049c32104de29ba027c03d003e00440ad82ab009e19e423a826718762acc335863323ca2fe2027c2ab009e018e01e801f1875013e155815b007a007c4a6801108ea00941868649207e1cd4328916923ca1ca201ec01102b611d400e803d0ed2018c0498075129a028415582bf12261fdc43c86dd0a4e013c668830f0e2e2802050c76908ea253418685ab109e21e406280a105424d42050c475014203142938b890caa184c62340a198d20c3c5c5409380c600f4008815b08ea0c4c9348093061a11d40ad8011007a018c1899269012625343b48041006616ac4278879018a374c19383fd18d20a84050874b06f60382062c9ef061e28ba049c2ab06460c84683854b2369018e01e801102b611d4031809305560c840628a01045626f2062c06301260c8401e82ab0626056ca4b894d046a004423a865514664a7430991b510aa0bfc137409380c6056ca4b894d007a0044020803308ea024c062865501ee20f4309811197f62b040508a3281ef03140498063292e00f4008815b06f620f44a6830d01c3195430983410ed211d42d592c9109208fc3e4883b051a467c14481c104c21e146c491c718810316031831302b6525c4a6803d046a0044020803308ea2a345c589ef06362da405082ff16e902866f0884b110e1e942ba80a08127018c189815b292e253401e8235002201040198475003a0a8419a829d1246024c18d8de116d2212c3d2888705fe2dd4050c36f0c6607ac37e81612702246c8a1864701461cc40de913c80c7056ca4b8011007a11d405080c1111e30ec23a894d111e018c5be40a18cba2b3c2b98c7881270cd42ba892280c71954309830080bf00748da83211c25010e1908921139900f623a815b00220d84a4b801d195a2b2c51f8c3706420e3200cc52718c9004e00e89cd14e20e34516401180ea30d465480110386056c23a801d007a2a141b8801300322d7409540198032010c1bd81f0808700640098011007a056c54281c308ea2e0c58e91c104c246840218b42803300440ad803d150a004c0ca87f10fc6070c4a6801d13b224ec58e920104c209fc05180e11685004e008803d11c600640208033003a0c4c0cb86d100be27640f081470eb20b0c7da80e5002604944c2405f80220c4c0ad803d150a00640e1801d1bca))) (q (q (ReplayFast.packedGroup 6 0x7ec01d8051008e498c75f4051843a229492583091902098409f8188809f498c1b1903326f2444a023c20f000d010e1d58007055e2dfc47c8041a412008201ec36d06d632b403e8aca800f05a4003893b12f9001e1d5803d03f6010c4cd80470146001c090899e800f011c1d5803d03f605841b580210086266c5bf8393000e0c4c196833b27be25cc0208141258e0bda003c39305ca001c6414047808e14e44cf4047875600f40fd836b0086011c012857d0f4d013613091d8808f0eac01e81fb1336010c33e88f5133100f61d58b7f02d2008c01e897d008e009201ec6c7016e00f2023c99b00fa267c324839100861bf41b680470626047413a8204808f01f44cf836d0dfa266c32483ab0042010c5bf8169268e001c0998139019e35543a6857709620b2408e4043875607bc010404187560b14003812716fe05a4011803d008200cc0f982af17ee010c0fd836b02c250143fc87ab041e062a020c3ab058a25cc4a3804112a2010e09c80428083008c0b483ab16fe001c01e897d058a1b0c9e781e906d650143f88041019e04d4021c0210a4a3552020c651058e4b9c4cf403d84d20dec0ea8307019500ee15a836b02c247743f487ab1282009201cc37b028605a2019cbf9055e302a018c05304b100ae01480c100de40cc015831306761a54983893b08ea0304012826724ba08349768031194e2f5c6548a3d14163022018c0310a4e30341008cae806328541008a42805701bc01480c10cc2325401480c100561984037837b017100ae0158029018201bc0b7826724ba087c0a2825e805705bc0378029018240cc23a802b00621ebc9fb81b511be23d4458403180520304819847504b2083412f80290e52159404e827f04c20f440188bdd187622b4657402b868a00a6014802b067a49fa015c02900de1af2014c033211200a4015803b293e00e2014c02b066200a201dd22d005100e6015803309323024653905b07120cdc1c2852f159232a41b79014805745bc019802b007245e2015d089245a00ac49b8a1503ea416c1c4803b138900ae844922d20b60e2419b83850a4e00ac1de8acd1f2632ba01dc8f5148500ce82d838922de00cc8bc802900734d6401c82a723d500e6293899c8067491c0198037948630646574033a342098492e820d114a00cc6538c09159228f43f38bd6806746841308487006300ac497896d159900ae50a8527181900a66528999054e2e4a010ca1f147e0abc49b400d80a6095a002c00f000a019c080800f1ea60094056800500ce0074006827900422a8c33f8b3b002e097c45781650b9e0302010c00f000a019c00682791ea600940569195115e173c060800f21e2525c03594b0801b003c7a98025015a02d405987331ef205d400691951efe030413e8f9d115e09a413683f5217a19149dd829505621ca401a81a2801b05d40078f791ea602d400280671546003c92080c1001a05cc12f4019801e2ca200bd1950ef50036060943b0b6e2432002c019001e005c7bf8005004248fc00684e71d8a3e742258f98801b003c7bf92ef1f363e747cf8f97001a3e2414f8f53271619e4996836080430054002c00f002e3a0c0078f7f218a170c2ec85bb23ee130c8ca80ad01e6001407a807701de03a449f8f5302120aec7cd867f1f3a3c247cf81a91f2e1b840068151093e3e2429685ef053e39841bb80511e6d005e1ea80170032008401c80f500ee03bc0bc80b5015a00ac0188207049e00a4005c2bb001500c61ea881b004200ac05680e9001e3d4c01380d7296a03347cd8f37050a3d147ce8099056500ae00788ae8043003c1ea80868033003c0834017801e3a0a00ac00f0201004e335908c802300c41ee400f80220e4c00785390021003e00a801302b600cc07880f9001e005c43286b0802f02cc0098011002a003c04a92e725121ccc05683e7023e26146b8872d002e1a7c0ad801d0b021a4497c9211298d003e00a827d002203e407880170d3e1ccc973815b008200743b7870b108621ac01b804d0f22531c380802b001e3ed200bc011002a1cb40098281012e4a242a08843012e03e4399827d016635c411e4015802a0af40084015802600743168056802700440198393050223e4056815b016609f407c80f10e664abc5d68a950e5a0434023858128420b72008c01700220a0405680b304fa03e4078873304ce005408a80af04a20b940c080fd035a0ca40094015802200cc3bd401380b62cb2008c15b002a29ec00a8b3f002211d42ba802106e246d40128475002200841c6831306e23784427887902b60064a4b894d00261da432482130e6a41043404021802a0064a4b8b20803f19ac8f240198022005400c8b3d00ea4bda00cc015103a00540ad801906e22a2200cc3ab002a004459e815b08ea007429389bb071a15d41898b0d236a0a7400c904700790066008815b002a0eac021401786d2056c1c2894d002e004423a8013002a0dec00c801f004200ea021c94d08ea2cf429388f51375005e00c80150022005c08989e8802f007c00c8369002600440198475008e097c303815900862edc53988371192005a021c033008e097c303801f0032056c1c2894d06d2004423a801d0a4e06e441b8319002d00ee01e803b1852149c50e403d8226275a01dc03b155e0e342ba81b5236a20dc9ed403b8a4e27041c68575036e) (ReplayFast.packedGroup 6 0x10c0b78475099e0eac00c800300920db40238c048093000c7a54047a3ce3022021c4cf072216ba020c4cf281a16ba01ec03102de11d426783ab0032007400183711bca0e343fc899906aa31ca018d12b099e4bb2013c1ed143d006e23a8694802b28fc65280150a46323200ac031000600ec61b8007001e441451f8015193e1fec0138cad1596058ca0b8ca50eda006c001815306d21cb200dc01b195a01040038005147e00c461b802703f2391c0ce803c8083000c01dc49b0665006e00d800f0935006e00d899b000a0c2c51f8ca5122a4b9c09b83610a3a325c9fd83f91b963ed43d4401b994a000c6768f52802b00546528ced01ae006a00ac99b00ea30dc00a803b195900564cd8a3f000a00540b8803d83f228fc0028007122a32941858e4710ee02c40558820807728fc65283610a3a077c64b402780062b2c00a81ef0ec21c541d58d0d076e1fe4002899b06aa31d200ac1ef0ec2000c38a83ab1a1a0edc3fc87ab1596245423a80151446009c6468ca50a4e15d45748cab0a3a064c0e08c9702ae05549fd847901c605344cd80071f6a26a2013c57b025100560518475159631d4052899b000e0402005c015000f002c001800f0236029c03b800b000e09fc127828106f6361a003c00b000a000c013803b000e0b3409d400780ee08d40038005004e007437a8017209900ee001800b1e92003c3d6802716a2000c7ae8f4d00ee08d400580050006009c52883db1eb22004371878109ae16b2005c077015a03a4013800b1a7e0bd4170400b82f200140018027003a00ec8fb92d7007a43442dd85c31f6a002c149403b8006009c7ad8077049e08d4056800500763d340ed843b12120bd201ecf591eba3d6c370837280773d647978f5b1e9a19dc1954039956e2c0c18e403596722c84705890d236900ce1858267001900ae95b8bc7003100a6024810b0ef9008627383cc8037000c0a44019a55e4a4c4e88abd0ece36541898e230e9e00749768a99017a07cc00b814f0db6000c00c82711c6e09dc5d683690aaa156493a872d1945006600e92ed1532028c052940d138a0c945664017957a274423a8017064a00640b792548033007450740178332274423a816f0911004e0f381f3156500360018f528017006c9fd8402800f002c0ba4003800e000c11a800d018205941828490801b001c0078003046a01dc9c6816d016602b4002830b24ba468423792830f1e1f3c13690fd168a1b6c25a850e8007003414080070056098400681750182008400280c7001e474c00e802500060c4c0cf8017041a1a9c08281e30052066482681c7002609440b981bb003221040a088971815005e002800f23a605d400e925d01524d540b98e2e8007001c00681750182001400e800324ba0d9c9aa4003800e00340ba80c1004a02cc015826b04da1ccc0108005001e474c00e8029033241340e3846f0f1e000c10f8825152a06ec29b8317002e097c47387290aa605da015c007001a05d401c400d800e003c00680c1006600d4353810104f200aa01ac007001a0304019820d003a0084002800f23a60e4c01d8279006a1ea40b68ab3159627149978dc1206d00ee003800d007300ac0604035800e03041b4800f003a098413c87a902da44dc99781e3006a498c0be8c6f0072090201ac0070182003c8e9801d07a2490c45d8a3f181630dc5ec83b502c2050443f4033a4ba00a2015d1a100530c2c0024021800a007c185400d800e002e948873f02ca07f4007801d000a030c1c58103015a0c2c989878701920414005893e800f001c006927f000e0084629800c80430dfc003800d06720e148348297232a001c00692171451003600680210f12001c015802124060aa4976400d800e00ac006899880430d14003400d96720aa461a4007800e00a4976802916fe0cec0148b7f0182003411080070086008461d83930dea00d44294021805201040fd800700762f0c0108141130607b401e8bf9045e00cc0238029008207ec00389f6808f1bf41b7818501b20482021c02916fe001c01988f91876073c0198029000e2dfc47c8c3b0eba010401e87290aaa07ec4c1802103da1e8c5fc404180522dfc060800d043e008c1c88041185a0b92020c66d04d6365c9a3403d805224ec060400d80522dfc42c802916fe0cec006403b805203045bf821d20660cb40064029a2de00a4901803322de0ab44ce89370a4e266201cc0df184d00ce0038c37006345bc905400780460eac0b48b7f000e07cc1578039006600f40218cad008200c43f187f111360134136804f004100c60208007055e0eac5bf8169008e00ec018924b23022fda018cd17052200c2026c3ab00a100ee011816907562dfc00382af007601040238039006600f40218cad009a01469259262809b1bf4130827924020d2c56582b505720b6a023c3ab000e00e401982af008632b437e803d02d201341a782612342320405f816907562dfc0208007007200cc157803d008632b437e804d03e61d841da87f90736011c010404d8082001c15783ab007200cc01e8161159632941c88ced09364052023c1c5069e0504130924b17b101061d58007055e2dfc19d80408077001c1578043195a1d841d58039006600f40f9940d03f600ec189827f009a0ed201dc007055e0e6c0b483ab16fe07cc01c8033007a010c65686fd281a)) (q (ReplayFast.packedGroup 6 0x7c01684750062009c19f401f803e00b460d87750062438401e947d22b5007e018801f008e069c03c401f8d2a11d495b801f18362eb426180310cde000c01380391df23f6c7f392af053213ec28589871fbe0d942e292fe803f000c8ca80dd232a00c45358b3c803b00b45d6401581fe00fc16c80488027000ca0c4011a42e503407f806b0db24c52002c0030009003e1c882d90006010400782d3232a0044780400f85a6003c00182d90025003e001800f04a20b6402082351e023d347ae8e7b1e5e1e2c2c640139eb2268412a40119eb239ec7a391851eb9003e001800f06260dec1c28393165e005453d8b3f16322c840098088801f3d7416c8f0100ee39ec13c801d001e00440218f4d1bfa0b4c7a340119eb2115c048813105ce0bec2ea8f46801f3d6c03b82d91e0209e47a0800f003a008c01d8083012e3d4400f91950021007e1e48e7b1e5e012c780802f0c6a080c05180211e9a007c2178028807701dc73d801d001e09e47a082d91e02008c797804b005e3d6c31a82030146010c7a6801f078a004401d8f51085e023c014cd5325b62b043ff880b0052483c03681e7011a178c240838e80774bfc2a0863911d500467a683c51cf6007c7978f5b0bc218d41018f550d4200443e287b504221f4c7a880a909ea2e3a008cf4d1cf6201c00840238c0e3d6c31a8555062608348e68ab128ba092c1418f4705ce1efc72e87ef0fae1f5441787c30fa609941318f510dfe020c35b92310a763d5200fc239184613947ae400f80ee0b6413c8369001e00ec00f804301063d6c7ab8e7b1e823c047a88f43040600bc1e484331582061c0c18f5d0bc21c5c48c864f0a6221a4857880b00520214132920f08a2385c32c87cb0fd2008c10a834c807713847ab8f5b1e9a111427c8c6c801f01dc012803b001e007c0269195056e013c59d83d3167a1b847d5404f8cf23ea2026d19503a5003e01d802500ee0b6413c801d09f20a8c00781d31a8a4734a2e804d08ee08ec28b86691add01368b78bac801f13e41518a7f001e079c189837b070a477c58d8b2501122d4a01dc02506a201dc16c91df0076007c8ca809b085210cc1238e80807713e40974005800a00ea024c0051905010e00291fc8047001409e4007800e374200fc005106900760028c1c802f00140ff4015800a2562007c00512b9002e32f91f0800f008c002c005003a0052002c0050616003c0038101000a007498980c9000e003c761800b02ca001400e904d002e31cc3b480a30192000c0058005000e003c2d28ac1137e1b146c59331180a4fec41383cf067603ea00bc00b02ca00147788313000622cc4ba87f10f921fe43d58483002e007c5c98655003a001472580a30006010a00fc01d000a005c72580a30006007c8d08c09120a09e41b5843f1fe1010e0218c09120a0dac3a8843f07263fc2021c37b003a001472580a3001e001c9208005116607bc001800b02ca0c4c13e826105120a2c10681c1021e0684654869d0a91002e934800a802f001c1c0400b800a007400a80030016028c05a8e4b209a25343b58043002e0ee43fc87ab009231cc2d28823180a0d246c54049803a00540028483016a392c0248005038e0074973813707260c2c0018fd906d6302400f818f172648447d981ba8093000c003800f0eaa073200bc005003a41340cc8017064223e4a124043800a00740059313209a066405680b30086011c00b831708b206ea023c0031e91010e002801d002a002c05a8047209a4c4c7258199015a02cc0518003038e0c840eb87f90f56010c0248c791b164cc447b8a9508f231c2024c01d002a001405a80a309061d44482837b1ec5011ea1c84830a7d010e00580b5000604bc4664041800e4c2a01ec775178e45248c78058806b077403e801d0726145414b8753005a05dc60d4027806e485c01a8a1f006a00dc90b80051306009c61a80311642000c034807d18761d7c28e8c31007a03ac3ca884f0b56148c2649249185d00f600289830a4e30e405e823b16f900de4d58005006a2acc4c180311642000c50f8069006e33246154037806a287c5598c35001a1e544278de10a4e30ec61c80d50ded00d60188003000a0eac01a8037062601041d48b39133228f4034803d0f2a1fdc1dc832f0ecd01060188035167200144cc8a3d00d2236c01b831300060cbc653808b0ff21e5c1be80e6807b000c5648cc918e500de01880350006001403f8b39133228f4190918c806b00d4006803d006a010403e81f70eda000c01b83b90ff221444478035255e2eb42d7808102ce15cc6384041800600dc4478555227600d201bc035075600c4006831313a203546ea4035800a1db401b83ab0062000c01a89d1009100d601a86d100820c4c0c68bc6808300143b680370006223c8f3855b18e2000c002876d006e223c2b691e718da49249984035800600143b6803704560eac0188035138a0c848f38300806f00dc4cf403d81aa0a1a01bc01d006e00f40064037806e00c459f81f307560074001847518f2290c41e8069077237ac3fc8c850f2e33240208cb919c22b3c65186cf09524a7c2c1845d0a99010663c800319524c8401ec99f18f212146544031806228d42678036806300f4018876102de11d426783ab0032007400180410146010c49d80470093479c6c54047800601c2021c031007a) (q (ReplayFast.packedGroup 4 0xc411d8391006e234a000c00d000e003c008800100050046007800d000e153a006c00d001e0a041b4827f04c230ac01280090626503429c837b158207941d887f10fc60be463c400d801e41a2004c03100220022001c003014d001e0068007003a00c40e580130622006c8ad40138022001c60d400d803a001c008800b0006003400c8013000e007401880110016003460d8017003200f40018c7318ee146c25f4013800e0052006c01d0062001c0058123001a071c02e802b0025006e23a8026802f007422e8694801b001c00880dc800f007432f8007001a1dd4349400d800e006c00e800d08ba001c00580312845001e06880010022001c007828105b20112003c00f044e0084018801d003e528c20b8007001e0a0416c801d01a2000400f806b001e0a0400b8d63054631b403989de802f1184404807b0776005a010c00f01a20a0400f80010d1e007422e865f02fe09fc04f87b706ae15042a28d570a26093200fc01d0cbe003c1ba823b11d1007600783f28033306c018803d003100560078ef2802300c403b400f806201dc007801d0045003e00f80210022003c0694011803e003c0108023005a007c8ca806b04fa4c5401894a30d1e1a3401a801509f20b8c220835b02fe17d40088b5e8047007c06880218d2a008400580328043) (ReplayFast.packedGroup 1 0x280030002003c00480310066002c1e9833f0c5e123a001c0010d2a11d400782810012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30990 : (runProg 6 (evenMask 217) (s30990,get4 s30990 0) p30990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h18 h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h112 h118 h122
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30990 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R (R Z7544 u88 88) u118 118),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4965 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1814 u100 100),Z5660,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2635 113),(R Z6444 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3842,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z5067,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2040,(R (R Z5765 u36 36) u100 100),Z2040,Z2040⟩,⟨Z2880,(R (R Z6756 u18 18) u82 82),Z2880,Z2880⟩⟩,⟨⟨(R Z402 u88 88),Z4542,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1375,(R Z5213 u102 102),Z1375,Z1375⟩,⟨(R u44 Z2198 44),Z5860,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3151 127),(R (R (R Z7039 u18 18) u82 82) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z676,(R Z4845 u112 112),Z676,Z676⟩,⟨(R u86 Z1534 86),Z5457,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2380,(R Z6163 u118 118),Z2380,Z2380⟩,⟨Z3320,(R (R Z7251 u18 18) u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3686,(R Z7650 u118 118),(R u65 Z28 65)⟩,⟨Z950,(R (R Z5003 u76 76) u102 102),Z950,Z950⟩,⟨(R Z1922 u102 102),(R Z5703 u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2688,Z6571,Z2688,Z2688⟩⟩,⟨⟨Z244,Z3880,Z244,Z244⟩,⟨Z1189,Z5124,Z1189,Z1189⟩,⟨Z2104,(R (R Z5781 u36 36) u100 100),Z2104,Z2104⟩,⟨(R u49 Z2920 49),(R Z6827 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z450 65),Z4630,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1411,(R (R Z5258 u36 36) u100 100),Z1411,Z1411⟩,⟨(R u44 Z2254 44),(R (R Z5963 u18 18) u82 82),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3200,Z7133,Z3200,Z3200⟩⟩,⟨⟨Z708,(R Z4868 u102 102),Z708,Z708⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5479 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6198 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3434,(R (R Z7280 u18 18) u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,(R Z7710 u118 118),(R u65 Z68 65)⟩,⟨Z980,(R (R (R Z5019 u36 36) u76 76) u100 100),Z980,Z980⟩,⟨Z1939,(R Z5720 u102 102),Z1939,Z1939⟩,⟨(R u113 Z2745 113),(R Z6628 u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4062 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1262 90),(R (R (R Z5148 u36 36) u100 100) u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2135,(R Z5801 u102 102),Z2135,Z2135⟩,⟨(R u63 Z3024 63),(R (R Z6907 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4746 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1447,(R Z5280 u102 102),Z1447,Z1447⟩,⟨Z2329,(R (R Z6035 u18 18) u82 82),Z2329,Z2329⟩,⟨(R u127 Z3251 127),(R (R (R Z7188 u18 18) u82 82) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4909 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1656 u88 88),Z5596,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2528 113),(R (R (R Z6226 u18 18) u82 82) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3517,Z7377,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3793,(R (R Z7768 u118 118) u122 122),(R u65 Z129 65)⟩,⟨Z1023,(R Z5044 u76 76),Z1023,Z1023⟩,⟨Z2007,(R Z5748 u112 112),Z2007,Z2007⟩,⟨(R u127 Z2841 127),(R Z6704 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z372,Z4230,Z372,Z372⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),(R Z5174 u112 112),(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨Z2154,Z5826,Z2154,Z2154⟩,⟨(R u44 Z3085 44),Z6978,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z621 15),Z4781,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1495,(R Z5309 u112 112),Z1495,Z1495⟩,⟨Z2354,Z6108,Z2354,Z2354⟩,⟨(R u63 Z3268 63),(R (R (R Z7226 u18 18) u82 82) u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4931 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1758,(R (R Z5621 u102 102) u112 112),Z1758,Z1758⟩,⟨(R u49 Z2546 49),(R Z6360 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3586,(R Z7505 u88 88),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R (R Z7562 u88 88) u118 118),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4982 u76 76) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1873,(R (R (R Z5668 u36 36) u100 100) u112 112),Z1873,Z1873⟩,⟨Z2665,(R Z6487 u118 118),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z201 1),Z3848,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1151,Z5071,Z1151,Z1151⟩,⟨Z2050,(R (R Z5769 u36 36) u100 100),Z2050,Z2050⟩,⟨Z2884,(R (R (R Z6762 u18 18) u82 82) u118 118),Z2884,Z2884⟩⟩,⟨⟨Z406,(R (R (R Z4554 u36 36) u100 100) u102 102),Z406,Z406⟩,⟨Z1388,Z5221,Z1388,Z1388⟩,⟨Z2235,(R Z5864 u112 112),Z2235,Z2235⟩,⟨(R u127 Z3162 127),(R (R Z7046 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z689,Z4852,Z689,Z689⟩,⟨(R u90 Z1539 90),Z5462,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z6174 u18 18) u82 82),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3351,(R (R Z7258 u18 18) u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3697,(R Z7665 u118 118),(R u65 Z34 65)⟩,⟨Z961,(R Z5007 u76 76),Z961,Z961⟩,⟨Z1927,Z5707,Z1927,Z1927⟩,⟨(R Z2696 u100 100),Z6580,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R Z272 u22 22),Z3886,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1199,Z5131,Z1199,Z1199⟩,⟨Z2110,(R (R (R Z5785 u36 36) u100 100) u112 112),Z2110,Z2110⟩,⟨(R u113 Z2952 113),(R Z6861 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z472,(R Z4710 u112 112),Z472,Z472⟩,⟨(R Z1418 u26 26),Z5265,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z5983,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R Z3226 u122 122),(R Z7150 u118 118),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z713,(R Z4879 u112 112),Z713,Z713⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5491,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u44 Z2467 44),(R (R Z6203 u18 18) u82 82),(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3455,(R (R (R Z7288 u18 18) u82 82) u118 118),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,(R Z7730 u118 118),(R u1 Z90 1)⟩,⟨Z990,(R (R Z5023 u76 76) u102 102),Z990,Z990⟩,⟨Z1943,(R Z5724 u102 102),Z1943,Z1943⟩,⟨Z2767,(R Z6652 u122 122),Z2767,Z2767⟩⟩,⟨⟨(R u79 Z335 79),(R Z4077 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1268 90),(R (R (R Z5153 u36 36) u100 100) u112 112),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2139 44),(R Z5805 u102 102),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u63 Z3037 63),(R (R Z6914 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4750 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1468,(R Z5284 u102 102),Z1468,Z1468⟩,⟨Z2341,Z6070,Z2341,Z2341⟩,⟨(R u127 Z3255 127),(R (R (R Z7203 u18 18) u82 82) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4914 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5604 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2532 113),(R (R (R Z6231 u18 18) u82 82) u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3536,(R Z7382 u122 122),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z158,Z3810,(R Z7813 u118 118),Z158⟩,⟨(R u86 Z1051 86),(R (R Z5051 u76 76) u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2016,Z5752,Z2016,Z2016⟩,⟨(R u127 Z2850 127),(R Z6717 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z377,Z4362,Z377,Z377⟩,⟨Z1343,Z5181,Z1343,Z1343⟩,⟨Z2169,Z5840,Z2169,Z2169⟩,⟨Z3093,Z6997,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z634 15),(R Z4809 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1500,Z5432,Z1500,Z1500⟩,⟨Z2358,Z6132,Z2358,Z2358⟩,⟨(R u63 Z3272 63),(R (R Z7230 u18 18) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4936 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1763 u102 102),(R Z5634 u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R (R Z2593 u82 82) u118 118) u122 122),(R Z6372 u88 88),(R (R (R Z2593 u82 82) u118 118) u122 122),(R (R (R Z2593 u82 82) u118 118) u122 122)⟩,⟨Z3595,(R (R Z7511 u88 88) u122 122),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,Z7581,(R u65 Z19 65)⟩,⟨Z924,(R Z4990 u76 76),Z924,Z924⟩,⟨Z1894,(R Z5674 u102 102),Z1894,Z1894⟩,⟨(R Z2671 u36 36),Z6547,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z221 65),Z3864,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1168,(R Z5098 u112 112),Z1168,Z1168⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R Z5773 u36 36) u100 100),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R Z2906 u118 118),(R Z6796 u88 88),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4574 u36 36) u100 100) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1393,(R Z5243 u112 112),Z1393,Z1393⟩,⟨(R Z2240 u108 108),(R Z5871 u112 112),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3166 127),(R Z7083 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z695,(R (R (R Z4859 u36 36) u100 100) u102 102),Z695,Z695⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R Z5467 u36 36) u100 100),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R Z2399 u102 102),(R (R (R Z6180 u18 18) u82 82) u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3372,(R (R Z7269 u18 18) u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3706,(R Z7672 u122 122),(R u1 Z39 1)⟩,⟨Z967,(R Z5011 u76 76),Z967,Z967⟩,⟨Z1931,(R (R Z5711 u36 36) u100 100),Z1931,Z1931⟩,⟨Z2700,Z6604,Z2700,Z2700⟩⟩,⟨⟨Z284,Z4002,Z284,Z284⟩,⟨(R Z1203 u22 22),Z5137,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2116,(R Z5789 u102 102),Z2116,Z2116⟩,⟨(R u113 Z2958 113),(R Z6887 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4738 u76 76),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1425,(R (R Z5269 u36 36) u100 100),Z1425,Z1425⟩,⟨Z2303,Z6015,Z2303,Z2303⟩,⟨(R u63 Z3234 63),(R (R Z7176 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z717,(R Z4890 u112 112),Z717,Z717⟩,⟨Z1627,(R Z5504 u112 112),Z1627,Z1627⟩,⟨(R u49 Z2514 49),(R (R Z6210 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3462,(R (R (R (R Z7292 u18 18) u82 82) u118 118) u122 122),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R Z7747 u122 122),(R u1 Z104 1)⟩,⟨Z1005,(R (R Z5027 u76 76) u102 102),Z1005,Z1005⟩,⟨Z1977,(R Z5734 u112 112),Z1977,Z1977⟩,⟨Z2806,(R Z6667 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4082 u36 36) u76 76) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1287,(R Z5157 u102 102),Z1287,Z1287⟩,⟨Z2146,(R (R Z5811 u102 102) u112 112),Z2146,Z2146⟩,⟨(R u127 Z3051 127),(R Z6949 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4758 u36 36) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1478,Z5295,Z1478,Z1478⟩,⟨Z2345,Z6092,Z2345,Z2345⟩,⟨(R u127 Z3259 127),(R (R (R Z7207 u18 18) u82 82) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4920 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5608 u36 36) u100 100) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2537 113),Z6256,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3550,Z7427,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3816,(R Z7829 u122 122),(R Z165 u36 36)⟩,⟨(R u86 Z1058 86),(R Z5055 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2028,(R (R (R Z5756 u36 36) u100 100) u102 102),Z2028,Z2028⟩,⟨Z2860,(R Z6729 u118 118),Z2860,Z2860⟩⟩,⟨⟨Z383,(R Z4454 u112 112),Z383,Z383⟩,⟨Z1356,(R Z5188 u112 112),Z1356,Z1356⟩,⟨(R Z2184 u108 108),(R Z5848 u112 112),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3119 u122 122),Z7012,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u79 Z648 79),Z4827,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1516,Z5441,Z1516,Z1516⟩,⟨Z2362,Z6144,Z2362,Z2362⟩,⟨(R u127 Z3292 127),(R (R Z7235 u18 18) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1788 u36 36),(R Z5648 u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2610 49),(R Z6387 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3614,(R (R Z7520 u88 88) u118 118),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,Z7644,(R u65 Z24 65)⟩,⟨Z940,(R Z4999 u76 76),Z940,Z940⟩,⟨Z1913,Z5692,Z1913,Z1913⟩,⟨Z2680,Z6559,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1180 u88 88),Z5116,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2081 u100 100) u112 112),(R (R Z5777 u36 36) u100 100),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R Z2910 u88 88),(R (R Z6804 u88 88) u118 118),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4582 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1401,(R (R Z5248 u36 36) u100 100),Z1401,Z1401⟩,⟨(R u44 Z2246 44),Z5918,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3195,(R (R Z7094 u88 88) u122 122),Z3195,Z3195⟩⟩,⟨⟨Z704,(R (R (R Z4864 u36 36) u100 100) u112 112),Z704,Z704⟩,⟨Z1553,(R (R Z5472 u36 36) u100 100),Z1553,Z1553⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6190 u18 18) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3412,(R (R Z7274 u18 18) u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3729,Z7689,(R u65 Z62 65)⟩,⟨Z976,(R (R (R Z5015 u36 36) u76 76) u100 100),Z976,Z976⟩,⟨Z1935,(R (R Z5715 u36 36) u100 100),Z1935,Z1935⟩,⟨(R u113 Z2738 113),Z6620,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4038,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1251,(R Z5144 u112 112),Z1251,Z1251⟩,⟨Z2128,(R Z5797 u102 102),Z2128,Z2128⟩,⟨(R Z2989 u26 26),(R Z6899 u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4742 u76 76) u102 102),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1433 90),(R (R (R Z5273 u36 36) u100 100) u112 112),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2319,(R Z6023 u118 118),Z2319,Z2319⟩,⟨(R u63 Z3247 63),(R (R Z7184 u18 18) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z722,Z4901,Z722,Z722⟩,⟨Z1631,Z5587,Z1631,Z1631⟩,⟨(R u49 Z2524 49),(R (R Z6219 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3498,Z7336,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3767,Z7755,(R u65 Z118 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5034 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2001,(R Z5739 u112 112),Z2001,Z2001⟩,⟨(R u63 Z2826 63),Z6692,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z356,(R (R Z4150 u36 36) u100 100),Z356,Z356⟩,⟨(R u90 Z1326 90),(R (R Z5161 u102 102) u112 112),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u44 Z2150 44),(R Z5815 u102 102),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3062 127),(R (R Z6957 u88 88) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u44 Z584 44),(R (R Z4774 u36 36) u100 100),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1490,(R Z5303 u112 112),Z1490,Z1490⟩,⟨Z2350,(R Z6100 u122 122),Z2350,Z2350⟩,⟨Z3264,(R (R (R Z7212 u18 18) u82 82) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z751 79),(R Z4926 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1734 u36 36),(R (R Z5614 u36 36) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2541,Z6300,Z2541,Z2541⟩,⟨Z3561,(R Z7501 u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3829,(R Z7849 u118 118),(R (R Z189 u76 76) u100 100)⟩,⟨(R u86 Z1110 86),Z5062,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2033,(R (R (R Z5760 u36 36) u100 100) u102 102),Z2033,Z2033⟩,⟨Z2872,(R (R Z6748 u18 18) u82 82),Z2872,Z2872⟩⟩,⟨⟨Z394,Z4502,Z394,Z394⟩,⟨Z1366,Z5192,Z1366,Z1366⟩,⟨(R (R Z2188 u108 108) u122 122),Z5855,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7020 u118 118),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z659 79),Z4836,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1530,(R Z5450 u112 112),Z1530,Z1530⟩,⟨Z2366,Z6155,Z2366,Z2366⟩,⟨(R u127 Z3299 127),(R (R Z7241 u18 18) u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4960 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1809,(R (R Z5653 u36 36) u100 100),Z1809,Z1809⟩,⟨(R u113 Z2624 113),Z6420,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3618,(R (R Z7529 u88 88) u118 118),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R Z7548 u88 88),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4979 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1815 u100 100),Z5661,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2636 113),(R Z6446 u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z194,Z3843,Z194,Z194⟩,⟨Z1129,Z5068,Z1129,Z1129⟩,⟨Z2044,(R (R Z5766 u36 36) u100 100),Z2044,Z2044⟩,⟨Z2881,(R (R Z6757 u18 18) u82 82),Z2881,Z2881⟩⟩,⟨⟨(R Z403 u88 88),Z4545,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1376,Z5215,Z1376,Z1376⟩,⟨Z2229,Z5861,Z2229,Z2229⟩,⟨(R u127 Z3152 127),(R (R Z7041 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z678,(R (R Z4849 u36 36) u100 100),Z678,Z678⟩,⟨(R u86 Z1535 86),Z5459,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2381,(R Z6168 u122 122),Z2381,Z2381⟩,⟨Z3324,(R (R Z7254 u18 18) u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3688,(R Z7651 u122 122),(R u65 Z29 65)⟩,⟨Z951,(R Z5004 u76 76),Z951,Z951⟩,⟨Z1923,(R Z5704 u112 112),Z1923,Z1923⟩,⟨Z2691,Z6572,Z2691,Z2691⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨Z1190,Z5125,Z1190,Z1190⟩,⟨Z2105,(R (R Z5782 u36 36) u100 100),Z2105,Z2105⟩,⟨(R u49 Z2921 49),Z6840,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4634 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1412,(R Z5259 u102 102),Z1412,Z1412⟩,⟨(R u44 Z2255 44),(R (R Z5964 u18 18) u82 82),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3201,(R Z7135 u118 118),Z3201,Z3201⟩⟩,⟨⟨Z710,(R (R Z4872 u102 102) u112 112),Z710,Z710⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5484 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6199 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3451,(R (R (R Z7281 u18 18) u82 82) u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3741,Z7715,(R u65 Z70 65)⟩,⟨Z987,(R (R (R Z5020 u36 36) u76 76) u100 100),Z987,Z987⟩,⟨Z1940,(R (R Z5721 u102 102) u112 112),Z1940,Z1940⟩,⟨(R Z2750 u118 118),Z6632,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4063 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1264 90),(R (R Z5150 u36 36) u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2136,(R Z5802 u102 102),Z2136,Z2136⟩,⟨(R u63 Z3025 63),(R (R Z6909 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4747 u76 76) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1452,(R (R Z5281 u102 102) u112 112),Z1452,Z1452⟩,⟨Z2330,(R (R Z6036 u18 18) u82 82),Z2330,Z2330⟩,⟨(R u127 Z3252 127),(R (R Z7194 u18 18) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4910 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1657 u88 88),(R (R Z5598 u36 36) u100 100),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2529 113),(R (R (R Z6227 u18 18) u82 82) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3521,Z7379,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,(R Z7781 u122 122),(R u65 Z130 65)⟩,⟨(R Z1045 u22 22),(R Z5045 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2009,(R Z5749 u112 112),Z2009,Z2009⟩,⟨(R u127 Z2846 127),(R (R Z6710 u118 118) u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z374,(R Z4238 u112 112),Z374,Z374⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),Z5176,(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩,⟨Z2155,(R Z5833 u112 112),Z2155,Z2155⟩,⟨Z3086,(R Z6980 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z622 15),Z4802,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1496,Z5310,Z1496,Z1496⟩,⟨Z2355,Z6120,Z2355,Z2355⟩,⟨(R u63 Z3269 63),(R (R Z7227 u18 18) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z758,(R (R Z4933 u76 76) u112 112),Z758,Z758⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5622 u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2547 49),(R Z6363 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3589,(R Z7508 u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R (R Z7563 u88 88) u122 122),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4987 u76 76) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1885,(R (R Z5669 u36 36) u100 100),Z1885,Z1885⟩,⟨(R Z2668 u36 36),Z6512,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u1 Z206 1),Z3849,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1153,Z5072,Z1153,Z1153⟩,⟨(R Z2051 u36 36),(R (R (R Z5770 u36 36) u100 100) u112 112),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2885,(R (R (R Z6763 u18 18) u82 82) u122 122),Z2885,Z2885⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4562 u36 36) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1389,Z5235,Z1389,Z1389⟩,⟨(R Z2236 u108 108),Z5868,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3163 127),(R (R Z7050 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z692,(R Z4855 u112 112),Z692,Z692⟩,⟨(R u86 Z1540 86),Z5463,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z6176 u18 18) u82 82),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3352,(R (R (R Z7263 u18 18) u82 82) u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3699,Z7669,Z35⟩,⟨Z964,(R (R Z5008 u76 76) u112 112),Z964,Z964⟩,⟨Z1928,(R (R (R Z5708 u36 36) u100 100) u102 102),Z1928,Z1928⟩,⟨(R Z2697 u100 100),Z6587,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z275,Z3978,Z275,Z275⟩,⟨Z1200,(R Z5134 u112 112),Z1200,Z1200⟩,⟨Z2112,(R (R Z5786 u36 36) u100 100),Z2112,Z2112⟩,⟨(R u113 Z2953 113),(R Z6862 u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z482 u26 26),Z4721,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1421 90),Z5266,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u44 (R Z2264 u36 36) 44),Z5995,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R Z3227 u118 118),Z7159,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z714,(R Z4885 u112 112),Z714,Z714⟩,⟨Z1606,(R Z5495 u112 112),Z1606,Z1606⟩,⟨Z2478,(R (R Z6204 u18 18) u82 82),Z2478,Z2478⟩,⟨Z3456,(R (R (R Z7289 u18 18) u82 82) u122 122),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,Z7741,(R u1 Z91 1)⟩,⟨(R Z992 u18 18),(R (R Z5024 u76 76) u102 102),(R Z992 u18 18),(R Z992 u18 18)⟩,⟨Z1944,(R Z5728 u112 112),Z1944,Z1944⟩,⟨(R Z2775 u22 22),Z6659,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4078 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1271 90),(R (R Z5154 u36 36) u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u44 Z2140 44),(R (R Z5807 u102 102) u112 112),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3045 127),(R (R (R Z6915 u18 18) u82 82) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4755,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1469,(R Z5288 u112 112),Z1469,Z1469⟩,⟨Z2342,Z6072,Z2342,Z2342⟩,⟨(R u127 Z3256 127),(R (R (R Z7204 u18 18) u82 82) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4917 u76 76) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5605,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2533 113),(R (R (R Z6232 u18 18) u82 82) u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3542,(R Z7404 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z162,Z3811,(R (R Z7817 u118 118) u122 122),Z162⟩,⟨(R u86 Z1052 86),(R (R Z5052 u76 76) u112 112),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2024,(R (R (R Z5753 u36 36) u100 100) u102 102),Z2024,Z2024⟩,⟨(R u127 Z2852 127),Z6719,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z378,Z4363,Z378,Z378⟩,⟨Z1344,(R Z5183 u112 112),Z1344,Z1344⟩,⟨Z2171,(R Z5843 u112 112),Z2171,Z2171⟩,⟨Z3106,(R Z6999 u118 118),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z645 79),Z4810,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1503,(R (R Z5433 u36 36) u100 100),Z1503,Z1503⟩,⟨Z2359,Z6135,Z2359,Z2359⟩,⟨(R u63 Z3273 63),(R (R Z7231 u18 18) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4953 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1765,Z5635,Z1765,Z1765⟩,⟨Z2594,(R Z6376 u88 88),Z2594,Z2594⟩,⟨Z3596,(R Z7515 u88 88),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,Z7633,(R u65 Z20 65)⟩,⟨Z925,(R Z4991 u76 76),Z925,Z925⟩,⟨Z1896,(R (R Z5676 u102 102) u112 112),Z1896,Z1896⟩,⟨(R Z2672 u36 36),Z6548,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u65 Z225 65),Z3866,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1176 u88 88),Z5099,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R Z5774 u36 36) u100 100),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6798 u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4576 u36 36) u100 100) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,Z5245,Z1394,Z1394⟩,⟨Z2241,Z5872,Z2241,Z2241⟩,⟨Z3175,(R Z7085 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z696,(R (R Z4860 u36 36) u100 100),Z696,Z696⟩,⟨(R u90 (R u86 Z1544 86) 90),(R (R (R Z5469 u36 36) u100 100) u112 112),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R Z6182 u18 18) u82 82),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3380,(R (R (R Z7270 u18 18) u82 82) u118 118),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3725,(R Z7677 u122 122),(R u1 Z40 1)⟩,⟨Z969,(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),Z969,Z969⟩,⟨Z1932,(R (R Z5712 u36 36) u100 100),Z1932,Z1932⟩,⟨(R u49 Z2706 49),Z6607,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u86 Z285 86),Z4006,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1205 u22 22),(R (R Z5138 u36 36) u100 100),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2121,(R Z5793 u102 102),Z2121,Z2121⟩,⟨(R Z2961 u122 122),Z6891,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4739 u76 76),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1427,(R (R Z5270 u36 36) u100 100),Z1427,Z1427⟩,⟨Z2304,Z6016,Z2304,Z2304⟩,⟨(R u63 Z3237 63),(R (R Z7178 u18 18) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z718,(R Z4898 u112 112),Z718,Z718⟩,⟨Z1628,(R Z5505 u112 112),Z1628,Z1628⟩,⟨(R u49 Z2515 49),(R (R Z6211 u18 18) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3464,(R Z7308 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,Z7750,(R u65 Z115 65)⟩,⟨Z1006,(R (R Z5028 u76 76) u102 102),Z1006,Z1006⟩,⟨Z1978,Z5735,Z1978,Z1978⟩,⟨(R u63 Z2814 63),(R Z6668 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4084 u36 36) u76 76) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1315 90),(R Z5158 u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u44 Z2147 44),(R (R Z5812 u102 102) u112 112),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3056 127),(R Z6951 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z579,(R Z4764 u112 112),Z579,Z579⟩,⟨Z1479,Z5297,Z1479,Z1479⟩,⟨Z2347,(R Z6094 u118 118),Z2347,Z2347⟩,⟨(R u127 Z3260 127),(R (R (R Z7208 u18 18) u82 82) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4922 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5610 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2538 113),Z6264,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3553,Z7437,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z173,Z3817,(R Z7831 u122 122),Z173⟩,⟨(R u86 Z1059 86),(R Z5056 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2029,(R (R (R (R Z5757 u36 36) u100 100) u102 102) u112 112),Z2029,Z2029⟩,⟨Z2862,(R (R Z6731 u18 18) u82 82),Z2862,Z2862⟩⟩,⟨⟨Z386,Z4462,Z386,Z386⟩,⟨Z1362,(R Z5189 u112 112),Z1362,Z1362⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z5849 u112 112),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7014 u118 118),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4828 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5442,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2363,Z6147,Z2363,Z2363⟩,⟨(R u127 Z3294 127),(R (R (R Z7236 u18 18) u82 82) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4957 u76 76) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1789 u36 36),Z5650,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2621 113),(R (R Z6400 u88 88) u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3615,(R Z7523 u88 88),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,Z7645,(R u65 Z25 65)⟩,⟨Z941,(R Z5000 u76 76),Z941,Z941⟩,⟨(R Z1918 u102 102),Z5696,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2682,Z6560,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z237 65),Z3875,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1181,(R (R Z5117 u36 36) u100 100),Z1181,Z1181⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R Z5778 u36 36) u100 100),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R (R Z2911 u88 88) u118 118),Z6819,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4584 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,Z5251,Z1402,Z1402⟩,⟨(R u44 Z2248 44),Z5955,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3196,Z7111,Z3196,Z3196⟩⟩,⟨⟨Z705,(R (R Z4865 u36 36) u100 100),Z705,Z705⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5473 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6194 u18 18) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3417,(R (R Z7275 u18 18) u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,Z7693,(R u65 Z63 65)⟩,⟨Z977,(R (R (R Z5016 u36 36) u76 76) u100 100),Z977,Z977⟩,⟨Z1936,(R (R Z5716 u36 36) u100 100),Z1936,Z1936⟩,⟨(R u113 Z2739 113),(R Z6622 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z300,Z4046,Z300,Z300⟩,⟨Z1254,Z5145,Z1254,Z1254⟩,⟨Z2131,(R (R Z5798 u102 102) u112 112),Z2131,Z2131⟩,⟨(R Z2990 u26 26),(R (R Z6901 u18 18) u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4743 u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1435 90),(R (R Z5274 u36 36) u100 100),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2326,Z6031,Z2326,Z2326⟩,⟨(R u127 Z3248 127),(R (R Z7185 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z723,(R Z4904 u76 76),Z723,Z723⟩,⟨Z1644,(R (R Z5588 u36 36) u100 100),Z1644,Z1644⟩,⟨(R u113 Z2525 113),(R (R Z6220 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3505,Z7340,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3771,(R Z7758 u122 122),(R u65 Z126 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5038 u76 76) u112 112),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2002,Z5741,Z2002,Z2002⟩,⟨(R u127 Z2834 127),(R Z6695 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z365,Z4158,Z365,Z365⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5162 u102 102),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u44 Z2151 44),(R Z5816 u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3063 127),Z6972,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4775 u102 102),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1491,Z5306,Z1491,Z1491⟩,⟨Z2351,(R (R Z6102 u18 18) u82 82),Z2351,Z2351⟩,⟨(R u63 Z3265 63),(R (R (R (R Z7213 u18 18) u82 82) u88 88) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1735 u36 36),(R (R Z5615 u36 36) u100 100),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2542 49),Z6328,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3572,(R Z7502 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3830,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R Z5063 u36 36) u100 100),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2034,(R (R Z5761 u36 36) u100 100),Z2034,Z2034⟩,⟨Z2873,(R (R (R Z6750 u18 18) u82 82) u88 88),Z2873,Z2873⟩⟩,⟨⟨Z397,(R (R Z4514 u36 36) u100 100),Z397,Z397⟩,⟨Z1369,Z5210,Z1369,Z1369⟩,⟨Z2189,(R Z5857 u112 112),Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R Z7032 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4837,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5452,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2367,Z6156,Z2367,Z2367⟩,⟨(R Z3316 u112 112),(R (R (R Z7246 u18 18) u82 82) u118 118),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4962 u76 76) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1810,(R Z5654 u102 102),Z1810,Z1810⟩,⟨(R u113 Z2632 113),Z6424,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3619,(R (R Z7530 u88 88) u122 122),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3637,(R (R Z7550 u88 88) u118 118),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4980 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1817,(R (R (R Z5663 u36 36) u100 100) u102 102),Z1817,Z1817⟩,⟨Z2645,(R Z6448 u122 122),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z195 1),Z3845,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1130,(R Z5069 u112 112),Z1130,Z1130⟩,⟨Z2045,(R (R Z5767 u36 36) u100 100),Z2045,Z2045⟩,⟨Z2882,(R (R Z6760 u18 18) u82 82),Z2882,Z2882⟩⟩,⟨⟨(R Z404 u88 88),Z4546,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1381,(R Z5218 u112 112),Z1381,Z1381⟩,⟨Z2230,Z5862,Z2230,Z2230⟩,⟨(R u127 Z3153 127),(R (R Z7044 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z682,(R Z4850 u102 102),Z682,Z682⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5460 u112 112),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2384,(R (R Z6170 u18 18) u82 82),Z2384,Z2384⟩,⟨Z3326,(R (R (R Z7255 u18 18) u82 82) u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3690,Z7660,(R u65 Z30 65)⟩,⟨Z952,(R Z5005 u76 76),Z952,Z952⟩,⟨Z1925,Z5705,Z1925,Z1925⟩,⟨(R Z2694 u100 100),Z6576,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z262,Z3882,Z262,Z262⟩,⟨Z1191,(R (R Z5128 u36 36) u100 100),Z1191,Z1191⟩,⟨Z2107,(R (R (R Z5783 u36 36) u100 100) u112 112),Z2107,Z2107⟩,⟨(R u49 Z2930 49),(R Z6846 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z455,Z4638,Z455,Z455⟩,⟨Z1413,Z5261,Z1413,Z1413⟩,⟨(R u44 Z2258 44),Z5967,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R (R Z3224 u118 118) u122 122),(R Z7136 u122 122),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨Z711,(R Z4873 u102 102),Z711,Z711⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5486,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u44 Z2465 44),(R (R Z6200 u18 18) u82 82),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3452,(R (R (R Z7282 u18 18) u82 82) u122 122),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3746,(R Z7716 u118 118),(R Z87 u82 82)⟩,⟨Z988,(R (R Z5021 u76 76) u102 102),Z988,Z988⟩,⟨Z1941,(R Z5722 u102 102),Z1941,Z1941⟩,⟨Z2755,Z6644,Z2755,Z2755⟩⟩,⟨⟨(R u79 Z331 79),(R Z4070 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1265 90),(R (R Z5151 u36 36) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 Z2137 44),(R (R Z5803 u102 102) u112 112),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3031 63),(R (R Z6910 u18 18) u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4748 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1464,(R Z5282 u102 102),Z1464,Z1464⟩,⟨Z2338,Z6052,Z2338,Z2338⟩,⟨(R u127 Z3253 127),(R (R Z7195 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5599 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2530 113),(R (R (R Z6228 u18 18) u82 82) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3524,Z7380,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z139,Z3797,Z7799,Z139⟩,⟨(R Z1046 u22 22),(R Z5049 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2010,Z5750,Z2010,Z2010⟩,⟨(R u127 Z2847 127),(R (R Z6712 u118 118) u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z375,(R (R Z4330 u36 36) u100 100),Z375,Z375⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u122 122),Z5177,(R (R u90 (R Z1340 u82 82) 90) u122 122),(R (R u90 (R Z1340 u82 82) 90) u122 122)⟩,⟨Z2156,Z5835,Z2156,Z2156⟩,⟨(R u44 Z3087 44),Z6993,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4803 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1497,Z5312,Z1497,Z1497⟩,⟨Z2356,Z6123,Z2356,Z2356⟩,⟨(R u63 Z3270 63),(R (R Z7228 u18 18) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4934 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5623 u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2549 49),(R Z6364 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3591,(R Z7509 u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R (R Z7564 u88 88) u118 118),(R u1 Z15 1)⟩,⟨Z917,(R Z4988 u76 76),Z917,Z917⟩,⟨Z1892,(R (R Z5670 u36 36) u100 100),Z1892,Z1892⟩,⟨Z2669,Z6536,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z211 1),Z3854,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1154,Z5091,Z1154,Z1154⟩,⟨(R Z2052 u36 36),(R (R Z5771 u36 36) u100 100),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2891,Z6767,Z2891,Z2891⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4566 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1390,Z5236,Z1390,Z1390⟩,⟨(R Z2237 u108 108),(R Z5869 u112 112),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3164 127),(R (R (R Z7051 u18 18) u82 82) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z693,Z4856,Z693,Z693⟩,⟨(R u86 Z1541 86),(R (R (R Z5464 u36 36) u100 100) u102 102),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2397 u112 112),(R (R (R Z6178 u18 18) u82 82) u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3357,(R (R (R Z7264 u18 18) u82 82) u122 122),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3703,Z7670,(R u1 Z36 1)⟩,⟨Z965,(R Z5009 u76 76),Z965,Z965⟩,⟨Z1929,(R (R Z5709 u36 36) u100 100),Z1929,Z1929⟩,⟨(R Z2698 u100 100),Z6588,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u86 Z276 86),Z3982,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1201,Z5135,Z1201,Z1201⟩,⟨Z2113,(R (R Z5787 u36 36) u100 100),Z2113,Z2113⟩,⟨(R u113 Z2955 113),(R Z6868 u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4733 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1422 90),Z5267,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2295,Z5999,Z2295,Z2295⟩,⟨(R (R Z3228 u118 118) u122 122),(R Z7169 u122 122),(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨Z715,Z4886,Z715,Z715⟩,⟨Z1617,Z5497,Z1617,Z1617⟩,⟨(R u49 Z2509 49),(R (R Z6206 u18 18) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3458,(R (R (R Z7290 u18 18) u82 82) u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,Z7744,(R u1 Z92 1)⟩,⟨Z995,(R (R (R Z5025 u76 76) u102 102) u112 112),Z995,Z995⟩,⟨Z1948,Z5730,Z1948,Z1948⟩,⟨(R Z2776 u22 22),Z6660,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4079 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1277,(R (R Z5155 u36 36) u100 100),Z1277,Z1277⟩,⟨Z2144,(R Z5809 u102 102),Z2144,Z2144⟩,⟨(R u127 Z3049 127),(R (R (R Z6916 u18 18) u82 82) u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4756,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1470,Z5292,Z1470,Z1470⟩,⟨Z2343,Z6080,Z2343,Z2343⟩,⟨(R u127 Z3257 127),(R (R (R Z7205 u18 18) u82 82) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4918 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5606,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),Z6236,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3545,Z7424,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3813,(R Z7822 u122 122),(R Z163 u36 36)⟩,⟨(R u86 Z1053 86),(R (R Z5053 u76 76) u112 112),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2025,(R (R (R Z5754 u36 36) u100 100) u102 102),Z2025,Z2025⟩,⟨Z2855,Z6721,Z2855,Z2855⟩⟩,⟨⟨Z379,Z4428,Z379,Z379⟩,⟨Z1345,Z5186,Z1345,Z1345⟩,⟨Z2180,Z5845,Z2180,Z2180⟩,⟨Z3115,(R Z7000 u122 122),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z646 79),Z4811,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1504,(R Z5434 u102 102),Z1504,Z1504⟩,⟨Z2360,Z6139,Z2360,Z2360⟩,⟨(R u63 Z3274 63),(R (R Z7232 u18 18) u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4954 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1786 u36 36),Z5636,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2597 49),(R Z6379 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3604,(R Z7518 u88 88),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3666,Z7636,(R u65 Z21 65)⟩,⟨Z937,(R (R (R Z4992 u36 36) u76 76) u100 100),Z937,Z937⟩,⟨Z1911,(R Z5678 u102 102),Z1911,Z1911⟩,⟨(R Z2673 u36 36),Z6555,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1177 u88 88),Z5100,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R (R Z5775 u36 36) u100 100) u112 112),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z6799 u88 88),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4578 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1399,Z5246,Z1399,Z1399⟩,⟨(R u44 Z2243 44),(R (R Z5887 u18 18) u82 82),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3177,(R Z7088 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z697,(R (R Z4861 u36 36) u100 100),Z697,Z697⟩,⟨(R u90 Z1545 90),(R (R Z5470 u36 36) u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2401,(R (R Z6184 u18 18) u82 82),Z2401,Z2401⟩,⟨Z3395,(R (R (R Z7271 u18 18) u82 82) u122 122),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3726,(R Z7683 u118 118),(R u1 Z42 1)⟩,⟨Z970,(R (R (R Z5013 u36 36) u76 76) u100 100),Z970,Z970⟩,⟨Z1933,(R (R (R Z5713 u36 36) u100 100) u112 112),Z1933,Z1933⟩,⟨(R u49 Z2707 49),Z6608,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u86 Z287 86),Z4018,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1235,(R Z5139 u102 102),Z1235,Z1235⟩,⟨Z2122,(R Z5794 u102 102),Z2122,Z2122⟩,⟨Z2977,Z6893,Z2977,Z2977⟩⟩,⟨⟨(R u90 Z495 90),(R Z4740 u76 76),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1429,(R (R Z5271 u36 36) u100 100),Z1429,Z1429⟩,⟨Z2313,Z6019,Z2313,Z2313⟩,⟨(R u63 Z3238 63),(R (R Z7180 u18 18) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z719,(R Z4899 u112 112),Z719,Z719⟩,⟨Z1629,Z5506,Z1629,Z1629⟩,⟨(R u49 Z2518 49),(R (R Z6212 u18 18) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3465,(R Z7313 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,(R Z7752 u118 118),(R u65 Z116 65)⟩,⟨Z1016,(R (R Z5032 u76 76) u112 112),Z1016,Z1016⟩,⟨Z1989,Z5736,Z1989,Z1989⟩,⟨(R u63 Z2815 63),(R Z6672 u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z349,(R (R Z4087 u76 76) u102 102),Z349,Z349⟩,⟨(R u90 Z1317 90),(R Z5159 u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 Z2148 44),(R (R Z5813 u102 102) u112 112),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3057 127),(R Z6952 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4769,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1481,(R Z5299 u112 112),Z1481,Z1481⟩,⟨Z2348,(R Z6095 u118 118),Z2348,Z2348⟩,⟨(R u127 Z3261 127),(R (R (R Z7209 u18 18) u82 82) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4924 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1712,(R (R Z5611 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u113 Z2539 113),Z6280,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3557,Z7470,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z179,Z3823,(R (R Z7832 u118 118) u122 122),Z179⟩,⟨Z1063,Z5058,Z1063,Z1063⟩,⟨Z2030,(R (R (R Z5758 u36 36) u100 100) u102 102),Z2030,Z2030⟩,⟨Z2863,(R Z6734 u88 88),Z2863,Z2863⟩⟩,⟨⟨Z390,Z4482,Z390,Z390⟩,⟨Z1363,Z5190,Z1363,Z1363⟩,⟨(R (R Z2186 u108 108) u122 122),Z5850,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7015 u122 122),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z657 79),Z4831,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1527 90),Z5443,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2364,Z6148,Z2364,Z2364⟩,⟨(R u127 Z3295 127),(R (R (R Z7237 u18 18) u82 82) u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4958 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1791,Z5651,Z1791,Z1791⟩,⟨(R u113 Z2622 113),Z6408,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3616,(R Z7524 u88 88),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3682,Z7646,(R u65 Z26 65)⟩,⟨Z948,(R Z5001 u76 76),Z948,Z948⟩,⟨(R Z1919 u102 102),Z5700,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2684,(R Z6564 u118 118),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z238 65),Z3878,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1187,(R Z5118 u102 102),Z1187,Z1187⟩,⟨Z2083,(R (R (R Z5779 u36 36) u100 100) u112 112),Z2083,Z2083⟩,⟨Z2912,Z6822,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z447 65),(R Z4613 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,(R Z5254 u112 112),Z1403,Z1403⟩,⟨(R u44 Z2249 44),Z5959,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3197,Z7129,Z3197,Z3197⟩⟩,⟨⟨Z706,(R (R Z4866 u36 36) u100 100),Z706,Z706⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5477 u102 102) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6195 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3418,(R (R (R Z7276 u18 18) u82 82) u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R Z7695 u118 118),(R u65 Z65 65)⟩,⟨Z978,(R (R (R (R Z5017 u36 36) u76 76) u100 100) u112 112),Z978,Z978⟩,⟨Z1937,(R Z5717 u102 102),Z1937,Z1937⟩,⟨(R u113 Z2743 113),(R Z6623 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4054 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1259 u26 26),Z5146,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2133,(R Z5799 u102 102),Z2133,Z2133⟩,⟨(R Z2991 u26 26),(R (R (R Z6903 u18 18) u82 82) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4744 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1438,(R (R Z5275 u36 36) u100 100),Z1438,Z1438⟩,⟨Z2327,Z6032,Z2327,Z2327⟩,⟨(R u127 Z3249 127),(R (R (R Z7186 u18 18) u82 82) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4906 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1653 u88 88),(R Z5589 u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2526 113),(R (R Z6222 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3512,(R Z7341 u118 118),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,(R Z7764 u118 118),(R u65 Z127 65)⟩,⟨(R Z1021 u88 88),(R Z5039 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2004,(R Z5743 u112 112),Z2004,Z2004⟩,⟨(R u127 Z2837 127),(R Z6696 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z366,Z4210,Z366,Z366⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u122 122),(R Z5163 u102 102),(R (R u90 (R Z1336 u82 82) 90) u122 122),(R (R u90 (R Z1336 u82 82) 90) u122 122)⟩,⟨(R u44 Z2152 44),(R Z5824 u112 112),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3068,Z6974,Z3068,Z3068⟩⟩,⟨⟨Z586,Z4777,Z586,Z586⟩,⟨Z1493,(R Z5307 u112 112),Z1493,Z1493⟩,⟨Z2352,(R (R Z6103 u18 18) u82 82),Z2352,Z2352⟩,⟨(R u63 Z3266 63),(R (R (R (R Z7214 u18 18) u82 82) u88 88) u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4928 u76 76) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1736 u36 36),(R (R Z5616 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2543 49),(R Z6346 u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3575,(R Z7503 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3831,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z5064 u102 102),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2038,(R (R Z5762 u36 36) u100 100),Z2038,Z2038⟩,⟨Z2875,(R (R Z6752 u18 18) u82 82),Z2875,Z2875⟩⟩,⟨⟨(R Z400 u88 88),Z4526,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1370,Z5211,Z1370,Z1370⟩,⟨(R u44 Z2191 44),(R Z5858 u112 112),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3128 63),(R (R Z7036 u118 118) u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z669,(R (R Z4839 u36 36) u100 100),Z669,Z669⟩,⟨(R u90 Z1532 90),(R (R Z5454 u36 36) u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2368,Z6159,Z2368,Z2368⟩,⟨Z3317,(R (R Z7249 u18 18) u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z792 79),(R Z4963 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1812 u100 100),Z5656,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2633 113),Z6428,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3620,(R Z7539 u88 88),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3639,(R (R Z7551 u88 88) u122 122),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,(R (R Z5665 u36 36) u100 100),Z1871,Z1871⟩,⟨Z2647,Z6464,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z200 1),Z3847,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1132,Z5070,Z1132,Z1132⟩,⟨Z2046,(R (R Z5768 u36 36) u100 100),Z2046,Z2046⟩,⟨Z2883,(R (R Z6761 u18 18) u82 82),Z2883,Z2883⟩⟩,⟨⟨(R Z405 u88 88),Z4547,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1382,Z5219,Z1382,Z1382⟩,⟨Z2231,(R Z5863 u112 112),Z2231,Z2231⟩,⟨(R u127 Z3154 127),(R (R Z7045 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z684,Z4851,Z684,Z684⟩,⟨(R u90 Z1538 90),Z5461,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2393,(R (R Z6172 u18 18) u82 82),Z2393,Z2393⟩,⟨Z3327,(R (R (R Z7256 u18 18) u82 82) u122 122),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,Z7663,(R u65 Z31 65)⟩,⟨Z960,(R Z5006 u76 76),Z960,Z960⟩,⟨Z1926,Z5706,Z1926,Z1926⟩,⟨Z2695,Z6579,Z2695,Z2695⟩⟩,⟨⟨(R Z270 u22 22),Z3885,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1192,(R Z5129 u102 102),Z1192,Z1192⟩,⟨Z2108,(R (R (R Z5784 u36 36) u100 100) u112 112),Z2108,Z2108⟩,⟨(R u49 Z2932 49),(R Z6855 u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z459,Z4646,Z459,Z459⟩,⟨Z1414,(R Z5264 u112 112),Z1414,Z1414⟩,⟨(R u44 Z2261 44),(R Z5975 u88 88),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R (R Z3225 u118 118) u122 122),Z7148,(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨Z712,(R Z4874 u102 102),Z712,Z712⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5490 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u44 Z2466 44),(R (R Z6202 u18 18) u82 82),(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3454,(R (R Z7287 u18 18) u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z88,Z3756,(R Z7728 u118 118),Z88⟩,⟨Z989,(R (R Z5022 u76 76) u102 102),Z989,Z989⟩,⟨Z1942,(R Z5723 u102 102),Z1942,Z1942⟩,⟨Z2764,(R Z6648 u118 118),Z2764,Z2764⟩⟩,⟨⟨(R u79 Z334 79),(R Z4072 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1267 90),(R (R Z5152 u36 36) u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2138 44),(R Z5804 u102 102),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u63 Z3036 63),(R (R Z6913 u18 18) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4749 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1465,(R Z5283 u102 102),Z1465,Z1465⟩,⟨Z2339,Z6064,Z2339,Z2339⟩,⟨(R u127 Z3254 127),(R (R (R Z7202 u18 18) u82 82) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4912 u76 76) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5601,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),(R (R (R Z6230 u18 18) u82 82) u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3525,(R Z7381 u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z141,Z3799,(R Z7801 u118 118),Z141⟩,⟨(R Z1048 u22 22),(R Z5050 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2015,Z5751,Z2015,Z2015⟩,⟨(R u127 Z2849 127),(R (R Z6714 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z376,Z4361,Z376,Z376⟩,⟨Z1341,(R Z5179 u112 112),Z1341,Z1341⟩,⟨Z2167,(R Z5839 u112 112),Z2167,Z2167⟩,⟨(R u44 Z3091 44),Z6994,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z632 15),Z4806,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1499,Z5431,Z1499,Z1499⟩,⟨Z2357,Z6124,Z2357,Z2357⟩,⟨(R u63 Z3271 63),(R (R Z7229 u18 18) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4935 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5624 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2570 113),(R Z6371 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3593,(R (R Z7510 u88 88) u118 118),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,(R (R Z7565 u88 88) u122 122),(R u1 Z18 1)⟩,⟨Z922,(R Z4989 u76 76),Z922,Z922⟩,⟨Z1893,(R (R Z5671 u36 36) u100 100),Z1893,Z1893⟩,⟨(R Z2670 u36 36),Z6540,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u1 Z213 1),Z3861,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1167,(R (R Z5092 u36 36) u100 100),Z1167,Z1167⟩,⟨Z2066,(R (R Z5772 u36 36) u100 100),Z2066,Z2066⟩,⟨Z2902,(R Z6794 u88 88),Z2902,Z2902⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4568 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1392,(R (R Z5237 u36 36) u100 100),Z1392,Z1392⟩,⟨(R Z2238 u108 108),(R Z5870 u112 112),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3165 127),(R (R (R Z7052 u18 18) u82 82) u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z694,Z4857,Z694,Z694⟩,⟨Z1542,(R (R Z5466 u36 36) u100 100),Z1542,Z1542⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R (R Z6179 u18 18) u82 82) u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3359,(R (R Z7265 u18 18) u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3704,(R Z7671 u118 118),(R u1 Z37 1)⟩,⟨Z966,(R Z5010 u76 76),Z966,Z966⟩,⟨Z1930,(R (R Z5710 u36 36) u100 100),Z1930,Z1930⟩,⟨(R Z2699 u100 100),(R Z6600 u122 122),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u86 Z281 86),Z3998,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1202,Z5136,Z1202,Z1202⟩,⟨Z2115,(R (R Z5788 u36 36) u100 100),Z2115,Z2115⟩,⟨(R u113 Z2956 113),(R (R Z6884 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4736 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1424 90),(R (R (R Z5268 u36 36) u100 100) u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2300,Z6007,Z2300,Z2300⟩,⟨(R (R Z3229 u118 118) u122 122),(R (R (R Z7174 u18 18) u82 82) u88 88),(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨Z716,Z4888,Z716,Z716⟩,⟨Z1624,(R Z5503 u112 112),Z1624,Z1624⟩,⟨(R u49 Z2510 49),(R (R Z6207 u18 18) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3460,(R (R (R Z7291 u18 18) u82 82) u122 122),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3761,(R Z7746 u118 118),(R u1 Z100 1)⟩,⟨Z1004,(R (R Z5026 u76 76) u102 102),Z1004,Z1004⟩,⟨Z1950,Z5732,Z1950,Z1950⟩,⟨(R Z2778 u22 22),Z6663,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4080 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1280,(R (R Z5156 u36 36) u100 100),Z1280,Z1280⟩,⟨Z2145,(R Z5810 u102 102),Z2145,Z2145⟩,⟨(R u127 Z3050 127),(R Z6947 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4757,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1471,(R Z5294 u112 112),Z1471,Z1471⟩,⟨Z2344,Z6087,Z2344,Z2344⟩,⟨(R u127 Z3258 127),(R (R (R Z7206 u18 18) u82 82) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4919 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5607,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2536 113),Z6244,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3548,Z7426,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3814,(R Z7828 u118 118),(R Z164 u36 36)⟩,⟨(R u86 Z1057 86),(R Z5054 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2027,(R (R (R Z5755 u36 36) u100 100) u102 102),Z2027,Z2027⟩,⟨Z2859,Z6723,Z2859,Z2859⟩⟩,⟨⟨Z380,Z4438,Z380,Z380⟩,⟨Z1355,(R Z5187 u112 112),Z1355,Z1355⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z5847 u112 112),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R (R Z3118 u108 108) u122 122),Z7009,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z647 79),Z4826,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1510,(R Z5439 u112 112),Z1510,Z1510⟩,⟨Z2361,Z6140,Z2361,Z2361⟩,⟨(R u127 Z3291 127),(R (R Z7234 u18 18) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4955 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1787 u36 36),(R Z5647 u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2598 49),(R Z6380 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3613,(R Z7519 u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R Z7641 u118 118),(R u65 Z22 65)⟩,⟨Z938,(R (R Z4993 u76 76) u102 102),Z938,Z938⟩,⟨Z1912,(R Z5689 u112 112),Z1912,Z1912⟩,⟨Z2678,Z6556,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z227 65),Z3873,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1179 u88 88),Z5101,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z5776 u36 36) u100 100),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6802 u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4581 u36 36) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1400,Z5247,Z1400,Z1400⟩,⟨(R u44 Z2245 44),Z5914,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3194,(R Z7091 u88 88),Z3194,Z3194⟩⟩,⟨⟨Z702,(R (R Z4862 u36 36) u100 100),Z702,Z702⟩,⟨(R u86 Z1546 86),(R (R Z5471 u36 36) u100 100),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6186 u18 18) u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3397,(R (R Z7272 u18 18) u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3727,(R Z7685 u118 118),(R u1 Z44 1)⟩,⟨Z975,(R (R (R Z5014 u36 36) u76 76) u100 100),Z975,Z975⟩,⟨Z1934,(R (R Z5714 u36 36) u100 100),Z1934,Z1934⟩,⟨(R u49 Z2719 49),Z6616,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4034 u112 112),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1248,Z5141,Z1248,Z1248⟩,⟨Z2125,(R Z5796 u102 102),Z2125,Z2125⟩,⟨Z2986,Z6897,Z2986,Z2986⟩⟩,⟨⟨(R u90 Z502 90),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1431 90),(R (R Z5272 u36 36) u100 100),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2318,Z6020,Z2318,Z2318⟩,⟨(R u63 Z3241 63),(R (R Z7181 u18 18) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z720,(R Z4900 u112 112),Z720,Z720⟩,⟨Z1630,Z5508,Z1630,Z1630⟩,⟨(R u49 Z2519 49),(R (R Z6218 u18 18) u82 82),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3467,Z7333,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,(R Z7753 u122 122),(R u65 Z117 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5033 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1990,Z5737,Z1990,Z1990⟩,⟨(R u63 Z2824 63),Z6691,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z353,(R Z4114 u76 76),Z353,Z353⟩,⟨(R u90 Z1320 90),(R Z5160 u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u44 Z2149 44),(R Z5814 u102 102),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3061 127),(R Z6955 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4773,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1482,Z5302,Z1482,Z1482⟩,⟨Z2349,(R Z6096 u118 118),Z2349,Z2349⟩,⟨(R u127 Z3263 127),(R (R (R Z7211 u18 18) u82 82) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4925 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1733 u36 36),(R (R (R Z5613 u36 36) u100 100) u112 112),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2540 113),(R Z6292 u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3560,(R Z7494 u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3826,(R Z7839 u122 122),(R Z188 u76 76)⟩,⟨Z1075,Z5061,Z1075,Z1075⟩,⟨Z2032,(R (R (R Z5759 u36 36) u100 100) u102 102),Z2032,Z2032⟩,⟨Z2871,Z6741,Z2871,Z2871⟩⟩,⟨⟨Z392,(R Z4498 u112 112),Z392,Z392⟩,⟨Z1364,Z5191,Z1364,Z1364⟩,⟨(R Z2187 u122 122),(R Z5853 u112 112),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z3122 u108 108),Z7018,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4834 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u86 Z1528 86),(R (R Z5444 u36 36) u100 100),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2365,Z6154,Z2365,Z2365⟩,⟨(R u127 Z3297 127),(R (R Z7240 u18 18) u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4959 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1808,Z5652,Z1808,Z1808⟩,⟨(R u113 Z2623 113),Z6416,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3617,(R Z7527 u88 88),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3684,Z7648,(R u65 Z27 65)⟩,⟨Z949,(R (R (R Z5002 u36 36) u76 76) u100 100),Z949,Z949⟩,⟨(R Z1920 u102 102),(R Z5702 u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2686,(R Z6568 u122 122),Z2686,Z2686⟩⟩,⟨⟨(R u65 Z239 65),Z3879,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1188,(R Z5123 u112 112),Z1188,Z1188⟩,⟨Z2096,(R (R Z5780 u36 36) u100 100),Z2096,Z2096⟩,⟨(R u49 Z2917 49),Z6826,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4615 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1404,Z5257,Z1404,Z1404⟩,⟨(R u44 Z2252 44),(R (R Z5962 u18 18) u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3199,Z7131,Z3199,Z3199⟩⟩,⟨⟨Z707,(R (R Z4867 u36 36) u100 100),Z707,Z707⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5478 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6196 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3420,(R (R (R Z7277 u18 18) u82 82) u122 122),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,Z7708,(R u65 Z66 65)⟩,⟨Z979,(R (R (R Z5018 u36 36) u76 76) u100 100),Z979,Z979⟩,⟨Z1938,(R Z5719 u102 102),Z1938,Z1938⟩,⟨(R u113 Z2744 113),(R Z6624 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4061 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1260 u26 26),Z5147,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2134,(R Z5800 u102 102),Z2134,Z2134⟩,⟨Z3018,(R (R Z6905 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨Z512,(R Z4745 u76 76),Z512,Z512⟩,⟨(R Z1445 u76 76),(R (R Z5276 u36 36) u100 100),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2328,(R (R Z6034 u18 18) u82 82),Z2328,Z2328⟩,⟨(R u127 Z3250 127),(R (R (R Z7187 u18 18) u82 82) u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4908 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1654 u88 88),Z5595,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2527 113),(R (R Z6223 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3514,Z7346,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,(R Z7765 u122 122),(R u65 Z128 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5040 u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2006,(R Z5747 u112 112),Z2006,Z2006⟩,⟨(R u127 Z2840 127),(R Z6700 u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z369,(R (R Z4214 u36 36) u100 100),Z369,Z369⟩,⟨(R (R u90 Z1337 90) u122 122),(R Z5164 u102 102),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2153,Z5825,Z2153,Z2153⟩,⟨Z3071,Z6975,Z3071,Z3071⟩⟩,⟨⟨Z618,(R Z4780 u112 112),Z618,Z618⟩,⟨Z1494,(R Z5308 u112 112),Z1494,Z1494⟩,⟨Z2353,(R (R Z6104 u18 18) u82 82),Z2353,Z2353⟩,⟨(R u63 Z3267 63),(R (R Z7220 u18 18) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4930 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1737,(R Z5619 u102 102),Z1737,Z1737⟩,⟨(R u49 Z2544 49),(R Z6348 u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3581,(R Z7504 u88 88),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3832,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),Z5066,(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2039,(R (R (R Z5764 u36 36) u100 100) u112 112),Z2039,Z2039⟩,⟨Z2878,(R (R Z6754 u18 18) u82 82),Z2878,Z2878⟩⟩,⟨⟨Z401,(R Z4538 u112 112),Z401,Z401⟩,⟨Z1371,(R (R Z5212 u36 36) u100 100),Z1371,Z1371⟩,⟨(R u44 Z2197 44),(R Z5859 u112 112),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3140 63),(R (R Z7037 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z671,Z4842,Z671,Z671⟩,⟨(R u90 Z1533 90),(R Z5455 u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2369,Z6160,Z2369,Z2369⟩,⟨Z3318,(R (R Z7250 u18 18) u82 82),Z3318,Z3318⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4964 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1813 u100 100),(R Z5659 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2634 113),Z6436,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3632,(R Z7543 u88 88),Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30990 ok30990)
