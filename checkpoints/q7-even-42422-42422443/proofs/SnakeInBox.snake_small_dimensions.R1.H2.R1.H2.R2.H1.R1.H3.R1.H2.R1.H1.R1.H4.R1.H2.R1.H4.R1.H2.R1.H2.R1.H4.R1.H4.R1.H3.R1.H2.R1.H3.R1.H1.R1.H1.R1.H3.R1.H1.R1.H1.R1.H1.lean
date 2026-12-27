import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s27453 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 109961632350236) (lf 90117) (lf 90117)) (node (lf 131403384971407) (lf 882810541331480612) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798002144061571270) (lf 801722100888010764) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846250203) (lf 1098986069003206724) (lf 16846250203) (lf 16846250203))) (node (node (lf 2885804043) (lf 138550948364346) (lf 2885804043) (lf 2885804043)) (node (lf 30239992635415) (lf 122607492530226) (lf 30239992635415) (lf 30239992635415)) (node (lf 778331) (lf 7231925398996240449556) (lf 778331) (lf 778331)) (lf 17249018081)) (node (node (lf 1237015) (lf 123158724870216) (lf 1237015) (lf 1237015)) (node (lf 1564847) (lf 1004418179181199434) (lf 1564847) (lf 1564847)) (node (lf 16712081637) (lf 101166076264484) (lf 16712081637) (lf 16712081637)) (lf 3375425)) (node (node (lf 1269903) (lf 1098953083654496264) (lf 1269903) (lf 1269903)) (node (lf 1486246157188947978) (lf 7453223270889304653832) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 68727329415221) (lf 8117540263416377835562) (lf 68727329415221) (lf 68727329415221)) (lf 3178861))) (node (node (node (lf 4630585349) (lf 7600959364060951412764) (lf 4630585349) (lf 4630585349)) (node (lf 102816619602099) (lf 105014367191076) (lf 102816619602099) (lf 102816619602099)) (node (lf 136903762043081) (lf 801731996492808204) (lf 136903762043081) (lf 136903762043081)) (lf 139105067049149)) (node (node (lf 3154239495) (lf 1966192) (lf 3154239495) (lf 3154239495)) (node (lf 136901614297269) (lf 118760075100248) (lf 136901614297269) (lf 136901614297269)) (node (lf 1153045214564942040) (lf 1098979474081218580) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3375377)) (node (node (lf 153937533632520) (lf 8855446074954330406990) (lf 153937533632520) (lf 153937533632520)) (node (lf 47834058006599) (lf 134155384815696) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040943819) (lf 882795694166409252) (lf 16040943819) (lf 16040943819)) (lf 3260743)) (node (node (lf 12080947332) (lf 122608834625548) (lf 12080947332) (lf 12080947332)) (node (lf 1695823) (lf 7231925392399170682888) (lf 1695823) (lf 1695823)) (node (lf 9298276040563618513076) (lf 8117540267814424346674) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3252619))) (node (node (node (lf 4764803079) (lf 8265123215508996046876) (lf 4764803079) (lf 4764803079)) (node (lf 64324987412501) (lf 891817740720455718) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733439131) (lf 891816085010481164) (lf 121510733439131) (lf 121510733439131)) (lf 909407)) (node (node (lf 9731956873) (lf 9297978767246163886132) (lf 9731956873) (lf 9731956873)) (node (lf 103916399583387) (lf 1004413780731969604) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990891) (lf 909808495837659156) (lf 1990891) (lf 1990891)) (lf 3408159)) (node (node (lf 1286173) (lf 9150593984532266614870) (lf 1286173) (lf 1286173)) (node (lf 963883583378350214) (lf 1099000919389798492) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 7449731119) (lf 9002812839971183280166) (lf 7449731119) (lf 7449731119)) (lf 3162451)) (node (node (lf 127005875364007) (lf 122607895740436) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192777) (lf 7231970428395444469768) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577781943) (lf 1098986073566904388) (lf 16577781943) (lf 16577781943)) (lf 85771570872336))) (node (node (node (lf 139273) (lf 117659824472116) (lf 139273) (lf 139273)) (node (lf 103916265447573) (lf 882798991828877354) (lf 103916265447573) (lf 103916265447573)) (node (lf 1567320846489067610) (lf 738671708118220820) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 9445859000902036996286)) (node (node (lf 12013756563) (lf 123157516910646) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860061) (lf 909835982755938374) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449927719) (lf 7748380198661611896868) (lf 7449927719) (lf 7449927719)) (lf 3309867)) (node (node (lf 846764701413228692) (lf 1004406080123928584) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12101460473106039095304) (lf 6567707497755597504520) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1990771) (lf 828760199379959850) (lf 1990771) (lf 1990771)) (lf 3277149)) (node (node (lf 129205167022219) (lf 1004421474092253204) (lf 129205167022219) (lf 129205167022219)) (node (lf 133605361377491) (lf 7748524298456525225992) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114361) (lf 7748515319844572790844) (lf 16712114361) (lf 16712114361)) (lf 7896134284241535614992)))) (node (node (node (node (lf 1161938600137375748) (lf 119857237147676) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1966254) (lf 1004411579561197604) (lf 1966254) (lf 1966254)) (node (lf 9076798001593970114710) (lf 909808493555515404) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 972886377069412422) (lf 2072701) (lf 2072701))) (node (node (lf 11476787339) (lf 119860189937736) (lf 11476787339) (lf 11476787339)) (node (lf 135802102669491) (lf 1004423675128807474) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827035) (lf 7969795161945964691476) (lf 1827035) (lf 1827035)) (lf 3219847)) (node (node (lf 5838659591) (lf 9150548940839411433544) (lf 5838659591) (lf 5838659591)) (node (lf 21475885116) (lf 1004423676739420234) (lf 21475885116) (lf 21475885116)) (node (lf 1117024664420122824) (lf 1098979475154960420) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3506497)) (node (node (lf 1564823) (lf 105014366601228) (lf 1564823) (lf 1564823)) (node (lf 15772377291) (lf 738665112927502344) (lf 15772377291) (lf 15772377291)) (node (lf 13724936103172250681396) (lf 972878686527881266) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3309933))) (node (node (node (lf 2483200005) (lf 8855337961075482624028) (lf 2483200005) (lf 2483200005)) (node (lf 102816619585683) (lf 1099000915631702052) (lf 102816619585683) (lf 102816619585683)) (node (lf 136354006221000) (lf 1098969576328445964) (lf 136354006221000) (lf 136354006221000)) (lf 139104664395965)) (node (node (lf 11745239183) (lf 123159664394326) (lf 11745239183) (lf 11745239183)) (node (lf 136351858475188) (lf 134155385372788) (lf 136351858475188) (lf 136351858475188)) (node (lf 843877) (lf 846758099175309332) (lf 843877) (lf 843877)) (lf 3424531)) (node (node (lf 6107127827) (lf 136353804124246) (lf 6107127827) (lf 6107127827)) (node (lf 12027664488512367419398) (lf 115455969452114) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 15772246187) (lf 9002902910864219226148) (lf 15772246187) (lf 15772246187)) (lf 3195211)) (node (node (lf 125356406513796) (lf 118760074313740) (lf 125356406513796) (lf 125356406513796)) (node (lf 131405532717255) (lf 801715507710803976) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135043461982748852) (lf 882808893406216252) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 3506553))) (node (node (node (lf 9597689991) (lf 100067235512366) (lf 9597689991) (lf 9597689991)) (node (lf 64324987297813) (lf 945860936248999974) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003407855819) (lf 107757508788236) (lf 138003407855819) (lf 138003407855819)) (lf 2105583)) (node (node (lf 3422724115) (lf 8265042163909842763828) (lf 3422724115) (lf 3422724115)) (node (lf 138001260109979) (lf 1004418178778546244) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315693637) (lf 81371108868116) (lf 7315693637) (lf 7315693637)) (lf 3522847)) (node (node (lf 51131384569877) (lf 9150666047623862812768) (lf 51131384569877) (lf 51131384569877)) (node (lf 1646665) (lf 738665108095467528) (lf 1646665) (lf 1646665)) (node (lf 16175194287) (lf 972878685722574886) (lf 16175194287) (lf 16175194287)) (lf 3293523)) (node (node (lf 126456052375686) (lf 882810540257738772) (lf 126456052375686) (lf 126456052375686)) (node (lf 12396716473473078771784) (lf 7748479262460251439112) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1693423836756623476) (lf 1098987173078532166) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 113259361976336))) (node (node (node (lf 110510650499207) (lf 138550545711156) (lf 110510650499207) (lf 110510650499207)) (node (lf 134702591025301) (lf 972882534281707562) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101305051) (lf 828753600833699860) (lf 15101305051) (lf 15101305051)) (lf 8658067553)) (node (node (lf 1220629) (lf 136351925076026) (lf 1220629) (lf 1220629)) (node (lf 103916399665309) (lf 122608834707526) (lf 103916399665309) (lf 103916399665309)) (node (lf 1958119) (lf 765702101975515172) (lf 1958119) (lf 1958119)) (lf 3162419)) (node (node (lf 990895282651873428) (lf 891787499385962504) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 14564270279) (lf 7305577260705321746440) (lf 14564270279) (lf 14564270279)) (node (lf 7718199347) (lf 882806693443436586) (lf 7718199347) (lf 7718199347)) (lf 3375457)) (node (node (lf 128655344099466) (lf 1098959680724262932) (lf 128655344099466) (lf 128655344099466)) (node (lf 119861130453138) (lf 9002920909869565952008) (lf 119861130453138) (lf 119861130453138)) (node (lf 141303956054201) (lf 972880879511273532) (lf 141303956054201) (lf 141303956054201)) (lf 117657408552976)))) (node (node (node (node (lf 1138823) (lf 6641611578635998052380) (lf 1138823) (lf 1138823)) (node (lf 32439284441139) (lf 122606553006116) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973401673) (lf 801730896981164044) (lf 5973401673) (lf 5973401673)) (node (lf 70926889558077) (lf 1098997064119550032) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 13624500363) (lf 138551887888456) (lf 13624500363) (lf 13624500363)) (node (lf 100617327796375) (lf 107764958822468) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555800657) (lf 846777894948012052) (lf 53332555800657) (lf 53332555800657)) (lf 3318163)) (node (node (lf 12282159239) (lf 117661569302606) (lf 12282159239) (lf 12282159239)) (node (lf 178125716103172) (lf 122609640030288) (lf 178125716103172) (lf 178125716103172)) (node (lf 136355549855944) (lf 7748479277853414228004) (lf 136355549855944) (lf 136355549855944)) (lf 3195205)) (node (node (lf 8191210140627507527822) (lf 105015306240012) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053962173398212746) (lf 9002758780282980319240) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 139104933028083) (lf 846774591849726002) (lf 139104933028083) (lf 139104933028083)) (lf 3457393))) (node (node (node (lf 11074084997) (lf 8855364982673246896156) (lf 11074084997) (lf 11074084997)) (node (lf 1089973376486105234) (lf 1004400584578973734) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 51133398278219) (lf 1098976173398310924) (lf 51133398278219) (lf 51133398278219)) (lf 1153060609606779068)) (node (node (lf 11745222791) (lf 131956428636256) (lf 11745222791) (lf 11745222791)) (node (lf 33539064487979) (lf 103360469008444) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 9002857866071852417044) (lf 942183) (lf 942183)) (lf 3326229)) (node (node (lf 12550643867) (lf 136354072559706) (lf 12550643867) (lf 12550643867)) (node (lf 118211393167559) (lf 990910678095855704) (lf 118211393167559) (lf 118211393167559)) (node (lf 1639371844329750628) (lf 1098968476817162276) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3342667)) (node (node (lf 6912598055) (lf 134153237331980) (lf 6912598055) (lf 6912598055)) (node (lf 1071978770998050958) (lf 891813890416492552) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986667575) (lf 945859288189517884) (lf 7986667575) (lf 7986667575)) (lf 3391869))) (node (node (node (lf 11208351879) (lf 117659421818926) (lf 11208351879) (lf 11208351879)) (node (lf 134702591025331) (lf 1004423674323501094) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956933029675162) (lf 118753162035212) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056431)) (node (node (lf 5570453523) (lf 8855364995867386429492) (lf 5570453523) (lf 5570453523)) (node (lf 9224227824150620029082) (lf 990899676537126980) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6778560549) (lf 972858890620960788) (lf 6778560549) (lf 6778560549)) (lf 3309861)) (node (node (lf 10478164998020038557708) (lf 1004384089891045384) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 48933703852103) (lf 882780298318807048) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911023) (lf 7969840207837843128358) (lf 16040911023) (lf 16040911023)) (lf 3490135)) (node (node (lf 19864535048) (lf 1004411578487455764) (lf 19864535048) (lf 19864535048)) (node (lf 12396716473473078722576) (lf 9002857859474782650376) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1693423836756607064) (lf 12348915792) (lf 1693423836756607064) (lf 1693423836756607064)) (lf 9297996761853464100880))) (node (node (node (lf 109960357789828) (lf 1490998) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702322458773) (lf 122607895986226) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832853149) (lf 9002758786880050085908) (lf 14832853149) (lf 14832853149)) (lf 1056889)) (node (node (lf 99516339626131) (lf 9298167921729048674362) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916332548252) (lf 972886377539240006) (lf 103916332548252) (lf 103916332548252)) (node (lf 16040911047) (lf 7231925407792333471780) (lf 16040911047) (lf 16040911047)) (lf 3424567)) (node (node (lf 778255) (lf 74773166686216) (lf 778255) (lf 778255)) (node (lf 119310502109321) (lf 666607518889443336) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443662515) (lf 972878685991010346) (lf 16443662515) (lf 16443662515)) (lf 3490145)) (node (node (lf 61026049810471) (lf 860280998322323492) (lf 61026049810471) (lf 61026049810471)) (node (lf 1761367) (lf 1098953083654373384) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 972880880853516348) (lf 8389615675) (lf 8389615675)) (lf 138548129792016)))) (node (node (node (node (lf 1089541) (lf 9297969746852769595420) (lf 1089541) (lf 1089541)) (node (lf 11289920815357227335731) (lf 972867685841567780) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 8120901705) (lf 90165322481676) (lf 8120901705) (lf 8120901705)) (node (lf 68726792364093) (lf 9003002018643323879512) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1206980094170578948) (lf 138552290541646) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 9076653869361651925158) (lf 122609103994954) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12987084341976450662480) (lf 101165002522644) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 3244301)) (node (node (lf 5972860937) (lf 136353267253326) (lf 5972860937) (lf 5972860937)) (node (lf 15369576645) (lf 120952655151184) (lf 15369576645) (lf 15369576645)) (node (lf 8255283307) (lf 9002857874867945439268) (lf 8255283307) (lf 8255283307)) (lf 3342661)) (node (node (lf 123156108116112) (lf 105015977410572) (lf 123156108116112) (lf 123156108116112)) (node (lf 1654980) (lf 7969759126551875895304) (lf 1654980) (lf 1654980)) (node (lf 139104933028021) (lf 9002893911361545863218) (lf 139104933028021) (lf 139104933028021)) (lf 3228021))) (node (node (node (lf 13221798021) (lf 131951865233436) (lf 13221798021) (lf 13221798021)) (node (lf 33538661834773) (lf 1004406082137194534) (lf 33538661834773) (lf 33538661834773)) (node (lf 104576584825608357357961242) (lf 12348686348) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1056863)) (node (node (lf 9346855575561) (lf 98967723868206) (lf 9346855575561) (lf 9346855575561)) (node (lf 11585104750433446215706) (lf 1099000917242314812) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1925349) (lf 9002893894868871446548) (lf 1925349) (lf 1925349)) (lf 3375389)) (node (node (lf 12550627467) (lf 138553498501216) (lf 12550627467) (lf 12550627467)) (node (lf 118210990497927) (lf 1098997069152944216) (lf 118210990497927) (lf 118210990497927)) (node (lf 1957999) (lf 828755801064947750) (lf 1957999) (lf 1957999)) (lf 3244369)) (node (node (lf 56628540203047) (lf 1004392886789505044) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535523123217) (lf 972878683709308936) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712130743) (lf 107764488208452) (lf 16712130743) (lf 16712130743)) (lf 3408255))) (node (node (node (lf 13356032135) (lf 102266661453876) (lf 13356032135) (lf 13356032135)) (node (lf 99517816152213) (lf 1099000915765919782) (lf 99517816152213) (lf 99517816152213)) (node (lf 68725987057755) (lf 828752501322055700) (lf 68725987057755) (lf 68725987057755)) (lf 2023647)) (node (node (lf 12013707411) (lf 131953475846196) (lf 12013707411) (lf 12013707411)) (node (lf 4094124085) (lf 122608700719172) (lf 4094124085) (lf 4094124085)) (node (lf 16443547845) (lf 1098959680724369428) (lf 16443547845) (lf 16443547845)) (lf 3457321)) (node (node (lf 103914654638229) (lf 1004400582565707784) (lf 103914654638229) (lf 103914654638229)) (node (lf 44535120437257) (lf 990866690986311688) (lf 44535120437257) (lf 44535120437257)) (node (lf 1657395039200723052) (lf 972868784883367974) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3490139)) (node (node (lf 1342130966160039946) (lf 945837291984273428) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1522266157846519826) (lf 7969876220142187741192) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 16712130745) (lf 1098997068683182168) (lf 16712130745) (lf 16712130745)) (lf 8043681215233716191248))) (node (node (node (lf 1006739467) (lf 109963645616186) (lf 1006739467) (lf 1006739467)) (node (lf 9002839869819446395028) (lf 1004410480989077554) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16980353181) (lf 765693305882492948) (lf 16980353181) (lf 16980353181)) (lf 17249050873)) (node (node (lf 98966516703378) (lf 8265069196502723313736) (lf 98966516703378) (lf 98966516703378)) (node (lf 1135011022429913244) (lf 108858899685446) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15503777959) (lf 9002812838871671652388) (lf 15503777959) (lf 15503777959)) (lf 3440955)) (node (node (lf 1319055) (lf 972852292678778888) (lf 1319055) (lf 1319055)) (node (lf 1663051) (lf 828752500516749320) (lf 1663051) (lf 1663051)) (node (lf 16846315699) (lf 7969876238833885413418) (lf 16846315699) (lf 16846315699)) (lf 3228003)) (node (node (lf 11745452175) (lf 105015709827108) (lf 11745452175) (lf 11745452175)) (node (lf 135804250415315) (lf 972852293551194120) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599003) (lf 891820485607211076) (lf 16980599003) (lf 16980599003)) (lf 9150666003643397701648))))) (node (node (node (node (node (lf 155653) (lf 113260167282716) (lf 155653) (lf 155653)) (node (lf 8781505959233624260750) (lf 882795693293994020) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8191327264458147414166) (lf 101165002031116) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846250171) (lf 972885278900027460) (lf 16846250171) (lf 16846250171))) (node (node (lf 5033287691) (lf 113263120072776) (lf 5033287691) (lf 5033287691)) (node (lf 1396180759362191382) (lf 1004418177570586674) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 778327) (lf 7305712375291212873748) (lf 778327) (lf 778327)) (lf 17248952545)) (node (node (lf 450583) (lf 136352864600136) (lf 450583) (lf 450583)) (node (lf 2621500) (lf 972888583004946506) (lf 2621500) (lf 2621500)) (node (lf 16175112393) (lf 945857087824085028) (lf 16175112393) (lf 16175112393)) (lf 3408193)) (node (node (lf 1564827) (lf 1099000913752653832) (lf 1564827) (lf 1564827)) (node (lf 14698537163) (lf 738665111048454152) (lf 14698537163) (lf 14698537163)) (node (lf 68727597867061) (lf 846777896961278002) (lf 68727597867061) (lf 68727597867061)) (lf 3195245))) (node (node (node (lf 1409392645) (lf 109961632350236) (lf 1409392645) (lf 1409392645)) (node (lf 100617462112403) (lf 90167202013220) (lf 100617462112403) (lf 100617462112403)) (node (lf 136904298930377) (lf 101166210138124) (lf 136904298930377) (lf 136904298930377)) (lf 141304224719069)) (node (node (lf 5301985295) (lf 2031736) (lf 5301985295) (lf 5301985295)) (node (lf 12416630964) (lf 122610043519064) (lf 12416630964) (lf 12416630964)) (node (lf 1013431976714764448) (lf 7231970434992514236436) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3457297)) (node (node (lf 3959660571) (lf 119861129461846) (lf 3959660571) (lf 3959660571)) (node (lf 47834057990151) (lf 972892981051457618) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943787) (lf 9002893903664964468772) (lf 16040943787) (lf 16040943787)) (lf 3293511)) (node (node (lf 15302295717) (lf 6375997452) (lf 15302295717) (lf 15302295717)) (node (lf 44535523139655) (lf 801715505831755784) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135043461982863540) (lf 972875383295377458) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3375481))) (node (node (node (lf 2617368583) (lf 8855446047466539712540) (lf 2617368583) (lf 2617368583)) (node (lf 33538661720085) (lf 909832139229970470) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003542139083) (lf 103359462211596) (lf 138003542139083) (lf 138003542139083)) (lf 14093889000144529899614)) (node (node (lf 10805715081) (lf 9297996781644673400884) (lf 10805715081) (lf 10805715081)) (node (lf 138001394393259) (lf 107758515519556) (lf 138001394393259) (lf 138001394393259)) (node (lf 133056612319460) (lf 9002920916466635718676) (lf 133056612319460) (lf 133056612319460)) (lf 3440927)) (node (node (lf 15944730714125) (lf 9150666042126304673878) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035941177416278150) (lf 134148204101727) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16175194347) (lf 846777896155971622) (lf 16175194347) (lf 16175194347)) (lf 3195219)) (node (node (lf 100067236438150) (lf 860290892853379092) (lf 100067236438150) (lf 100067236438150)) (node (lf 53331750363153) (lf 7305757404690416893960) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577650871) (lf 108863999836230) (lf 16577650871) (lf 16577650871)) (lf 9297861653864642740240))) (node (node (node (lf 4899086345) (lf 119858847760436) (lf 4899086345) (lf 4899086345)) (node (lf 134702859493557) (lf 1004410480452206634) (lf 134702859493557) (lf 134702859493557)) (node (lf 1567305453124927516) (lf 7969732111551181389844) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 2105473)) (node (node (lf 14161240211) (lf 9298059835337991585850) (lf 14161240211) (lf 14161240211)) (node (lf 4094074909) (lf 1004413780866187334) (lf 4094074909) (lf 4094074909)) (node (lf 7986798663) (lf 7969741127546529169444) (lf 7986798663) (lf 7986798663)) (lf 3326251)) (node (node (lf 990879889489084564) (lf 882780300131205128) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 119310502125765) (lf 828743704423596040) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852679251) (lf 7969795174040592597034) (lf 7852679251) (lf 7852679251)) (lf 3293533)) (node (node (lf 102266259726474) (lf 1004423673115541524) (lf 102266259726474) (lf 102266259726474)) (node (lf 120410953375891) (lf 7969885227341442498568) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641107641) (lf 7969876248729490063420) (lf 136905641107641) (lf 136905641107641)) (lf 8043708236831480463376)))) (node (node (node (node (lf 1106053) (lf 123155772080156) (lf 1106053) (lf 1106053)) (node (lf 16107552912) (lf 909817291058266148) (lf 16107552912) (lf 16107552912)) (node (lf 1777753) (lf 81369229328396) (lf 1777753) (lf 1777753)) (node (lf 68727732084845) (lf 972886378411655238) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13624270987) (lf 123158724870216) (lf 13624270987) (lf 13624270987)) (node (lf 101717107859607) (lf 122607492759602) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827031) (lf 8117369114535909539860) (lf 1827031) (lf 1827031)) (lf 3227907)) (node (node (lf 5838921751) (lf 8265123239698251857992) (lf 5838921751) (lf 5838921751)) (node (lf 2621568) (lf 1098989367538212938) (lf 2621568) (lf 2621568)) (node (lf 136355549855972) (lf 7305757420083579682852) (lf 136355549855972) (lf 136355549855972)) (lf 3522881)) (node (node (lf 1826967) (lf 90166329114636) (lf 1826967) (lf 1826967)) (node (lf 14698504331) (lf 9002749773083725561864) (lf 14698504331) (lf 14698504331)) (node (lf 13724918087124272316468) (lf 101167016017970) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3342701))) (node (node (node (lf 4630683653) (lf 9298059818845317169180) (lf 4630683653) (lf 4630683653)) (node (lf 837769598330101906) (lf 860280998456541222) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1117015867454570696) (lf 972870983906312204) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 1153060609606975708)) (node (node (lf 13892722831) (lf 136353804124246) (lf 13892722831) (lf 13892722831)) (node (lf 16644513974) (lf 882810542942093372) (lf 16644513974) (lf 16644513974)) (node (lf 876645) (lf 7748479269057321205780) (lf 876645) (lf 876645)) (lf 3178773)) (node (node (lf 6107389979) (lf 138552827412566) (lf 6107389979) (lf 6107389979)) (node (lf 12027736546106405347334) (lf 122609640243282) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1126030764498567338) (lf 909817290051633188) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3244363)) (node (node (lf 1368103) (lf 122610042732556) (lf 1368103) (lf 1368103)) (node (lf 113813078204559) (lf 9002812823478508863496) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023543) (lf 891816092660973628) (lf 2023543) (lf 2023543)) (lf 3539321))) (node (node (node (lf 10134560903) (lf 102266258800686) (lf 10134560903) (lf 10134560903)) (node (lf 103916265447603) (lf 1004418176765280294) (lf 103916265447603) (lf 103916265447603)) (node (lf 120410684874907) (lf 945863679390810124) (lf 120410684874907) (lf 120410684874907)) (lf 2105567)) (node (node (lf 5570207763) (lf 8855337974269622157364) (lf 5570207763) (lf 5570207763)) (node (lf 138001260044443) (lf 972885284470063172) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315693605) (lf 1098959680724140052) (lf 7315693605) (lf 7315693605)) (lf 3178789)) (node (node (lf 51131384569869) (lf 12818571276) (lf 51131384569869) (lf 51131384569869)) (node (lf 44535120453701) (lf 801715503818178568) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943823) (lf 101166210711590) (lf 16040943823) (lf 16040943823)) (lf 3342675)) (node (node (lf 1035927981531652230) (lf 882786897200971796) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12396644407632502259728) (lf 7969840191345168711688) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13872528070710259515480) (lf 972888582535184458) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 1179664))) (node (node (node (lf 110510650499205) (lf 102266795671606) (lf 110510650499205) (lf 110510650499205)) (node (lf 103915996881045) (lf 1004421475568648234) (lf 103915996881045) (lf 103915996881045)) (node (lf 139103322218715) (lf 6936723450620822208532) (lf 139103322218715) (lf 139103322218715)) (lf 1056893)) (node (node (lf 29139004465171) (lf 138550948364346) (lf 29139004465171) (lf 29139004465171)) (node (lf 139100906021045) (lf 945864779774967878) (lf 139100906021045) (lf 139100906021045)) (node (lf 2023655) (lf 7969759141945038684196) (lf 2023655) (lf 2023655)) (lf 3227955)) (node (node (lf 990895282853224596) (lf 1004411577682149384) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 119310502125705) (lf 7453151213295266594824) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577896691) (lf 909828291207708714) (lf 16577896691) (lf 16577896691)) (lf 3408225)) (node (node (lf 1053944579064422538) (lf 1099000914557960212) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 133055269986450) (lf 945830694042075144) (lf 133055269986450) (lf 133055269986450)) (node (lf 16711884985) (lf 990895278289190972) (lf 16711884985) (lf 16711884985)) (lf 119856431841296)))) (node (node (node (node (lf 1204359) (lf 6715425576528734748700) (lf 1204359) (lf 1204359)) (node (lf 32439150206995) (lf 945846088077295652) (lf 32439150206995) (lf 32439150206995)) (node (lf 8120901719) (lf 101166075904012) (lf 8120901719) (lf 8120901719)) (node (lf 68727329366109) (lf 134148204101712) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 909820593553129611) (lf 1687630) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 135801968418983) (lf 107764488331332) (lf 135801968418983) (lf 135801968418983)) (node (lf 70925010313297) (lf 882806691967041556) (lf 70925010313297) (lf 70925010313297)) (lf 3326211)) (node (node (lf 14429642887) (lf 119860592590926) (lf 14429642887) (lf 14429642887)) (node (lf 1459221259681832964) (lf 118760074313808) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 136355549839560) (lf 7969840206738331500580) (lf 136355549839560) (lf 136355549839560)) (lf 3227973)) (node (node (lf 10805813393) (lf 122607492284428) (lf 10805813393) (lf 10805813393)) (node (lf 14832722117) (lf 828755799051681800) (lf 14832722117) (lf 14832722117)) (node (lf 136905641320629) (lf 7969840214434912895026) (lf 136905641320629) (lf 136905641320629)) (lf 3482023))) (node (node (node (lf 13221568645) (lf 117658213859356) (lf 13221568645) (lf 13221568645)) (node (lf 1089973376620322962) (lf 105015709843494) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 67626072694859) (lf 103366441533452) (lf 67626072694859) (lf 67626072694859)) (lf 1139548161054572732)) (node (node (lf 13892706439) (lf 136354475212896) (lf 13892706439) (lf 13892706439)) (node (lf 32439015923739) (lf 1004418178241675324) (lf 32439015923739) (lf 32439015923739)) (node (lf 942187) (lf 7453367392674450538516) (lf 942187) (lf 942187)) (lf 3424537)) (node (node (lf 14698127515) (lf 138553095848026) (lf 14698127515) (lf 14698127515)) (node (lf 127007486189767) (lf 118760074477656) (lf 127007486189767) (lf 127007486189767)) (node (lf 1639378441600868458) (lf 8117540260117842952228) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3359055)) (node (node (lf 3691307015) (lf 134148203995148) (lf 3691307015) (lf 3691307015)) (node (lf 1071978770998018190) (lf 909828288926007304) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712130803) (lf 972880885953790012) (lf 16712130803) (lf 16712130803)) (lf 3416479))) (node (node (node (lf 13355835527) (lf 123156980039726) (lf 13355835527) (lf 13355835527)) (node (lf 103915996995749) (lf 105014501408806) (lf 103915996995749) (lf 103915996995749)) (node (lf 9224371956933029609626) (lf 120952453726220) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2056415)) (node (node (lf 82814444134824463330082835) (lf 117659824472116) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9224227824150619963546) (lf 1004423676336767044) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2007269) (lf 9002983966861419020308) (lf 2007269) (lf 2007269)) (lf 3326245)) (node (node (lf 103914386186389) (lf 738665112055087112) (lf 103914386186389) (lf 103914386186389)) (node (lf 44535120453641) (lf 891787497707765768) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040714415) (lf 882796791798988838) (lf 16040714415) (lf 16040714415)) (lf 3277145)) (node (node (lf 19864518664) (lf 1004413777510744084) (lf 19864518664) (lf 19864518664)) (node (lf 1728595) (lf 7305793433487435923464) (lf 1728595) (lf 1728595)) (node (lf 16712130805) (lf 134152767570000) (lf 16712130805) (lf 16712130805)) (lf 7600959357463881646096))) (node (node (node (lf 109960827576454) (lf 117659958689846) (lf 109960827576454) (lf 109960827576454)) (node (lf 6936804533563976614036) (lf 1004406082942500914) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16980386013) (lf 828755799856988180) (lf 16980386013) (lf 16980386013)) (lf 8657969249)) (node (node (lf 99516339626117) (lf 113263120072776) (lf 99516339626117) (lf 99516339626117)) (node (lf 138551150198964) (lf 1004421477447696454) (lf 138551150198964) (lf 138551150198964)) (node (lf 16040911015) (lf 7305712384087305895972) (lf 16040911015) (lf 16040911015)) (lf 3473719)) (node (node (lf 1288081172219478030) (lf 122604673957896) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 13490495625) (lf 9002677715489687502856) (lf 13490495625) (lf 13490495625)) (node (lf 16577880275) (lf 101166479147050) (lf 16577880275) (lf 16577880275)) (lf 3514795)) (node (node (lf 1360147563759878158) (lf 765702102982148132) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 48934106587207) (lf 7969939270536971042824) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255135803) (lf 9002983988851651575868) (lf 8255135803) (lf 8255135803)) (lf 8265105194513416765456)))) (node (node (node (node (lf 872488965) (lf 7379535384781250838556) (lf 872488965) (lf 872488965)) (node (lf 11289920813158069854226) (lf 1004421475165995044) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 12691900407449987498056) (lf 972867685371379724) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 114852675792889672121417788) (lf 1098997064119713880) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1206980094371930116) (lf 1753174) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 9076653869361651925142) (lf 12348809296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 141302345474265) (lf 945857086750343188) (lf 141302345474265) (lf 141302345474265)) (lf 3260685)) (node (node (lf 153933104447496) (lf 138552290541646) (lf 153933104447496) (lf 153933104447496)) (node (lf 13490495621) (lf 122610311200848) (lf 13490495621) (lf 13490495621)) (node (lf 7315742795) (lf 7305793448880598712356) (lf 7315742795) (lf 7315742795)) (lf 3162439)) (node (node (lf 1351717) (lf 107764957872140) (lf 1351717) (lf 1351717)) (node (lf 1802442) (lf 9002776794681489833992) (lf 1802442) (lf 1802442)) (node (lf 136905641205941) (lf 9002902918560800620594) (lf 136905641205941) (lf 136905641205941)) (lf 3277173))) (node (node (node (lf 882795696851320965) (lf 136349911810076) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 64325524299827) (lf 882810541465698342) (lf 64325524299827) (lf 64325524299827)) (node (lf 104576584825608357357895706) (lf 118759604551692) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1007735)) (node (node (lf 44531361882121) (lf 9297969756748374245422) (lf 44531361882121) (lf 44531361882121)) (node (lf 103916399648939) (lf 891820484734795844) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990885) (lf 891794095449096212) (lf 1990885) (lf 1990885)) (lf 3391773)) (node (node (lf 14698111115) (lf 138555109113976) (lf 14698111115) (lf 14698111115)) (node (lf 127008023109831) (lf 1098997064119607384) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211023) (lf 765703201487142950) (lf 7584211023) (lf 7584211023)) (lf 3260753)) (node (node (lf 56628003266567) (lf 860278798225293332) (lf 56628003266567) (lf 56628003266567)) (node (lf 62128917192783) (lf 990893082218823688) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880279) (lf 945863686236028996) (lf 16577880279) (lf 16577880279)) (lf 3506559))) (node (node (node (lf 7305658333200028598407) (lf 109963242962996) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702322573477) (lf 1004400584847409194) (lf 134702322573477) (lf 134702322573477)) (node (lf 53332555816989) (lf 6936714443421567451156) (lf 53332555816989) (lf 53332555816989)) (lf 2023615)) (node (node (lf 14161191059) (lf 136351522422836) (lf 14161191059) (lf 14161191059)) (node (lf 4094124061) (lf 1098986074036666436) (lf 4094124061) (lf 4094124061)) (node (lf 16443547813) (lf 6567788577942053109796) (lf 16443547813) (lf 16443547813)) (lf 3522857)) (node (node (lf 121506840682645) (lf 105015709597704) (lf 121506840682645) (lf 121506840682645)) (node (lf 48933166948361) (lf 1098953083653816328) (lf 48933166948361) (lf 48933166948361)) (node (lf 1657395039200723024) (lf 91266713518118) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3539291)) (node (node (lf 1342130966965346314) (lf 1004418175557320724) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1522279351986053138) (lf 882780301003620360) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 136905775325369) (lf 134152767570028) (lf 136905775325369) (lf 136905775325369)) (lf 8265042144118633463824))) (node (node (node (lf 1812045835) (lf 1523770) (lf 1812045835) (lf 1812045835)) (node (lf 9002857884217955877012) (lf 1004411580500721714) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1135030266232520860) (lf 9002776801278559600660) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 17249050865)) (node (node (lf 98966046916740) (lf 8855365006862502707272) (lf 98966046916740) (lf 98966046916740)) (node (lf 138551150149788) (lf 1098987168514957382) (lf 138551150149788) (lf 138551150149788)) (node (lf 16712081639) (lf 846777896021753892) (lf 16712081639) (lf 16712081639)) (lf 3506491)) (node (node (lf 1564833) (lf 1004421473286946824) (lf 1564833) (lf 1564833)) (node (lf 1486246157188972619) (lf 6936714436824497684488) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16309182643) (lf 9002893906963499352106) (lf 16309182643) (lf 16309182643)) (lf 3260771)) (node (node (lf 16040452267) (lf 122607895871524) (lf 16040452267) (lf 16040452267)) (node (lf 135804250415303) (lf 9003001974662858768392) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980598971) (lf 972885277557784644) (lf 16980598971) (lf 16980598971)) (lf 98966515908636))))) (node (node (node (node (node (lf 90119) (lf 1277980) (lf 90119) (lf 90119)) (node (lf 16174669969) (lf 1004410480049553444) (lf 16174669969) (lf 16174669969)) (node (lf 9076798002144061571222) (lf 846758097832804364) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846119099) (lf 9002983993249698086980) (lf 16846119099) (lf 16846119099))) (node (node (lf 2885902347) (lf 1638472) (lf 2885902347) (lf 2885902347)) (node (lf 101717107957927) (lf 972882534818578482) (lf 101717107957927) (lf 101717107957927)) (node (lf 778319) (lf 7453286327881157722132) (lf 778319) (lf 778319)) (lf 3162371)) (node (node (lf 712727) (lf 138551887888456) (lf 712727) (lf 712727)) (node (lf 21475885116) (lf 972888576562495562) (lf 21475885116) (lf 21475885116)) (node (lf 16711983305) (lf 972878685588357156) (lf 16711983305) (lf 16711983305)) (lf 3440961)) (node (node (lf 1826971) (lf 105013292728332) (lf 1826971) (lf 1826971)) (node (lf 15772278987) (lf 7969732104954111623176) (lf 15772278987) (lf 15772278987)) (node (lf 13724936103172250681444) (lf 882806693980307506) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3244397))) (node (node (node (lf 2483134469) (lf 8043681221830785957916) (lf 2483134469) (lf 2483134469)) (node (lf 133602945179827) (lf 122606553235492) (lf 133602945179827) (lf 133602945179827)) (node (lf 123159866687688) (lf 91264834125836) (lf 123159866687688) (lf 123159866687688)) (lf 141304224719037)) (node (node (lf 9731956875) (lf 2064508) (lf 9731956875) (lf 9731956875)) (node (lf 136351858475188) (lf 14966784108) (lf 136351858475188) (lf 136351858475188)) (node (lf 1153045214564941984) (lf 7305757411287486660628) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3490065)) (node (node (lf 6107144219) (lf 123159664394326) (lf 6107144219) (lf 6107144219)) (node (lf 56630687883271) (lf 972892974609006674) (lf 56630687883271) (lf 56630687883271)) (node (lf 16846250187) (lf 891802891542118436) (lf 16846250187) (lf 16846250187)) (lf 3424585)) (node (node (lf 15302172804) (lf 115461539381260) (lf 15302172804) (lf 15302172804)) (node (lf 61028331806791) (lf 7748434226463977652232) (lf 61028331806791) (lf 61028331806791)) (node (lf 1117027414004498612) (lf 9002983983354093436978) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3424633))) (node (node (node (lf 4765048839) (lf 9150593952646429409308) (lf 4765048839) (lf 4765048839)) (node (lf 64325524299813) (lf 1004413778718703654) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510733373595) (lf 972880879511109644) (lf 121510733373595) (lf 121510733373595)) (lf 2105595)) (node (node (lf 87970662170760) (lf 7600959377255090946100) (lf 87970662170760) (lf 87970662170760)) (node (lf 138001394393243) (lf 122608700489796) (lf 138001394393243) (lf 138001394393243)) (node (lf 1876069) (lf 972858889278717972) (lf 1876069) (lf 1876069)) (lf 3473695)) (node (node (lf 33537050976269) (lf 9150593986731289870426) (lf 33537050976269) (lf 33537050976269)) (node (lf 1035945575462789254) (lf 134155384815724) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16175194343) (lf 882806693175001126) (lf 16175194343) (lf 16175194343)) (lf 3227987)) (node (node (lf 126456052433063) (lf 846758100181942292) (lf 126456052433063) (lf 126456052433063)) (node (lf 62127843385361) (lf 7453331357280361742344) (lf 62127843385361) (lf 62127843385361)) (node (lf 9150697582724241866934) (lf 972886383511928902) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 98965710602256))) (node (node (node (lf 4899086345) (lf 123157382692916) (lf 4899086345) (lf 4899086345)) (node (lf 101716973625493) (lf 93464864358442) (lf 101716973625493) (lf 101716973625493)) (node (lf 12839492374438441861148) (lf 9002749779680795328532) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8658067577)) (node (node (lf 14161436819) (lf 113262180548666) (lf 14161436819) (lf 14161436819)) (node (lf 8389107765) (lf 108864469598278) (lf 8389107765) (lf 8389107765)) (node (lf 7986798631) (lf 828755800930730020) (lf 7986798631) (lf 7986798631)) (lf 3359023)) (node (node (lf 8117414157133615939732) (lf 1004410478170505224) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13490512069) (lf 6936642379230459625480) (lf 13490512069) (lf 13490512069)) (node (lf 7852679219) (lf 9002812842170206535722) (lf 7852679219) (lf 7852679219)) (lf 3342685)) (node (node (lf 128655344124075) (lf 81371108990996) (lf 128655344124075) (lf 128655344124075)) (node (lf 133605092909203) (lf 9002902895471056437256) (lf 133605092909203) (lf 133605092909203)) (node (lf 17249018073) (lf 891816085681651772) (lf 17249018073) (lf 17249018073)) (lf 8265069165716397735952)))) (node (node (node (node (lf 1138821) (lf 136349911810076) (lf 1138821) (lf 1138821)) (node (lf 1966224) (lf 1004413778584485924) (lf 1966224) (lf 1966224)) (node (lf 66526963769431) (lf 81371108376588) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727732084797) (lf 972892974139195472) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 11476885643) (lf 131954818023496) (lf 11476885643) (lf 11476885643)) (node (lf 135802102669479) (lf 1099000916571226162) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827023) (lf 801722104780570644) (lf 1827023) (lf 1827023)) (lf 3285391)) (node (node (lf 12282159251) (lf 8855446071655795523656) (lf 12282159251) (lf 12282159251)) (node (lf 1613893) (lf 1099000918181838922) (lf 1613893) (lf 1613893)) (node (lf 131956832239816) (lf 7453331372673524531236) (lf 131956832239816) (lf 131956832239816)) (lf 3547567)) (node (node (lf 1564815) (lf 122606552645644) (lf 1564815) (lf 1564815)) (node (lf 15772246155) (lf 828753600028393480) (lf 15772246155) (lf 15772246155)) (node (lf 13724936101522781798452) (lf 1098979476094484530) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3285391))) (node (node (node (lf 4630814725) (lf 113260167282716) (lf 4630814725) (lf 4630814725)) (node (lf 1089973376620331187) (lf 1004396186532397094) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 136354476007624) (lf 846774590507466764) (lf 136354476007624) (lf 136354476007624)) (lf 1153060609606975676)) (node (node (lf 11745222795) (lf 138552827412566) (lf 11745222795) (lf 11745222795)) (node (lf 16644513972) (lf 882808887433527356) (lf 16644513972) (lf 16644513972)) (node (lf 942181) (lf 7969840197942238478356) (lf 942181) (lf 942181)) (lf 3277077)) (node (node (lf 10537361555) (lf 123159932829786) (lf 10537361555) (lf 10537361555)) (node (lf 12027736550504451858438) (lf 1098993765584724050) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 13429788193594314408036) (lf 972867685371740196) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260747)) (node (node (lf 3691372583) (lf 122610311200780) (lf 3691372583) (lf 3691372583)) (node (lf 1071978770998051014) (lf 846777894142705672) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147479) (lf 909830491170488380) (lf 8121147479) (lf 8121147479)) (lf 3187075))) (node (node (node (lf 11208302727) (lf 109962840309806) (lf 11208302727) (lf 11208302727)) (node (lf 101716973740197) (lf 1004421475300212774) (lf 101716973740197) (lf 101716973740197)) (node (lf 138003407855771) (lf 1098986069003108364) (lf 138003407855771) (lf 138003407855771)) (lf 2105535)) (node (node (lf 3422740499) (lf 113261777895476) (lf 3422740499) (lf 3422740499)) (node (lf 7010609527555859234970) (lf 972885278027612228) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852564549) (lf 945837292856688660) (lf 7852564549) (lf 7852564549)) (lf 3227941)) (node (node (lf 10478164998020038606868) (lf 107764958093380) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 48933166964805) (lf 101164196659208) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943791) (lf 1098979475289178150) (lf 16040943791) (lf 16040943791)) (lf 3359063)) (node (node (lf 2617548809) (lf 1004410478975811604) (lf 2617548809) (lf 2617548809)) (node (lf 12396716465226540187664) (lf 8117414143935113560072) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1693419988264583256) (lf 115461069619280) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 123154966773776))) (node (node (node (lf 79174032212100) (lf 109963377180726) (lf 79174032212100) (lf 79174032212100)) (node (lf 134702859460773) (lf 1004423674591936554) (lf 134702859460773) (lf 134702859460773)) (node (lf 123709890977949) (lf 747678907372978196) (lf 123709890977949) (lf 123709890977949)) (lf 8658034801)) (node (node (lf 3557007381) (lf 9298140900131284402234) (lf 3557007381) (lf 3557007381)) (node (lf 139100906021021) (lf 1004418178912763974) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892551) (lf 828760198977306660) (lf 1892551) (lf 1892551)) (lf 3326259)) (node (node (lf 221207) (lf 909801897895477256) (lf 221207) (lf 221207)) (node (lf 13490512009) (lf 666607517010395144) (lf 13490512009) (lf 13490512009)) (node (lf 16846332147) (lf 101166478917674) (lf 16846332147) (lf 16846332147)) (lf 3440993)) (node (node (lf 1433647) (lf 860278799299035172) (lf 1433647) (lf 1433647)) (node (lf 133055538421906) (lf 972852292208951304) (lf 133055538421906) (lf 133055538421906)) (node (lf 9445854497302812229816) (lf 1098981670956695612) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 123154966773776)))) (node (node (node (node (lf 1204363) (lf 6862999529118679597084) (lf 1204363) (lf 1204363)) (node (lf 63225878454323) (lf 1004418176631062564) (lf 63225878454323) (lf 63225878454323)) (node (lf 6510288969) (lf 846766893925957644) (lf 6510288969) (lf 6510288969)) (node (lf 68727329366077) (lf 8117540285406610391122) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1206973497100812292) (lf 123159127523406) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 135801968320663) (lf 122608701341764) (lf 135801968320663) (lf 135801968320663)) (node (lf 12987084341976450695256) (lf 891813891221798932) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3457287)) (node (node (lf 14429905047) (lf 123159127523406) (lf 14429905047) (lf 14429905047)) (node (lf 1459221259681832964) (lf 118753631862864) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 1925227) (lf 8117414159328276348964) (lf 1925227) (lf 1925227)) (lf 3260741)) (node (node (lf 15100813469) (lf 12819300364) (lf 15100813469) (lf 15100813469)) (node (lf 14765605060) (lf 6936741458422261956616) (lf 14765605060) (lf 14765605060)) (node (lf 139104664576181) (lf 9002857882564526833714) (lf 139104664576181) (lf 139104664576181)) (lf 3539313))) (node (node (node (lf 11074183301) (lf 119857237147676) (lf 11074183301) (lf 11074183301)) (node (lf 1482805) (lf 122607895887910) (lf 1482805) (lf 1482805)) (node (lf 50033349713947) (lf 107764488110092) (lf 50033349713947) (lf 50033349713947)) (lf 1153060609204125884)) (node (node (lf 13892968591) (lf 138553498501216) (lf 13892968591) (lf 13892968591)) (node (lf 67623924949035) (lf 972882535489667132) (lf 67623924949035) (lf 67623924949035)) (node (lf 1594336947366314084) (lf 882786896194338836) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3473689)) (node (node (lf 12550627475) (lf 131956428636256) (lf 12550627475) (lf 12550627475)) (node (lf 113812943986823) (lf 118754504335448) (lf 113812943986823) (lf 113812943986823)) (node (lf 1639378441399517284) (lf 9002983975657512042532) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3178833)) (node (node (lf 6912663591) (lf 134155384815628) (lf 6912663591) (lf 6912663591)) (node (lf 53331750412361) (lf 101164197216264) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130791) (lf 103366441926716) (lf 16712130791) (lf 16712130791)) (lf 3359103))) (node (node (node (lf 11208417415) (lf 136351119769646) (lf 11208417415) (lf 11208417415)) (node (lf 103915996995733) (lf 1098983323579875366) (lf 103915996995733) (lf 103915996995733)) (node (lf 9224371956382669815962) (lf 6272631656766815633428) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056383)) (node (node (lf 10134659219) (lf 119858847760436) (lf 10134659219) (lf 10134659219)) (node (lf 9224227823600260169882) (lf 107764958199876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876165) (lf 990873289130475540) (lf 1876165) (lf 1876165)) (lf 3162407)) (node (node (lf 121506572230805) (lf 1004392885984198664) (lf 121506572230805) (lf 121506572230805)) (node (lf 48933166964745) (lf 74772159496200) (lf 48933166964745) (lf 48933166964745)) (node (lf 8855513644349823500462) (lf 891803991053746214) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3391835)) (node (node (lf 1400875) (lf 81370236452884) (lf 1400875) (lf 1400875)) (node (lf 50033618214931) (lf 882780299124572168) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905775554745) (lf 972892980581695570) (lf 136905775554745) (lf 136905775554745)) (lf 109960827043856))) (node (node (node (lf 109960827576452) (lf 123157516910646) (lf 109960827576452) (lf 109960827576452)) (node (lf 9002857885867424759972) (lf 882810542271004722) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101304989) (lf 6936741465019331723284) (lf 15101304989) (lf 15101304989)) (lf 1056881)) (node (node (lf 810733704834072708) (lf 7896134315027861192776) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1135011022429913244) (lf 990900776048754758) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16577781959) (lf 801730898994544676) (lf 16577781959) (lf 16577781959)) (lf 3522871)) (node (node (lf 1319067) (lf 945830694914506760) (lf 1319067) (lf 1319067)) (node (lf 14564270217) (lf 6272631650169745866760) (lf 14564270217) (lf 14564270217)) (node (lf 16577880243) (lf 7969840210036866383914) (lf 16577880243) (lf 16577880243)) (lf 3539297)) (node (node (lf 1360147563759845390) (lf 1004396186398179364) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 103367511432038939215052822) (lf 8117513223126915891208) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599027) (lf 891820483728162884) (lf 16980599027) (lf 16980599027)) (lf 8265123208911926280208)))) (node (node (node (node (lf 1409359877) (lf 102265050841116) (lf 1409359877) (lf 1409359877)) (node (lf 11289920815357093109778) (lf 990882084351082532) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 123709622509769) (lf 90167201529868) (lf 123709622509769) (lf 123709622509769)) (lf 139105067245789)) (node (node (lf 3154255887) (lf 1785946) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651826838) (lf 14966784080) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890961569) (lf 972878684514615316) (lf 123709890961569) (lf 123709890961569)) (lf 3293453)) (node (node (lf 153937533648916) (lf 8265105228598277226574) (lf 153937533648916) (lf 153937533648916)) (node (lf 125357748953220) (lf 7248535632) (lf 125357748953220) (lf 125357748953220)) (node (lf 7315742763) (lf 882795692287361060) (lf 7315742763) (lf 7315742763)) (lf 3211591)) (node (node (lf 6778429477) (lf 107758515421196) (lf 6778429477) (lf 6778429477)) (node (lf 14765605060) (lf 828760197098258440) (lf 14765605060) (lf 14765605060)) (node (lf 139104664461493) (lf 972875381953134642) (lf 139104664461493) (lf 139104664461493)) (lf 3309941))) (node (node (node (lf 1105927) (lf 138548935098396) (lf 1105927) (lf 1105927)) (node (lf 29140480991253) (lf 882796792805621798) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733439179) (lf 12348915724) (lf 121510733439179) (lf 121510733439179)) (lf 974959)) (node (node (lf 1224988445433233416) (lf 6863008549512073887796) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 103916399648923) (lf 1004411581708681284) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925351) (lf 891794097328144404) (lf 1925351) (lf 1925351)) (lf 3473693)) (node (node (lf 14698373275) (lf 8265123247394833252438) (lf 14698373275) (lf 14698373275)) (node (lf 118211393151111) (lf 1099000919121363032) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584210991) (lf 7969759143044550311974) (lf 7584210991) (lf 7584210991)) (lf 3293521)) (node (node (lf 56628540137479) (lf 1004393986301149204) (lf 56628540137479) (lf 56628540137479)) (node (lf 53331750412305) (lf 101164197445640) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880247) (lf 972885284000301124) (lf 16577880247) (lf 16577880247)) (lf 3539327))) (node (node (node (lf 1122313) (lf 113261777895476) (lf 1122313) (lf 1122313)) (node (lf 134702322573461) (lf 860290894329774122) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725718605853) (lf 7231862348601457147924) (lf 68725718605853) (lf 68725718605853)) (lf 1958111)) (node (node (lf 12013723795) (lf 138550545711156) (lf 12013723795) (lf 12013723795)) (node (lf 8389107771) (lf 1098986069003329604) (lf 8389107771) (lf 8389107771)) (node (lf 15369543845) (lf 6936723459416915230756) (lf 15369543845) (lf 15369543845)) (lf 3162411)) (node (node (lf 121508719763613) (lf 122607895642120) (lf 121508719763613) (lf 121508719763613)) (node (lf 48933703852041) (lf 6051198663690790535176) (lf 48933703852041) (lf 48933703852041)) (node (lf 1974511) (lf 1098969576328790054) (lf 1974511) (lf 1974511)) (lf 3178845)) (node (node (lf 102816082649227) (lf 972882532805312532) (lf 102816082649227) (lf 102816082649227)) (node (lf 1522279352254488594) (lf 9002893888271801679880) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 17249018101) (lf 7305793462074738245692) (lf 17249018101) (lf 17249018101)) (lf 8855337954478412857360))) (node (node (node (lf 2885787659) (lf 123157785346106) (lf 2885787659) (lf 2885787659)) (node (lf 9002857885867424645268) (lf 1004413779524010034) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1826911) (lf 828760197903564820) (lf 1826911) (lf 1826911)) (lf 17249050849)) (node (node (lf 810733704834072708) (lf 117661166649416) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564859) (lf 1099000917913403462) (lf 1564859) (lf 1564859)) (node (lf 16175128777) (lf 882806693040783396) (lf 16175128777) (lf 16175128777)) (lf 3522875)) (node (node (lf 1826977) (lf 1004423672310235144) (lf 1826977) (lf 1826977)) (node (lf 1486237360290619402) (lf 7231862342004387381256) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 9224480056519836713138) (lf 972870983906623530) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3309923)) (node (node (lf 11745419407) (lf 860290893927120932) (lf 11745419407) (lf 11745419407)) (node (lf 119311441649815) (lf 1098953083654602760) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846315739) (lf 990899676335702084) (lf 16846315739) (lf 16846315739)) (lf 100066027552796))))) (node (node (node (node (node (lf 155659) (lf 117658213859356) (lf 155659) (lf 155659)) (node (lf 1425552) (lf 891802892548751396) (lf 1425552) (lf 1425552)) (node (lf 9076798002144061472918) (lf 882786895388639244) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9298289549712696230074) (lf 1098986069003436100) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5033517067) (lf 117661166649416) (lf 5033517067) (lf 5033517067)) (node (lf 101717107957911) (lf 1004421476105519154) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843423) (lf 801722102901522452) (lf 1843423) (lf 1843423)) (lf 3187075)) (node (node (lf 5838659603) (lf 8265105225299742343240) (lf 5838659603) (lf 5838659603)) (node (lf 21475885116) (lf 1004421477716131914) (lf 21475885116) (lf 21475885116)) (node (lf 16712081609) (lf 101166076493860) (lf 16712081609) (lf 16712081609)) (lf 3473729)) (node (node (lf 1237135) (lf 122605478772748) (lf 1237135) (lf 1237135)) (node (lf 13893197963) (lf 8117306057544056471560) (lf 13893197963) (lf 13893197963)) (node (lf 112434676557187077582389300) (lf 101167015788594) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3260781))) (node (node (node (lf 4630618117) (lf 8265042150715703230492) (lf 4630618117) (lf 4630618117)) (node (lf 133603213615283) (lf 1098968476817285156) (lf 133603213615283) (lf 133603213615283)) (node (lf 136354476007638) (lf 972868784883023884) (lf 136354476007638) (lf 136354476007638)) (lf 141304224522429)) (node (node (lf 9731956871) (lf 119861129461846) (lf 9731956871) (lf 9731956871)) (node (lf 136351858475188) (lf 134152767570015) (lf 136351858475188) (lf 136351858475188)) (node (lf 1153045214564909216) (lf 7453331363877431509012) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3522833)) (node (node (lf 3959644179) (lf 131955757547606) (lf 3959644179) (lf 3959644179)) (node (lf 12027736550504854519879) (lf 1004423677276291154) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16846250155) (lf 7969885242734605287460) (lf 16846250155) (lf 16846250155)) (lf 3162443)) (node (node (lf 125356406513796) (lf 122609640030220) (lf 125356406513796) (lf 125356406513796)) (node (lf 100949364644900102929432590) (lf 7969795155348894924808) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135041812513980596) (lf 1098976173398786098) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 3449251))) (node (node (node (lf 79187223900077411688054791) (lf 98967723868206) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 64325524299797) (lf 105014501179430) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003542139035) (lf 1098981670956531724) (lf 138003542139035) (lf 138003542139035)) (lf 2105591)) (node (node (lf 1204243) (lf 109963242962996) (lf 1204243) (lf 1204243)) (node (lf 138001260109995) (lf 945863680263340100) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852630117) (lf 990873288056635412) (lf 7852630117) (lf 7852630117)) (lf 3490079)) (node (node (lf 51129237020685) (lf 9298167939321234718810) (lf 51129237020685) (lf 51129237020685)) (node (lf 1035945575865442438) (lf 666607512983797768) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16175194319) (lf 101166210482214) (lf 16175194319) (lf 16175194319)) (lf 3277139)) (node (node (lf 126455515504774) (lf 1004406080929234964) (lf 126455515504774) (lf 126455515504774)) (node (lf 62128917192721) (lf 846751502105542664) (lf 62128917192721) (lf 62128917192721)) (node (lf 2039929) (lf 108864000065606) (lf 2039929) (lf 2039929)) (lf 109960827043856))) (node (node (node (lf 598025) (lf 131953475846196) (lf 598025) (lf 598025)) (node (lf 134702591025317) (lf 1004418177033715754) (lf 134702591025317) (lf 134702591025317)) (node (lf 1567320846489067548) (lf 6272640663966070390804) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 8658067569)) (node (node (lf 7748434236364146507923) (lf 123157785346106) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107741) (lf 108858027147334) (lf 8389107741) (lf 8389107741)) (node (lf 6912794663) (lf 6936741473815424745508) (lf 6912794663) (lf 6912794663)) (lf 3457327)) (node (node (lf 990895282853224602) (lf 891817738707189768) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 110514274869385) (lf 7231790284410349322248) (lf 110514274869385) (lf 110514274869385)) (node (lf 8255332403) (lf 846777896424407082) (lf 8255332403) (lf 8255332403)) (lf 3318163)) (node (node (lf 128654538793098) (lf 122605479493652) (lf 128654538793098) (lf 128654538793098)) (node (lf 133055538446547) (lf 7969903241739952013320) (lf 133055538446547) (lf 133055538446547)) (node (lf 17249018041) (lf 7969903270327254335548) (lf 17249018041) (lf 17249018041)) (lf 8855364976076177129488)))) (node (node (node (node (lf 1204357) (lf 138548935098396) (lf 1204357) (lf 1204357)) (node (lf 1466419) (lf 90166329475108) (lf 1466419) (lf 1466419)) (node (lf 6510288983) (lf 1098959680723648524) (lf 6510288983) (lf 6510288983)) (node (lf 70926889558125) (lf 118754504278096) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 13624369291) (lf 136352864600136) (lf 13624369291) (lf 13624369291)) (node (lf 135802102669463) (lf 122608164470844) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843297) (lf 9002812830075578630164) (lf 1843297) (lf 1843297)) (lf 3293443)) (node (node (lf 14429642899) (lf 9150593976835685220424) (lf 14429642899) (lf 14429642899)) (node (lf 178127595176005) (lf 115455096930384) (lf 178127595176005) (lf 178127595176005)) (node (lf 136354878750920) (lf 846766895268331556) (lf 136354878750920) (lf 136354878750920)) (lf 3178821)) (node (node (lf 1826959) (lf 105014500835340) (lf 1826959) (lf 1826959)) (node (lf 129207314800843) (lf 747672310303211528) (lf 129207314800843) (lf 129207314800843)) (node (lf 13724936103172250566708) (lf 7231970451485188653106) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3375473))) (node (node (node (lf 10000343173) (lf 8265069172313467502620) (lf 10000343173) (lf 10000343173)) (node (lf 1089971177462849682) (lf 860285396503117862) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1794139) (lf 882803388063301644) (lf 1794139) (lf 1794139)) (lf 9445872513900345000124)) (node (node (lf 13892706443) (lf 138553095848026) (lf 13892706443) (lf 13892706443)) (node (lf 1531963) (lf 1004410481660166204) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 846758101054357524) (lf 876647) (lf 876647)) (lf 3293461)) (node (node (lf 10537361547) (lf 131956025983066) (lf 10537361547) (lf 10537361547)) (node (lf 12027736550504854511622) (lf 1099000918718709842) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 13429788193594314408036) (lf 90167201890340) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3293515)) (node (node (lf 3154436103) (lf 12818677772) (lf 3154436103) (lf 3154436103)) (node (lf 999912930287337614) (lf 882806691161735176) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121147447) (lf 103366441697340) (lf 8121147447) (lf 8121147447)) (lf 3219847))) (node (node (node (lf 13355786375) (lf 1425454) (lf 13355786375) (lf 13355786375)) (node (lf 101716973740181) (lf 990896932522786854) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003407790235) (lf 108857020432396) (lf 138003407790235) (lf 138003407790235)) (lf 2056439)) (node (node (lf 3422773267) (lf 8265069185507607035956) (lf 3422773267) (lf 3422773267)) (node (lf 9224227824150620029098) (lf 1004421477313478724) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852564517) (lf 9002956945263654748180) (lf 7852564517) (lf 7852564517)) (lf 3260709)) (node (node (lf 10478164998020038606860) (lf 118760074371160) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 40136939708425) (lf 846751500762972168) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911055) (lf 846767994779959334) (lf 16040911055) (lf 16040911055)) (lf 3424599)) (node (node (lf 19864535076) (lf 891794096455729172) (lf 19864535076) (lf 19864535076)) (node (lf 12396716473473078771728) (lf 846751503984590856) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1693423836756623448) (lf 118759604551760) (lf 1693423836756623448) (lf 1693423836756623448)) (lf 98965710602256))) (node (node (node (lf 900799099506311300) (lf 113261912113206) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 134702859460757) (lf 1099000916034355242) (lf 134702859460757) (lf 134702859460757)) (node (lf 16980353243) (lf 747678909252026388) (lf 16980353243) (lf 16980353243)) (lf 8658034785)) (node (node (lf 10182836931262867980292) (lf 9150593969139103825978) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 139100905971869) (lf 972886383981690950) (lf 139100905971869) (lf 139100905971869)) (node (lf 1892519) (lf 6936777502612443775012) (lf 1892519) (lf 1892519)) (lf 3359031)) (node (node (lf 778263) (lf 105012487913480) (lf 778263) (lf 778263)) (node (lf 14564270277) (lf 8117233999950018412552) (lf 14564270277) (lf 14564270277)) (node (lf 16443662547) (lf 945857088226738218) (lf 16443662547) (lf 16443662547)) (lf 3473761)) (node (node (lf 25841409253391) (lf 1004393987374891044) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089990970954113170) (lf 74774039101448) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 8389615707) (lf 8117540273311982485564) (lf 8389615707) (lf 8389615707)) (lf 136349106503696)))) (node (node (node (node (lf 80273610948740) (lf 98966515908636) (lf 80273610948740) (lf 80273610948740)) (node (lf 32439284424723) (lf 972882533879054372) (lf 32439284424723) (lf 32439284424723)) (node (lf 8120967257) (lf 882795691481792524) (lf 8120967257) (lf 8120967257)) (node (lf 68727329235005) (lf 990910672525819992) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1206980094371930122) (lf 136353267253326) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 7010591510958326464662) (lf 122608835559494) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450695248) (lf 909828289731313684) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3178765)) (node (node (lf 963870385950048390) (lf 131955220676686) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 178127595151364) (lf 122610042732624) (lf 178127595151364) (lf 178127595151364)) (node (lf 7449976939) (lf 846766897147379748) (lf 7449976939) (lf 7449976939)) (lf 3293509)) (node (node (lf 15100813457) (lf 14966784012) (lf 15100813457) (lf 15100813457)) (node (lf 14765605060) (lf 765686708812726280) (lf 14765605060) (lf 14765605060)) (node (lf 139104933028069) (lf 882803388868755506) (lf 139104933028069) (lf 139104933028069)) (lf 3178869))) (node (node (node (lf 13221666949) (lf 123155772080156) (lf 13221666949) (lf 13221666949)) (node (lf 33538661834789) (lf 860290894061338662) (lf 33538661834789) (lf 33538661834789)) (node (lf 104575551798932480008470554) (lf 108863999754252) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 1056887)) (node (node (lf 1187857) (lf 138555109113976) (lf 1187857) (lf 1187857)) (node (lf 11585104750433446281242) (lf 1004421476776607804) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1892581) (lf 882786898073387028) (lf 1892581) (lf 1892581)) (lf 3490073)) (node (node (lf 14698111123) (lf 136354475212896) (lf 14698111123) (lf 14698111123)) (node (lf 127008023060679) (lf 122610042896472) (lf 127008023060679) (lf 127008023060679)) (node (lf 1639378441600868452) (lf 1098968476817391652) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3211601)) (node (node (lf 30239724199943) (lf 738671709124853780) (lf 30239724199943) (lf 30239724199943)) (node (lf 62127843434569) (lf 945857085945036808) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712130775) (lf 1098981675520393276) (lf 16712130775) (lf 16712130775)) (lf 3383707))) (node (node (node (lf 13355901063) (lf 100067638165556) (lf 13355901063) (lf 13355901063)) (node (lf 134702859460787) (lf 1098969576328912934) (lf 134702859460787) (lf 134702859460787)) (node (lf 1810525) (lf 6567779561946705330196) (lf 1810525) (lf 1810525)) (lf 2023663)) (node (node (lf 10403094675) (lf 123157382692916) (lf 10403094675) (lf 10403094675)) (node (lf 1548349) (lf 107759388057668) (lf 1548349) (lf 1548349)) (node (lf 1876133) (lf 9003001981259928535060) (lf 1876133) (lf 1876133)) (lf 3424553)) (node (node (lf 121508719730843) (lf 860278797419986952) (lf 121508719730843) (lf 121508719730843)) (node (lf 48933703852101) (lf 972852292208394248) (lf 48933703852101) (lf 48933703852101)) (node (lf 1974385) (lf 909818389563260966) (lf 1974385) (lf 1974385)) (lf 3440987)) (node (node (lf 1342130966965370923) (lf 122605479264276) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1522279352254513235) (lf 7748515291257270468616) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 16712130777) (lf 118759604715608) (lf 16712130777) (lf 16712130777)) (lf 7896107262643771342864))) (node (node (node (lf 1138699) (lf 136351656640566) (lf 1138699) (lf 1138699)) (node (lf 9002857885867424759956) (lf 882803389875388466) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 139103322218653) (lf 7231889370199221420052) (lf 139103322218653) (lf 139103322218653)) (lf 1056865)) (node (node (lf 85771907383428) (lf 8043708267617806041160) (lf 85771907383428) (lf 85771907383428)) (node (lf 138551150198940) (lf 1004423676470984774) (lf 138551150198940) (lf 138551150198940)) (node (lf 16577781927) (lf 7969795170742057713700) (lf 16577781927) (lf 16577781927)) (lf 3391803)) (node (node (lf 1319063) (lf 972882532000006152) (lf 1319063) (lf 1319063)) (node (lf 972888033719779464) (lf 6567779555349635563528) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16846315731) (lf 882798990822244394) (lf 16846315731) (lf 16846315731)) (lf 3162467)) (node (node (lf 11745452199) (lf 1004400584444756004) (lf 11745452199) (lf 11745452199)) (node (lf 119311441748167) (lf 9002956938666584981512) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599019) (lf 7969885260326791331908) (lf 16980599019) (lf 16980599019)) (lf 8855446040869469945872)))) (node (node (node (node (lf 2483101701) (lf 9297996768450533867548) (lf 2483101701) (lf 2483101701)) (node (lf 11289920815357227327506) (lf 1004423674189283364) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 136904298930391) (lf 1098968476816801804) (lf 136904298930391) (lf 136904298930391)) (lf 139105067245757)) (node (node (lf 5301739535) (lf 1835104) (lf 5301739535) (lf 5301739535)) (node (lf 9076653868811560468630) (lf 122609640865874) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 141302345474209) (lf 101165002752020) (lf 141302345474209) (lf 141302345474209)) (lf 3326221)) (node (node (lf 153937533648904) (lf 8265123242996786741326) (lf 153937533648904) (lf 153937533648904)) (node (lf 1630279) (lf 134148203995216) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 7969876235535350530084) (lf 7181262891) (lf 7181262891)) (lf 3227975)) (node (node (lf 1315106070263537668) (lf 122608700391436) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1802436) (lf 6936777487219280986120) (lf 1802436) (lf 1802436)) (node (lf 1135043461982863588) (lf 1098976173398556722) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3342709))) (node (node (node (lf 2617319431) (lf 8265105201110486532124) (lf 2617319431) (lf 2617319431)) (node (lf 64324987412517) (lf 1004410480183771174) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003542139091) (lf 882808885621522444) (lf 138003542139091) (lf 138003542139091)) (lf 974943)) (node (node (lf 1225023080250851336) (lf 100067638165556) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 138001394393267) (lf 909834889686761540) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990887) (lf 9002902902068126203924) (lf 1990887) (lf 1990887)) (lf 3490077)) (node (node (lf 8043618171440365453450) (lf 8855446079352376918102) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1035945575865450695) (lf 122610311331932) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 7449927727) (lf 801731998506172454) (lf 7449927727) (lf 7449927727)) (lf 3342673)) (node (node (lf 10847144912193109417990) (lf 1004400583371014164) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 62127843434513) (lf 1098979473275912200) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577781975) (lf 107764488437828) (lf 16577781975) (lf 16577781975)) (lf 6862891436130552741904))) (node (node (node (lf 1140924423) (lf 1474612) (lf 1140924423) (lf 1140924423)) (node (lf 103916265447589) (lf 882810541734133802) (lf 103916265447589) (lf 103916265447589)) (node (lf 68725987057693) (lf 7305649324896429572116) (lf 68725987057693) (lf 68725987057693)) (lf 1958079)) (node (node (lf 14161207443) (lf 8855446060660679245876) (lf 14161207443) (lf 14161207443)) (node (lf 33539064504349) (lf 1099000917779185732) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892455) (lf 7305658340891777351716) (lf 1892455) (lf 1892455)) (lf 3244331)) (node (node (lf 121508719730837) (lf 860290892048072712) (lf 121508719730837) (lf 121508719730837)) (node (lf 12101460469257547055112) (lf 6272559592575707807752) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2105585) (lf 9002983976757023670310) (lf 2105585) (lf 2105585)) (lf 3244381)) (node (node (lf 129205167055019) (lf 972858889748545556) (lf 129205167055019) (lf 129205167055019)) (node (lf 12470512453668972421138) (lf 891787498379329544) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16712114393) (lf 882808886426894396) (lf 16712114393) (lf 16712114393)) (lf 113259361976336))) (node (node (node (lf 5033271307) (lf 136351925076026) (lf 5033271307) (lf 5033271307)) (node (lf 1499191) (lf 97862910869554) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 6936777493816350752788) (lf 794719) (lf 794719)) (lf 17249018097)) (node (node (lf 98966516703364) (lf 119860189937736) (lf 98966516703364) (lf 98966516703364)) (node (lf 1564855) (lf 111057050402890) (lf 1564855) (lf 1564855)) (node (lf 16711999689) (lf 891813892295540772) (lf 16711999689) (lf 16711999689)) (lf 3350935)) (node (node (lf 1269911) (lf 74774039224328) (lf 1269911) (lf 1269911)) (node (lf 1486246156383641610) (lf 7305649318299359805448) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 2007157) (lf 1098971775352045610) (lf 2007157) (lf 2007157)) (lf 3342691)) (node (node (lf 16040452263) (lf 1004406082002976804) (lf 16040452263) (lf 16040452263)) (node (lf 135804116164807) (lf 738671705165299724) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315707) (lf 107759387934788) (lf 16846315707) (lf 16846315707)) (lf 102265050841116))))))
set_option maxRecDepth 524288 in
private def p27453 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b140b946958d9205ca349c6c302e5034e35480d2808f1a5402340098d260022347c68f00111a2e34580088d0b1a140044f5b898e3a2a21cc48108710fd624183f4874f12141d3449588fe125207fc48901fd129e24384a69d8313e47604f598cee0c2a765c57b1d953d5e2658e8e9ca313547284e4f85fa393a0d0c0350341080e1808202875f12341d743ad891a0eb21d9c48d07650a6617f8298853b0bfc14e429f85fe0a7a16ac2fd05a90b3e17e82ce859b0bf4166440989161022203c48b080d10162458404852f0bfc14b429b85fe0a6a200c48b0801100e24584029c4f151c713445589121152228c48908a1114e24484528947121c25144a1890e1282252c48709493b7626d8edc9cdf122c7374e7b85fe39ea355c0c904361aac0774f5582be01d27a9c76d0d671e9c3594f5189de0722762c4f91d891b0636081728daf1e9c36b47518ee61d42378c7a70de13d3e2c58f4d862a3d2e38b879c9e9307e47a3c08903cd3d16357879c9e87016427c83469e8317ec2fa8232816302c405680169e7f11fc33b84949e7b077c167449988fe126279dc03306391516277850e8a8715142a184c29e731db43d2c7a70f493cde277850a9e6b0134799c02f00d93cc60ff855d04113ba626e8ee89e5f1ba43874f2d8c8e193c3154f298af63ca2795c48b0b7e0cdc2034f2981ca0faa793c47f0cee125475783089e4b14a426142d185fa0b42371c6ff0dc53c8e06d83ec9e433c5478c4f1f805e03dc78ec01300d93c6e2458487084d3c6602681c89e2f122424583e69e2b13dc279866091d320ec16d88e89e27036c1f54ea98cf63aa2788c02f00e13c3e1b48f0d89da0d0a3c7c4ef03891b962ad878f0dc93c2e04e81f485a70bf41694f0985fa17ec1694f078a5202440f44f059dee3bfa781c03f037d3c062a8854d09853bfe03e81da894f1a0c2534efd8832241a487c413081e10444874efb98760464601472f80fa1cba77cc51d00fa3b6c0ed8ef79c821a5a779c2fd0ada15c416a472f8a3e1cbc7794ef5804e3bc2779c08703b53bc626483168d0f132428e807d004e1a1a38bc7670e2d069e26e8039034d1abe3b386ae9ddf157c2ae86609ddb18a42d14eeb8e321ac637f86b09dd300e40d24ee7897a12fc3034e2989f238a2772c6550ca2193c0e0829f030e080a3b7c76f1dc71e4c3c8855a9dc319ac1834edf88fe19cc1e384969dbb09c4767431389920c4a76dc07d1d293b6626386150a693b5e265851d00fa3a3c0ec8e410d951aae37486aa9dab3ae433c86609da717642f386609da3021c0ec46e98f5a1ba2767c035034d3b3605580c49a8b35140e68cfc9c0f3b3426784cb1c0d3b3669084c71a453b2e07283ee9d9300841894ec780a602d41a34ec580b23b0e0ff81c69d830a1471443e387c6244a75fc7011d7b1edc3724ebb82f6063406246bb8f661aea75cc5f70bea130a75bc1cd1a5d3ad626985e10a153ace092843a8763123405a83b09d6311fc18584971d5f1c243b8c7730ee13ab62f9812b056d3aae17e86031d53150c330416b89120bf4302866082d305a40ba816a9d2712d474985349d4f090406480ee9d4b139c022832c9d47023425e81eb1d4304d400b4e9f8a36372a73ec4d51b7a135c2698dd71cfa30ea74ec1ed016e082a74dc5fb0cc13a663c286cc9d2f184c29a4e95803602ec04a4e938f021eb43bb4e918c261632747c025033d3a3628d85309d1709140cf4e898a3a14c2743c61509553a16018806c9d070c4c29a8e818e261e163d087849cff155c1054e798c2a163236ece790db91a36346879b0b1939f668280251bb2131425d8e7f1cfa39c40cf8d89193a08d412280d9046236cc15782bb1ae201f428e868783b61b74343870f062d39fe26286918da21a4438b83169cfb131426b84d31a0a376411f819e9cf7170c08a829a8e4f1c9c73cc7ad0e1d39de006831c9ceb133401583169ce7032c0774e71899e09240cf4e6f8b8604542024e6d81de1b3c356c78d0d5939ae39387ad0d2d39a62e985dd0cc1399e08285ad1ccb047c731c5cf1cc31adc3b987a89cbf0dd403946ef820616bc14185cf0dde1edc3d140ff8bf2114207cc4d7034501d607f800f01f101ce03a800b00e5397624384a69cb7175c2f286609cb313bc29bc28b0a6701540e444ab8a6e12ac2994e578c6a03d272ac51b0a69394e7298cb104ce3242729c26d04be3282728c36f0639393e30182ce9c9b000c725463581ae03540c843b18aa60ec2319c6330c8a18d2711c25d1c45392e2b2821a9c9312341d847238ece1c8a723c5311c8b155c286478f8f6e1e3a721c7ad0e4d1c6e343871a9c831eb436e4e3f84c20ab271ec0010e8f14740ec471d8d1a1d1a344c6890e39068613281a08e5f0dfc39786e09c7714d439387ad0f0138e6333855a9c6f036407e472f8d221cba36ac7ad0da938d626b81a49c672ffc60a826118251bae37586df8f421b7a718c0db01f938be26b81a88d471e4c3514e2d821e044c00b4e2b8222043400b4e2980b20722713c48907060ec2712c24f0b53036411745a38b5212ec2d14e2381b215c41174e2182ee05fc0b34e1f82f206040b342a7850a0a9a6c1cd831c3e08ec1228cec9c3f342411b8d8c9b0733ec6c1823f1b6d387670e8e1f0036007c5ff4e1f9c3a2d740128b469c3b007401180291691) (q (ReplayFast.packedGroup 6 0x40a6368869d0131402e1fb9009809e0d12524c07f1d2928ce03f8098945f292480486cb0dd21b3c3be88fb046a40bc4f680290da21abc077900b145e29545198a37028a263a519d03f11f528be47d8235205216342c582e70cd628dc1838a330e0a092c3788a2f1dfa086a475c2db05ce23aa805d02f2015402681789ed005223ec11a9009033d41061b78510a07f098c519503d8d9e40ee3be8586a07315bc2cf503786de143a814c565205228ba524c0cb01922924517903585fa0bfc819c0e50af608ca814c2fd05fe15842b1823301ca2922728c0371ca128ae28e9029145514be3c2852e9033206404a46eb8002000c0ed86eb043940be8178a32a06300d471a502f91f6097c133824d04ca28dc52a8a2f1376263c8178ee9147540be0a287590d5a1c5477a8a52a05b15c4116502b80fa0262814c2fd0602145428d81eb0122290a813c2b1204b147477f48198d321b3240ac161028a205416e8818a047136479d502187ee3c4a80fc3f706d240762768344a03715a406883daa03300bc80bc0db01f5405626c901386e23cea808c19f0b16403e3be86cea01b0bf417f822d045612ec00781a8a01727b4804c4cb14a5401e1b99002a00b15942c5500389aa3cea800c56f1e45243617f82a291f70bfc1518a3291f300c426d81a88fbb0bfc180804d03851f6e2f887768fa71f743e988f9077e1f6a3e9c3c707761f4a3eec7dd11f60ef4486491d897e0d0c1f247e1923a0f0c1da87e0923b1fcc1dc891c87cb0f9420445758af215d230dc5f10c353ffe64c8dd3049234027fec6831ebd3fee0cb84a68117022c1cc4ff98326059a731c5ad020a19bc731811c9fef04f430284509feb029405380169ecf3d9c1854ff3824617c415b4ff18b820a7a7f7c1971cb93fb62d8810b05053fae2688314829f048c170814f1f1d3fa622e893890630f041da883090530eec4144efd820616bc141494188262492487c90f1dfa25027f3c8b30832222a484c41512113f9640488af08b6203a404c45908be20227f1c11508112426207841712113f862d685ca9fbf12f40f4412d825a0582071c0e301be06427eec41512053d4e33784171ea53f6e09882e902c13f6617e813103213f5e2a980b507653f5608b81909f9300dc07d412b8be604aa289c5710b49053e7e4814e8a23144425b85129fa7149c0f44fd19f9205327e7c0d904551bd608a84068c871bd43214fcb87063f2a7e6c13703213f2e322864908a6060472446a3817e1a8c0a64fc98d7e1bea349c6b30d251aee35d814c9f8f06042294fc58dae07427e1c0951f831a7c38c4fbd9ec20c52347c68f0dc1387e0b48e1f02ce3ef40624f8d832a3e327dfc04f1e213ef601780691f553eee055854706620eca7dcc63501f53e7617e8f9c9f6f00bc74880168ed71dac24a4fb58d661c141854fb3805e03ea236c13308da059a7d8c4b9098216927d7c4d30b493eb60ca84751f193d7633e8f5c8573048c15c4fab825a04bc00b42b985c20ae27d4c1910522080a353c0650d4d3e9e323864f0c613e9604c8fa38a6a3e8634f878a9f3f16ec3304f9d8bfe0b442bac5750cc107ce2a081f29f371c243b884989f33009c04c4f978c060b4a7cac5f908d618c27c9c2e71dc13e4632b82029f1f048c15cc5f105713e3634184a49f17136418e4f898dfe10e27a9c4991ea6047a7c3c67d08e63d7a7c2c6d30e313e0e18386b7023d1b06715829c8d771aec360412b825610ea7c0c4ef1eff01340e34f7d89de071a7bdc4f906893de60c080c49eef049422e85ef08753dd62658f739eae3a6429a4f7187060ec27b7c13d0c0a114a7b6c331075d3dae19883b30cae101a184c67506113da623684a49ecf1a943844f5d88ee3d727b2c6770611125e75784969c4f02ac7134f6389a6143a3cac70b0f293d86342870e9ebf065c2524f5d832a129235bc6b70e113d3e2a081f49e7b13bc78c46a7817e1a9c2ad46a38d461af23bfc71d0e291dae3bf876a9da3065472e4eb38e2e1b0a754c6e30d893a9e01a8e2e9d2f0e7c1cc838308f53a46024804b03213a2e34786c29ce305cc3bc46a78d4e1e52733c54707651ef62668f4e8f770cc420347b98bde1e423dbc09f017d1ed60188e2e8f6703942bd82308f63002c00980fc8f5f104c73347ad898e3a423d3c4c71d2d1e861808f3c8f3717dc75447938a3e3b423c8c4811d651dce0148e708ecf133c745475980563a9a24bc47f092d1c360158310886f120421b443b890210ea34ac70d0d291c2e386870a8dfb1c3437e46f58e1a1bd236dc70d0db51a9e38686a682e71dcc0b946bf8ee61afa37fc7730eb11a963b986a48d6f1dcc35b40098dfe0022369c6ff0da51a7e37f869e8ddb1bfc376468f8ece1a3a3b1c7670ec51cf63b3873c8d3b1d9c34e47498ece1d22023c793008d1e363c987908dcf1e4c37346d98f261b62069c7a701a51d3e3d3874e8e4b1e9c392477f8f661ec23aac7b30ea91bde3d986f68eef1edc3bb474d8f6e1d32399c7b70e651df63c6879a8ec31e343b047538f1a1d4a3afc7a10ebd1ce63d087388e571e8439546998f421a6239bc7af0e6d1b1e3d686c68d0b1eb434247418f5a1d02321c7bd0c851dee3dc86428ef31eec32147778f6a190a25ac77b09691b263bc84b48d8f1ddc25a46c58efe12d2361c77d096905ce36381728d53) (ReplayFast.packedGroup 6 0x7a2050c3a30fbd011e019849303622fa44c0803917162d7c0658019001e002c5fe8047047a1e445d540478996147c03f80cb1eae12d476b86cb02861d0434286c70d920f6c08480a1064a011c3544791977e2ff45c884cb00fe1b2434b80ed01311b2628f8e410d0a1b1c0dd8792836300e4019849317162d7c065801900160e4c5fe8bfb0996051c83f8bd1096a08f45d585850d2e39043648b9b0a3a01f40ec86c703da06c426f907c8d93003429490828b0b051c8158b9b0a330aec78344b59cda3d5a249cb5f0ac6032c01980390032003c24984bf09be14645c484c71cf22dec364858507b61c743a087970f5a2e1c1c98b810a3612d22c2c563063600cc01c801900160fc42c287970f3a390c3578e73028e2e1c1c987908b0b131c18d8033007216123c8cb83170241b41d083a306822dfa364c4c7046a09045bb8231055e0aec7548b748b0b0fc42c585c70826161228cc4df0ac6032c00c8249099e1b247ab86cb0da21b3c3a086c70d5e1df41ed83dd0a2e146c28c8e730f5a16342c584830f22183c2d686ff0ef11b262678249063600cc364449396be0c6c019803909262e2412484cf0d931b2436787728d93158c065877d0e3a162c1ed85c708260fc42148bf88b0b10a45c24493898e2d7c2b180cb063600cc01c801900162dac5b78493170e0e4c5c18b8100fe3a4c83687310e5a1cac38e83db07e20d145bf8009064a1b22249c56301961e9c3c087890f0e1d043b1877d07b604142638563028e184c3d384670b0a124c7a94e9387420e8c1a18b7e96df00e400c84c716be39e40198b6b16f60c6c26a800d00160f4c28a851d0a36130c5ba8b81072607a40f382c3057607ec2be8f490b760d12249c613028e131c2b180cb0f021e243c387410ec61df41ed84670b0a124c3d74b6b898e158c065831b09aa09248428f570c1e1b2c36787410efa0f6c3d7858a96bf0c6c26a8033007200dc0058b5d16e6133c2b18b5f07262db45b88b6b0a362dbc723906d07420e8c1a18b689c8f390c3c08e4696df146c26f84ed0d922da439583a320d92d7e01b803316e6158c01c8b5d0636135400683d316de2dc4309839b1d26145428e8b5f210a13a42768f499e9207a41d98ff707214216267850f0b8e16143cc87851c8a12aa749c613099e3a4c3d384df0f0e1df42c285c70a1d420e15d81e8a103185c41e50698b7e130a5c8cb91050a41a425f81c8a0ff090c0a28e6d033d41f60e38b90a0f701e40b9507983ee071a83bc0bb013541d603f8094a0e710b42db8424a0e30aec118506f847e321a836c07f0a360dfa754c51d1d52409273cc2471cf205143ce86af1ce541ae14281c8a0d308d41178285177d419e2b180cb04921dcc36586cf0e821df41ed858b07e2171c21450658b3a18b2831c08f01220b4a7f1c5c31fc54186016819e9c7701fc28d8e3b06fd417e012801f16a141760688237043a22fc0cf451384ba144a82dc26f05fa057c82d49b18ade265621e8f2293231c5c4c4c02d09a20c5a4c2c2e10b191b16362899a917f1ba436548b992962a42362c6c5131226140418991047a22e44ca82630d2226c245cc8fb05fe0c0445f81ad11711a46268802d0d221dca4ccc0d113310a962f082a4a0b718a417a49998ad20f72362c6c51331416626985a68d8b2624041899b132200b4268823703731a440cf41b791f60bf418081b9036e1b14342851500ee07aa82bc2fd20ab216416d87fa91e3001c10e48ed8e161eaa40fc8ed11e2116c40f50518ce20c2a825c86b109706b4425408182820bc2021c08100860022806c0db01ed26be17e82f6917b12e4260859e90270bf417f88bd05b6204a4d2c4d30b3d020e0418989201a414412989af209a412c81a899b130a08d44d289991cf2414e3ce87171ce941464d8904f85fa0bfc2b8825b0459413617e82ff04b23f3a825d04b099a266a825c08313620bf417f8571045a096c4c44083810613444cd5049862e3a04298408393364124041494b85fe17ac1554083930a00b481a894b134a26542f789b10492020c3b945ef85fa0bfc2b882510459020e2b180cb11f61b2c36886cf0e821abc3be83db07ba39cc2c5858d082616b408285ef08ba049433285cf0f5e1ea401f86ff02e61a14041843a9cf3158c73c504985fe0bf47e7824f1329411e25d84bf0a1d3c2e28e87a69d333a6429846e580fa1b2c36886cd1c821a743c281d9012a3a5429885350a7a199c3728f0a8dd70ac437550458f121a74517504380160c7281fd0270dc240be34e902a95cb0d3c1ac8ae4a05b177c2844a2b80fa01fc52f8a2b157d1c8e39186c294ab057c07b4a5381a21a12527c0d90465291e21e83e69487002c00980fa839708b411584bf0026072a51bc2fd05fe2b6c8168a74945f01f404a4a2b85fa0c044abc529012207aa3a8c7510ef123ee4ab88fa93db147c1bf49bb882e24f24c7c71d0e41255e17f83010f1d23ee47d8a5286cf0d9c79d48fb931e28ac81789ed0996255c5278a2f137623ec11a8f570d9a1e1429a87a70c3228da51dc04f00e128de51b826f14a9255e523902f13da23ec11a895714760e4c5298a43131e132c51580251eae01fc520c6cb0da21b34721869d0f0a0dfc04a83bf0a61255e5238a2f137640bc4f688fb046a1344016819f0da21c5c18a834906960d645208fbf12ad))) (q (q (ReplayFast.packedGroup 6 0x5dc72e510b88321bba455c69511551d56070910a886f10dc381c7550e0544762f58510a23703b408d41b1833606c45b9823d1755419615d82789a53194432490649293443c02c855321a1250e4a4840f128533ce22b839e98bf34a462f824119e544663d9829ea22f097c3da511588de18aa889d113222a0d741ab8b7ca22b34741ad8b82a2272e1469683591a3d444609e82d4a21f01640e345e384c6178c156510d83622e2a183c831060d0ff602b83fd0689442e15e8230a213079c883c00d002201c2738c6650b5e040c7385103809a012c14f510199fa44045bc48ab9166103c4554b7fa206441c5be834d16fd441e1aa835b1a35441638286f11fd9440e5c28d1f069e349a880c34f19fd43fe387871b065943f619083f49f3719dc7cd8f648dfb217c45285831145026e07183ee812f1bf424c40018136000404b4881901e0b6c44050fb86da013c78650f982620b4287bc2e505b2220287ac19302c143ce01585650f7943c60278342a1df3c1c1cc50ed8aca032410e50eb81de001c04c50e98192392a873c01103cd41de2c2870ea0bb15a482e4e8389923a0a73cc4c71cf13c8600d90768fbb1f7479046ad85fa1ab2486c269121943960138316a1bf132472a4fe988b63fa27eec4171fb9417e26890de9fe700b482f43e58b760f927b4c2e11fe506560ca8f6888db065423647a18c061e82871c0311c6943860558e66a1bf00b418a50dd85e6436e17d813105a906e626881b88e8f01f43a350d9899a0d6c18a50d7806a057c13580fc9c3f064c70f5079870e02bc1d74df7809e0dac78846f58b861bd25f1c4d30bbe0dd42a248f789d213ac33047e58ae209442d247e389de41e23ecc7e312161f641de88f68fa71f943e94921826611423fac19509451f8e3f183c30772247a3f1c7f5076a1f8a48ec91d06b20d4c6fb491d97c60d2c5ec47f782fe05dc0b147e78026043c48e47e58fce1f941dc83c512411f963f387e5076e1fda86ac52107211f9e1e183c1076a1f9a869c47107d943462788342a19f014c0c850cd8326029c0c850cb85420712372c51d0dc943265cb8b5517de3b5c5c1506fa0de08f41248d9ea0df41bc66550c7a18e08fc11e8cbea18f320c1248d9aa18b15d411850c3891a02ac0c850c189f23ae285fc45b09291d163af8744a17b152c26150bb88d20e0c7e584a502ea05e422990b98ca23922758c6771d6142de2b8859e837300b40dc4fcd89123f3285ac1931d991dd603087ca8edf14ec3b7470b8eea1c2c7ac4941805209244a04a6f961a393453750b3849209044fb50b187e6406a857c3bb110542b62b885a0905320a441b50ab89b609b40d150a983ee0aec7bf84bd03c91e8e3a687a2a14f098c15650a5a14a27dc1218a72a14b08f411c89fea1470aec17c50a183ee0b4a84fc62d08f5427600a83909e7f121c2458f3ea1370d2418e5099806206922c2c6e90d8e087428a858491f3099c47c50978542109a84ac267034d424e2f18f1aa1230a14116508f8e363a92846c11d0d6e0c1a845c25f1c5d422601a81a4a10f005400680f688bb1174842c45f125941fe785907d9d023bd2835c5630b15418611a80749d3708d407d498587463a6a16fc2df1309412618b8fc19f8202625fdc14117f53e3e138826b0c593b3e13584dd1d9d3dee01a826b1c5d3cfe1a484249d5f19dc1858eaf1e7d3de6243848b08490c8e1ea83230d091f86245848d0fc13d4e245848d149a3d0c5794f4981b208c27a2ca511e862bda771c57101b209741184edf89a24182754d02b1f823bc274dc04509ce0caa4a0c563172239ca3adc66f092a1bf679c85ce8d2b105c4a045678aca1ac426682410eb203242c6858b024a159c10e821b08ba10e417081030eae1d6c37886fd0d2a3bf40218f8e9377121c2458489082626ea749c51b0e8a1c743958715070200047784e8b8d1a1c52736c487091220f4499845b12713936244848d17fb0244294839097f7182423d4be9891612247654be581b203ea5c8cf450b192e1e31882630c5507ce05181f28fc30dac1a047d7890e123424587e10fae241c1de88f49703032c2b18e8a96ef2ddc185476f8ce60f1c3b78ede96ef3b8c3834b6f850a0a8a5afc48b09122d7a5b5c56f1e2d2d7e06d83e896bb269c7658992948309ac7674341809e0d0241ac30b10631c143d285ce905320f43d3c45910691e4e302813d05a51e4626687970f3a1ba438b8e4d06291d2626490488acf159c2f8821c8e5f01647bd46c9906220a441046ad8cf63a6a354c0e307d51a6e0ba8f788b0b0abc0f444b58e92104c1ed44938bd6143a192c4ef20d50ade3bd86f7056d06c60d8823f04822d720d8cb6104922dda084c07f0a362902023c0390066124c5c58b5f019600640078047095a15842b48bab20fe2f440848be907262ff45fd81470b0a12d434b82351c8208c415782bb0361042603f8379092600cc00c8b5f019600e45c58047095a41fc5e8856917561584259831b001e002c0848bf117fa2e6c192823504620abc39783a107463c345f241b1a04a2e6a023c0390066124c5c58b5f019600640d88be900fe011c5e88243028a026428fc0ef0d5a1a6a023c0330926011c5cd81b116be04260198be900fe00e45c58019001e00345f88bfd0996146c084832594823d5a084c235047a2eac15d82310982) (ReplayFast.packedGroup 6 0x6fa6afc4cd00563d342c747918f2216326a8c6510c9209a48a34ceb99d60aaa3cac55d0f2933ae15086510c92195c675829f049618b26a5c24d053d34f60cb8ecc99d730a41554c2189e607122acc55923252dd66a88bcb039a344a3cac79516ea2d6e27484d70a191e568e9879516ea19443248d3d0b32469c316862b08160b5c22b91ab0412154c6a58d469697192432885990c56195c237917a8f2b474c5ba8d3d0ca219242cc862d04c2387412582d70b8e1e545c384570c1208d48d5820918aa07b42a885530bd6143426a8ceb22262d2c6ac8c2121912d2e70e82351a9630845ad8b4a99d72dd45c384570412154c675888d911a42bc4454d4b9a963c9c89788b09a973c9c4454d3d96ea1442675ceb111151e563ca85991d6d30a6128829e96eb30a45ba8209230609b48b08ceb0ca2195c26b8e35187a3c0400791a7084215f423783e8985330a45ba91ab041231540f682351a8e34f45bc8b4d1dae2e4a69ecd3d039a34e46948c229a7b33946948c12985331546144c3d89ae3f42614cc2916ea3e3c6758209230609b48d58ee9069230f45de8d731a9636fc64f8d8b1bb6006c03e803f019213347de4ceb8ca2192412d915298ab07ec1044c2996ea46ac60dcd07177a07346a54b9b8ca2192412f914896eb182411a80b70ca219248d58ef70f2a171c2cc862d04120b5c12f824b04c207b40fd8e1d1d6e306c6108b4b16b62e2c5ba84c71f452d6e2658ed71eae3dcc5cd86cf096640ea5a5cb5b168e2d245a58d3d0ee5308611a8c21185231546948c6782323182614c1cd1dae04646334c21846a33ac0e684cb033e30a46108d3d8d9e15943be858898ab046462a4ceb823238ca60dcc1b16ae2e14613ced71731306e60d8d5f098e3e8c69e81cd19d5306e61381cd18353ade32886490c5a0b5c29c918a9ab7356c75b8beea317462c4504ef78bd61e52694cedb1dee1d1a3cad1ab0cae1e546948fd08f2b461c12591b68ab31e542ac51d3832e082405480c4a3a3019c08f51cf9d6246a24f6ceaf113d021e04389ec9abf357c0e68d34a39b201416d887a8d53197c32e86a89a9b07346a651cb9142227c1dd8892a387470c15551c98cbe194432e86571ddd471e01f804119bd3e1676f8f8520bd464613e919104e9471613e91c3850a09ea8e0c4f3038d3b0e2798ec2a37f00843de4ba58ac615945d24e939d2626628dec5650b1946ee2b1858ca3731664287517b8bd645ec21251b7853e0aaa8dac0f704f546ce5dc8d05039a35228a8c59922a146c62a98208a35f16742ca85429ab32fb469681cd1ab1351e6a38d01039a2ed28d6c2ab049641ba8d5c1ff041146a634a8936a34f192432b918ea34b146c7b9517b88123c8c8bd919ea34700ac3de457b88de467c2bd83eca34315ec8bd4f8f8ca219247c7519f84e618a413c4fa38a3a01f47d18094a33b13247034d55808200fc6aa516d8cae45b420051838ca219243168d29230545b61f08f00a2d745ac8b651618ca219248b04b878ca219245c3519b90020b6c43c46f38ce21bcc18551998cbe19748cbc0e307d146562d68306a2db45b448151938cea0c2a8c8c0d901ed46268c4880a8ab319d42ac518f8b3217b28c6c383075d462e33a85590f2a0c228c4c2db10f9461e0bb8187018946168ba8232a3071654780518188e60e7a379c8ed0b991b9e37386f28f7f0b7417387bea2ff090c665517da2ea005a04bc66f0b5a103404b517b81ca0fb28bcc46b0c5537065df834f1b8144868908e5ca2ef16bc1835125808a44927f3c17509493f767ee8fe69f07194432b8f828c37117c30d51758cbe197406e9126a2e7367c11b8d309b23343c6c8823f1bd9206e16e881a9287250c20b8413127d16c624185b0a2e302ac1d7405b814e016a8b7d0cd01e90c1e3388306a2db104c47e516b882210644944e09923a2fb46fd834f1c1145462699150a2d30054118490f89e20cfa088c0a70222016a484c909121d459e0298342a2cb148c0f35163811a06428b0c62b04da18c28a2c115228a0a7a8afc18105a9457629181e4a1f30ba411390f8a0ab13a428643c387861f22770c3e10af920c62d684190ce20b9c4188ee08fff05dc20242d9a0aa0b8c16c87fea2b70a6c14c8111038d1a4e0828692a2af455c14f5129a252227a8acc4231fdd455e0bf82d4a2ab194432482ef0c59454e129862c9fa313a42854f699ed20b840918fd0a2a313a428450bd8a9e42f28a7c22705a1453632f865d0c6a03da730ce610239452e451841911094526133862ca28f09843164113880a10040898342a28b15ec2615143844a0a6a8a0c24119ed44fe02b829e8c6f105444f45d19c5a101a2d2c56f0b4917362e886370b9944f605283908f931f241da87c6a263101c89884009f0711540bf84088ed704147c1461b8ed6186a2f8c2e7101516c62f885b0a2770aec0f25139883a129a886c2211cf541be08a829e9fdb2014076885e8c8741bc6988c61048233d20d8c1b1221916c62d886431fd944de0ba8450a26b117c1738f26a267107437a5131821e0fb2897c3b71129125e33b84971ec9431e2d683f48ce719cc24c4c5fa18e317a896c46b08a53e6e1da8f9aa257103c4935129882e228a349c6930239449e0708190a24b139c19745cb823e39842e55123822a0a72297c52f0d9944860bb8406a23f)) (q (ReplayFast.packedGroup 6 0x12a459d870d0e1e1c5438d8753083604644c0863f0c72120c1b685c915f61eac75286db03a112a6513812713d200ac1e78485090611fc596831509520da41ba8afb13020c9c4d9c9b30e3e02ec39c83ca965b289c1e7848509061c3c38d836906ea46a2513c12713d200ac1e7848508fe2cb459d8a27098a0c5438887370792155c88e8aa6965b0f3c09389e9090a11fc38687110e6e0f2c08c80b700e62602513c12713d20f3c5138b2d0056121423f83110e1e1c4438d87370792155c2418e4515f60fdc47e4e45890a120c19384df0a190df603f837c944f00ac188877f07b10f3e09389e906920f3c56e802b06b20d5c1a5898116762bec276804f20120fdc59683d90e3a1c5418b84d1144e1d0e0188070879f0d2409389e9200626041a9835d15f62cec26a84ed063a002c1a289b307ee02ec59683d909aa121423f87430e6e39141e750038692400a585c14708c50f66240848301960f623fac37d1c861d72093c12715ba00dc26a909b0fea2c2c89b8735090a11fc1e5812715ba401c8cc8980a33f0d948cf5137890a1204721837d00fe26ca3fac12715ba0e4c242847f23720e0c48a812715ba00dc72884a10fea128c322900d226d46e60938add006e120424191b1237212843fa84a30c8e40340bb8405124546e60938e5115b946c6240847f125946ae34184a0a35326048cfcafb1687010419441279686289c8cf8981024e121423f905f0e221cdc8cc83caa33f467c0178b43144e121423f905f0e1e1c4438d8737079602dc0368485090600f4027832915f545b6242847f22d9469e2b483de96872d0c4d9519f86ae0d2c59d8df715f52d0e5a190e313012d0e013848508fe049c05d83cb0e6e1c441898b42a33302ec4d9412786b20d7456e8e5116750216720808503b6049c342518b8ad2086a8c2c2ff0b7219828c1c0610f5d13e602c84f8a2fb140427d84c298bb3174124823f190113e627c83429fa716fc2034cf185863f4a62ecc5d048233c28bdc4bd0972143a8bac5750459160e48288c70b06240a808c4cf202115ce2bb85730cc145b682f91550791458612f80f8a2b30f448aac7390e25454e2b6856b0cc13d3e13185e11dd92a8e0518f4e95432a8c5508190a2a319dc8a6c30b0e0a1e942d685ce8b6716d42d984c2a29316b420985cea28f0cc43dd8f67830e0eca735d0751cd641b205fcf67017d1ade030811f0d6e3d62863c1050826431a816c553205a0ec28a2c6b72325450e27f85051d7144be33c862aa25b0cc47eb512ba1c603121b3d0e1216a11e41cf84d506cd448e0c980c4a23316dc203510f89aa0c7287cc4bd09820fb40098342921f0cfc4878dc989ea19826e0cdc11b91436626e831ca077098c179502d9e0e080a7eacf91053d19b623a87f48ab714f4336855a9f5315bc1f34f4d897e1422024c06f0092013c1d94e79867e0d140298e4890b3216416e88689cc714ec1db855a9c8f13f42818eb89c3b045437a8e6f1292446270dc50109f63ae26fdcebd0e020c226bdc6811cb9357e276836d0a1913a6274902c9283133c4a04d51804639e2675c5f9225931562de91428fcf16ec3f34c4d804243625cdc68122b12e1e2ff90f89697170c891494989f2443a1f2c10f07c921c62658e46896b032c25a440d881a398a353c3c50d4d18de1808fa88af7194432484e910e218b2092c57b024a197c328865d0cae18dc8d38eef0a21250e86a87958aa6151c10446379f0e1e5406180c10af6049432f865d220e174427490e30aba144428682090976154c7de8b4b02fe3edc31b8115084921c62ce91b889e713cc4a446378976167413e827905d646122bdc79506e6192470e8fef0f2a049431b806b00d2195c71a80c101860e7c1cc845708f23d348cf917522fa15ec1c3855d06da3f442008e7d1286473a3c8c66f09291aa6740830e8c6f0dd48d345d1801e004c0384125a39246c409245518c6e2212092c551024a45422a8c2090f2a049406180a90aa22e1c2e885110a1a0a8425d86510c9218b48aa910705d63ef432f865d0d5201c400987911d211aa632886490c5a0bac8aa865f0cba002c00786a9022e06443c8c46f027d1aa632b846f2261174688e8125a36204922acc89f081e226a29cc871035a213a092c79506e6192470e8fef0f2a01ac0348349170e35445cd805d0ca213a475a836d0c5a092c35485c70542141406080c3041231540f686510c9218b416b91550c1208d432b81250a723f542be8f008a73467411a865f0cba195c200840701c614e421e83ed0ac20c0c38286d703a63e142ac8029033e1b3c81d8c4d1dae35ea2accc771dae301a29cc17f012638b2092c4570a721e442ac8657080e04942e8817f06f2024a3c8ce1b1c06357c66846a98ca219242748eb50c5a092c8d58e1d1fde0d245c384570c1208d432b8fd1235a33ac15584c5097605dc0c3827f0d52250c8e78e0d1c2237ec6ce85690f21250e4a189eca1a30744857c6d70e093f5632f865d01c646642208fd4a11f45147374fbd809e43424a1c94323520eec20b8918907313343c8455589d2155235ac6d90d6915662ac8437a25624d2092c5390cae10041e9916d0ab220e44978303024a10da7c7c86d035a21327a6c02f22993bde08f86b706053ade27883a921e138ce230875f0e2538761ba87949ae7423c38741bf808a) (ReplayFast.packedGroup 6 0x12044d98331122526ce2428481136605dc0bc84070cae0ecc48949b39cba191c32484071ece229a24fd1b114061fb4025847d093e3fbc7fd81970c9a1a040718f4d07d9127e8d887ed0902127c2508683125f26cc47f449fa3621fb424f8e5d02f6280c025848108fa23fc45387eb078a282c2a3892e941715cc1d98e4907ce0cec4f9449fa362280c025847d0c921934340849f0d06229c07183b307d2281e19d850894071fb424081791cba1a0c47f88a7015626ca4f9c385098527961d683af0cae262e0c38408927f151c82a47f3875a45c42a387f3078a24fa49ac3ad075e19447e3490b82123d5a3f6c90b090211fc496890b090a11fc48a804b131627944ec85470ca2012c4c5890b13ca27cc23f8901126a42f41e283e10fda11540ba8ecd1e760e624f9c485090211fc48a892d066227647c183e1217927964858975890611fc492490b92161cf448590bb12e9277e33e846b1fce33aa4ecc3ad1c920fdc19d8181139717f422a49b38fd60f1449745fd8bfa1804261490b9216107c23489b29217107c24289b3121642ec48c490b8816107420f89cb131626cc7b7863f090a42ec472890b060e018c16e87df1f0e246a4e7c5471c91272e481863f0c7220d24dbc4cf0c2e09148dd498b93160e0c4ba898b070612144db89cb083e24624e5c9cb131526de4c589b7139711fc1c18485122926de4c583830816121420e899d11e5262e4c589b3881618fc2408639106a24c24cec0671215265605583b293171cf4240847f083e24b24c0c037063925d6242848312210f5e38e83d692d313b419f494789da4022485c63f02de18e473248a7890a1204489475f890a11fc48a475583ee252239ec4810906248a39dc76108c51ce639c871e8e1b009c197872706291b6e1b5900a879f09645f243cb890a1204241847f127a0cc448f43c98b7641a2018c0311475012e26a804a86531cdc3944327802603da093c48108fe11c423a890a80970ca456b8327024e26741cc804b0972121423f84d714060f3c4e5877304921b4439e83cb079202dc2ab86db14c225d476b43cf89ae280c02584bb090211fc1e780b70176258c78f815f08e211d423c8aad0c2a251a36dc48508fe229c1c1846911290f3e012848508fe0f2c39f869f0da628bc7ab8f5b14c208d411f8aad14ee0364838437d801a01b2193c329024e120423f8ad109ae2b5c5018613133a0c9c3c4878b0ec61b4c2328f570ee6050411a807513950c9e56b804b0c261314242847f0a6a12bc19383cb0e761d843a54327890a120c05b80bb12c601cc1b68abb064e1d2c3af871e865f1214240837c8653049c025832909ae0cbc2628ec912fe254c0168312865f1c4439b84c5090a11fc19783c9016e1d52194c12700961b6c25d84c5090a120c386803d009e0c3c38787150e36390c3a0876106520f3c1eb874b15d62b8457a899512d11c3636d870d13021c3c189801900d926063a083d70e1a3ccc4b4c6db1c860f3c26b870d090a11fc4b48a0b142626dc73a87150e221d8439b83c90e96287421e898b0aae390425c88a713e61d1c4bac1ed0415229e24084830122079c1c88889225a229a4b4c70d22da1d562ab820c8db71c3436d905f0e1e1c64369871b0eaa3ccc3b989e48eab1214241803d009e0ca457c470d816e131419743d78902120c2b183d68db7135c511432f890a11fc1e59155061d012e36d8ad709ae280c1a484c50e1a2aec1a88353159a258c02586cb0da21b3438d869d0f0a26741a98963090a120c0128755145e02545308005065e139c51e87ab809a1f8a3aac48509060f142988e89095e2984197803d008a1f8c51e404b95ae135c501894d097611f44ce8773004a3d5c4e58f5b046a08fc0178f11155a29dc2e88e5f00961d548b747458902120c2b1874b0e8a0f5a3a9c5d101ed1d2e240847f08c11c3636d84d714061c34563875313960f643a586d30ee51d4e36d870d158e2b5c26b8a0306923efc4b1899d003e158c240848301761d4c36586d10e821a741ef800701291d4e7ab823f039a2a4c53b8ec114791c3636d83490e1a2b341ae8963009e1d4c78889ca8ea71b6c26b8a030ee6135c36d8a03005209241a48ad70e1a2b3426286d10d9e1b3434e877d0f0a26743a98615155a1eac20c90108f571b6c56b84b9098a12cc2b2853114ee0f14517809514c201dc84147538b1a12cc7b9470d897612dc3a946db89ae0d24262835906ae0d2c36d870d12f22bc450c90fb005a106c5928317009e1c3c38c8e430da60f3c582877313be00bc06d8387002d1c3626b84bb096e1c344a98969005a106c4ba875387ee0d1400983ea88371204241841a8e1b135c24084830e1a281c016875315d6106e2b1841b1de11d4e0dc8235049240644e744618c261182386c4d7096e40241fb870d142600b425b900907ee013c77887190da61dcc78889d88e1b131424084830ac60f5c38e8715062e3bd4016898a8db7135c26284b70902120c57c8a2312fe2cd4804802d07ee2ca42b1831708371dfc1eb4127824e2a9a1e7c4850902146c1bd41278db626041e7848508fe26cc36d898108362b741e784850906467c20d8add09aa1b6c4c083cf024e27a4241870d0a8a143c52b84ed1d4a2bea386c5eb02322cea36dc41b200e2b72254c03306e601ba20dc3cf024e27a4241847f144e)))) (q (q (ReplayFast.packedGroup 6 0x22e4103820915963fec2028875081e21ca284c2ff05fa40cc47d81890cb60c0445c81ad040e08245658ffb080a214c2078850887710ec47d82fd0602212a21dc2ff05fa21aa1eac18d02f60c0489582068757008c0a28098871f0bf417f824f04550df62ef8f62814318d47d940858a3a14d2037cb1b06fa2b4c4d6802700de25f405d80a10e321a7c042406f80de438c50f40a186fa2b4c05089ac86fb01bc7748a1e85db01f4342410780724362069c01106f9021604a8a2f00fe29b47268b0880df0e7c1cd808512fa26b4012837300661234243848906f239345368b3f163601f4265851d05da3d5c1d585571d121e043c48e410d3a076c04a8099016e048c3eb806f0fb200f42f9868508760e3c109810707aa034c3ab43ab810a25f426a8373091a122428684bd220e0e42176c07d090e123436886cd0d3a1e1404a8e89016e155c3e942b787460d441f988f481433bd459f4085935a0bb45a080a116123934536807d0756133c2848025091611f424681cd14a23d0c57b856b0b92025459f8b1b0d2e14747d186e51df234a404286c70c2a183c3058f57042614fc27182b68c7f3f0c76440a1891612340e68a511e862bdc02e89ad031e05f4246856b1636031405042ed85da1426245848d007e01047a242ed935a194c0c2863f16123934536807d0a122b4c26c8b6b164e1724063838f01a20bb44f1463f935a01fc2848ad30b920e3c31f42ed951200dc771857104ba03f416982ed0b4d1726012868b0d32172231fc4d900ba26b40c7817d091a278c01b831d06ca2c6c0628af701760282284c02509a2142476487190d3e172604a856b81762c6a284c349091612341a7896915ed13a61b2831c88a309bc03a43dd86de15121c7c0cb01920e3a1d5c5650ac60e3e5448be9164d04ee065856307b9012e2db84008093012c1c78049090a120c09d838f0096114420f8049090a0eac48c44518f76012a09dc41d1221012e02484850902244c02584d300921214241813b1222012c2b5856f0ada0e3c202817f08d2114209dc38f027619f423584a08277012c1c7859f0d021f7a09bc13b026d128e18e83e180163c321c7c0490ebd05be12d82d080930f84024838f02de19343248645009611f47e586231cd2167a22ac42d084e0cc4031438f871e0eae025857f0c7e18e42e4438f871e012432686490c8a012c240847d08fe39a44a2438f82de012402586810cfa0f842cf437b832e128a0b7c16f0e7a01241bd86830d02012c2b784bb097e19243238063066214221bdd1b102df01243228649009615bc1c183ad07563922031c98b07650126025804900c605bc25d856d0ade15ac1bd89e5066246c44d983ab080a39242a384e886f70124240847f070624b20b7c06302de0dec1f090bd070627621bdc04b09a6018c0b7847d217a253422a85fd09860e3c724818d10e219820b7c0492361018e4ba804991da05bc72e817702f23dac0248481217623fa024d0bb00c60dec72e834902ee02dc025848108fa24bc2a384730fda134c024859e86f7012c240847d02de39747f7817702f205ec3f584d306f5172e19887fe82df1204205841d083e42ec47f899d1261018e2408f5f00c642ec3f5406391da128420f841d0816012c2bf863f090205bc31c90bb11fe24c403185ca91db120424190bb12451fce09e860505a11eee3f9842880931eec2db804b080a0fb40078f8b0a8e01244b147bb8b6e10843dd45c9861623b42e448718c9e0ffc1d547f38bbe012a3f6d1530ade15ac24fc18908090f86269804a86f725341bd8657217a0f84202437b8bfa198472485bb10e1012e1bd849f0fda012c3efc4690941012e3f9837b093e1fb402586450fbe245c251817502ee114c2288f2b07c20e242614917893e11a41bd47df893e0dec23487ed06f6254c34184850946065c4798917078a1f7a4a9c7ed0fe6254c4b6c6490c8e451a4a9c04b0fda127c3f9894d06f61a0c3408508929b12fc19d84548fe712142418911093e42ec1bdc75f06f6120c23f87f312a61d7c3f6848308fe25324a9c75f093e1fb4025848308fe254c3af837b090611fc3f94953924a0f8422a494d8ffe24923f9c331124904de09b8016872b0e24237839486f71d7c23f837b1201115685e83ad07660e3c0c38fd309850dee22a849f0fe60f84025837b0706241e85e83ac86f7115424f87f307c2012c19d837b10e30e3c261437b8fe60cec22a849f07c21fb402584850902241c79d831d0072130c28a887106ba2c1450c837b166921c6242848112da254c4bf837b90e20dea483c7f3067611541ff849f009625e41ab893f0a1a253423e890692f31fcc19d845507fe127c3f6804b08fa253c49f850d120f143c33f85fd0cc11fce24f87ed090611fc48383830fe625e4276900912c525e6241847f120e127c1c189790fe7120c23f87f292f3012c27690430689115624f838308a9258e4b18acd06b225e24b1c35d06ae258a22ac49f009627cc22a8181127e39224f9c49f009619442fe84ed075926ce0bf8187217211521d5c181075611523ffc4030802061c32b83b2893f46c424f873c8b7f35ec2db87fe893f16fc3f6849f080a05dc72e86831af6100402588a70662281a2dfc7ed090a120432386571cba05e42df8e49122516fe2df85bb009627cc453449f8e7a1fb48d8849f090a) (q (ReplayFast.packedGroup 6 0x59604182fd05fe23b2021c17b03060b5c02189dd02c205940a289a882cb020c0b2881311f60c040d6881082cb059402189dd048608e450b904f1509059602189dd1672091c0b2865505ae193431641658086277416b808305fa05ec0c188151351010e0418043035e05940d38a1682cb0bf404182ff1f9e2a1402181af02ca06dc5988393166626a458184cb004a0ad20dbc45705fa020c17f8fcf150a08dc16b817b0306059c82b41659672133c17e808305fe3f3c5428565046e0b5c32a864d06022ccc31689a90c2a230c01287670646230445d82170d961b4c0db8a68810706240c6817b0306020c542816513ba093c550416583e22ad40de8b3101062a1432a864d02f6060c074814902ca085450b904f167218bc840421581062a1481a8b23037a2cc40f88ab50292032c11a8189031a05ec0c1802901de1abc3ce89b7167217bc55041f18306020c542817b031206340f841bd81062a140c4818d02f6060c0de8ab503e3092c55041bd93522ccc0de8b3901062a1481a8b23046a010c0d78615098e35444ee904d142e0e4c8d28b02837b020c5428235008606bc82789a9142e0e4c59981bd1605020e0418a1703df010c77481ae810708d417e8301010629a44ab8b33160626a40dec73d1625020e0418ab511f60bf417f83010562412a041c189031a05ec0c1808304c22a82041cb331352020c50b89dd005208d447d82fd06023d5c26586cb03de29a40f281e30a2a01dc0de41ef8106285c11a89a91eae1b2c26589dd005223ec03e851d037b06f41318129167106f60c4818d02f6060c5504083831206340bd818304be2a82021cb3305fa0bfc0218b3901062a148278571142e08b40ddc2350371020e0418a690a3a132447d89a9004e01f40de8a1703de050481586970d3a390436890250e8e06ec0cf41ef810629a44d481bd142e0c8c55a807d004e147426488fb073a3904812874703de07c40dd8f571ee61b44366869d0e2e1e1404a83150a62199c35341bb842a084c36381bb0d090e7617e86cb0f02067c04282350c120bd2191d027046e39043658f56837b26a4013808314d2010c59c84c9037a05041918ab5028a3b744ee432385fa09b417841bd85fa40ac81f869f156a1e2c13680850c120bca041c083004e26a2041c083156a0c0417e89571606010c59c84c9037a26a415a8edd142d0ad603f851b046e3d5c7b986cb0da2390c34e8381013210bc170900120ba2c8a0dec083156a0c0417e8957160627740648239099223ec4d4807f028a026434b869f0d3a1a1438c86d1007a00fc18a819f12ee0d243a18a1681070c0417e895700862ce41868083135e18a41ce408380862ce418082fd12ae020c0c4818d02f6060c0b18aa10c520bf481d40839606010c59c86550306416c2298b3120022c8c2188e928087132417e82ff0602010c53489571606146c4d480271dea01fc38787190e2a390c3be838120da0e8404189dd037a08d41208247150a2ad411684c1227506f63a0851b11f6253c0948a85206a2c8c2b180cb07b646ec21983230d8e162c2d690c70c1e13843a841298dd2159406486c70d0a06f472540838da623ec4a78083142e00d48268a850aca1b1c27384e509c22bbc87d8977007e00240688129056a162c2c686650c16184c7c48778856b135c11a81a881070bf417f8f57046a08fc45c40438086245c4868b2280871474264894f11f627740418ef511ea010c50b890b1509020e4ee851d09920c344a788fb01062a1473a8043848203242b2802b0e1e1c6438a86e90d8e1ac4021877d1c96087427087590b16163409182b51ce1246626083ec922f23d450b89a901b640d4542907f0d0e2cc415890d71569243647a8a1712162a142b280d1121a3bd44d4490d8a3a132447d870f1c821b1c4d4807d0e8e06ec013868492171474264830d11f6413481a808313ba2c8c013807d1dea032c2b1870f0d0a390436381bb0e8d23d617e82ff037208d4476c249047e277445ccfcf150921ce2458f9e90e315d4119486b83fa071a428c5bd053a0a7c11282ac909717fc8a7408983c602248b1465d8ca2197432488f71d691cf6265873c909312f4260823122b5211e8d08fe28fdb12fc25d850a8fd7093c15647d99f6a04823ebc0d123151eee06888bf23151d7e0cd8c5d1b3208f465c473d804a242a372c4bd0972142a2f9cf190405172637a8949169515ae18086830a92198229fc2ff021a449c284c5b9053510ee111829687ab135427683650a1d084633881051cc245220f9cfab02c106be1ea8a0105fe10ec0d78211139207cc53a8a370492142442b41f391f60bfc11e81f3035a215a108c3d5140206bc21d88fb05fa0bfc7e78a7503e606b442b823f15b6243454841f385fe0c044238211109106be4cd823507aa28040d78f5715a906be17f856b0602212429f8a75046a10ec1ea8a0105fa1b2c3668e430f0a06bc06489c90b92297c78381e5157e2b5428a84cb20da3dcc29881f305ba37ea2e4c53f14ea10ec1588aab04c22a420d7c6cb07aa28040128a2b05fe15ac180884911f606bc342456b8a7e29d411a843b07aa280410b8a910ad62aac130826313921b1456d802914561dcc36588fb03661a122b5c43b07aa280417e83010562297c0f28ad51336145426582dd1ee514fe28482ff05fa40cc0c4865b0602) (ReplayFast.packedGroup 6 0x8dc546496586aa0d344b24b3989a617842a24b3589de14324b9c35506a225ca375c2b10dd52cce245848d12d128e62f090a692c328e40e68960966326f40e68950965b00ac0778eeb06212ca61f98ea4964f29340e6897a964b27bc5128a09140a263450a8a1b1dea0fcc6b94b23847e09145394b1f817618fa58ec86310ca1164434442b86ea10aa4edc489091626fc7658a7913b510ae243848b0bd610aa58dc48b091a0da44b44b19899e08fc8de4b1595823934531481b8ac6159440d8a149613122c2448a7d1d962c02564c48b09122a2c7658b2a905716342598ed890372fa44fb4817903620aa3d3c8ab1435117676e89fa82cf33cc3d3845d08ae194c0c7818b0c9605f40c284d91612059c8038b1313c22a842f090950fca2b2440b82630c612c4e243848b115617844e08b0f823225720b3c7a708ba059c22b86530c9601d4137863096130dbc7bc483794fa2a041d18a7a8f4f192c32984570c5611760b38e6d02ce121c244845d0f4e20da22ec4870912117240bc167090e122446b88d508b6205a582c5610ac6159478b8a829607003400a80fa95ff03141064afb8bd6109a528c0a30a8229420b3c45702fa06140b1816705ae121c44f80e90916226c7b287050d6626ca57cc5eb0559059e22b817d030a059a57bc4870916177c2134ac9950e08f450d4a79965e092450a49bf94f227ac4dc823f137d29e68598a8d047a28a22a7c5630aca2b245f48a7888d711ac7af454b8cae19242a7854b0b3617b20b7c26d02dd166e2cd8593098523b64768af592921bd20edc565098e185428e858d0f2e390437481da95e3032c1ed4aef899a184c7458ef095d7134c2f090ac95cf092463e4ae18bf2445256ec6ff1eed2b6e2db85ec95af0414846476b88261daa211c6811c920eb40bc8e5d0846107c1a24ad58bc23eba07fc0ff072104ce2388133158d2b4e02b90ce95a3141427f84c2959b04f43028ff71e520b42565cfab02c52b1e0c98162958734641208cee957f02cc00b477792920ec427c47238e460caa3b4cbf91c060d6470744958eee1da424a4abb899a414c2c54ab5806e405a278c4f11b91285e2b28a1695630da42864aad8ef2009c7b04a6d94da0e624d4c4e105551e7e0c1879e929b13244d4465f85ae253232ec65f0cb908a609a822892ef0a844bb44998cee1262041c0b301052aae012876693ab1334872456b890e15aa21dc10d087516fe20f85be871f03641c7404980922752553c049158525c602489709537012458c4a9380922a6a507c049141d268e02489a29523012458e4a8980922bfa542c049161d29fe0248b1e94ef01245734a7580922c522b3c4810acd19a626790668c3719a430d43c386920f0a536c39f08e20e42534cd3b039a2e5a532c0ab1c91298633e8f9494bf01245324a57809229fa528cf651d7e07d251ec049156128ee0f682088dd715a4375905c946f07b473f4a2b89c2109a513c0b7041902fe04f80be9447401c1cf474d89c210a2399c469072118f66118c13039a2d322a6c54d04050e9e70d8eee86430c84399874d074e18f487e422984520b524f1c3f70e5d14ee1dd853b13c51e8e8a487a3218d26ce20789b2943f07dc1044a139c12282e5098a0b06ae0d345ef4a1d8bfe180c8be4a19974a2eac2b48bf6942f08fc8084a1394162f4c1a88bd494170d541ae835b1be9281e6218deb028e32a2500ca0114070b94171883c94032374173881693e710b437a49e38cea2dda4eec69b02c127668a2811c9393133418a470b8cee1c2a4dbc5b90539125633484948e171c2c24c49b3820a04724d7c4030c8e447a3cfc1850cc11bb626685650fae1bb43cf858a935b16e414c49a986960e8c3bc872720d90f7e241848107bd26766c4823f1bb1266e26485311d023b224c5c64f0c8a17b20b2c679231d046e0b2811a92ff0a340e4497d8bbe3eba4bcc547075925de110850892c7091467b4953a0ca09f24a7c00f001a055c09f494d929a091408d494d929a319411d8c56929b08e41238cf8928b105442d49318cc211240f7492fa2aa0f3248bc46907d9243611082ac92170b1430348f5811e0e4246fc3b511bd10ce62e843291e3065c6bd48ed8b86423a461c56f0b4d23066698c63047e322245dc43d08f522e62948398902b13840728e6e90271a0476848118ade0fb22c8c5910b2e130a056c301015a023c0c847c78b6e170c154427189b609c42d344f589ea16dc1a34779804e0c523b6cef5004e3f0a3afc5b708091d4633e84730941076e15888f103b51a9605589ce8ce739f42854361878219cc3b6872506c118be340841f1fdd0d861e083608bdf019c03087c689c3170c83744338ebe348a218c43d23410e761988994856b099c12d8e7a854b111409f421783da1d1a10ac5010b6507c6048852903cd07be2b983ec837b15bc0dbc43d07d9059611f8245049231fa08dc11b047a090c6ca411b996208dc64740bd813e121438287090d661a940b9811b028602f2041c547067a0eca040c4b90982169a021c9a9008629a403e81ef142e0204012902903de285c5998083031206340bd818305fe059459c82a51541010e59981ef142e009426581b70102010c55a808305fa0c044ab8b0305e601fc3048fa48103010c55a808305fa02020b2c1651ead06de17e83010a3a146c53489571605))) (q (q (ReplayFast.packedGroup 6 0x1a542d382a10b163cf43cb8a3f0f4f139c363476f890e122c2468911081e2452391c1a90e46178454a472383522bdc5cb8ace8a2701fc03e8b148353401c0be418f97f602620c2cf2710c905f60be87a702fa06140c78513159e2c5c0d48a1b02ce01bc4d5872307262c1a391c0f50e7a2cda289c97b0352286c1868377063e07347a9418f8352286c07a818f0da226ac7ab8b36831f2c5c0d48a1b12f6063c00f8717039a293459c8b3d099e03d40b3806f062a2cdc567839313561cf4583418f86922ccc59d8af2830b0614243848b11561c8c289818e8e470d24599897312d519661bb84ed0a1506160c28513172d194e5598be914e5169e07a84870916067646b840f11a506160c2818f890e122c0c5c901081e23f20c2c34906aa0d745998ae882fb063c0c5817d030a25740ce83491ef22a841aa8b33152d06760be818b033a063c0c286531ef2169a329c17d0316067407a818f091606142448b0f15420dbc54a8af715523c6c2e38652833b06a44fd895d031e062c243848b02fa06140ce8aa1084e27045af8a9f003e03d42e385df163639445548a97152a158c1a787bc833b06a44fd840b0cb22a540ce80f51f09196607a816700de0e4c54c8aa5132e1cf454e464b84a603e20d4c1a901ea059c0c78487091605f4246864b1e36109428380c511ae23343e7876f11b1144e283818f02fa2bfa12cc00f1c6906a628981a901ea121c245848912ba2aa43258425084e0d242e3836f152a008412c89c10ca7468c2b0856307ce2a7a12cc0f504b22c143de464b8a2606a40c7818b0c96121c245817d030a19642f688ab1541169e5878aa08a2706a40c7818b02fa061457b8aa11dba2c4a1edc25f05f50c9630482fa84733cdc14f41a981f2097c13381a102ce01bc329864b090e05f40c2848902c2427a0cec349166625941928af281fb2fa452d40f5847206748b089c701ea03f449381a912aa04644dc41a9924e06a407e80f5091612341ed85131e86046459845138b4e27441248afc87b7169c4c1824912a106a60ce823502ce01bc7aa80fd035203d42d389bf07b627ac08c898287b708e411a824912a207345b789bc835303f428985a7033a08d40b3806f1452206c50a83f303521c8438e83db01963d544dc41a981fa03d44aa83550a2628540d489f7047208d45948b6f13dd0c961a48b3312d60d6c55e40fd81ea067411c81a9046a059c0378a87143625644f0815f01b203f40058325164d03d60ce81a9046a059c03788370e462a1c4f080d902be03d2391c925106e169c11c848d124e26fc4ed89eb1372158c26790fb12c227444de804509ce1c8c4e689ff005a43fc7f54723891a43ec4e8816700de0e4c4f389d713a6146c1a883a30e45249e591819c924b067411a816700de3d5441b89e10b4e12344ed83f321f6274241bc5130b4e123453c895921f620dc1f98afd0492282241bc48709161234488892513fe23f441b83bb124e141c45549ff8916121c20a8924906f169c41b49598b4e2cf41248a1a906f2c841248a108b4f06740b3806f1e9e08e20cec5a709a608e40ce842b0bc206a4243848b0fca22ac543419d8b4e08e40d48235033a25642b88ad4833b169c5d2823903521784269819d0fca27da0cec5a713fe06740e6840b09a608e42f081a9046a059c037848b091a168c3f28faf0c1228c454590471e860ddc1c98a7d106e38ec4c949ff8b4e134c11c85e103521f948498a868b4f2e940d482350b4e28a45468ab9048627ac06c8fb31306169c5d28a291572090c4f581a9151a08e411a8653030a07345388a58938f08e43d3c5eb1e35169e2d381a914e62e944ff8249138e036411a8fb30f4d258602683248f4f169c5d289ff035229cc11c87a7050a25823d3c239046a0a8a2d3cba5048a1e9c50281a913ee08e455b8afb0e1e1c6c2d389ef064a002c51a4afb899a1234626895521f628241a687791319169e5d28245048e2adc2d387a7137228d4205800b005e2cfc5048b7f16512ade11c848709162bec50d4a35974a28d2538c2850f1e42847e74a35848a091c4dc81a913ee036474d47a7848a091c4dc81a913ee036411a8fc88b4f2e942898a15165e0914559451387a62dac5af89da89b72fa45464239846a08e455484db151e091412389fb1d4e270226dc23915522e944fd82491646270222ec01503d108e60d48a71047227040c2818f031605f457b8aa109a615c411a816700de169c3148b410f6a2c3a11cc4d3035229c40c7818b090e122c0be81850a26177c2ac8aa0835308d40d4823b047208dc3d384db08ba27023d3cbd313d5136e2f08f1b01f21784243848b0f4d06a61078235156e06a407c90a483532adc11e8241041e08d40c7818b02fa061432c8bf705362aa44fd84db15ee2a846098a3503523d42609c2350f6a25745b58a9f1846304c54b4c23846a136c59f81a9801606a2609c355131d2fde55b916101d2083c0b38bf700dd2ade107816700de2adc59189c122c22fde7a789be97a72aa40d08a289647059c037815f20c12ade54789c7156e2c8c0d089fe956f2a3c8498ab7090e122c2f088aa974b08d407c4b97890e122c4554b778dd21f5a5a0c9fb1382090c5474b3f891612342768346931f0fcc594898f203525964b2897b069e2b3a59dc97312f60d4c58b40f5805e03d2591cb231572) (ReplayFast.packedGroup 6 0x1bc050453f80de14fa2c5c06f232d15d603790c48ae701bc2b9456780de454a2a7c06f121d14b603791848a2701bc86644db80de23da246c06f1ddd122e03786ac891301bc2ba448780de3f62071c06f01c511f60378fb6885701bc31b43d380de3e721a1c06f1d210b7e037879a850301bc78a426b80de1f7212dc06f1da5086e0378ed4842f01bc73441b380de3aaa0d4c06f1cad0646037863482fb01bc330416780de064204dc06f0ae6026a0a7c5b30bd903f60378ad30685000e0038003012903d627686da80df12340be81a9061a09ac03780fd004e43ec07a81670d2a26e45048b5f029e0d2c4a68313141a2c943878e4d1f02390410b89f482cf03d40b38a2503422a920c7c4af06fd059e03789e6829f05f4243848b06ea109207ec06f130e03d44c681a1132d03d60d480f5037101be0d480f50372059c0378af7035203f4015842b029e0c443878e411c9a0f4c246817d21f60c344fa8b25144a26343a381ed1f01059e0378af7035203f4015842b06221c3c3a080cb01ea2cb4246817d21f61ed412d8167028a264c4d590b11341059e0be87b500de09b447c8a8e80df03d40d4802b01fa032c215814f06221c64369869f0e1e0de4037817d14de2d144da8f5705da01f404a8a29007a02dc742414f80de12340be90fb085609ac0a78b0d15fa0e8c0b38b3d06ea23ca0a7caf7035203f4246817d21f610ac01583110e1e1c6c3a0814f160e2b8c59490b1153229144b08a7c829f03d40d4802b08560c4438c86d3091a05f487d814f02ce2a5c47c8edf1411059e0d480fd005610ac188870f0e82390c38d826b07e60e8c0b38af0829f06a4015842b06221c3c721871b15ee12340be90fb04d62bcc1d18985010e29343d58a6a81fb12340be90fb085606a4015826b031e0c4c387871b1c8606cc07e8b6b15da2c041d1898502ce292c0a78f3d15060a1454f40fd836606a4015842b031e0c4c387806f161a2cbc07e84da836706a4015842b031e0c4c38987850e321a7c3878e41099201bc1bc81b314de26d403e8e890e8e155c74e8094836739340d4802b0856063c18987190da61a7c07a8b6b14ce269c03e8f57075628548558ab2831f01bc0c78b4481fb0324135806f091a05f487d8afd074610ac07a871b0dd2390c4c2816714b203f410d418f96d62caa0b3c4b3096206ca0a7c0c9091a05f487d8aed085609ac07a871b0dd2261410d8a4b01fb09fc79e406f80de06a4266842b0056153c18a406f80de2b240d484cd085600ac18a87150efa1c64358870f0dd205f402e80f5090e122c244856501921d6410e91a30b1a0b7c33285670f5e26ec30d893c80df122c244806f031e03f428e8b5d03521334215802b062a1c543be870f0dd21c6407a85650192392c8d1858d0d8e19940da856713761bba07ec06f03521334215802b062a1c543be87190d621c3c37480f502ce03f42b280c90eb208740a7858c83670dfc002832a81fb063c07e81a9061a39341cc418f83521334215802b062a1c543be870f0e8205f402e80f50ac646ec57891a30c1e1eba037c1a9099a10ac01583150e321b4c3b9806f031e06cc23e860f0f9e0a0223ec1a9099a10ac01583150e2a1df40be80f50a261632140c48d02fa43ec13581a90c2a194c1408e4d161225348718a08850305f44fa8a5b04a61ed20d9c1a9099a10ac01583150e2a1df438c86b10e1e1ba407a847d0aca03247258759050208742c681b302860ae4556907b0df5063e03781a9099a10ac01583150e261e1438a877d0e1e1ba40be80f5031e102c1ba858b0a5a183c3e787230aca032472586ef23451f3e0d484cd085600ac18a870f0e8205f402e80f50ac62bc43d791a28e4703d40d484cd085600ac18a87150efa1c4c3c2817d00de063c1ba858b0a5a1c6436987730e4514b629684b30b191c8e0be86150ca61c8c5f490e313ed1c8e0be8a67150642a4525458b83521334215802b062a1c64369877302fa03d42ab85110b8e2aec289d0e31035063e0d484cd085600ac18a87150efa1c64358870f0dd212340be90fb04d603d42c58513129a1c8c79e827f21d22c2472680fd81fa299a037c1a9099a10ac01583150e321a7c0b3806f090e122428e807d031e3a0a391ca451c9a28b234ad0e302f9144e0d484cd0e2a1df438c86b10e1e1ba4215802b01ea2bcc2c58aed17d229ec2b285671376468a215c1a904d605f4245848d06920d2c1ab834115e610ac54b426b84d6144c58b454f8e321c54358877d0b15144e289854e8b1706a401580f502ce01bc24384891ce62fec8dd454f84d63de458b426b8a9e09ac1f98b110a9e09ac0d4834d01ea2dac5af8be916422a044eb85650826468a2a7c17d091a43ec574426b8916226a0d4c1a904d60e62289c37502f909ae0be858b159e0dd45628ad90e462b7c2638e4d14c6121c246826b016e1f4c2ab8e890a9e1e02135c99f0a2639345318ad90a3a1a543918adf01ea1dbc502854f0d2e1e045178ed900462abc13589cc8a9f39345318ad90a3a1c8c56f84c7133e05f42c58acf0fc22af42a78e410d8e1d1c26f84e703da3dfc51f476f9eae009440c469582fa162c56780f50d2a0dd442d46958b163cfc56745a7897e12ec286458b958a12340be90fb157a1c8c56f854f01ea121c245876f07462b047268a6315b214742638a951156)) (q (ReplayFast.packedGroup 6 0x141c02b9129063229ec102855d0abe13f419482f7118a16ac183893686530aac8c382ff055a09845638a8d02ae0e4c2898f7d06512bd657a84e095f7102c7fd88aa94f7401c02b45b1958e115c793405b916a214c454887510fa19ac0d685b080af015c28382ac80af092c57d85070a0613f402b836905560bfc2af855d0d36461c57e805b0a260a3453d4afda30e1a6c15582051efa138450688510c9e1ecc5788a5a80af081457d8377129213f4281824b0a0e0aac17f84e115fa015c50688510c9e1a6c28987b314b52bf61028949068e1a940f882ab0d36461c85a8a0d0c9e296a57dc05d0a0e0aac1ba836d1ff61bd4455839f08ae3abc77b810511512bde047801695e724341554453838e00443e44339832e031219bc3370672114a578cfad084d2bb6047898295d30bfc715801702ce038414f4ae384f63f6c1194ac78d362b1a470ceaf11c2040c77b4adf832203da4c1c34313052b6615f8ee705ee0bcc12a813295ab159c2cf49f380562ffa48bc9f3122e3f8a569cfad08592b3e0828ef694a306b45284ac98b6623da562cbd117822d948798b9e958716443164ac19a960aaa55ec3591325243614e890d053d2aee8ac8778945b094c5164ab982720bda25bc4b7097e167a55bc391088a0e7a497c92f062529365e1835117950ca61558a4d1419021e1d183cd0652021a559cf2f0fad2abe71582aa955b292c23d475b882e1d6a39cc98507461ce2525c2fb05ee092c5254aa988f60e7a552c52d0a4e0b0a550caa11bf20d447014aa186ae0d2c705494f929e0d441ab8d1a91db170c47681b31c390b0e17f84c313c212248ad41e58b86109a0f0c2c3055a079411088c50c9e278416881e11d4128d68bd910893a7023400b408983c6274c04444f98b86045414e824d09c10b0e0f282ff05860b0451a428f89c213e437a41e585fe07940448527051d2a7e0058f7c953b13ac2e24a9980223c3254bc67b0c592a562b3848904f52a3e2bc8274951b064c1748088951712248be4a8791ee0bca541c39f08d22ff2540c41711ad29f64f0829e94f7231417b4a5b85f6296c17b46038c0617fc56849978a8a3fc2377c4ef0dde265a53cc4fb11ee086c17b4a73899a13448ce8d368b43134c2b385a094e3088417b409b813605f2537c6570c9217b2535c4ed1fa5231617e817d0cb706cc46241898cb606242034a678a560f223b4c76914ce2f6c1ab8bee94cf0d6c1ae8dfe949b193c5264a639b7e2ef41a78dc6929f347c1a58d26888f0b14223894e94b7092c16a4a59993237346e98db90eff39d43bf86da8587149c1614a4d8a562782525c6052221291608a8166947f0e641cf838908f5274e00889d2946b059c147c28f02f90b0e16181e4946315cc1f54a2d85aa0bda514c3871c91289632782bf053d27be31089ee943727840be4a1580a20722508cd0919da090462c4a0d853a0a7c12582ac941319e42964a0582fa0a044f081c893ff0a340be48c58bfe130a439c87320d1230646088c5228234d249bc83b126e44d449d49fb8bfa3b824fbc43d17f927d62b980e307d527be313817c93d73bec5a649e7893a06624f1cfd717f922ee45d839893c317042de84c288a717f409b845293b714940be49d783be130a4e9c015022d27462448e248bd3176c2f4817c939b15e4303497392e627345e1834b178127361a983591bb925964b28c3e938f3ae44d049c18c3609da4dfcb4d186a0d3c61b49bd9b5e2eb41ac8da893772e4c6b683591ad126e65c880ee936b01dc2c249ab980a30fc6238c2d21d23cbc4e449a78cf6391c316497f89ee25fa4d0c5990cf218b24cfc6790c61265e0e48fab1c56059a4c9c4c9131b24bc7644987a3860ab239cc73907990dfe686895d00fe0dfa4c1c11702cd25ee6db82491921233e4678dec92e737945e3834f1bbd25ae2d9821a92cb0d2c1ac8c4121f62d3a4b0c8510555257668683a31a1510e67d5816682db05b421c48c389b2230a4accf05145d058e0c9813102c525560c0818701cd24c675c862a8f9317f448843c387861f223e6c12504351abe01186af0d3a43aa1e1c3c31262220a1e1c3c3077222523e4c7c90f9925462f0850f055a0aac2758c2892630ef444549279c5a100a46fc02520e9193632d864d0bd923462db8112906328bc17686968a3f147c22f83b51005147e40588b3106222a2065c0cb028a008c28f8000919f09246544871891208ba1dbc3b7105d0f0643883c1076e237a1e0c87111a20f0446749258aba4152488c52507211136226879e921f06b433590d106151f3e0d687ce91f317f422941eb859607aa04dc5fd013523de17e8a1d02f9234e1d18e6a91973fd400b83ef119304dc1c58092918b2304124823d1b4921c646588c50776232241bcc3b1bae1dbc682413982723a8240dc10d01cd12661e0849890333fd406247e1a1b60b3a3eec193090d0d8603383608fa73fec87084ed07f9046e08d8ac318b51f3e0e890af1eb11ece79283988f570d8c4f1479b85761eca3acc0b104051c8e0fb81f08ddf015402881668db7158c57846b180422c7a356c235034d1a5612090e8821f101408780fa835300bc0d444f1816a399a037c06f09e10e9e03783a68cc301bc8ba40ad80de02b2329c06f126107be03781ee8c6f01bc7dc463580de396a044c06f0111186e03788708143) (ReplayFast.packedGroup 6 0x174405085b9058623dc42440a181420bf417982f108f2288a050c5070ba2030406184fb01f214042ae867f10e2116c70d8f870436085c31a85b70ab20284460885e88b719fc17d82f3026223dc2db898280ef2a8c75f830280b7016c02b807708b63ba480384d507aa143c2a290e109d6193428f846b230e0a7228fc55f09b61354774855d1ff63e1c7288ad515b209e2235cfdd08d6171222dc45b00b601dc8bd851f1a7a3ff42348197073244f4062451f80ae016c03b845b085a3fec7ee8cf31ff62ee46e78dbd06b2242222dc05b00ee45ec02b82051f02288c1cc845b1696251c8709107072211a423784710a3d116e02d807714460e640c6c457018601748bd855f0aba441c0c6840b15a610a44708f8708d20bdc1c882fd21c20cf43e990c307f601c4223879e831b3fec7ee88e080ef01dc1b78ffb00b6401c77484fd0a06157c2ae823500ae08142ab818d0586172428a8afb1a0a375c5dc8297803e07962658e99033d06361b790071dd21e3c373407780b6015c03b81e5031909565eb87d71741079627e855d040a157c28182c30a2a0bfc1a4829712923df41bb80a704aa3e1c0f282de84ab081412a8339084d0e5626486a90a610a5e2ab8297183610ec26485310f121c5c764905f16f10a5e1299187052d0636102878f00ee13f4281805b00ae155c05b85b105de3e1c72391290d8a0e54246817b031a44ac3264395a25217141e4839508b63c9a362c4270d8916c602d807700ae16c43a9840b083a17146798f268ea708143c78ffb225214e46a446e7a25246ca2d8c2050f1e13f428183490abe15742ab80b715f61b141b490e10b6238d434d8399001a07c43e48af1145916c687082050aae02dc6a38c1b0c9a109c56a848f1ffa3eb4234919d07a20bdc39b85b10f06130c7448e8d044e09e484381e7072235aa362c3771b9e36f48d98dd717722af471a83a100160d1a326c8fb12b607344fc443b9a8a2eba03bc05b046a015c10280b71f020dd4871806900d6193421d8b4b002e2bec03b88368c9b0dd47fd805d00b6288c22b8601a252238212acb4b129239ec8868fe304aa0bdc09991a08a5f215455188968a573c9c45940899f562ae202dc057040a19fc2ae85010a0e13ec02d82ff0a5a16e4161860122b629e429282570d4a262c1cc84a31f5a211c212405b8aba015c102805b05d60bbc70d80890c6a14e447d4215805e1d4a044c5991c3644bc30484fb0a0e14042ae8235040a059432682150b6e022418e8393001a078c29540898a2a3fec102878f0aba221c044855714261da41a2800b1c6a444c8ce8ff3054b14bc0cf40898186030488385d10112260c152852a80b7157433f805b1ff6175c47b8fad05ed016e2ae867f00ae016c2eb88f705ee19fc2ae85d711ee177c28385010d8a3ba4803831d1ca209e475d86e68d8b064c33f855d0bae23dc2ef8507040a155c05b8399073e07c40af84710d8a42d40628ebb014a244431a46c5828208d487185d104f2186c36281af00021a7c34e878b0da23b7c51089f1233a3a2202dc05700b613ec283855d0cfe16dc2f688f704de164c2cd82f702661ff489890f90225016e102878f0a02157433f805700b60bdc4378ac89133351c1ae83511761221e426888b10da221c0d6840f1a911f3e426888b0f9e21b2437c559147e3ba480391b28ffb0e14352405b85d2064c10284fb0a0e157402b88850ab2010c04487fd04de166c10b85250d4a0e64803805a8ffb13ec28385010aba19fc2f6898b042a14ac1c2833f0ffa401c1c9831d006e2b1a3fec193073e284c0ab80c10ba2260a373c00f0c35178e3738aa288b717142f1845b1139178e40691770ff9171643a9177116511ae385846b076a225c8bb886e88d7223c8bb886c850323ec14040579132015c17889ed0559015e02b812515fe0aac17f824b04be09842e285e308d6170c24689ef1c8e3ff4216446b885219ec15582ff08160dd41b78e4702fa16f449b819708d60f9c5464aff8bd6171257ec86510c61fec22d8184955b22ac183c3071145171644c8ffb00ae19ec10285c5055a0aac853812504960bfc57a8afb126e193c7238621073e0aac80384d5230e15145064a7b929213b489f8344926f18ac0be84570b560c1c75788b28b8b19ec2e282a3024a141c28085d914f2010c7fd85509133015c17782ad00ae0bbc15185c585fe16e41d345b1897a13042e281b280af015c10285b105f60bdc17e88991ffa3fec341846914f60aac21485c3235a25247f1855d1efa004c0f7489980ae24dc2168937055616c417d824b00ae081457a851f95f6221444f8f270e163e6c7f28e270a3e226249bc5b114f52426757888a8b63242402b8fad0b620ab47ee8261126d16c62f589091d76461c34d8513216a015c2d88f0d223116c64848fad040a16c415089ed05e516c62ac90b50546098402dc2e90b62016a546c69b018a00ec40d8ff49213401c54682ad04960aac02b9107040a0e640f8890915a6292c1028f8122f613841c8894721c12426102839903e20e7c54682ab05fe0ab412580570182030c02e8ffb15ea2424556832982ae0ca40b34a8da00e17ac02b805d1ff60e7c22b89ed05e60a842a888e094f70bdc4f6c67f0aba176447b432982023bda02dc853112a150402d405780ae0dbc1944937958e115c4f643299ff6))))) (q (q (q (ReplayFast.packedGroup 6 0x2bd41109189082e23a221cc193018201a4035843888a7201c17388ac87c303c40798016864b19c433588b6860f2bec45988a9053b19c48a640f585ca0b9c33582dd10ca202c3ec80f510f9088e08f86b30e0a0c2c335888083c30b6c407418d85ba21e207ac0e91fb5031634d8ff8814f22441738800814b10540c540a188ae0b5c7f28acd2399021e5cd855880ef213c44985391545015e05380770142015c1028557175a36d40438ee909aa0f5467d81cd1a861e3c2a2836f0149021e5d689bd1b52008426483130e261e147448e8d010d029e0508057040a155c05b8c3321c6401c6da8cfb1b5213241cc802d03e2359c8228e88814b1bd457d8db2810f359c0f88dac80ef01dc77480a509f614042ae867f0142015c1028557016e36bc67d8bad039a350c3c789490a5a2a948708dab08a6359c1a980871b5901de05285070142015c1028557016e01dc71a918700163df44db89bd1f1e350a03bcdaf19f636a45d689bd1b6a00b449781cd00ed0296803850721c6028402b80a51b5e33ec6d48357069636cc6d585df1bee03d46db8c910cd236c2052c507220e438c1028f8109f614042ae867f0142015c2ab80b7109a36bc67d8da91b6a350c016892f035a0e841cc886d0f9214b2050c0a503c2028402b8205014e06ac4a4854521c213544b9829c814f0284052811122f6078402b818d16ea411c15582ad085a10a47fe819709c2088c69e80c5014e3c3448b418d855a0aac26b918713c22b02088c40b1ff63f72052c1e1014202941028503035623ec3c7828d091a391c02b82ad040a3df40058e35014e004c00881ab11f61e3c2af855d15aa471407b81930d361bba052c32503c202840528ee906ee461c07c8ac10b56102c18340a580ae07840c6832509fa140c05082ab014a170c2708fe3091a17f48d040a581420784281832500ae06341f0836f05560444052444f96ca31ac0e68c5a814b157c2ae9187055a0aac2058057084e0294127829f0b560c1a052c197018a029401d8017044609ec5468ad514c23ea21f0c05703c20c940508b751ff60d9a1d3c64f14cd0d9e15586f511550c9627e834903c2028402b82050aae02dc1b4894907aa0d9c07c8e3500160aac19284f91bd22f2c6f88de3068e13241d0898c86cf0da405082051292078402b8b75064b3fec89441e18142081406180c10aba157c7c081e106ce0c944a582ab0852170c27081151fc6059c22691a0864b078402b8205016e3fec8718a3506490d9e05081e122f6411c1028f810182030c87d84ed128e1a941d3894b07fa0fec0b382ab220e1744246890d089e181c1b3813e874f02840f0820521f61a940f890e300ae02dc7fd8325855a3f7411a832483c3438c2af855d0182030c02b8205016e140c27e837500d201ac1b682ab055a1bd40f0823515f60c966ba8c451a2637c4161c07d0edd0a76447884d110619c45518ebf0609028633f8057040a157428085070bd6176427d8ffb01420a7415188ed05fe14b41d385fd05860cfc22d888b112222240c5845912110b0e33f855d0a5a0bfc28382050d4a43842928a8b14f50a7605085eb1ff6141c02b820505420a7419282c31dd238d41f089728587081428385eb1ff60a8414e83250142140402b82c30946116e22d80671499116e5e38de906aa3792161c0a10bd6157402b818d12e60b0c12d4325909a21b44458a5111050b0e28084fb0bfa141c2ae867f1e1a0cfc00981ef11a10a7627d80a10bb217ac283855d0cfe1a94870829d1c6a3aec8c3800b001e0d143298404853b1a94280805701421784283855d053a3aec12d852522fa15e44c0827a853b13ec2808057138e02842f58ffb0aba063412d85fd216a2aa20c6c8fb13fa07344af40a18bd613ec28385010aba19fc102910701420a8c476852d128e17f4870891101fb401c1cc40a1840a27b4283910703c6438c02e85eb1ff613ec2ec85e10a02157433f8057016e08d415087cf0142438480380fd12ca2a844a783990ede1f2403e8a5d04b503f66f48de5069a377a050c5d1128e013c038802f04f6186c819849e80ef01dc426405b90d244d43fd4057840a015c02d80a101fa063414e8f7d014e461c07c864d0aba1a6c0628513032e0bec178848b0b56170c556429da30e03e42af855d040a306c5a5829d15f613ac8d984290c7a0d24281836f058610ec28a802715e20c94741418d80b603e407e8057040a1e3c60d80a10aba155c05b863d031a18247c384ab0f021e24720869d0e2e00040a082f1055e122c81284eb08b61354287836f0dcd116e31e8c1b040a10ec1cc802703e226ec189418d80b603e407e8057040a1e3c60d80a10c9a157c2ae80b705f616840a08fad216a0004894846b0d3e46cc1a4836f0e3210ec8ce877881fb08147c080a10abe157402b8a23031a0bfc07e8b4b1f0e18843148afb126d063622b9007073201740c683751ff618020b1c47905e103f606080c300ba016c17d82f3090e04540868afb06523ecc0b140a180b6015c07c80a10c9a157433f805b01fa16e41d38a8681fb028427d805b01f2141c280855d00ae08143c780fd1c363e1c4b5821b0c6a1ff42db8887067e116a07ec05b01f2015c05084fb0a0e157433f82fb05e6064c85a8fad026223dc07e9073110a116e44c91b28143016c02b84fb0a0e14042ae867f040a) (q (ReplayFast.packedGroup 6 0xa8c5cd80c1018601ac034813506e210840868017073e232423d4135815a0ab45cd80c101860a8c035806906da1bd418c810d973606a406e80e3021a046c40d8fcd026a0b640ce8afc8633005c464847b144502b642a80c10186197c0358069002e015c10480c301820aac07b91c504f6080c14382251e0202b418c839890ab0304061865f00d60a8442a87332369215606080c300d601a442a837110de0e6242acb9b0182030c1b6806b00d2215243ac4bd1e32153242ac65f002e03dc13d88c9234211ec0258855073521ce700823f1b2d21be210885490db0bdc04482d502ce2166328828b04052156150865f15da005a429c5070419213602b820890930a1c21c4843a2ae0af614382bd02cd197e0c880dd04f5046e32f811a907b22941738804906f363c3eb8de080df3b9c037481f850e03744e981668cd705fc335415d82ba055c0b3481d8c3e136a251c5b915d1037606e84a286d739bc1b58fe288a70af40ab82f4832f065c460440f889a114a172c90111fa103c17245218a42149412d86e4901f164423d480d8a42276a1dbc91907210b8e48890d50a5903b61e0839102660edc17183030e0a1acc076812090173abc46b48098a4214942f443e9887a0fa2403c23b048a33d2172c90511fa231c1728ace9007233446b83bb11b11d4e0168752831306241da480185fe286a3fecdeb18a6051466347fba26222aa3eecf2f0d291f4e25e84b90a191f3e3f689a48b8317042e189e1070a0d1a3d2c27d14e209e23b5c8f10e151da601389f28ea700940148c068e673d044d0470b91760e7a380c39913ee0e7a364c52f073d0ede3648827076e210a377cde31f0a344a16ec81d05ba20f20bdc17b02c11b9e85e83b28d8b0884168864f12191b060bb8a0c8d6339bc8d08af48d53003c78e43bd913e1f2c1de88928d4b09147c2467781a600bc03686c10fd6440a335c17702c119a633f88f68c7f0d6435843cf86da0f3a1b0c41506c118ee26580848c0319d473145f1804e3aa2167c5ff059d178e1288aea8b930db44a345c584a60aec25d84b922d207a2140c1ab050116c6010863e8a8314744cd42118826084229cc41322a1090e1218245194114be39983988a3f2adc1cc4513932e143a23bc4771d3e375a270c5730809128e0708166893f019c5dc42cf844e0b3a245d0751f423a3223bcdbd1876375c6e584c9004e14c47d0907488d724e416e88e688b70b6c47144599c362a5a229c0e303dd0f3e7c08b4b128d0ed6439817c864b280c02d43079c36096a111d0f710b1081645b82dd10fd016e02d886483c319ec31841b39a9e343c0e68bc6806b00d41e741ad8a9230820cbcc5f069a10ca0cac5030985063615f824b0ae905b63b588a882230bec3ee82f28147102c37a80a2818b0bec17990dd050e121a052c94510c9028e22d818a8143159c7d74077901a0b9c45b405780ee3fec2058ffd0aba015c16b80a308ee028445186f30afe2a5c2fd91cc814701dc7fd840b00ae0b5c0518325014a031405380670fb20c2c07487050d661b5c3d2811f03a60744080819b0356228c7f691cd0b9a173c2bf85ab15e609f2062c0a300ee02941928ffb08163ff422b81970abe015c0a0819506161c1438486b30dae1e9437f80c5112222dc45780670b9a173c3ec811f03a618ec4a0816c818b0b5c16e888500ce1f64074887b02620582052cffb083a0c9418587050f4a228c8a4889a814701dc7fd840b0abe157402b8b9b0bae107c47b80a3014e114c03381050445028e7d680768143386c54b85df0086085a03bc55f0aba015c16b8077014602940628111031a115c75780a1231215fc2fd8a96831b0b5c31886330bf615fc37988e8818b0b5c27d8e1b152e2b0c2ef85d3042e06cc0219189082a466a052c0a30abe015c16b8077014a044406288b30de615fc07ac4790c650316757845714460312052ce1b08f218c2051c07700ae028c053846b00ce105433b87d91d5e1c2c0a483b5101e200c71388088147064c03b805701460444052888b00ce03d2052c0a3064a015c03b81110359028e03b855f0aba015c10280a310a6222c45a806705ba243c43e8875143a14b2051c55f0aba015c33b81ad014a10542db889111ee063203bc55f00ae0b5c28380771c8e18c454b84570afe44a4050ceaf0de622ca03bc50709fa140c2af855d00ae0c94051846b06161c1435987a501420c1c03b8eaf05560bfc2e188c5091a17f440481e1103d0c1e28380a300ae11ac192830b0e0a1acc3d280a109c20814251849f08b20ab2050c05715f6114c0508eae8147141c02b82d7060e028c894848a814713f428185070abe157402b80a3116a0aac16e85c3118a21f2183c50700ae0b5c1838afb09151386283855d00ae0e741838afb1eb23abc38286b30f4a1384050845288b7029420888a8835b0b5c757845708b6031203bcf590e023af4757805700ee2802050c67713660524406880f0c2e3f8203bc057040a02847dd8077221a4732051c2051166214c18386711f760c2c44a87010a82028c75e81f5035606b45a5887489c3015c16b848a8947081420588ab0b923eec24f88b310a621d444a81ad0bc63bf224fcf590e023af420b885510ee06b4297448b9d5e115c70f446b8be222d222dc19305ae017407a8eaf08ae05a407487d881eb03d445a44598816) (ReplayFast.packedGroup 6 0xc24088867910e22674433885710c244148c9411182220c62184c8b10cea0c2216ec28b05ca141c07c91b305ba16e427f850500863cc410b821b0c060bcc1118db285bb262c5378a0901da083450f81fd05ba04c443283199bb204c46d988690c2e3aba184c865115209141248ad685cb0b9407c864d051613fc2838505042a1e5408642eb81521532172ca6f0516141c2ac820d073a0432171cd4d1a110b7686e829102210b167148533223108562ee85d304290a2e2a8828b0583015c2f78bb88517154473e81a3166a46ca135c56d0c3a4162118c72f045339bc7148401080613dc29942158436159c82c42099776184c5de420780ce231a0cbcd83140638dc0b1c97b19f504c66828db3048a3762095c0dd0461013e871804f024b0c04076c84d040d024e78383b0809f401c027809300e6015c28840c5822a3f8c0b383ed0882112c1cb404f8bc2013a051c39f0732110c488404f812601cc0cb80930ba20494151807300ae08240609107014603140278215141217d42fb85f90bf60fb411881e91dca080c1a2828b0bd61d7a062cfd70cf22b8417183988147024c2e881251f660a8c03980570412030c06091070146085406282e5073e0e64783852901da3dc423d813121e903b61a0851f1489031618f82a300ae080c760828b0222046c42d886706c22192051cfb300ba3f5c051839f07321c045fe8fe308e210940b140a38146044442c80c481473f5c0518057073204ac2a68a6d01da016c19280b082570e7c22b839905160a140b3811b0a3e11141e0818510120edc09542158f2a3ef2092c09300e6015c10480c30182174488382a1042a04944788681083e176c7af89830c5a055c17b82c5058209ac1148398824b085416e809300e6049402b82090182441c17282a10a750b96678825a85bb085416e809300e6015c104910705ca292c55442dd84c20a84049807300ae082406180c11fb60bac714902d220e43c47ef82dc85d7024c03980570412441c7eb82dd05cb33c40fd825a85bb01cc060910710ea29b2114c2031496250a10ac2150126065c0394215812601cc06185d1220e08a413d847d042a0af60aa839e8453024c03991070ba20304061805704120a84127873304520e7c1cc847b070643ec049807300ae082415091070ba20304061824f0e6608a41cf88bb073211ec22289830b6e17ac20042299fb62b8c87a84bf09823c640f4851f0aa6080a0cbc5eb11e101be037834482c723c41cf845700ba1dac23d8e6f088a0e0c17281670682058c143819682c7235c20a880a8127401c1b6809302c6015c10385e1045215242af8567057a0b563a889a4857b0ab41288057040e429c155822909fa140c26187a10dea08d42af8349134a22ac723863108f24734377422980ae397a102ca6d0e1507060a386ae82c7024c10681630382401c1558a1f00d601a406180c10dca134c4f08ae901220e620efca830731070610680c1012608240e0865d040507060498163055608240e08eb482c71784049c09302c60ab20cec24522fd02c64678d0e812702c40b182ab01260db472f86f482db23ac16e40b1812602c410340fd8fd2104c3f740b181fa15742af850309fa0dd41b981630556024c0588e5d094205dc0bc819d10a21ecc10140b186e60e7c07e836d1fae15742af850309fa0dcc0b182ab0126034c02e819d02da19dc05885bd0f6505b60ef848d051209ec16b8457115614ac793867102d9077e28184fd0f920e620eec221118a193c4f081df22be15320cec28d03fa0a2c79a91c5118a27bc0ae82f6825704ac70740b18d52034c0178f35049e38ac0588fd482c7141c07e412b98a233147088d511c1903f6106809386da03f415682a305b2015c06080c300d201ac049820501fa0ab415181dd0b7204ac1b8839f02c627bc31084791d86210c178416382560dc41cf80fd055a015c06080c300d201ac0498205054607740b182090222216486e4163850e114c0b3412b80ae0304061806900d6024c10280fd055a0a8c5cd81dd06da0674095837302c60e7a0eec091143e128a095c0c1018601ac31b806905ea04ac4248acb1182115c405419d857a0672095c0c1018601ac31b837905ae01a402b82f508722b2c2388e2b08ae10dc18487090dfe04ac83c831907763ac2095c8e7025624b20cec60305aa08a457b40fd840a01ac03480c30182067415580fd022a0dac0b380e315ed03f60498205033a015c10481dd00d601a406080fd05d60494783820312fe27bc51140fd80ae0824155826104960b5c06180c100ba03f41948aca83bb092c205805704120aac0358069018603040ee80fd0ea222aa316c12513dd14ee79e820286332394095891285b3108437a420586e60e620eec40b0cda22aa07ec86d05ee02240ee8aaf02cd024e0358069018603040498205055a0a8c2dc881f05b2059c07e8e2a85b305fc14f81f71d463dfa102c09300d601a406180c10cbe005c07ec09101f902b6758889e812701ac03480c3018202b40f9819101f60304034806b015a3eac06181f30322005c049843900ae08241b68235049e0b340ce82ab0516080c09283751c3e01ac03480c303e603a402e866d06ce0d241c986ef040a19c43ec419d86da015c1048fd71736043645088930a76227a056c0ad055a043409ac679228618b2086c0ad055a))) (q (q (ReplayFast.packedGroup 6 0xd1c41d44f7804e3062256c80722e5127624e84ad0476258a256cda5046e34d224ecdf31b2608fc689445d9fae38a4299419d9a2a316c0a38c14816302c40ce8d31048e3182207c1150b86103c7f1443b887614c2221c527058e117430d439d8bae0bdc1b0c55d0cd10cee40e837c856b13b41be422787a612b20cbc0d90ae9022e00886c88033065c0b285d7024a12342ae866901da00641cc8f070a4a13dc0454197832e135c0d2800f02ca00641cf84690d06157409280ed03de089c8bd842906c2022a113c4d70d0646042ae8125034a0e7c076800d02ca127407c83991f5a155c1a484fd06d23f5c0ef852f01460ad41ce81dd02da089a0cbc01923023eb4341855d024a0cec194823500ea0bec01d8196867700641cf8165093a0e642ab855d024a03b4221917b0852022c27b8fd7016a0cec78383fd07f6059c165856a81170e7c0ef852f0116080a221c48f0692110a295c3f90ca5128e1a58b6886c30f24031833b083a143a15ac683097a13048bd913905690c762da852a830b0b1c1b04019803205942eb855d0cfe04940be80ed030a26b44db848902fe05dc0c3917d0a4e10aa0c2c0190a0213ec2ae867f02ca175c092817d0bfa086c33485df09460c7407c82f30cc2360c1118b1d03090c7600c81650cfe15742ef85d70cd204940be831d01da152c71a800d19e213dc051454b8bae14042ae84fb024a086c334867f0bbe05f418e82f701da15742eb86690bbe141c33f839f0732057c783880d084a09e427b917d0fce186a18ec31d1c6a40c400789c0863b2a3c18e44f58a3a0792270c0270e91010e28e874880330064216804288773a0418a42d38dba1de215bc39920c6147c1694227975a36a46da85411acd00660b283690946089c71a9031001a006421380ed09e20adc16b839f08ae3c9c44f42b781da049428184fd0abe15741a484e1040606040bc839f0146058415b83b505a6182428a91cd08750ade28182b7147e0ed221dcda91d0636d2113c16506d2140c27e834901da13c42af855d02ca109c07681ed0aae306c21d84c909ea089c74487810f12390438b8e3d062913d609284e1873214a404887c90769128e2058164888710ec60d8d470c7a13247c284431575127e53584c3079213821dbcbbf04922d8a1d3c57307cd0ca62b389a4863b09d4527827c85d70d144b48053070a392215bc4fd0a06391c2fe847a844f339469c81cd172508461378eec82cb010c1088681076e010c11380ed0422059426a89250d02049402b91ab0bde35ec2348393063a05dc1d8800b001e3c340f7840317722ed45d98bb1056e2eda113c04304221a041db816500ae17bc5dc8bb5175e0d5c442421182ca144402b85ef22962ee20b2c04305d6010c0768165065208320b2c16500861d4418d866d024a0d9426a8ee90d06157427e91ab15aa0e4c0cb82fb05ee231411380e9210e4034493889b0422228a113c7a504f2254c11383a71539065e8c8819710bd0596021816505d72e6c429416580860ddc0768329041a0bac253817902ee1a0c281855d063e03b40928751073211a40b2820303be0cc4451889b0ce21e8a0b2c55d09da38a402c85c105361234462880d02c911de79283d31e0d0ede7f7820c86c3149c3034347882620ca194c0a906710bae8d5820c822304446c342c1876e166c10a42b589862a7440641658912181a021c165058214441b082b500860bac19484ed1cfa1432175c20d05830d840b282c0856b0ad402b8dcf093e223215ac5ef039f0f0c5f641658b1e38d400c84d720623ba41a4836100860ddc27684770a1605942a58dcf13d6083405b8a6501da07b411a8bb91bae36f469484c9062a16c46b8870f000e3c1c79286e9055e089c2b0821d1b1105962c784d71dd20ddc27684770a1638d4006800b0336010c1a384f5056a05942f68663041a461c3af82050e020bac0d581ce88ef163c7748361069211dc6e783a10aae2ee46eb8dbd00c2264a23bc55d0abe163c774837709da38d4006800b09ae0d241b083470aae2ee46eb8dbd00c2150423b8d7109463c922c7c58f08960d842c980ec8bb734147c28dbc8b533f5c076440f881e059a2c9c1ed1772375c6b88dcf1a5230ea2c7c361236516061d980b31ef90d862a8858122520d842ac45899ada3b5c61c43618a0e0d941b091188b0315441bb85590b020cc408642b589ae04942c982b50b3638a41db80ed1e0210da0e7c1cf0db21c1c1854581a252141c2a8456d89b6130a29dc4d51e6d14ce2a984f68a5716dc1a244f7816a080a256cf970985128e26085bb118a07a2225c1f701d9110e05d8b78864f002c193423384662d2c45544418fc607dc8734439936e08ca21bc0ed041a02a410142eb81da0bac10643c189a6142a1dbc5230a4e085a16cc2d905890e7651680ed0302080a1cbc037221d0dc6774836b89ae19621b0d18704190d062c784ad0b110ca62a58994864b07b4076404380860c945dc8dcf0652015c3e54329817630ea18cc5810d8d0b961228dae8087010c18c819b22520b9218cc04306320c960219128863339f479b91b286132a0446d42e59cfa068c68242dd9bb6341c124823f193e16a46c5428b83f64592088cdd3047e3402021c2dd051613fc283850501f20b9402191b303563d443c78533058a07fc0fe8013042a37646828043041a) (ReplayFast.packedGroup 6 0x2040d4900708f626947f7804f0c8a0adc0b68db11b6636dc6488dab1b520fcc3bf404b8b5204bc0f5834917fa288c1bc8457010204940d490070186030402e8057016e0b5c871804b01ba1fb437288f502ce040402780e308f626947f7866310fa0d1c18287050e121acc36b86ff03a604cc11a8f8502ad04ce88d88d50f722372071cf871156189c31084db00ae19ca06ec04b21c616a409781eb1446020409280c30182015c6bd850509fe037400a838d011e2b442d9880f02ce260c282847b0b1627bc8a1857d050e08ca06ec0c31af616a409781eb00d201ac1a48bfd1446020409281a9200e030486a83911222005c12d82170a2a130429f80e301ba3cf423d860904f202dc112843305ba1d4c741404b8b5204bc0f58a230102049406181331af613fc28291190096037c0de85b70dea015c23d89ef0f9a0a8c11941eb80ae11f20b0c1332232012c06f80c31af6288c097808100d6141427f82bd098611ec2fa87d0826716a409780570fda1b941c8801507da04ca0abc2c31b7d04ce2d4812f17fa030420080ec825f04bc511846f08d202040929007018603041cc88bb071611140b3813300961562099c0570a2222ac0358e2c825f288c2d48469009e015c8e58dce825b472c52c40818cda06a409285a9200e030c0608057009e04b43da8081009a3cf43f184ef0dea04bc1cf8479026619ac14882f30fc2262c4558672826705740b1885e825f3e040ff84ef00ae134c10a8f36810304cc0b081690cd621dc243812f08ae055c0408a6c82af058c0ab830910f9055e02b89b70456200c0f54133826603b40f9839f073218a40ab8bfd05e63bcc82c41f3826607ca119ca6f1fa107ce02b839917fa080c32b8a6f0fda3f443fd8e7c825b013c0d48133024a16a480380c301823f6c07690e3046607cc096839f05de055c877854d14da005421c887c83e7438c80380c30182015c0268f3d0fc613bc0ff81f3073e055c215827909a6166c28541f389de0134061805704fa07cc269806b0a1908ce33682331e7a1bd42ac459b8b36085c2928398846716a40d4812521c6030c7ed866d0266401c060812d073e0bbc0ab90ef040615345368015087209e453780570fda08ca21cc0c30182015c40882570f9e26b4440412d9fb604b4335887704fa09cc26990b70ae210e20d4c125035111f688387d307210896438822505863e14187870f0e361d0423e8ce119c6337c8588cda88fb340c6828b2919fd0b0e67e8c35058635a2112cdbf1f0a341a0d4c883018603040c8802f0b52401c1cc82bd0352441c28f847c835300bc076900707320af471a804f035208d4060834906ea01a400b80911192221c3b484ff15a2166c13a8a6f044a17ca3b4c0570fda3c8c2008768910f19b407b440184523e442004883805e030c0608191200e29541cf47699156176a15ec0570fa60e3403480168353401c06180c1160604940c881a9057a11f23a9c7530ed12206025898290ff09e442f487d9bb236f46828691193921ee03981648faf05f414486608d87186429a41b58ad21f5c0da86c290f30904876487788f205a2424c181109121d65fa804716b121ce14681c483cf149c0f3419383262772243c66b090d0616244818502f9062e88c818a903f177c3cfc7ed1f5d07ae321881e811b02343cf852703d5024e049845c908f211c73d487194e6381a437c4d9130121b60ff89fe859f393c1674869869e32ea42cc4c70a6a3a0473a4857a03a284a326c23f0c9921562668e8a8dd736046f78da11c2e34cc70a851d0dd5214612d8510859f0b3c261484d828e119a424c18701ce1962422c8c5032d05ae0b582890fe51ad62af880c817b018405e411f80c2074c35a811e9087009c5a3481f9d62235a40ec331120d0bf617e8870902f08fc5cf4733808e2fca0c4c3c90e660622405c549238120261558018826f04dc23d42db80c20b6a3d9c7b30ef1201e10189550eb10cce19986e68fcf14043f3418d8c8a0632100c523040104a612081288ffb134c4a847e78cfe2b22375c2370dd50636328818c8fa319e456147c1851612723dfc665066b0cd436e445f88be227a0a4c1490ff916f66808f851b710fbe20383ee893b110c0be445b91561272116c553016a116a070c22f045a0384784420184023d1a121c4bf0b7a456a0b1c163048634241238c588f67009c7e042e59ba60b9468047959bb236cc1238c9c8457037411542db8f7e1f4416d87c28ed73b1c7a182028e9b26bc20041498292281a3a4c0db124d0d0e0ac815306851cce2bb84008e170a2415f817c8dbb19641d946d990e6347217ec2fd045504de09b89ca8ccb005c32c8a28817f199405f46c782f239720d7c1af0d8e0d2c1ac89668d8f06bc572896e8d5f328c08c8bc08c07180c16841498292052c605468181e638b40aa4677828a2cb232fcf290b1e09ea32ec155064d0a7e53e82aa83970a140e540fb960603ec71580d9053d116e095879f02cd0b9e40b82e708b519660578abe8ca72fc40e68d5c8c9b3fcc267819f201e2c62256c4ad1b2105560ad815502cd18f603087f08c6334746a981cd17a918b63f882e70f811706267903d033d16d647782db108916c63a682aa859338a476288008257059c164812a8b27305405d8d0e8b1f15cc789423993c208e22a5ce6f115514be51582aa868f)) (q (ReplayFast.packedGroup 6 0x41268c7f0aca271411a8aef1dea1c3c38c86e90d3e087400380cd0006033c7cc80b90d7500a60148c61003a2e0a0fac53d03e910ae3438f690be10e5628e839488431b3c3be86d10492158c25a906a871f0e3c4e8433d8a460cf2095c65502550bb632282ec856319f415843018cae0c0220fc05110d50bfe0259122831b19540c6403186da00c2062c2ff018907762a481dc882b25dc362421589a608521ffc52b14610cee312833a87e7177c19443db899210ea19ac00b066904ae2bc812a879f12fc1e7439189da39e2176c65108850b6621082d88583134c16042e18a8e0282158c5f922f107ce01281e483c700dc71841b5858605920d4c80508be2292014c01f00522db203dc383073500e677482788003000463283f303e62dca000c0f91ca60fcc5b9807b19a606a41768cb906b633642648c0f062a1c6465080f9049a086c11a8e35001a078c63d869f0e1e000425784b30b0a001c74a8cca80030ac463883f316e601ec66981a905da32e41ad8cd90992303c18a8719194203e4126821b046a38d400684d703c631ec38987850d3e1c3c374871700723a0c3618cd7036a333c51390750006000466182e10a5207c421e821d072215847eb84ed1e49078e66c851d05da32e403d8cd307e62dcc1ad81a90992303c03e81e31d061ecc658860902820f6a0d4c2ed035232e203dc07b198633641768cb919960ffc26483f316e63b2438c869f1492303a03dc07b06d2105203dccd905da32e466584c907fe32fc1f98b731d921c6434f870f0e36102c4f48c0f1db63a5463d807900f61c8c63886931d49105601c911d19410e2e1b7816485db0fcc5b98ee918ca07ce0e682b118e100e66508ccb19b20fcc5b98557056231c40e68c65181e006c01c8c7b1dd238d407c8cb9001a08d412684c90c7e07cc1ff83130436001c25784b320ed00e61f98b73181e336400d8ccb0aae147401c81f319710ac61f98b7301da07b40fb8c7b199633646948c0e80730fcc5b98ef901763b6c694869703da0bb4632803905610bb672082af00fa0fcc5b9801b0a3a07343b78c71046a13bc0e5821b000a084c17642b1a1160e2c1588cb088231ad429043ff86b20fcc5b942338c6a096c0b241e383c608ca1f9c04f19410fb620f9118879f16ec4fd4149829220120c7ce430e3601041d1818f06550f1e328892121a90a66886872f05310eee84c8018875f19fc2f6438d841a03b42a482028717069c84a824d04350d86013904881df00ac0778eeb062d08061d68201075d0d1e2eb8360867b07ec2aa4321977e08fc5ce4309899a1632182c2371f0907660128a2e812f08d48518162807b236c432809710c10016002803d03b207b40e342818c9e191c14088728603191c14482fc85df19c441a42eb8b32116216ec14510090b4e27781c70016135c71790cb1e6d08b61b68072843708b46a0821b19f20b4c0e68baa85a7013c6c642cb8bd64102161c04b041908b607681f71aca07b410d8cf91b4e132c1168bab009a012c2548e5f1b3e36646d28c3106ae0af61698746845b369c618822d01d90ade2ae86dc84670c5404c87128437086c6c6422d83da367c694844b1ac908ae0258e5e843703e48718bab04ca323c10d8d99044a04646d2422586de041a10dc265191e097c6ca8c31028a369c8718bab0232369410d834f040a366a10dc4c91d921c6434f8f211b3d081626b84ed06d2124a0f9c4c906b210ea0f5c04b00e5026603e86df0d321e14812809905c202120f4c4d30bbe04b44d241e7862a3b2442141e3805606a60138c0e82f719647b6416189921eca0abc18302f504ce311861d0b32136c285412fa2862682096c6230c3a159c2b6411780ae1514071c073003103762cc84288197400479185f50c55030e0f481e3097a148c180821a815740ac7d08084812f030c4338097078e0eec3e2885d015616b420b866f0f5e1e8c2e7805d063e1ea485a918d0ee2201485f8862818719bc02b91830f8903065d48b9f0c2a2eaa032c7c500ca216a038c55f09aa0d942768573098620341ff82ea80d301a403840a5882a1262049c05700e502362b280c913710206082841123a101c620e833112da1b1c1d9406b813e1edc19086a080d30cc43248657083a448202dc1e702f9012e027805b00960db42e480570a22357c317812500d2154473e406980960db402b900707323adc714851109da43ec06183fd00d2015c025836d0a22179427683fd200e0e6475b90fb0b9216dc06190c3011a10da034c3010a66024c31a82cb2185016e025836d21f6172419e8071005e015c6af84d30e8614442db862f0b4e174480380c305fe0f3c08a8e7b0aa6430c1cf805b0bca18d4116844704f9016e73d8e6f15b6434c33c87a508a6058c052805a8097015c2d4804b06ea14442ef85e500d2401c1cc8ae103d501a6025805706ea14442ef911d0fa6441c0d485a9200e1b24102842507e204b2025d007073204bc5118081024a16a406181eb009601a46bd84ff00d604d423d406b901e174c2ee880c80d316a40978bfd03d6012c0b080570fda01ac03486e50722005446581250186030447a8167022e288c0d480dd1f0e22ac06584d30c3a188c7e888008197013c05b8db31baa32743ca80cb187503762d4812f17fa07ac025816100ae1fb403580690dca0e4400a88cb1446) (ReplayFast.packedGroup 6 0x1fcc1678f2510962e1c0ba84a708f5062e08f89a70a0e0d2402b816d02823eb4155827f08d6062c0c981af1b462e9c30a863c835f105c08c80c11275064e2b286aa823f008c08f418b843603245968e0502322f72097c0c509da081426b90e3000a097c126826704ca08d4285850d0b8e04bc1a48365041a064c34d818b031f180c0b6418b83ce2b140c586af1bc5062e00e87bd0aca04646c941838732024438080a30af9055e20388aa819f461c14f40c59dd2135c871800504be09341338265018a060c0c580cf069245ec823850f02ae4604341839f073206bc23484db031e181a08fc01d00562d42067c259023e0994133824d04be001487184d7018a060c0c58057033608748c0839f073211a41bc80cf0faa241447f8f770eae1b5c03081d2819f0de42058057033610740a0829d059a033c49442cd85de41442d6870912462b74495429d8fde18b48ca87e8843b05041cf8399085a269c27e847b043a109a12cc11f08160994133824d04be001487180c50306062c0ab8fad1046107441d829d1065055e08f826504ce093412f800521c6135c0628183031610b44d384fd084e0e7c1cc821d08f6055c1558fe30b8609642bb848c84b3135c20884c2843b0e241e784c2823f0994133824d04be001487184d7018a060c0c5819b14260ddc02b82ab0dea144c080916b023e1f520c5c5eb059a284c17585070b8e0e7c22b821d08ea062c484421d87323c1c2ab823505ce096410e8de3072a37c2166ca1d05a1096611a82e702322b120c5c66b0315060e26b81a5001a049487181830bd6083412c837701462d6c4284259932a0ddc49f421d9ac635e46158d75019219da0c1c1830a22135c79b90e3055613e4213836a83cf2f4408c8df2831f03341664183818a135c871825f049a060c37287ed0a1630f479b851106ee0e7c8c0849b08d20aac53e8801030e3b9c19981df0599060e2f588f104190316062808f0731033e082811e818b060426b90e3018a12fc260851f0766151c49f850b0bd60dda062d0e309ae060c1cf8399088a060437390d50146096c28f84bd0a1e0ddc290825f17fa093472782ab04b206040ba813f018a2bc204ac615098e20aa036c2d309662162018c04b00d9001e42a89c8800b0254002826704ca0004126823519a232342b28007031e32dc01885c7019e07ac5b8403184ca00140188cbd09ae001c2a28c6f008a143c26f809519a2063c65b834d04ce00042668c0d0ef21c3c38d832d07e245aa0c7c007020d00c6003826704ca0004002824d191a159404a8cd109ae08d427680310a1e2dc42e380cf020e32da067c35b237d001e1338265000200141268c8d012a334411a80cf0a0e063c65e83d5006232dc5b88cc9099a313438786e903ce09fc72580070c7e30320f3c5070555063e18f826704be033c4d3800504ca32bc04a8001031e013c04a8376831f0d248038b711992155c668818f19aa46ac0f3418f8726303466080bb00fe0e8c0c787350799033e1a4826704ca0004002824d191a159411a80cf0b8e013c5b891bf1dd232da0f3c617092224e2067c34904ca0014126809519a2135c133800104be08d43f68f370a1631bc26f84ed197a033c5b89007196e332426681e70ef230320f3c349191a263c666804500021594657870f0e2a1c6c3be8985065a163466083f10c2e291c66a40cf812a01741b8409584ca001404a8225196d0256102822b04ca0254187835910d10256132800504ce081426b825f049a303411a822b000213340f387110e6e1c543be870f0e36012418685eb08162dc46468caf197a332405d85650082025479b850b18de13ac75280cf230e46da067c10519922dc405d84cd03ce1c4439b89d907a210343fc40958bd6102c2ab83cd07a20e94247839f084e115c1f8832d09c61d6c2c386110c1a1252002c26704ca000411a80050c2a033c04a82d304390c3e2518b6c85a7131c2c68f4b1de9087604a80cf04ce099400080050c2a131c11a8c0b0b1a1e7438b830f01720d240f58b46812b099404a8ee9180d033678381f10fe6278a04ad0e304ca02547748b66812b033c04a826704ca00040028615098e093411a821d1dd232d405d80cd012216343cb879d0f321a743c280030a6a12bc2c2421d84ca09347748c80819f025413382650002001430a84c7049a08d425984b10aca300429a87810f121e1c38d869d0e2e1df41a08ef50b8e320426e80cf1912401c1ea8b6119060d5402084130659033e809839316c2322c643814b1e41025613382650002001430a84c7049a3ba406784b30aca14d46008c8519021e2403f8e3b004e1a7438b8095062a0ee464340cf84ca3ba41338001000a185426382350b1a1e743cc87170f0a14d428d8c091dea32ca066cc8103b631da05cc3591d910016027826504be03346518c05017231d403e851d16ca006c1338001049a31fc2b284c7019e39043a381ed000a31ac3d38ca506ca041a002ce4109ba097c13289c3049a31fc2778e59000a294c3c782d312920a047be90cb1956144c2af855d091a004c1b785730bfa0fba067c6971db632a2066c25f04ca301405c8c7516ca099c000807d098e033205cc25f04ca30145b282670002131c05c8ee919463c1c653807f019b18fc65440b984be099415780b91dd2328a05cc25f04ca30145b2801b04ce)))) (q (q (q (ReplayFast.packedGroup 6 0x134c7d7857b0259049626985df0a15048615381ff046d04363098b1881ff03fc2d140a583da019a040c36906de01c41ba801880cf015c42788a10cea0c2c38287090e0e1acc39286d70ee21e340868885024a18040338081014a224c0e9889b113e18bc7eb914b063e0d7c3488120821b02a4025833900ae228433a830b0e0a1d3c054889f021a0bfc41e81a91d5e125c2ac912d2395043644f8057021a44b444d81e10a72228a0f0c6790aa644b47eb855911360c7c08283f50b56450c0be412580ae228433a830b0e121dc438286b3110a0204052889b113e18bc8a586f3114503fe3cf80a18cf6028206ec2bb06e1032e239867d072a19f423982f1094a05dc0ba823d094213547c5839b001a177c07f80dd01960b9c0f040ff824a16947d880fe847b08f423982e109aa3e1c33e82f10c5624c425084a51c3613bc728817905563ba41c682d104f10e561b784a0847b135417884730cfa18cc3158f2d126212942778e1b0d81086e5088395000208f410d4395847e2b9a178cf8704190b86239867d1eba0b8417885fb0c550b862398632824b0494170438f824a2b7a1c4c12508210d0e0928342825b049409641e9824a07a2099c12502650dc609287d686d70494436435b824a1c2a1a6c12510890d0609287c08677049424e4333824a1a02194c1250b1d0c46092865c861f04942074307824a197a0aac12502a90bbe09283fe85db049424f42eb824a0e9a173c12506750b7e092832885a704941f942d1824a0bb2037c12500dd08560928214859f049451842c1824a0b020aec12502b90b36092880c8593049418342bd824a2a5215cc12513dd0a8e09285a08137049404d429f824a17a214ec12512d50a1e092866083df04940f74283824a18da13dc1250c6909de092861a84e704942ba4267824a15ca132c1250acd097e092854e84b7049426d4259824a1232126c1250911091e09282de846f049412d4217824a085a0c8c125032105f6092817c82cf04940b34233824a27d2116c1251409089e86082c8843f411c4d2421d84ba38da102c8291fd2421449942018f262984236816c83cf049411941978c9e196a0c2c54907a6140c27e89d7044d03ee07d82a282d7049406c824f06021fac2f3818500b6127412d819702d60a1c512418583f603b20b5c1250bce093c12d81970bf6049412780d906020e3c0cb816b0309072e2ca859d098501b6123861500d9064e11b8e8e823709ec0028276810f3f5c0f8820080e3151c7eb85808007021c6518c050006401c5b240039952049402e81e7089e324472c80871946000c65283650eee0f5408b84f30e5e17ac038875e800702ec0f38c5b195e000c648805d089e3d5c0128087194613540c98c750236234c653411b89de046c7924193808202ec65781e718b6000c6488f57046a017422780250a3a3be46948193055e07b40e58c7e8237049427781f70f1e255c14082850bfe046c2468eb48007017465781e718b600940438ca309aa132c36586d10dd21a7465480bb02123b6c0018ca718ea113c64884ef03ee3c943c789570ac209fc14282af043e31fa043cca9040a2d940438357045632b2043ccaf040a2d940438f8103da01343f18c75180a084e26482bc810f08145b290e318d6021c65284e7008a087462d822d0e1e1c6c19683f1195226146538213040a08ac5b24213995a2ca46558f291f0a084c11a856f1f5241647d78a470892267a116c02d062632ba043c20516ca021c116421d840a2d941a481ea840b0874102424380ba059210ec19b0042017465784c919520d6418987130f0a08742ab855d0abe113c648805b1d1231d202dc1250fc607dc008828100b5028609280a0843b32bc654835900420c4c3878e41033601740438caf089e082c0f681f718ea1d1c60242138336046c7c2411789aa13b41b2850c810f32a40f38c5b00962d9402b8c05230e073463582131946045c0258b6503ce316c0e68c6b00ae0dbc1b2853b195a44640434213995e316c2658b650c7e01f450f8c74822f045c02b804b09aa2cd4774844e822f32bc65184c9022e012c5b28ec90e321a7c02b8c051db631d450f8c6b039a081662d81e7819e324208bcca306b2012c5b240cb824a193c32885f70bea187c26984c30bbe02842a284ed08521ff420481172342032c083827281bb04943a8868313be17e4570838901ba16748d783b4835f151c1c889788157009426580aa823b3ed408e419392b2084c418417387ee25a20a1c5430a92090c0d64129809a040e0258f3281df00140d340cf800a03e203cc6e51e6e033a015c02b0aca03241698ef501de183c305870f0e2a050c374877d0d2a21e48028103057216bc37c86fb0dee1bc40b9877b050601e428b8128831709fc155418387e21b6a097cbcd07262f1208fc51b00fe3b647d083aa818b0abc7834005800a041c06284d709da001428782a1025e015c4f683991e0e38a4076838d08ba459a002c00521c603141b2811f073208d41328267049a097c1a482050316079c09785070aae13b426b82ab04fe26ac0c988b91e4a27840c183a106620ea40d788ab179637a46f18df101762af20d7c683118a3c1a0c9c11f03261abc08c83110fba2e7a0c9cd751796378c2a08df0831703141b28267025e097c276820509ae438c002824d134e08d41cf83990316) (ReplayFast.packedGroup 6 0x896269805d02ca177c79b820f839a31a20a0c00118b2324c10d820f13121c4c3c2863b0c2610ac60140979926000462c84cf02c6086c1128c7305763c1c64b8ef500fe146c38983610f0a050429a8609012d08966498c590002133c0b1851d044a41f429a4225846a18242f8868702820abc17c421d80ea000210bc4ed156108460138021005a2d22105c3b716f1038e02b850309aa038a101c5ef219107a6397807081673924059842283c7386c13d406b877201aa0edc67108321f620dfd0e302c9069e27381be8327064c5aa835116a5064e1ae8355189d062612589a88227044c2028187139d05ee260818882e31b3c259868c827710bc09d412785de0b3c0f788f907f21132075c2fd06b609ca050c0a10b45038600584d509d1034669881a71c01030e12882ad04a203442b885970baa19e4070828501da3c04054852d040617ec8b480c281c308bc07080150681037e2f082ac81a315c412b8faf0b2e034430f8571042e174c12c85e11e020594025820a81a315c412b897c8123102c2a5402b83f64572004c009005501ee00487da80d30dac155404989a609942614009934601ec06f804901d62a4406881710012295c7118571006a09742dc80690bba0b34093400982e2268c54880df009201ec0048edd00d10026548807b01be01240758009134626c454280910e3a1c5477a417180122a4426480eb01be01244d1802700f60c4c386870f15121d040b88a57012205ea0b8c9a300122a44264870d1512034403d80df009203ac71185710b721774166825d024f177482c826b04b61642068c07b01be01240688a570ae209747d740d193462a44075807b01be012400484c9090a049c06380d1150a15bc0de8a890e1a38ec034860904e1049e4d18a9101d601ec06f8049042228f400484c9024e283c0c983050d9601a43a0817102f726c454241718902120c8d3412780f6037c76e804881d72a440048a9b01be01244d1807b090211fc77a87150ec2118c0ed814108a228f206fc9a30012009c240847f1522037c54d82e71de1037e03d84d301d62a144d18009152213242b7848509020a6c54481bd148e037c1f18385217a0f2426181e909da101a075c9a300120f6438e87151dea2a42004caa700120d244d180eb00f621bc1c9804915362a440a381710a22155c093417180f617845494127890211fc231807b09b21d743b087410f0e0f642558a850c1240e2075ca91154e00241a489a3020e01a65448069141d023612d850e80d312148368e430f021cc434f864102e218e426588df0d4e3a3202fc26d034d00260f189a3154e012404680091536051c03d84d9090a1204241847f00be0c6c034882f108220fc1c18337126901a62428483105a01a4419405f890a120423f8821104e42ec41240098092008c03d848507262a24548807f065e1cc434f86d3024e041c8118a0f12e23d5c5198e6b01d6017c0044127890a11fc0938915072601ec26c897506620eb44f2856f2179049e240848308d2229c0348922811b023403d84d9090a1204241847f024e0e4c23884750636247c49e83cb02f60f9440e408d811a08d40a089a30092008c03d816904da0ba450789a315220e6c7ab8f070da240bc52f408d8282087453a823d153601ec80a8971044a1d7438d808d14ee177c1ea423d80f6049c1c9847108f20d8c4618475090a1204241847f123e279449e421d874a401c4b841e3934601ec0f18aa706ca21ba0f1ca77154e01ec01b8481200e25c404687210e3e1c743b0872b065e2a4454483931536076c51e826f044a05040f1821d150a266452b4225890211fc23141db890211fc0a5861908c902462b480d107bd02362428483168501ee4d18a7f1522076c54d8613054e2a9c0468049044a283c24284811d9e18cc48d807b126502361128a0f0c260a9c55386ad05e22a24309847f109a1d843c38f0b14be024429487630f3a051c01184c70f5a02342598a571db2420c51e422586be2a143a587650ec21d8c36987870f3a3d5c5558f0b021a08d451e8a5f0f36295a0edca7f15220d7c542823d14ea076c5078225154e0b4402480db05c22a2421883e914ae0fdc11f8a771f0a0d2417f42e1898e0a6a112c393069e2a220edca7f152208f453a81db05a2089455342d186be2a1411e8a75098e1204241847f061a39d4170870f0e2a10f4218871b0dd21df449188a7125a295c1fb806904821a548028a77063e23fa0edca7f15220d7c542823d14ea131c242804901b60dc451e86151c762a2421883e914ae0fdc11d81db019a297a11ec395154e08f450783a7147a01b454981a1009108f61ca8aa7004e131c18b87190da60b44544835f150a3d5c11f823c874f2a4c88b81a112e20e9608c8048872b0e4c544834f141e03bc549437181b6435a1a7c48520da1cc4369869f06be2a1401287731eae28cc1a7804886bf0d7c553837115121d141c98a9a86e3121483683d70e590d7e013841a863f18e418f910a869f08d40a081e2863f1214241912485e301fc24284810fea0bc2185c26706523c8c1fc843f02f90bfe1a781eb12e10b4616889a285e3120423f8b0a85cf1c540a3873a85c3268c54482d1954e133414d42a7890211fc71989d485370cbc39390e4847b10c452b41e1899e10820e9c027062504ae327812b053504b68bd9047134a)) (q (ReplayFast.packedGroup 6 0xb7c27e8049048e17dc26980a10fca098c7d3847300d214ba10fc5df043e0a041cf425d8a4a157c12c829304b90a8e1068e4704b1030e06185e2853f3e9c123420f8be22e4a099c165026604c41cf413382ca04cc2af855d0bbe083c16980ff050104ce0b285df208204cc1cf420f82ca083c09940a38022028a04dc4ed00ae03b404d838c853b12fc26084bb053a411a140c629025901a60be829f00d20a020a4c16902910a6e043820c83870bbc224909c8093157c024401584e6424400a8cf107190586121816480a3070c028816083531bf40d442998aba28740f3413389a6207c099828a852b252403840319e3e0592017c02f00620d0c3d8428b8bbe12dc09242839156018211dc56504761854184410b883e042c03a4279a1c63ba400c8a9f1c6909c67c987031eed09be155806084731b9411c426d849e0364180834c807b116c01e426b802a1d2212ec4c1153a0b3212dc5490eb1095e2a38664832f19140cb42438a0e07aa0dfc0cf037d004e0098334847b032c8c04233806621d2117c221053108961a48856812f0bf41498096843b40243978018842f39dc6784215899e132c70942118a46149c11b419589fa0652024c55d009100b6108802d004a3122108c4f71a3907c61088ff316fa006c60b40178cb2005c0f88e4881d708d40758642841f00645d78557177a2ed41078b930a3a13845a6420f8e461d545d98bb1129a2d320f8c08f02cd06a67f6821c82df003c0f74161929230841d94159870a241a02ec1a900b9054e27683f706d2407c19f801307d612ec2bb9047127e09ea09ec5eb00a904c62ef836f06fa12dc065842c825313b409e41019dea2d3a069c177030e38841c7409b8a66459a035c8470eee2d2a033c42d1fba01861218bb900c2401c6de406184862ee4025820d037e34140168dd71b9e155c61d8061008635c2030c55d0abe155c682802d09920c34030877907b6176c38985150a3608d43c28dcb09563c1c30487e7054604c415d899c80c3090c5dc8e7d06920d2c6e284ed0b92143c1608ada80ab13541ee400d80aa13bc03081c9052a034c09e80671c6a3ba4006812904b1019e27780d3027a102c02a806103920a4408a8e5900ae026c033810100e2054c1be82790bde1f14430885b00d621720a9c4ef00aa01840e4829504b2157c06982911cb23df42a4809b00ce391c169887e81a713bc02a806103920a5402b8e5910f6059412c80ff06da034c094c0710145018672c81b5045613bc09e805500c2135c71a8ee91e6e3df40068fd703fe028c13d406189de04f404d806700aa396409485df02a63f5c0e4829104f2219c42e8061230e1f12030c061077e2ed20a9c0551ef904a6277809b00ce015472c81c907820a4443f409b80ce015472c84ef039204a413f8115052240c40b28e510136054c79b87ed0a22131478981f082a701547be81ff09de072408a8295025239640b2816f1ca240c404d88710b8e04f4148827f03da1f8c033815302c20564789409b80aa3df40ff84ef0392045414a81291cb205940b78e51027a40c4148827f03da1f8c033818702ee157c438820f0b8e140404d816190e2054c0b08140841f08cc21481f18692054c0a0416f89de134c2ef84271e6e1a0c2b58eb905bd05868808dc1137e298c76b8d691ac21bb46b7415989de01540e48291052a045413f8f7d03fe019c72c818702ee12ec3f685a70bca0d2404d814082a708447f98cfc8283050467e8d0319da2acc18a4141833e3e143658d8516ee36ea09ec36907f904761908b7881ff401c1c5406789de01540e482911efa08d472c81ff01fe019c07c821a81ff13bc10a80fe80cf019c11a80750252396408081650816047435b8475113d047611a8177030e0a0c01b839e8217054c0ac816680cf08d45218f7d03da019c3e5408d84f6023205cc285103502967f19096812f05f415f8272810f0294076405d9c2e386426386ea809b1bd41624045987235b46e88db900fa0582010ce89146e1d1a000cc99180600845b18001200e324a010c04518b2008464b8001192601740b2836f009a31cc0f881f7041d013664f804518b2132c0008c9309aa3b6c34f81cd0f1631a47448557166901160008ee91925008664f8001192600847748c58804302ec00d80011926132c2458e6b0aae0e8c08b8c948003327c0228b6306b2132476487190d3e1c3c38d80010aae0c340108c591c6a135c0df800b001a300c10b8edb192a31cc3f18087067a31a475281df01460fc40f3842680432d8c1868020808b00042ab82c28003300c0228b6306b200046398541193d00060228b63061a00040108c58800301145b180bb06b20c3426b844b02ca068c71a8c690032102c006803f042e0a2c64a808709ce1ce464b8f0703e22ff40f6813d0c0a09ec0b7850b0002096c266866301721c3c38d86d5065a3c0c085811c808b438c64f830d18b2011404b81b8808b327c2648027061a013463481410ef20f6c38784af0a3a1c6c63981eb06ea0db464e8c95008a0cac59483a10e02326a0a0c34906960d5c64a82b51939013664f804d1f021f8c5f181ed18e632741ab8212804308bc11e8c73044a066c6498021193e0c4c38c86d302823b7a11ec44b041d08be649835919310896649802100ba08942ab80190abe157464f84ef193201241ac851507b5) (ReplayFast.packedGroup 6 0x1442063c23505f60b9204bc2351ffe044417280d9012d02c65d883a3176501467eb805081530ae40ae847a808b0114000408d977a2ebc1078b4c80b740c408d404d81da04a4026815500a739441cf404d80a602d4787402f89aa1512014c4d50a1d007e07083d4802b00b400a801f005200bc71f85d904c200dc07d402f8052396427782610215007e00a802d005e00a480380ef003e08d4026853b00ae03b422581ed0eea4322026c39706ca03bc0248e5909de39442f390cb054201347eb8f51142a016c0ff830680b7004426a832706220e6c1e387c9046d007e0148e5116de016c0778049095a401c6968d9d1c222fb46f48e0f003e159430a85c10b8e0ab202dce51005201240778a4300ea19b44bf80b0805f005401680290092401c0778d5b036600bc02d8615011a00dc5f284ad11b9023607a8074805f00a4127808d0152176407790071ca2356401b910f06ca031c069802e818f023401b910f09fe00a40248135049e02a40779007036613541c980c7019603c440c8852819740341938136818f05d40ad818e815300a407790071ca206cc01b88131af605d488780cb031d0236014900701de06cc04682ab1ca200dc3368751064e03dc0b6813901aa1052046c02901de394480391291ab100a68038e5102c900560168ee9002900760008bb51ba2370c6b68c391b0e007402080c902490056016900701da07b400a8d4703ee01e47ff8d010b12374200ac0ed005a00545c1802918ce0ab42f58d2c805301e46988d2f18c200a460c808d1a1e047c6958393029102365c180c7049633d40648c191a5e13545c181ed07aa3494020812519d2112c0fd80a90abe0464696836f042e0232063c5eb023234b200ac02d01da031c0878079005200542e385eb0bce17646ac80d103f608dc07281cd17e21dcc0f08a1717d603745d140e582322e3a06ec33b01ca0b1c150827281a3356c0f68a6901ba073406840dd83da03aa00ac02d01da031c6ad810f00f207b400a8a6901a2073407540d19aba092476b8c24802b07b403c80c70152015c2af854907aa043c10a84d5005207e408b8b8f1aba355412487730d96048400a8d3f01a2046426f90371ab10056126824b0576005406e4121984a35746ad810f0366052408f83931aad045e1ea81cd17e22f7c3b986cb0daa062c0d340d1819215944da868481530f5426a82cb0a1608346ac84eb01520342063c13d09de07dc26a81ed018e3cdc59a811705b2135479b8079041a23c4090812d0ab23312096c12d0ab23842096c2490232383c6be8ed718a104862ac8bec818f07dc03c81ed00ae031c28385ef16da03ae0908bf0818f01e44c383d503ee07fc2af813d00f200a40f6812d16da31e465d8cc91816010476b8125018e03aa096c2ad042a00a411a819f21921b2c72081191c1e31443a38d7c82430924864410f96da31840e68c6c81a3461c19c815680b7194c068402f880e1562016cdb9005e00b46bb8211021e11040af402f805e013c6dc402f821e00bc2778630805f00bc2ae855f005a35dc087863100b636e2017c02d1aee043c28584b9088218c2016cdff005e377c096810f1a3a312401690251c821b2c7ad8144805f04845ea8161025a043c68e8c49204a39043658f57046a00ba090cc49021e347400f8161025a409472086cb039a3d5c6a9823500f213bc6dc8e010db21d9c06c82851bbe063409081c482c332d4096851d021e347403c8e010ee61b2c720832503ad04b6624812d028b01e4700412d855e043c0968cb5028a365c6dc824f1f9e0a140afc04f0c6105160878d1d047e0c8c6ef812d196a0094265819f0d9a1e147858dfd02be2014159814d004a132c11f819f0d9a1e1476b85650a3a1af43c681450a6214f471c41458996067c367877d0396156c2c3412d821e347412483251dad049603e868f0e8d043e0678db88013090400440e186ca045c070831d075d03fe1b181728163156406f80b110bd037e01b8ab5021d01e606f80ff009201a402b855f0aba0994092819500f205941b682d5073214a435480ed073e06f403088ab0806061c200407980f2049602b804900d221ea07fc04900d2058406fc069009206d2061cb8517f2309c5ab409183d60592022c045187205146d74079809203fa025c8491ccd012603c85e100d2012c09684fd0092130416a407980d2012c2f084d30fda0ab41558251047205dc72e867d0b3d012e06780910bc2134c02b80c3009601e2048c4d300d217840928a39025a024406f8251041a13f402482470a2a155c11a804f01da1e8410f8df11a260a5c5e5421f88ae15fc10f86f30b69087e10f88e8848f130414f859e843f173479c87908397132c152413197063e1431840a1800a0ab2048c5e109a6072c2778f3705560a3405085490bc2134c098809120723ae412c413180d21d4434182de8143178409882ab04a201a457a88ab0ea202820e5c13104a2178403481cb117a1d444d488aa839f13041c2881c8397178405081310bc201a40e5875109da0d9a098c5e100d23ebc2d1856f0ea20244154412d8bc228e40f581310a2201a402b85ef025a46ac7ee81ce82631784269850f09da16a2092c0df04d2098c2f08877014312dc45e8049078101a6098821f010e01a4092828b09d60a8a034c21f00d208ac0438775026501a62ef855d0abe))) (q (q (ReplayFast.packedGroup 6 0xddc19883290a0613f41369031002a155c1a480170f7e03c40038056802f064400b40759c7e040c0b240598a8e033c02c8267049a13042818507002601d407684f107620f541b683870076095c55780e70112089c4b040758a8e033c02c8507057a0ab202cc5030a0e06540ac838507aa0e62025c0690a0613f42f5805300962be403a842700b20fe408d91a10bfa096203acaf9009601a4029841d1e52046c02cc04b0aba01d402c80ec80eb01a41b78683083a3eb413383e7032a0ac445c8a4a80b315742f582ab15f2092c025836f0a0613f4213852f07f2045412c85fd03fa02a41cf404b8bd60ab42ae85eb0556014c002822b06de00ec1b48069014a1a0c02c824b0096140c27e80ed0d0608f47d681df05ee201c14688c480b3001408d82bd051206541c4839880a701a400a85571ca208ac00683490a0e13f4281836900b2068457c82ab046a0984127827f0abe157404780a5000f123c0f88871000e014c05d8abb07a21cd439f87370dd21b4c3c18837033e34847438d2280a721c40298f85033e30bc3dd8c4a80a7307c60b8c15183a304430a85651071001e0f8887100062864029807516fa001c5c540759f0a067c45f825480b3003402c8075083a020403b408f81b60c2c0934077812e005203ac50715e1016600680810456394400c84fd0a0e0d2403480590d061074193908700ea071c0e482350a9209fc194903110e207c41cc86c904ba050202cc22b1ca20064006836909fa141c02b855f084e0c9c0e381c90a9207f418740538182014c30a8b890d4a2f6a029cbdd060a2e2a006c00d15f2093c2f582ab085210b42d8811509de107c02981551f19014e0068af9049e17ac2d884ef04c2107c1558429022a10b4823822b1ca20c9c3f1805b000608047918fe31e1e01641cf80b702cd003603b85010bca175c1158e51003213bc034805307320b348be808f03c619a4126841f2062003403a82f704e9023e0d6854902860a4462a8a43038d0036006815480ef08ac7288019085a01dc7d6807480ef08d4277850f09ae45ec22080ed03da016c5a68b93177a3b5c5bc40599ca2151c115818101ae0ecc4e784ed011e02fc03b8019043a0a5402c8e290b860f841178f71027d01de05f8181139e023c2a383b30456394407482610bd6411c810842907f611541cf8333047a016c00180a703b601da05fcaf90302151c1d984ed02fe05d41158e510032087471485c302560962043c0870ee902de04389e68063021c01840ad810e0b6a04bc0870779024e04380fc80e7021c3544065810e0f0a02dc0870bdd015e0438198807f021c3ea402d8a6603b2010c07905c62efa001c00300422dec03c805b01f1000e0108b7b006a01e4016800307322f3c5e08bd11cea1c3c3a0802116f606fc26b81a5001600fc4b98b4f01da07b41098b950b521c045fe813b179100fe2768369203e0d140c18bc8805b00847748b7a804300b45e08bad00922f440108b9f047e06e2010c02d17822f3c5d6804917a21a440018b4f09a200fc38787190e26390434f878502d62e540ec80b7004100fe0168bc102022f3a016cbcf00f22f445a78bc70996009401680030ee609243688109007e04ba016cbc7175a00b41278056805b15fc5a78b9f005a08fc1c98f57179a019436740579ca22f2c5d6803700ae217c71b881680af394433685590f8e037a020ceb303a500fe0e08b4e8037345c00d803f1a26401c5bd84d513020464001401b86ca010468a8d0f200e2dec60a85930726006c686895d1cd50106687803f1a26401c5bd84910b26010422b857f0c2618cc3f8837b1271010603c8d18807f30540348d191ca20dbc8038b7b1a2e00fc1c985931a2a05a40ce86330c261f0c02b911d19f500fe0348d191a2e131c728800309aa0dbc8038b7b0036343401f807f0a363444020850f005e0f5426f91c7170101062f58cfa807f345c686851b182a00fc83683a101fe0dfc687403f807e3054686807f1a2e006c39887291c861cac37186890f021a2c0648cef1e520fc41fb8d0b06de1354034910f1a32002c263804119ba3a941a98d0e8083345c60a87e3166a339c02b8020807f00fc0208cdd0f56342a032c77d021901162188398805b2f445e78b9f169e2f1411f873c803b00743418fad04560e6411e87df06f222944028271113900761b98092802b03b400e8015005a19ec02284fd00f2140c4988457047a02b2016c0450a0e015c01683691fae228c3e588a50eea02fc449402d80ca157c768804500f20d24016804f018e16f2016c045005a01e4283834903da015c0b282ad00e61dd411a81f7026101ce2ab80730dfa08d486480971f0a34ba04bc5411f0a33a2039c5571c262fc42a08d7e80cb0e7c22b80ac808b01940228015861a0052032c05700e6005418680dd00f2152402b8d470abe025c06c806501a503760278015061a0ab406cc235003a0362069c0d30059011603c8057048619fc07681ed0a920a640f38e1b008a00640fb80970405011602b80450542088c17985ef178d011633f8549008a08d406cc02d00ae17bc069c1b91705011602b828704460bcc5e384ad00c90076067827909ae07b477480cf21120eec22580d3069201140df80cf01a60da426b8ee90776112c84490e30c960072069c0cf21c6015c2f78bb481a311a41cd40cb80e2) (ReplayFast.packedGroup 6 0x9c02d805122d600241c980a1055a2f640dd8b84802f00448bd8017005210a200bc683002200340f5904722f642ec2a3823d073e016c214800901060aac05082ad002e170c01d818902fa095c48580b880571a0c00890bb0a8e07bc007910f234207ac0a980cb0b620062014c54700aa0f5401e8062804f1ffc1ea8040802300dc01381eb002200d400a868304de00ac32784eb0b86097c014891c80571a0c72e8177235611a4008803504de009c0f5904722f6005411e82590056181c48e802f121900de0088429006e00448bd84eb0b8600f4014808b1ea100de008842903d6005401b81150556016c000403d8b860f2415580e2806f1574008917b0d060964015840903860e64068803382de443a015c3d501463c32013c011006a3eb411e8027120607ac82886f30e0a160c36b805b014e0744004802b0005009e7d6823d007900460138011001600cc34185d7221e0e6416686c8804f00cc01380371f5a08f41ce40378bd6175c280800d00d207ac11e868304fa046c0838399073e00641668469101608b41a389cc804f00cc2f5800d00d200dc07c8026806f3eb411e834705e9009e0f5801502c6081c0134033806e002c02d8032806f00fc0f58035002a00dc4b4910f123900ce0f5803516ae00fc8d584690d0600dc2ae8079044a0bac019910e806b102c01a916b008a010c1ea874c8087102c01a916b235611a48d08042808b46ac0f58399008210c4021c28f05560242020ce6f0452202201ac035081600fe7d6823d006e00f605388fd104600fc4798105017a0c0a01ac035002a0d441ae840b235611a40f58683006e25a450581930aba01e488782eb008e2f8201bc6831cba05dc8d5846907da16fc78690f90016004488786c8806b1a0c2058e5d02ee07ac8b5917b14d600a45058a990d9100ae0d581888047155c5fc8b5717ce2e1428d81f2803f0c0c38287090dae1afc0e8811902a1005e8bd904700920ab4155811b04420a2412c84690c0d00265da800180122ebc01b8021007a2efc1048001004e2ef40cd8b4d002e047415d8f07007a2d3400f8009175e00845df8209177a131c26a8bb3006a260200fc19b00422efc1048bbd0416005a000cb4d177a008c5bc8b9300422eec00f8001028e00ac055401f80462de40048baf177a132c5c9851d004e0b5c0108bbb1ca200f40308bbf092208247858f750f021e2411a823f1c821d8c55a801f1dfe11845db8bb11d5a158c3d38fc50df1008e0048baf1726009c26e802314820002015c20900a5008e0108bbb00561e2434e8b4d028e008c815402b804e00245d7802b00be2efa015cbbd00423c2c5dd40278006009c0158000806f3ba45bc402b80422eec5a6814b00122ebc5de86191ca200f40308bbf0922119c3b287610ec61b4c3c3879d155602543568b78804f000c01080e9169a05a416e4021807a009c0048baf006e00ac010823517ca0472010c02b16f22d340048baf00422ef201ace3b06ca02c2013cb4d004e00ae0048ee9175d009e0048baf177a2de410580218e7a0e4c5d94009977a00240138bbe801300245a680350041009e0048edd00430c340208b4d004213245bc80530412275432681b90e262e7412287850006395415d8f07176500860218bb30a3600245a6803d1dea2efc38987851db2000c7bd80431766146c1868009004200f45df8b4d1dea1c4c3c28ed9176e01fc3878e43070210d483687190d3e009c22b80e916f200ac46f8a330162027c3514043861a2d3402080271dea1c64369803d177e010c5bc8f571eb6047428c80028087002401e8bbf169a00d677a87150efa00d45ce823b1ef6000a010c30d02662efc5a68ef5008a1c545ce877d0476000c5a68ef50e261e1438c86d30e1e0c3400484c91ef62de4015804d00863d5c5d8802117662e34273851b0632437a026c041169a2de40218f57004208fc28c8b9c80130c34029804d00022ebc02b8003169a01040ea8009173a094c2e281a280af00045d7806d169901365bc803d177e2ebc3488000805701045d78b79008606e40108235048a092403c80030002047415d8165009a0be47a4802b06d20a72020c05300ae2e4c5d78b4d20fe01f428e802709923bd42708687011a1db43878713024639043c28099029a1d1c04286b9013a14f43338f691d7a01ec351856503ea13941e2804080af2d345c9851d175e39d4270870f0aae390451d874680872ebc5a680430aae287c5c98a3b0e8e26443704043969a2ebc021844b1725014e01e8bbe8087009c0214051800e06ba01ec049026500262638008806700cc399401789963d5c0b88f74802738a402840078026001c2af80588027004c00b91ab0a06141c2a3803d1156172c4b68267039e065201ec01300c1005e2a385070026140c0b2836d12f2157c00e807305061ffc0bd81b68027012c04040078abe151c0298507002601d42a3903100a601e428184fd0a0e004c4d3810302ca09b400383d5006e399c4bc80cd056e05e405780db04d6129c01e88ab07c20e4c02e40078a8e140c27e80530026040c0b2826d00f2269c818850706920ddc1988329002e0aac156823501e609fc03c80150aae001c74b40178a8e014c009810302ca140c27e80ed0762005c0bf80d50a6e11dc12d40178a8e014c009810302ca141c1568235055609fc07680b500f2)) (q (ReplayFast.packedGroup 4 0x2e05d801e801300047d68007802a001c04b40058002001c5fe855d000213f4281800701da1dac2e1811507120bb2000c00d00020aac02d800b009e00140008009001e10b4008c27f046a155c0118b57170a2fe4008802509ea08847838b988023155c0118b57170a2fe45d38f57004a079427a86cb09662e6437480c50431003e00080091fb9002e005800d80020024033400b855a0006000800900ca0052000c67f0a8e13ec2808001046e17f400680330b52000400685eb0bb213ec2a3800b02260e42005c4fb0a02151c11b85fd059217ac4f68079072619fc0048397221e002c037875f00b61fdc1028232801b16a42a3867f07320e148be8267000227b478385eb0462026a000c2430a0213ec2a3800d03c609ec1a385fd00020e6400c838500e2004c4e681290a11000633f84fb0a02151c006827b0bfa00cc000400d8cfe01e42808adb029e0e1402840018cfe443c007810709f614042a3827b0bfa0d1c2eb800d03c601e412180150012109403181290002142403583851399000613b80390436081c00040098d0600442a3800909f602cc1c2917d0fce099c78385bf03d200b2004c0170056005c0f586830022411c03c90bb0a8e016c1758f23234207bc00482ab01421ac440a81b103da07dc8a580c2802f07ac00880172356) (ReplayFast.packedGroup 3 0x5360004001804b06de0e7c1ba8015010e0082001c007000600740b24003800213f42818009000e08f400182f7032e0bec25381750d06141c1558a5b000213f4281800e8007001c11e81bf00f2000428380090352000c018827c800700042838007235611a434182ab009e000c1cc800506ed000e0278009000e08f400084a702ea1a0c076818502da000c28382ab235601e40d4800d100a115c0df801506ca006c8998093039a002a006c2350002141c0df801506920184137804f01da00440c2800d0dde31146898df107261cf46f34007800e0002007c0ed08960772006c0090159))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27453 : (runProg 6 (evenMask 217) (s27453,get4 s27453 0) p27453).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h38 h42 h70 h76 h84 h86 h88 h96 h104 h106 h116 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4285 u22 22) u42 42) u86 86) u106 106)
  have u81 := (R (R (R (R Z4286 u22 22) u42 42) u86 86) u106 106)
  have u33 := (R (R (R (R Z4287 u22 22) u42 42) u86 86) u106 106)
  have u97 := (R (R (R (R Z4288 u22 22) u42 42) u86 86) u106 106)
  have u12 := (R (R (R (R (R Z4945 u22 22) u42 42) u76 76) u86 86) u106 106)
  have u20 := (R (R (R (R (R Z5201 u22 22) u42 42) u84 84) u86 86) u106 106)
  have u32 := (R (R (R (R (R Z5366 u22 22) u42 42) u86 86) u96 96) u106 106)
  have u102 := (R (R (R (R (R Z5383 u22 22) u38 38) u42 42) u86 86) u106 106)
  have u16 := (R u32 (R u15 (R u12 Z764 12) 15) 32)
  have u28 := (R u32 (R u20 (R u12 Z1411 12) 20) 32)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s27453 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5078 u22 22) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1171,Z6194,Z1171,Z1171⟩,⟨Z2236,(R Z6888 u70 70),Z2236,Z2236⟩,⟨(R u127 Z3164 127),(R Z7753 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z5362 u22 22) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1355,(R Z6424 u104 104),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7097,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3296 127)⟩,⟨⟨Z512,(R (R Z5770 u42 42) u106 106),Z512,Z512⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6608,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 Z2684 116),(R (R Z7231 u28 28) u104 104),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3614⟩,⟨⟨(R u79 Z748 79),Z6027,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1896 u33 33) u38 38),Z6756,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨Z2972,Z7479,Z2972,Z2972⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5149,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1262,(R Z6226 u118 118),Z1262,Z1262⟩,⟨Z2276,(R Z6919 u70 70),Z2276,Z2276⟩,Z3213⟩,⟨⟨(R u15 Z317 15),(R (R (R (R Z5400 u22 22) u42 42) u86 86) u106 106),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1424,(R Z6474 u28 28),Z1424,Z1424⟩,⟨(R Z2501 u104 104),(R Z7117 u28 28),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3392⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z5832,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1770,(R Z6652 u104 104),Z1770,Z1770⟩,⟨(R u113 Z2738 113),(R Z7255 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3647⟩,⟨⟨(R (R (R Z911 u81 81) u84 84) u86 86),(R Z6068 u70 70),(R (R (R Z911 u81 81) u84 84) u86 86),(R (R (R Z911 u81 81) u84 84) u86 86)⟩,⟨Z1977,Z6808,Z1977,Z1977⟩,⟨Z3013,Z7623,Z3013,Z3013⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5183,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1298,Z6258,Z1298,Z1298⟩,⟨Z2328,(R Z6983 u70 70),Z2328,Z2328⟩,(R u63 Z3244 63)⟩,⟨⟨(R u88 Z385 88),Z5520,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1481,Z6540,Z1481,Z1481⟩,⟨(R u113 Z2534 113),(R Z7150 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3462⟩,⟨⟨Z671,Z5858,Z671,Z671⟩,⟨(R Z1813 u97 97),Z6700,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u63 Z2826 63),Z7331,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3697⟩,⟨⟨Z961,(R Z6124 u28 28),Z961,Z961⟩,⟨Z2047,Z6829,Z2047,Z2047⟩,⟨(R u127 Z3062 127),(R Z7651 u28 28),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4761 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R (R Z5334 u22 22) u86 86),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1326,Z6311,Z1326,Z1326⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z7046 u104 104),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z5634 u42 42) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1510,Z6571,Z1510,Z1510⟩,⟨(R u49 Z2607 49),Z7182,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3524⟩,⟨⟨(R Z718 u70 70),Z5988,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R Z1843 u52 52),Z6735,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2912,(R Z7411 u28 28),Z2912,Z2912⟩,Z3746⟩,⟨⟨Z1069,Z6152,Z1069,Z1069⟩,⟨Z2121,Z6850,Z2121,Z2121⟩,⟨(R u116 Z3112 116),Z7691,(R u116 Z3112 116),(R u116 Z3112 116)⟩,Z4877⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5083 u22 22) u86 86),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z6200,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2241,(R Z6893 u70 70),Z2241,Z2241⟩,⟨Z3177,(R Z7777 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5377 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1371,Z6436,Z1371,Z1371⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7102,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3320⟩,⟨⟨(R u15 Z530 15),Z5777,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32),Z6616,(R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32),(R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32)⟩,⟨(R u116 Z2694 116),(R Z7237 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3618⟩,⟨⟨(R u79 Z752 79),(R Z6034 u70 70),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1905 102),(R Z6762 u118 118),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2988 u42 42),(R Z7573 u28 28),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5154,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1273,Z6232,Z1273,Z1273⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6931 u70 70),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3222⟩,⟨⟨(R u79 Z334 79),(R (R Z5404 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z6492 u28 28),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2509 49),(R Z7121 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3405⟩,⟨⟨(R u15 Z631 15),(R (R Z5841 u42 42) u106 106),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1787 u33 33),(R Z6667 u118 118),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2745 113),Z7264,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3663⟩,⟨⟨(R (R Z915 u81 81) u86 86),(R Z6082 u70 70),(R (R Z915 u81 81) u86 86),(R (R Z915 u81 81) u86 86)⟩,⟨Z2015,(R Z6816 u118 118),Z2015,Z2015⟩,⟨(R Z3017 u106 106),(R Z7633 u28 28),(R Z3017 u106 106),(R Z3017 u106 106)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5314 u22 22) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1308,Z6270,Z1308,Z1308⟩,⟨Z2338,(R (R Z6994 u70 70) u104 104),Z2338,Z2338⟩,(R u127 Z3250 127)⟩,⟨⟨(R u1 Z414 1),Z5547,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1492,Z6548,Z1492,Z1492⟩,⟨(R u49 Z2547 49),(R (R Z7156 u104 104) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3467⟩,⟨⟨Z690,Z5869,Z690,Z690⟩,⟨Z1818,(R Z6714 u70 70),Z1818,Z1818⟩,⟨(R u127 Z2841 127),(R Z7338 u28 28),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3704⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z6130,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z2051 u38 38),Z6833,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R (R Z3093 u28 28) u52 52),(R Z7659 u28 28),(R (R Z3093 u28 28) u52 52),(R (R Z3093 u28 28) u52 52)⟩,(R (R Z4791 u22 22) u86 86)⟩⟩,⟨⟨⟨Z174,(R (R Z5339 u22 22) u86 86),Z174,Z174⟩,⟨Z1330,Z6330,Z1330,Z1330⟩,⟨(R u102 Z2376 102),(R Z7056 u28 28),(R u102 Z2376 102),(R u102 Z2376 102)⟩,(R u63 Z3267 63)⟩,⟨⟨Z459,(R (R Z5691 u42 42) u106 106),Z459,Z459⟩,⟨Z1532,(R Z6576 u104 104),Z1532,Z1532⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z7195 u104 104),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3553⟩,⟨⟨(R Z722 u70 70),Z5995,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u116 Z1852 116),Z6739,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u49 Z2932 49),(R Z7424 u28 28),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3758⟩,⟨⟨(R (R Z1074 u81 81) u86 86),Z6167,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R Z2131 u97 97) u106 106),Z6862,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨Z3116,(R Z7713 u104 104),Z3116,Z3116⟩,(R (R Z4883 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5088,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1236,(R Z6208 u104 104),Z1236,Z1236⟩,⟨(R u12 Z2251 12),(R Z6904 u70 70),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3190,(R Z7826 u104 104),Z3190,Z3190⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5381 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1381,(R Z6454 u28 28),Z1381,Z1381⟩,⟨Z2465,(R Z7107 u28 28),Z2465,Z2465⟩,Z3326⟩,⟨⟨(R u79 Z555 79),(R (R Z5817 u42 42) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1734 u33 33) u38 38) u42 42),(R Z6632 u104 104),(R (R (R Z1734 u33 33) u38 38) u42 42),(R (R (R Z1734 u33 33) u38 38) u42 42)⟩,⟨(R u116 (R Z2698 u84 84) 116),Z7242,(R u116 (R Z2698 u84 84) 116),(R u116 (R Z2698 u84 84) 116)⟩,Z3633⟩,⟨⟨(R u79 Z757 79),(R Z6050 u70 70),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1923 u97 97),Z6778,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2992,(R Z7581 u104 104),Z2992,Z2992⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5169,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1286 u81 81),Z6244,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2300,(R Z6970 u70 70),Z2300,Z2300⟩,(R Z3227 u118 118)⟩,⟨⟨(R u79 Z343 79),(R (R Z5412 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1452,(R Z6507 u104 104),Z1452,Z1452⟩,⟨(R u49 Z2515 49),Z7127,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3420⟩,⟨⟨(R u79 Z647 79),(R (R Z5845 u42 42) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1796,Z6674,Z1796,Z1796⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7277 u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3670⟩,⟨⟨(R u20 Z924 20),(R Z6098 u70 70),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z2027 u104 104),(R Z6820 u28 28),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3037 63),(R Z7637 u28 28),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5321 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1318,Z6280,Z1318,Z1318⟩,⟨Z2344,(R (R Z7017 u70 70) u104 104),Z2344,Z2344⟩,(R u127 Z3254 127)⟩,⟨⟨(R u1 Z426 1),Z5563,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1496,Z6555,Z1496,Z1496⟩,⟨(R u49 Z2551 49),(R Z7165 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3495⟩,⟨⟨(R Z697 u16 16),Z5960,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1823,(R Z6721 u70 70),Z1823,Z1823⟩,⟨(R u127 Z2850 127),Z7348,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3722⟩,⟨⟨(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),Z6136,(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52)⟩,⟨(R Z2056 u38 38),Z6838,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R (R Z3097 u28 28) u52 52),(R (R (R Z7671 u28 28) u104 104) u118 118),(R (R Z3097 u28 28) u52 52),(R (R Z3097 u28 28) u52 52)⟩,Z4848⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R (R Z5345 u22 22) u42 42) u86 86) u106 106),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1334,(R Z6404 u28 28),Z1334,Z1334⟩,⟨(R u102 Z2383 102),Z7067,(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z491,Z5704,Z491,Z491⟩,⟨(R (R Z1547 u86 86) u96 96),Z6583,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2632 113),Z7217,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3575⟩,⟨⟨(R u15 Z739 15),(R Z6003 u104 104),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1859,(R Z6746 u118 118),Z1859,Z1859⟩,⟨(R u113 Z2947 113),(R Z7429 u28 28),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3762⟩,⟨⟨Z1142,Z6174,Z1142,Z1142⟩,⟨Z2189,(R Z6868 u104 104),Z2189,Z2189⟩,⟨(R u63 Z3128 63),(R Z7725 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4888 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5114,Z35,Z35⟩,⟨(R Z1257 u17 17),Z6215,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R u12 Z2262 12),(R (R Z6910 u70 70) u104 104),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3197,Z7845,Z3197,Z3197⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5396 u22 22) u86 86),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1389,(R Z6464 u28 28),Z1389,Z1389⟩,⟨(R Z2479 u16 16),(R (R Z7111 u28 28) u104 104),(R Z2479 u16 16),(R Z2479 u16 16)⟩,Z3375⟩,⟨⟨(R u12 Z580 12),(R (R Z5821 u42 42) u106 106),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u102 Z1750 102),(R Z6639 u104 104),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2705 49),Z7247,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3641⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z6058 u70 70),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R (R (R u102 (R Z1973 u70 70) 102) u104 104) u118 118),Z6788,(R (R (R u102 (R Z1973 u70 70) 102) u104 104) u118 118),(R (R (R u102 (R Z1973 u70 70) 102) u104 104) u118 118)⟩,⟨Z3004,Z7596,Z3004,Z3004⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5175 u42 42) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1294,Z6252,Z1294,Z1294⟩,⟨Z2318,(R (R (R Z6975 u28 28) u70 70) u104 104),Z2318,Z2318⟩,(R u63 Z3235 63)⟩,⟨⟨Z354,(R (R Z5424 u42 42) u106 106),Z354,Z354⟩,⟨(R Z1471 u31 31),Z6532,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2526 113),Z7136,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3451⟩,⟨⟨(R u79 Z658 79),(R (R Z5849 u42 42) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1800,Z6686,Z1800,Z1800⟩,⟨Z2806,(R Z7295 u28 28),Z2806,Z2806⟩,Z3691⟩,⟨⟨Z935,Z6104,Z935,Z935⟩,⟨Z2037,(R Z6824 u28 28),Z2037,Z2037⟩,⟨(R u127 Z3051 127),(R (R Z7645 u28 28) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5328 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1322,Z6292,Z1322,Z1322⟩,⟨Z2351,(R Z7041 u28 28),Z2351,Z2351⟩,(R u127 Z3258 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z5569 u42 42) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 Z1501 32),(R Z6564 u118 118),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u113 Z2575 113),(R Z7172 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3512⟩,⟨⟨Z709,Z5980,Z709,Z709⟩,⟨Z1831,(R Z6727 u70 70),Z1831,Z1831⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z7378 u104 104),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,Z3739⟩,⟨⟨(R (R Z1046 u17 17) u22 22),Z6147,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R (R Z2105 u33 33) u42 42),Z6843,(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨(R u116 Z3106 116),(R Z7681 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩,Z4863⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5353 u22 22) u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1338,Z6412,Z1338,Z1338⟩,⟨(R u102 Z2394 102),(R Z7075 u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u127 Z3291 127)⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z5764,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1551 u86 86),(R Z6595 u118 118),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2636 113),Z7226,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3593⟩,⟨⟨(R u79 Z744 79),Z6011,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1871,(R Z6752 u28 28),Z1871,Z1871⟩,⟨(R u113 Z2956 113),Z7448,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3769⟩,⟨⟨(R u88 Z1158 88),(R Z6186 u28 28),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2218,(R Z6876 u118 118),Z2218,Z2218⟩,⟨(R u127 Z3153 127),(R Z7739 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5080 u22 22) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1181,Z6195,Z1181,Z1181⟩,⟨Z2237,(R (R Z6889 u28 28) u70 70),Z2237,Z2237⟩,⟨(R u127 Z3165 127),(R Z7761 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z5374 u22 22) u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1366 u28 28) u31 31),Z6428,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7098,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5772 u42 42) u106 106),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u32 (R (R (R (R Z1627 u16 16) u24 24) u28 28) u31 31) 32),Z6610,(R u32 (R (R (R (R Z1627 u16 16) u24 24) u28 28) u31 31) 32),(R u32 (R (R (R (R Z1627 u16 16) u24 24) u28 28) u31 31) 32)⟩,⟨(R u116 Z2685 116),(R Z7232 u28 28),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3615⟩,⟨⟨(R u79 Z749 79),Z6028,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1899 102),(R Z6757 u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2978,(R Z7567 u28 28),Z2978,Z2978⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5150 u42 42) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1264,(R Z6227 u118 118),Z1264,Z1264⟩,⟨Z2285,(R (R Z6920 u28 28) u70 70),Z2285,Z2285⟩,Z3215⟩,⟨⟨(R u15 Z320 15),(R (R (R (R Z5401 u22 22) u42 42) u86 86) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z6476 u28 28),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R Z2502 u104 104),Z7118,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3395⟩,⟨⟨(R u15 Z621 15),(R (R Z5838 u42 42) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1783,Z6654,Z1783,Z1783⟩,⟨(R u113 Z2739 113),Z7256,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3649⟩,⟨⟨(R (R (R Z912 u81 81) u84 84) u86 86),(R (R Z6075 u70 70) u104 104),(R (R (R Z912 u81 81) u84 84) u86 86),(R (R (R Z912 u81 81) u84 84) u86 86)⟩,⟨Z1978,(R Z6811 u104 104),Z1978,Z1978⟩,⟨(R Z3014 u106 106),(R Z7625 u118 118),(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5187,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1305,Z6262,Z1305,Z1305⟩,⟨Z2329,(R (R Z6985 u70 70) u104 104),Z2329,Z2329⟩,(R u63 (R Z3247 u31 31) 63)⟩,⟨⟨(R u88 Z396 88),Z5531,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1482,(R Z6543 u104 104),Z1482,Z1482⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z7151,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3463⟩,⟨⟨Z676,Z5860,Z676,Z676⟩,⟨(R Z1814 u97 97),(R Z6711 u118 118),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u127 Z2834 127),(R Z7332 u28 28),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3699⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z6126,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2048,Z6830,Z2048,Z2048⟩,⟨(R u127 Z3063 127),(R (R Z7653 u28 28) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4767⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z5335 u22 22) u86 86),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1327,Z6312,Z1327,Z1327⟩,⟨(R (R Z2370 u38 38) u42 42),Z7048,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3264⟩,⟨⟨(R u65 Z450 65),Z5671,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1512 32),Z6572,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u49 Z2608 49),Z7183,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3525⟩,⟨⟨(R Z719 u70 70),Z5991,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1846,(R Z6736 u28 28),Z1846,Z1846⟩,⟨(R u49 Z2920 49),Z7418,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3747⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z6156,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2122,Z6851,Z2122,Z2122⟩,⟨Z3113,Z7692,Z3113,Z3113⟩,Z4878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5084 u22 22) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z6203,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2242,(R (R Z6894 u70 70) u104 104),Z2242,Z2242⟩,⟨Z3182,(R Z7789 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z5378 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1375,(R Z6444 u118 118),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7103,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3321⟩,⟨⟨(R u15 Z531 15),Z5779,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 (R (R (R (R Z1631 u16 16) u24 24) u28 28) u31 31) 32),Z6627,(R u32 (R (R (R (R Z1631 u16 16) u24 24) u28 28) u31 31) 32),(R u32 (R (R (R (R Z1631 u16 16) u24 24) u28 28) u31 31) 32)⟩,⟨(R u116 (R Z2695 u84 84) 116),Z7239,(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩,Z3619⟩,⟨⟨(R u79 Z753 79),(R Z6035 u70 70),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1906 102),Z6763,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2989 u42 42),(R (R Z7576 u28 28) u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5156,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1282 u81 81),Z6234,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R Z2293 u76 76),(R Z6941 u70 70),(R Z2293 u76 76),(R Z2293 u76 76)⟩,(R Z3224 u118 118)⟩,⟨⟨(R u79 Z335 79),(R (R Z5406 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6494,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2510 49),Z7122,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3412⟩,⟨⟨(R u15 Z634 15),(R (R Z5842 u42 42) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1788 u33 33),(R Z6668 u118 118),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R Z2750 u118 118),(R Z7265 u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3665⟩,⟨⟨Z917,(R Z6084 u70 70),Z917,Z917⟩,⟨Z2016,Z6817,Z2016,Z2016⟩,⟨Z3018,(R Z7634 u28 28),Z3018,Z3018⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5315 u22 22) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1315,Z6272,Z1315,Z1315⟩,⟨Z2339,(R Z6995 u70 70),Z2339,Z2339⟩,(R u127 Z3251 127)⟩,⟨⟨(R u1 Z415 1),Z5548,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1493,Z6550,Z1493,Z1493⟩,⟨(R u49 Z2548 49),(R Z7157 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3488⟩,⟨⟨Z691,(R Z5879 u70 70),Z691,Z691⟩,⟨Z1819,(R Z6718 u70 70),Z1819,Z1819⟩,⟨(R u127 Z2846 127),(R (R Z7341 u28 28) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3706⟩,⟨⟨(R Z969 u81 81),Z6131,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2052 u38 38),Z6834,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R Z3094 u28 28),(R Z7662 u28 28),(R Z3094 u28 28),(R Z3094 u28 28)⟩,(R (R (R (R Z4792 u22 22) u42 42) u86 86) u106 106)⟩⟩,⟨⟨⟨Z180,(R (R Z5340 u22 22) u86 86),Z180,Z180⟩,⟨Z1331,Z6332,Z1331,Z1331⟩,⟨Z2377,Z7057,Z2377,Z2377⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z465,(R (R Z5692 u42 42) u106 106),Z465,Z465⟩,⟨Z1533,Z6579,Z1533,Z1533⟩,⟨(R u116 (R u113 Z2622 113) 116),Z7197,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3557⟩,⟨⟨(R Z723 u70 70),Z5996,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1853,Z6740,Z1853,Z1853⟩,⟨(R u113 Z2940 113),(R Z7426 u28 28),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3759⟩,⟨⟨(R Z1075 u81 81),Z6168,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z6863 u104 104),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u116 Z3117 116),(R Z7714 u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R (R Z4884 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5102,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1241,Z6211,Z1241,Z1241⟩,⟨(R u12 Z2252 12),(R (R Z6905 u28 28) u70 70),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3194,(R (R Z7832 u104 104) u118 118),Z3194,Z3194⟩⟩,⟨⟨(R Z244 u70 70),(R (R (R (R Z5390 u22 22) u42 42) u86 86) u106 106),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1382,(R Z6455 u28 28),Z1382,Z1382⟩,⟨Z2468,(R Z7108 u28 28),Z2468,Z2468⟩,Z3327⟩,⟨⟨(R u79 Z556 79),(R (R Z5818 u42 42) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1735 u33 33) u38 38),(R Z6634 u104 104),(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R u116 (R Z2699 u84 84) 116),Z7243,(R u116 (R Z2699 u84 84) 116),(R u116 (R Z2699 u84 84) 116)⟩,Z3635⟩,⟨⟨(R u79 Z786 79),(R Z6052 u70 70),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1955 102),(R Z6781 u28 28),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2995,Z7583,Z2995,Z2995⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5172 u42 42) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1287 u81 81),(R Z6246 u28 28),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2312,(R (R Z6971 u28 28) u70 70),Z2312,Z2312⟩,(R Z3228 u118 118)⟩,⟨⟨(R u79 Z344 79),(R (R Z5413 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1464,Z6512,Z1464,Z1464⟩,⟨(R u49 Z2518 49),Z7129,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3434⟩,⟨⟨(R u79 Z648 79),(R (R Z5846 u42 42) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1797,(R Z6682 u118 118),Z1797,Z1797⟩,⟨(R (R Z2777 u22 22) u38 38),Z7283,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3680⟩,⟨⟨(R u20 Z925 20),(R Z6099 u70 70),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R Z2028 u104 104),(R Z6821 u28 28),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3045 127),(R Z7638 u28 28),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5323 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1319,(R Z6286 u118 118),Z1319,Z1319⟩,⟨Z2345,(R (R Z7018 u70 70) u104 104),Z2345,Z2345⟩,(R u127 Z3255 127)⟩,⟨⟨Z429,(R (R Z5566 u42 42) u106 106),Z429,Z429⟩,⟨Z1497,Z6556,Z1497,Z1497⟩,⟨(R u116 (R u113 Z2569 113) 116),Z7166,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3496⟩,⟨⟨Z703,Z5963,Z703,Z703⟩,⟨Z1825,(R Z6722 u70 70),Z1825,Z1825⟩,⟨(R u127 Z2852 127),(R Z7355 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3729⟩,⟨⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),Z6140,(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩,⟨Z2083,Z6839,Z2083,Z2083⟩,⟨(R u116 Z3099 116),(R (R Z7672 u28 28) u104 104),(R u116 Z3099 116),(R u116 Z3099 116)⟩,Z4860⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5346 u22 22) u86 86),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1335,Z6408,Z1335,Z1335⟩,⟨(R u102 Z2388 102),(R Z7070 u28 28),(R u102 Z2388 102),(R u102 Z2388 102)⟩,(R u63 Z3272 63)⟩,⟨⟨Z502,(R (R Z5761 u42 42) u106 106),Z502,Z502⟩,⟨(R (R Z1548 u86 86) u96 96),Z6584,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2633 113),Z7218,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3577⟩,⟨⟨(R (R (R u15 Z741 15) u16 16) u31 31),(R Z6004 u104 104),(R (R (R u15 Z741 15) u16 16) u31 31),(R (R (R u15 Z741 15) u16 16) u31 31)⟩,⟨(R u116 Z1860 116),Z6747,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2952 113),(R (R Z7432 u28 28) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3763⟩,⟨⟨(R (R Z1153 u24 24) u31 31),Z6175,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2191,Z6869,Z2191,Z2191⟩,⟨(R u63 Z3140 63),Z7726,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4890⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5128,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1259 u17 17),Z6216,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2263 u42 42),(R Z6912 u70 70),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3201,(R Z7848 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R (R (R Z5397 u22 22) u42 42) u86 86) u106 106),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1390,(R (R Z6467 u28 28) u104 104),Z1390,Z1390⟩,⟨Z2492,(R Z7112 u28 28),Z2492,Z2492⟩,Z3376⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z5822 u42 42) u106 106),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u102 Z1751 102),(R Z6640 u104 104),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2706 49),Z7248,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3642⟩,⟨⟨Z864,(R Z6062 u70 70),Z864,Z864⟩,⟨(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u118 118),Z6792,(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u118 118),(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u118 118)⟩,⟨Z3006,Z7604,Z3006,Z3006⟩,Z3847⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R Z5176 u42 42) u106 106),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1295,Z6254,Z1295,Z1295⟩,⟨Z2319,(R (R Z6977 u28 28) u70 70),Z2319,Z2319⟩,(R u63 Z3237 63)⟩,⟨⟨Z366,Z5430,Z366,Z366⟩,⟨Z1478,Z6535,Z1478,Z1478⟩,⟨(R u113 Z2527 113),(R Z7138 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3452⟩,⟨⟨(R u79 Z659 79),(R (R Z5852 u42 42) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1808,Z6687,Z1808,Z1808⟩,⟨(R u63 Z2814 63),(R Z7300 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3692⟩,⟨⟨Z936,Z6106,Z936,Z936⟩,⟨Z2038,(R Z6825 u28 28),Z2038,Z2038⟩,⟨(R u127 Z3056 127),(R Z7646 u28 28),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3885⟩⟩,⟨⟨⟨Z139,(R (R Z5330 u22 22) u86 86),Z139,Z139⟩,⟨Z1323,Z6300,Z1323,Z1323⟩,⟨Z2352,Z7042,Z2352,Z2352⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z5570 u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1503 32),Z6566,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2576 113),Z7175,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3515⟩,⟨⟨Z710,(R Z5982 u28 28),Z710,Z710⟩,⟨Z1833,(R Z6730 u70 70),Z1833,Z1833⟩,⟨(R (R Z2884 u24 24) u52 52),(R (R Z7381 u104 104) u118 118),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,Z3741⟩,⟨⟨(R (R Z1048 u17 17) u22 22),Z6148,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R (R Z2107 u33 33) u42 42),(R Z6846 u118 118),(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨Z3107,(R (R Z7687 u28 28) u118 118),Z3107,Z3107⟩,Z4864⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R (R (R Z5356 u22 22) u42 42) u86 86) u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1339,Z6416,Z1339,Z1339⟩,⟨(R Z2397 u106 106),Z7081,(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u127 Z3292 127)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5765,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1552 u86 86) u96 96),Z6599,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u116 Z2678 116),(R Z7227 u28 28),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3595⟩,⟨⟨(R u79 Z745 79),Z6012,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1892 u33 33) u38 38),Z6753,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u113 Z2958 113),Z7452,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3771⟩,⟨⟨(R u88 Z1159 88),(R Z6188 u28 28),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2223,Z6880,Z2223,Z2223⟩,⟨(R u127 Z3154 127),(R Z7749 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z5074 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R (R Z5081 u22 22) u42 42) u86 86) u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 Z1218 88),Z6196,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2238,(R Z6890 u70 70),Z2238,Z2238⟩,⟨(R u127 Z3166 127),Z7762,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R (R Z5375 u22 22) u42 42) u86 86) u106 106),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1369,Z6430,Z1369,Z1369⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7099,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3317⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5773 u42 42) u106 106),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32),Z6611,(R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32),(R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32)⟩,⟨(R u116 Z2687 116),(R Z7233 u28 28),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3616⟩,⟨⟨(R u79 Z750 79),(R Z6030 u70 70),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1900 102),Z6759,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2986 u42 42),(R Z7568 u28 28),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5152,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1265,(R Z6228 u118 118),Z1265,Z1265⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z6925 u70 70) u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3216⟩,⟨⟨(R u79 Z328 79),(R (R (R (R Z5402 u22 22) u42 42) u86 86) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z6488 u28 28) u118 118),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R Z2504 u104 104),Z7119,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3397⟩,⟨⟨(R u15 Z622 15),(R (R Z5839 u42 42) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1785,Z6655,Z1785,Z1785⟩,⟨(R u113 Z2743 113),(R Z7258 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3654⟩,⟨⟨(R (R (R Z913 u81 81) u84 84) u86 86),(R Z6078 u70 70),(R (R (R Z913 u81 81) u84 84) u86 86),(R (R (R Z913 u81 81) u84 84) u86 86)⟩,⟨Z1983,Z6812,Z1983,Z1983⟩,⟨(R Z3015 u106 106),Z7626,(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5188,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1306,Z6264,Z1306,Z1306⟩,⟨Z2330,(R Z6987 u70 70),Z2330,Z2330⟩,(R u127 Z3248 127)⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z5543,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1483,(R Z6544 u104 104),Z1483,Z1483⟩,⟨Z2541,(R Z7153 u104 104),Z2541,Z2541⟩,Z3464⟩,⟨⟨Z688,Z5864,Z688,Z688⟩,⟨(R Z1815 u97 97),(R Z6712 u118 118),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u127 Z2837 127),(R Z7333 u28 28),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3701⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z6127,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2049,Z6831,Z2049,Z2049⟩,⟨Z3068,(R Z7655 u28 28),Z3068,Z3068⟩,(R (R Z4785 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5336 u22 22) u86 86),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1328,(R Z6323 u104 104),Z1328,Z1328⟩,⟨(R Z2372 u38 38),Z7052,(R Z2372 u38 38),(R Z2372 u38 38)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z452 65),(R (R Z5680 u42 42) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1513 32),(R Z6574 u104 104),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u49 Z2609 49),(R Z7190 u28 28),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3536⟩,⟨⟨Z720,Z5992,Z720,Z720⟩,⟨(R u116 Z1847 116),Z6737,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u49 Z2921 49),Z7422,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3749⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R Z6163 u118 118),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2125,Z6855,Z2125,Z2125⟩,⟨(R u116 Z3114 116),(R Z7698 u104 104),(R u116 Z3114 116),(R u116 Z3114 116)⟩,Z4879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5086 u22 22) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z6204,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2248,(R (R Z6899 u70 70) u118 118),Z2248,Z2248⟩,⟨Z3184,(R Z7818 u104 104),Z3184,Z3184⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z5379 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1376,Z6448,Z1376,Z1376⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7105 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3324⟩,⟨⟨(R u79 Z550 79),Z5783,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1712,Z6628,Z1712,Z1712⟩,⟨(R u116 (R Z2696 u84 84) 116),Z7240,(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩,Z3620⟩,⟨⟨(R u79 Z754 79),(R Z6036 u70 70),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1907 102),(R Z6767 u28 28),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R Z2990 u42 42),(R Z7577 u28 28),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5165 u42 42) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1283 u81 81),Z6236,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6960 u70 70),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,(R Z3225 u118 118)⟩,⟨⟨(R u79 Z340 79),(R (R Z5407 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z6495,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2511 49),Z7123,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3417⟩,⟨⟨(R u79 Z645 79),(R (R Z5843 u42 42) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1789 u33 33),Z6671,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R Z2774 u38 38),(R Z7273 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3666⟩,⟨⟨(R u20 Z922 20),(R Z6088 u70 70),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z2024 u104 104),(R Z6818 u28 28),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3024 63),(R Z7635 u28 28),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5317 u22 22) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1316,Z6276,Z1316,Z1316⟩,⟨Z2340,(R Z7000 u70 70),Z2340,Z2340⟩,(R u127 Z3252 127)⟩,⟨⟨(R u1 Z420 1),(R (R Z5559 u42 42) u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1494,Z6551,Z1494,Z1494⟩,⟨(R u49 Z2549 49),(R Z7161 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3491⟩,⟨⟨(R Z694 u16 16),Z5915,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1820,(R (R Z6719 u28 28) u70 70),Z1820,Z1820⟩,⟨(R u127 Z2847 127),(R Z7342 u28 28),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3716⟩,⟨⟨(R u20 Z973 20),Z6132,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z2053 u38 38),Z6835,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R Z3095 u28 28) u52 52),(R (R Z7667 u28 28) u104 104),(R (R Z3095 u28 28) u52 52),(R (R Z3095 u28 28) u52 52)⟩,(R (R Z4795 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5342 u22 22) u86 86),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1332,Z6336,Z1332,Z1332⟩,⟨Z2378,(R Z7061 u104 104),Z2378,Z2378⟩,(R u63 Z3269 63)⟩,⟨⟨(R u12 Z471 12),Z5701,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1536,Z6580,Z1536,Z1536⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z7215 u28 28),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3561⟩,⟨⟨(R u15 Z731 15),Z5999,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u116 Z1854 116),(R Z6741 u104 104),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2943 113),(R (R Z7427 u28 28) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3760⟩,⟨⟨Z1129,Z6170,Z1129,Z1129⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z6864 u104 104),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨Z3120,(R Z7717 u104 104),Z3120,Z3120⟩,(R (R Z4885 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5103,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1242,Z6212,Z1242,Z1242⟩,⟨(R u12 Z2260 12),(R Z6906 u70 70),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3195,Z7833,Z3195,Z3195⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5393 u22 22) u86 86),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1387,(R Z6456 u28 28),Z1387,Z1387⟩,⟨(R Z2477 u16 16),(R Z7109 u28 28),(R Z2477 u16 16),(R Z2477 u16 16)⟩,Z3345⟩,⟨⟨(R u79 Z557 79),(R (R Z5819 u42 42) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1736 u33 33) u42 42),(R Z6635 u104 104),(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,⟨Z2700,Z7244,Z2700,Z2700⟩,Z3637⟩,⟨⟨(R u79 Z788 79),(R (R Z6054 u28 28) u70 70),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z6782,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨Z2998,Z7587,Z2998,Z2998⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5173 u42 42) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1288,(R Z6248 u28 28),Z1288,Z1288⟩,⟨Z2313,(R (R Z6972 u28 28) u70 70),Z2313,Z2313⟩,(R Z3229 u118 118)⟩,⟨⟨(R u79 Z346 79),(R (R Z5414 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1465,Z6514,Z1465,Z1465⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z7130 u104 104),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3436⟩,⟨⟨(R u79 Z656 79),(R (R Z5847 u42 42) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1798,(R Z6683 u118 118),Z1798,Z1798⟩,⟨(R (R Z2778 u22 22) u38 38),Z7286,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3689⟩,⟨⟨(R u20 Z926 20),(R Z6100 u70 70),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2035,(R (R Z6822 u28 28) u104 104),Z2035,Z2035⟩,⟨(R u127 Z3049 127),(R (R Z7641 u28 28) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5325 u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1320,Z6290,Z1320,Z1320⟩,⟨Z2347,Z7038,Z2347,Z2347⟩,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z434 65),(R (R Z5567 u42 42) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1499,(R Z6562 u118 118),Z1499,Z1499⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z7168 u118 118),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3498⟩,⟨⟨Z704,Z5964,Z704,Z704⟩,⟨Z1827,(R (R Z6724 u70 70) u104 104),Z1827,Z1827⟩,⟨Z2855,(R Z7363 u104 104),Z2855,Z2855⟩,Z3735⟩,⟨⟨Z1023,(R Z6143 u104 104),Z1023,Z1023⟩,⟨Z2096,(R Z6841 u104 104),Z2096,Z2096⟩,⟨Z3101,(R Z7673 u28 28),Z3101,Z3101⟩,(R (R Z4861 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5348 u22 22) u86 86),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1336,Z6410,Z1336,Z1336⟩,⟨(R u102 Z2389 102),Z7071,(R u102 Z2389 102),(R u102 Z2389 102)⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R Z506 u76 76),Z5762,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1549 u96 96),Z6587,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2634 113),(R Z7220 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3579⟩,⟨⟨(R u79 Z742 79),Z6007,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u116 Z1864 116),Z6749,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u113 Z2953 113),Z7439,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3764⟩,⟨⟨(R (R Z1154 u24 24) u31 31),Z6176,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2214,Z6870,Z2214,Z2214⟩,⟨(R u127 Z3151 127),(R Z7734 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4894⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5131 u42 42) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1260 u17 17),Z6219,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2273,(R (R Z6915 u70 70) u118 118),Z2273,Z2273⟩,Z3209⟩,⟨⟨(R u15 Z308 15),(R (R (R (R Z5398 u22 22) u42 42) u86 86) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1392,(R (R Z6468 u28 28) u104 104),Z1392,Z1392⟩,⟨Z2493,(R Z7113 u28 28),Z2493,Z2493⟩,Z3378⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z5824,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R (R Z1762 u97 97) u106 106),(R (R Z6647 u104 104) u118 118),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u49 Z2707 49),(R Z7250 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3644⟩,⟨⟨(R u20 Z879 20),(R Z6063 u70 70),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),(R Z6806 u28 28),(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨Z3009,(R Z7613 u104 104),Z3009,Z3009⟩,Z3848⟩⟩,⟨⟨⟨Z88,(R (R Z5177 u42 42) u106 106),Z88,Z88⟩,⟨Z1296,Z6255,Z1296,Z1296⟩,⟨Z2326,(R (R (R Z6980 u28 28) u70 70) u118 118),Z2326,Z2326⟩,(R u63 Z3241 63)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z5509,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1479,Z6536,Z1479,Z1479⟩,⟨(R u113 Z2530 113),(R Z7143 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3455⟩,⟨⟨(R u79 Z660 79),Z5853,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1809,Z6688,Z1809,Z1809⟩,⟨(R u63 Z2815 63),Z7302,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3694⟩,⟨⟨Z937,Z6108,Z937,Z937⟩,⟨Z2039,(R (R Z6827 u28 28) u118 118),Z2039,Z2039⟩,⟨(R u127 Z3057 127),(R Z7647 u28 28),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3886⟩⟩,⟨⟨⟨Z141,(R (R Z5332 u22 22) u86 86),Z141,Z141⟩,⟨Z1324,Z6306,Z1324,Z1324⟩,⟨Z2358,Z7043,Z2358,Z2358⟩,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z5571 u42 42) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 Z1504 32),Z6567,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2577 113),Z7177,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3517⟩,⟨⟨Z713,(R Z5984 u28 28),Z713,Z713⟩,⟨Z1836,Z6731,Z1836,Z1836⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z7382 u104 104),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,Z3742⟩,⟨⟨Z1063,Z6150,Z1063,Z1063⟩,⟨(R (R Z2108 u33 33) u42 42),Z6847,(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨(R u116 Z3108 116),Z7688,(R u116 Z3108 116),(R u116 Z3108 116)⟩,Z4865⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5359 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1340,Z6420,Z1340,Z1340⟩,⟨Z2401,(R Z7095 u28 28),Z2401,Z2401⟩,(R u127 Z3293 127)⟩,⟨⟨(R Z510 u106 106),(R (R Z5768 u42 42) u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6600,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 Z2679 116),(R Z7228 u28 28),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3596⟩,⟨⟨(R u79 Z746 79),Z6016,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1893 u33 33) u38 38),Z6754,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨Z2961,(R Z7469 u104 104),Z2961,Z2961⟩,Z3773⟩,⟨⟨(R u88 Z1161 88),Z6190,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2224,(R Z6883 u118 118),Z2224,Z2224⟩,⟨(R u127 Z3162 127),(R Z7750 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z5075 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5082 u22 22) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z6199,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2240,(R Z6891 u70 70),Z2240,Z2240⟩,⟨Z3175,(R Z7768 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z5376 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1370,Z6432,Z1370,Z1370⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7100 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3318⟩,⟨⟨(R u15 Z525 15),Z5775,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32),Z6612,(R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32),(R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32)⟩,⟨(R u116 Z2690 116),(R (R Z7236 u28 28) u118 118),(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3617⟩,⟨⟨(R u79 Z751 79),(R Z6032 u70 70),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1901 102),Z6760,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2987,(R (R Z7571 u28 28) u104 104),Z2987,Z2987⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5153,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1268,Z6231,Z1268,Z1268⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6927 u70 70),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3219⟩,⟨⟨(R u79 Z331 79),(R (R Z5403 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z6491 u28 28),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R Z2505 u104 104),Z7120,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3399⟩,⟨⟨(R u15 Z630 15),(R (R Z5840 u42 42) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1786 u33 33),Z6660,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u113 Z2744 113),Z7260,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3661⟩,⟨⟨(R (R Z914 u81 81) u84 84),(R Z6080 u70 70),(R (R Z914 u81 81) u84 84),(R (R Z914 u81 81) u84 84)⟩,⟨Z2002,Z6813,Z2002,Z2002⟩,⟨(R Z3016 u106 106),(R Z7632 u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z3861⟩⟩,⟨⟨⟨Z113,(R (R Z5313 u22 22) u86 86),Z113,Z113⟩,⟨Z1307,(R Z6266 u104 104),Z1307,Z1307⟩,⟨Z2331,(R Z6991 u70 70),Z2331,Z2331⟩,(R u127 Z3249 127)⟩,⟨⟨Z406,(R (R Z5544 u42 42) u106 106),Z406,Z406⟩,⟨Z1491,Z6547,Z1491,Z1491⟩,⟨(R u49 Z2546 49),(R Z7154 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3465⟩,⟨⟨Z689,Z5865,Z689,Z689⟩,⟨(R Z1817 u97 97),(R Z6713 u70 70),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u127 Z2840 127),(R (R Z7336 u28 28) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3703⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z6128,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2050,(R Z6832 u104 104),Z2050,Z2050⟩,⟨Z3071,(R (R Z7658 u28 28) u118 118),Z3071,Z3071⟩,(R (R Z4789 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R (R Z5337 u22 22) u86 86),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1329,Z6328,Z1329,Z1329⟩,⟨(R (R Z2374 u38 38) u42 42),Z7053,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,(R u63 Z3266 63)⟩,⟨⟨Z455,(R (R Z5689 u42 42) u106 106),Z455,Z455⟩,⟨(R u32 Z1516 32),(R Z6575 u104 104),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2610 49),Z7191,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3540⟩,⟨⟨(R Z721 u70 70),Z5994,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1848,Z6738,Z1848,Z1848⟩,⟨(R u49 Z2930 49),(R Z7423 u28 28),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3756⟩,⟨⟨(R (R Z1072 u81 81) u86 86),(R Z6164 u118 118),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R (R Z2130 u97 97) u106 106),Z6858,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u116 Z3115 116),Z7707,(R u116 Z3115 116),(R u116 Z3115 116)⟩,Z4880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5087 u22 22) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1235,(R Z6207 u104 104),Z1235,Z1235⟩,⟨(R u12 Z2249 12),(R Z6900 u70 70),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3188,(R (R Z7825 u104 104) u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z5380 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1377,(R Z6452 u28 28),Z1377,Z1377⟩,⟨Z2454,Z7106,Z2454,Z2454⟩,Z3325⟩,⟨⟨(R u79 Z551 79),Z5784,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1733 u33 33) u38 38) u42 42),(R Z6631 u104 104),(R (R (R Z1733 u33 33) u38 38) u42 42),(R (R (R Z1733 u33 33) u38 38) u42 42)⟩,⟨(R u116 (R Z2697 u84 84) 116),(R Z7241 u104 104),(R u116 (R Z2697 u84 84) 116),(R u116 (R Z2697 u84 84) 116)⟩,Z3632⟩,⟨⟨(R u79 Z755 79),(R Z6038 u70 70),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1911,(R Z6772 u104 104),Z1911,Z1911⟩,⟨(R Z2991 u42 42),Z7578,(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5168,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1285 u81 81),Z6242,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2295,(R Z6961 u70 70),Z2295,Z2295⟩,Z3226⟩,⟨⟨(R u79 Z341 79),(R (R Z5411 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1447,Z6496,Z1447,Z1447⟩,⟨(R u49 Z2514 49),(R Z7126 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3418⟩,⟨⟨(R u79 Z646 79),(R (R Z5844 u42 42) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1791 u33 33),Z6672,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R Z2775 u22 22),(R (R Z7276 u104 104) u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3668⟩,⟨⟨(R u20 Z923 20),(R (R Z6094 u70 70) u118 118),(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R Z2025 u104 104),(R Z6819 u28 28),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3025 63),(R (R Z7636 u28 28) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R (R Z5320 u22 22) u42 42) u86 86) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1317,Z6278,Z1317,Z1317⟩,⟨Z2341,(R (R Z7002 u70 70) u104 104),Z2341,Z2341⟩,(R u127 Z3253 127)⟩,⟨⟨(R u1 Z423 1),Z5562,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1495,Z6552,Z1495,Z1495⟩,⟨(R u49 Z2550 49),Z7162,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3493⟩,⟨⟨(R Z695 u16 16),Z5935,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1822,(R Z6720 u70 70),Z1822,Z1822⟩,⟨(R u127 Z2849 127),(R Z7346 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3719⟩,⟨⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),Z6135,(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,⟨(R Z2054 u38 38),(R Z6837 u118 118),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R Z3096 u28 28) u52 52),(R (R Z7668 u28 28) u104 104),(R (R Z3096 u28 28) u52 52),(R (R Z3096 u28 28) u52 52)⟩,(R (R Z4819 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5344 u22 22) u86 86),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1333,Z6348,Z1333,Z1333⟩,⟨(R u102 Z2382 102),(R Z7066 u118 118),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u63 Z3270 63)⟩,⟨⟨(R Z484 u42 42),Z5703,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1545,Z6582,Z1545,Z1545⟩,⟨(R u116 (R u113 Z2624 113) 116),Z7216,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3572⟩,⟨⟨(R u15 Z737 15),(R Z6002 u104 104),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u116 Z1858 116),Z6744,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2946 113),(R Z7428 u28 28),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3761⟩,⟨⟨Z1141,Z6172,Z1141,Z1141⟩,⟨(R Z2135 u97 97),(R (R Z6867 u104 104) u118 118),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u63 Z3127 63),Z7723,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4887 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5108 u42 42) u106 106),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1247,Z6214,Z1247,Z1247⟩,⟨(R u12 Z2261 12),(R Z6907 u70 70),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3196,(R Z7844 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z5395 u22 22) u86 86),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1388,(R Z6460 u28 28),Z1388,Z1388⟩,⟨(R Z2478 u16 16),(R Z7110 u28 28),(R Z2478 u16 16),(R Z2478 u16 16)⟩,Z3372⟩,⟨⟨(R Z562 u76 76),(R (R Z5820 u42 42) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R (R Z1737 u33 33) u38 38) u42 42),(R Z6636 u104 104),(R (R (R Z1737 u33 33) u38 38) u42 42),(R (R (R Z1737 u33 33) u38 38) u42 42)⟩,⟨(R u49 Z2701 49),(R Z7246 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3639⟩,⟨⟨(R u79 Z793 79),(R (R Z6056 u28 28) u70 70),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u104 104),(R Z6786 u104 104),(R (R u102 (R Z1972 u70 70) 102) u104 104),(R (R u102 (R Z1972 u70 70) 102) u104 104)⟩,⟨Z3002,(R Z7590 u104 104),Z3002,Z3002⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5174 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1293,Z6250,Z1293,Z1293⟩,⟨Z2317,(R (R Z6973 u28 28) u70 70),Z2317,Z2317⟩,(R u63 Z3233 63)⟩,⟨⟨Z353,(R (R Z5417 u22 22) u86 86),Z353,Z353⟩,⟨(R Z1470 u31 31),Z6516,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2525 113),(R Z7135 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3437⟩,⟨⟨(R u79 Z657 79),(R (R Z5848 u42 42) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1799,(R Z6684 u118 118),Z1799,Z1799⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7292 u118 118),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3690⟩,⟨⟨Z934,Z6103,Z934,Z934⟩,⟨Z2036,(R Z6823 u28 28),Z2036,Z2036⟩,⟨(R u127 Z3050 127),(R Z7642 u28 28),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5327 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1321,Z6291,Z1321,Z1321⟩,⟨Z2348,Z7040,Z2348,Z2348⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z437 65),(R (R Z5568 u42 42) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1500,(R Z6563 u118 118),Z1500,Z1500⟩,⟨(R u116 (R u113 Z2571 113) 116),Z7169,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,Z3510⟩,⟨⟨Z707,Z5966,Z707,Z707⟩,⟨Z1829,(R Z6726 u70 70),Z1829,Z1829⟩,⟨Z2859,(R Z7370 u104 104),Z2859,Z2859⟩,Z3737⟩,⟨⟨(R (R Z1045 u17 17) u22 22),(R Z6144 u104 104),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R (R Z2104 u33 33) u42 42),Z6842,(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨(R u116 Z3105 116),(R (R Z7680 u28 28) u118 118),(R u116 Z3105 116),(R u116 Z3105 116)⟩,Z4862⟩⟩,⟨⟨⟨Z194,(R (R Z5350 u22 22) u86 86),Z194,Z194⟩,⟨Z1337,Z6411,Z1337,Z1337⟩,⟨Z2390,Z7072,Z2390,Z2390⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5763,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1550 u86 86) u96 96),Z6588,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2635 113),Z7222,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3591⟩,⟨⟨(R u79 Z743 79),Z6010,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1866 u104 104),Z6751,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2955 113),(R Z7446 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3765⟩,⟨⟨(R u88 Z1156 88),Z6184,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2217,Z6873,Z2217,Z2217⟩,⟨(R u127 Z3152 127),Z7736,(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5137,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1261 u17 17),Z6220,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2274,(R Z6916 u70 70),Z2274,Z2274⟩,Z3210⟩,⟨⟨(R u15 Z309 15),(R (R (R (R Z5399 u22 22) u42 42) u86 86) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1393,(R Z6472 u28 28),Z1393,Z1393⟩,⟨Z2496,(R (R Z7116 u28 28) u118 118),Z2496,Z2496⟩,Z3380⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z5828,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1765,(R Z6651 u104 104),Z1765,Z1765⟩,⟨(R u49 Z2719 49),Z7252,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3645⟩,⟨⟨(R (R Z889 u17 17) u22 22),(R Z6064 u70 70),(R (R Z889 u17 17) u22 22),(R (R Z889 u17 17) u22 22)⟩,⟨(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u118 118),Z6807,(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u118 118),(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u118 118)⟩,⟨(R Z3012 u106 106),(R Z7617 u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5179,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1297,Z6256,Z1297,Z1297⟩,⟨Z2327,(R Z6982 u70 70),Z2327,Z2327⟩,(R u63 Z3242 63)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5514 u42 42) u106 106),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1480,Z6538,Z1480,Z1480⟩,⟨(R u113 Z2531 113),Z7144,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3456⟩,⟨⟨Z669,Z5857,Z669,Z669⟩,⟨(R Z1812 u97 97),(R Z6696 u118 118),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u63 Z2824 63),(R Z7325 u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3696⟩,⟨⟨(R Z943 u17 17),Z6120,(R Z943 u17 17),(R Z943 u17 17)⟩,⟨Z2040,(R Z6828 u28 28),Z2040,Z2040⟩,⟨(R u127 Z3061 127),(R (R Z7650 u28 28) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4756⟩⟩,⟨⟨⟨(R u20 Z147 20),(R (R (R (R Z5333 u22 22) u42 42) u86 86) u106 106),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1325,Z6310,Z1325,Z1325⟩,⟨Z2364,Z7044,Z2364,Z2364⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z447 65),Z5581,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1506,Z6568,Z1506,Z1506⟩,⟨Z2594,Z7179,Z2594,Z2594⟩,Z3521⟩,⟨⟨Z716,Z5986,Z716,Z716⟩,⟨(R Z1842 u52 52),Z6733,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 (R u88 Z2903 88) 116),Z7391,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩,Z3745⟩,⟨⟨Z1064,Z6151,Z1064,Z1064⟩,⟨(R Z2109 u33 33),(R Z6849 u104 104),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u116 Z3111 116),(R Z7690 u104 104),(R u116 Z3111 116),(R u116 Z3111 116)⟩,(R (R Z4876 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5361 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1341,(R Z6423 u104 104),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7096,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3295 127)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5769 u42 42) u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6603 u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 Z2681 116),(R Z7229 u28 28),(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3613⟩,⟨⟨(R u79 Z747 79),(R Z6023 u118 118),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1894 u33 33) u38 38),Z6755,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨Z2965,(R Z7473 u104 104),Z2965,Z2965⟩,Z3774⟩,⟨⟨(R u88 Z1162 88),Z6192,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2229,(R Z6884 u70 70),Z2229,Z2229⟩,⟨(R u127 Z3163 127),(R (R Z7752 u104 104) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z5076 u22 22) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27453 ok27453)
