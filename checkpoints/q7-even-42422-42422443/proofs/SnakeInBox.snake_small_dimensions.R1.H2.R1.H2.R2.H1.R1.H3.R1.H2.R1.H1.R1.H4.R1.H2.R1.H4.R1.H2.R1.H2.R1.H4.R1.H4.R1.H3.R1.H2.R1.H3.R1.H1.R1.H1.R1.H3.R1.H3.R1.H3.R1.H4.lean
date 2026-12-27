import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s17901 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123159664312360) (lf 90117) (lf 90117)) (node (lf 11745452175) (lf 765686708812726280) (lf 11745452175) (lf 11745452175)) (node (lf 135804250415315) (lf 846777890384609336) (lf 135804250415315) (lf 135804250415315)) (lf 3162467)) (node (node (lf 9195012228) (lf 1135009369000771642) (lf 9195012228) (lf 9195012228)) (node (lf 9002857885867424759972) (lf 90167201529868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 843877) (lf 117660831105064)) (node (node (lf 14429642887) (lf 1004406080929234964) (lf 14429642887) (lf 14429642887)) (node (lf 35738221912093) (lf 7305712375291212873748) (lf 35738221912093) (lf 35738221912093)) (lf 2023609) (lf 79167790317584)) (node (node (lf 319523) (lf 105015977803836) (lf 319523) (lf 319523)) (node (lf 8634058123378647646346) (lf 846766897147379748) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3473689) (lf 1135024762163740696))) (node (node (node (lf 1335435) (lf 918836583665713196) (lf 1335435) (lf 1335435)) (node (lf 102816619585683) (lf 846751502105542664) (lf 102816619585683) (lf 102816619585683)) (node (lf 15034163414) (lf 972878681830260792) (lf 15034163414) (lf 15034163414)) (lf 3383707)) (node (node (lf 81000834017453136398098442) (lf 123159127375944) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7010591510958326464662) (lf 846777889042399244) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 827429) (lf 117660831105068)) (node (node (lf 14698127515) (lf 860288694903832612) (lf 14698127515) (lf 14698127515)) (node (lf 532543) (lf 9002857866071852417044) (lf 532543) (lf 532543)) (lf 16846315707) (lf 1134986279256653840)) (node (node (lf 98967120789636) (lf 122609640243282) (lf 98967120789636) (lf 98967120789636)) (node (lf 7315496973) (lf 1098968476817391652) (lf 7315496973) (lf 7315496973)) (lf 3309867) (lf 7527082315773431414812))) (node (node (node (lf 10000343173) (lf 123159127375916) (lf 10000343173) (lf 10000343173)) (node (lf 64324987412517) (lf 1098953083654373384) (lf 64324987412517) (lf 64324987412517)) (node (lf 8389369947) (lf 972888576092667978) (lf 8389369947) (lf 8389369947)) (lf 98966985670680)) (node (node (lf 10035389081661512728584) (lf 1004418174752014344) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11511056563710617616424) (lf 118753162035212) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 110016824868412175078228012) (lf 837769597188259894)) (node (node (lf 846764701413228692) (lf 891817740720455718) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1459221259950292996) (lf 6272640672762163413028) (lf 1459221259950292996) (lf 1459221259950292996)) (lf 1139548161054572732) (lf 102258474057752)) (node (node (lf 31338833174565) (lf 891787497707765768) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535388905489) (lf 9002983976757023670310) (lf 44535388905489) (lf 44535388905489)) (lf 3506491) (lf 9298077833243826683932))) (node (node (node (lf 11208417415) (lf 123157382430772) (lf 11208417415) (lf 11208417415)) (node (lf 103915996995733) (lf 909808493555515404) (lf 103915996995733) (lf 103915996995733)) (lf 1135030266232520908) (lf 89620667170844)) (node (node (lf 3556974613) (lf 115461539381260) (lf 3556974613) (lf 3556974613)) (node (lf 9224227824150619963546) (lf 7969732111551181389844) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 2007157) (lf 138551552344128)) (node (node (lf 1237135) (lf 1004406082942500914) (lf 1237135) (lf 1237135)) (node (lf 5973352521) (lf 6789203550022498926628) (lf 5973352521) (lf 5973352521)) (lf 3326211) (lf 123157516566552)) (node (node (lf 33538124898341) (lf 9002677715489687502856) (lf 33538124898341) (lf 33538124898341)) (node (lf 958547) (lf 1098971775352045610) (lf 958547) (lf 958547)) (lf 3162443) (lf 98960878764072)))) (node (node (node (node (lf 155659) (lf 123156979630124) (lf 155659) (lf 155659)) (node (lf 1425552) (lf 6936777487219280986120) (lf 1425552) (lf 1425552)) (node (lf 135804116066455) (lf 9002857885863061717048) (lf 135804116066455) (lf 135804116066455)) (lf 3260781)) (node (node (lf 5033271307) (lf 112155286896704) (lf 5033271307) (lf 5033271307)) (node (lf 9002857885867424645268) (lf 972868784883023884) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 13060808272824844976162) (lf 95668450738220)) (node (node (lf 31337759285257) (lf 1004418175557320724) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570810909) (lf 7969795161945964691476) (lf 68723570810909) (lf 68723570810909)) (lf 1777849) (lf 810727101253910544)) (node (node (lf 1368227) (lf 1004421477447696454) (lf 1368227) (lf 1368227)) (node (lf 51132727140427) (lf 891802893421166628) (lf 51132727140427) (lf 51132727140427)) (lf 3490077) (lf 85766202261532))) (node (node (node (lf 7158066364012550996100) (lf 112155286831148) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8929043885775664726162) (lf 846751503984590856) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510733439179) (lf 7969885255928744820796) (lf 121510733439179) (lf 121510733439179)) (lf 107212047712272)) (node (node (lf 3154255887) (lf 1008923977966075980) (lf 3154255887) (lf 3154255887)) (node (lf 9076653868811560468630) (lf 101162317971468) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1925227) (lf 138549404860460)) (node (node (lf 1286173) (lf 1004411579561197604) (lf 1286173) (lf 1286173)) (node (lf 1564859) (lf 909808495837659156) (lf 1564859) (lf 1564859)) (lf 9298289549712696230074) (lf 85766202163224)) (node (node (lf 56628003282983) (lf 118760074477656) (lf 56628003282983) (lf 56628003282983)) (node (lf 14765629642) (lf 765703203366191142) (lf 14765629642) (lf 14765629642)) (lf 3408175) (lf 837755297430192156))) (node (node (node (lf 1105927) (lf 9297969756748374245422) (lf 1105927) (lf 1105927)) (node (lf 64325524332597) (lf 8117540244724680163336) (lf 64325524332597) (lf 64325524332597)) (node (lf 8389369885) (lf 1098997064119550032) (lf 8389369885) (lf 8389369885)) (lf 13086818328)) (node (node (lf 3422724115) (lf 105013292728332) (lf 3422724115) (lf 3422724115)) (node (lf 33539064487979) (lf 972892974139195404) (lf 33539064487979) (lf 33539064487979)) (lf 7852679219) (lf 102265520652346)) (node (node (lf 990895282853224596) (lf 105014501408806) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 12027736550504451858438) (lf 747687703466000420) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 1056879) (lf 15032746008)) (node (node (lf 1333096278779019272) (lf 1098953083653816328) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 6107619411) (lf 7748461266753439596586) (lf 6107619411) (lf 6107619411)) (lf 3440961) (lf 100059182366760))) (node (node (node (lf 13745036271623) (lf 1008918478797242420) (lf 13745036271623) (lf 13745036271623)) (node (lf 134702322573461) (lf 990873288056143884) (lf 134702322573461) (lf 134702322573461)) (lf 778331) (lf 1134996726765027356)) (node (node (lf 85771907383428) (lf 120959097602060) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738222026797) (lf 7748380189865518874644) (lf 35738222026797) (lf 35738222026797)) (lf 16980549813) (lf 117660831105096)) (node (node (lf 1826959) (lf 1004406083345154104) (lf 1826959) (lf 1826959)) (node (lf 1663051) (lf 7969795170742057713700) (lf 1663051) (lf 1663051)) (lf 3178765) (lf 112155286831128)) (node (node (lf 59927477723179) (lf 7305649318299359805448) (lf 59927477723179) (lf 59927477723179)) (node (lf 958553) (lf 1098971775352274986) (lf 958553) (lf 958553)) (lf 3490127) (lf 100060390408232)))) (node (node (node (node (lf 1204357) (lf 918833285130780716) (lf 1204357) (lf 1204357)) (node (lf 92484965266054652776169490) (lf 7453313342881852227592) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9076798002144061472918) (lf 9002902921859335503928) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3482023)) (node (node (lf 11476885643) (lf 963882476215304256) (lf 11476885643) (lf 11476885643)) (node (lf 101717107957927) (lf 891806189405683724) (lf 101717107957927) (lf 101717107957927)) (lf 1990851) (lf 10939269164)) (node (node (lf 84628054144109948558278664) (lf 105013293449236) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 139100906021021) (lf 828743700665794580) (lf 139100906021021) (lf 139100906021021)) (lf 8389615675) (lf 123154966347792)) (node (node (lf 29140078370853) (lf 122609640030288) (lf 29140078370853) (lf 29140078370853)) (node (lf 5167996941) (lf 1098968476817162276) (lf 5167996941) (lf 5167996941)) (lf 3195173) (lf 85766202294300))) (node (node (node (lf 2483101701) (lf 113254932742188) (lf 2483101701) (lf 2483101701)) (node (lf 33538930286643) (lf 7969885227341442498568) (lf 33538930286643) (lf 33538930286643)) (node (lf 138003407855819) (lf 1098981670956695612) (lf 138003407855819) (lf 138003407855819)) (lf 107212047908880)) (node (node (lf 9731956871) (lf 1004384089891045384) (lf 9731956871) (lf 9731956871)) (node (lf 31339772813337) (lf 103361341259788) (lf 31339772813337) (lf 31339772813337)) (lf 16846250187) (lf 95668450951214)) (node (node (lf 85837127663781805736280076) (lf 1004421475165995044) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705601592) (lf 1098959680724140052) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 68727329366109) (lf 100059182333976)) (node (node (lf 56628540137479) (lf 1099000919389798492) (lf 56628540137479) (lf 56628540137479)) (node (lf 100949364644900102929432590) (lf 828753596270444582) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3522863) (lf 918820090991345692))) (node (node (node (lf 2617434119) (lf 123156979843118) (lf 2617434119) (lf 2617434119)) (node (lf 33538661720085) (lf 1098953083654602760) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709890977949) (lf 9002984000946279481426) (lf 123709890977949) (lf 123709890977949)) (lf 117658683621400)) (node (node (lf 12013707411) (lf 105014500835340) (lf 12013707411) (lf 12013707411)) (node (lf 138001394393267) (lf 120953527566348) (lf 138001394393267) (lf 138001394393267)) (lf 16846332147) (lf 1135009371618508858)) (node (node (lf 1319063) (lf 105014769614890) (lf 1319063) (lf 1319063)) (node (lf 117661100425350) (lf 6936741473815424745508) (lf 117661100425350) (lf 117661100425350)) (lf 2056415) (lf 98960878764056)) (node (node (lf 90068884478223274941366282) (lf 6936642379230459625480) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981902380672499858) (lf 7969840210036866383914) (lf 981902380672499858) (lf 981902380672499858)) (lf 3178821) (lf 112155286667304))) (node (node (node (lf 40134926016521) (lf 100060390490166) (lf 40134926016521) (lf 40134926016521)) (node (lf 101716973625493) (lf 765702099425329164) (lf 101716973625493) (lf 101716973625493)) (lf 1827035) (lf 107214463729704)) (node (node (lf 98966516703364) (lf 134155384815628) (lf 98966516703364) (lf 98966516703364)) (node (lf 33539064504349) (lf 6936741465019331723284) (lf 33539064504349) (lf 33539064504349)) (lf 2023667) (lf 138553498820732)) (node (node (lf 2214797329) (lf 1004421476508172344) (lf 2214797329) (lf 2214797329)) (node (lf 129206509478091) (lf 7453313358275015016484) (lf 129206509478091) (lf 129206509478091)) (lf 3326221) (lf 15032975384)) (node (node (lf 59926403915789) (lf 6789149491433807593480) (lf 59926403915789) (lf 59926403915789)) (node (lf 761877) (lf 8117396152626348228658) (lf 761877) (lf 761877)) (lf 3359063) (lf 112155286831144)))) (node (node (node (node (lf 1204359) (lf 100060390408236) (lf 1204359) (lf 1204359)) (node (lf 102816619602099) (lf 8117396129536604045320) (lf 102816619602099) (lf 102816619602099)) (node (lf 5973401625) (lf 101162318168120) (lf 5973401625) (lf 5973401625)) (lf 3187075)) (node (node (lf 42333143965709) (lf 123159127375936) (lf 42333143965709) (lf 42333143965709)) (node (lf 135802102669479) (lf 990885382684229644) (lf 135802102669479) (lf 135802102669479)) (lf 893029) (lf 112161125400620)) (node (node (lf 6107144219) (lf 860278799299035172) (lf 6107144219) (lf 6107144219)) (node (lf 1135011022429913244) (lf 9002839851673342902292) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 16980599019) (lf 918813493921579024)) (node (node (lf 98967120789636) (lf 134155384815696) (lf 98967120789636) (lf 98967120789636)) (node (lf 5436448781) (lf 972867686713983012) (lf 5436448781) (lf 5436448781)) (lf 3162407) (lf 1134992876326191132))) (node (node (node (lf 106501) (lf 927853678659469356) (lf 106501) (lf 106501)) (node (lf 33538661834789) (lf 7969903241739952013320) (lf 33538661834789) (lf 33538661834789)) (node (lf 9224371956933029609626) (lf 972886377069412422) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 13086556184)) (node (node (lf 13892968591) (lf 860288693024784392) (lf 13892968591) (lf 13892968591)) (node (lf 35737953542185) (lf 111056043720716) (lf 35737953542185) (lf 35737953542185)) (lf 68726792478765) (lf 123156980588590)) (node (node (lf 103914654638229) (lf 1099000915631702052) (lf 103914654638229) (lf 103914654638229)) (node (lf 1630403) (lf 972858890620960788) (lf 1630403) (lf 1630403)) (lf 139105067049149) (lf 117653515862040)) (node (node (lf 819750800901554310) (lf 738665108095467528) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 122059683840142) (lf 7453331373773036159014) (lf 122059683840142) (lf 122059683840142)) (lf 3522871) (lf 1134992876326420508))) (node (node (node (lf 11208302727) (lf 9297996781644673400884) (lf 11208302727) (lf 11208302727)) (node (lf 103916265447603) (lf 801722100888010764) (lf 103916265447603) (lf 103916265447603)) (node (lf 139103322218701) (lf 1098997064119713880) (lf 139103322218701) (lf 139103322218701)) (lf 15033983000)) (node (node (lf 14161436819) (lf 122607894986764) (lf 14161436819) (lf 14161436819)) (node (lf 138001260044443) (lf 6936714443421567451156) (lf 138001260044443) (lf 138001260044443)) (lf 16577880243) (lf 119859854393408)) (node (node (lf 1269911) (lf 105014769844266) (lf 1269911) (lf 1269911)) (node (lf 4899528713) (lf 7969759141945038684196) (lf 4899528713) (lf 4899528713)) (lf 137455464071358) (lf 1135006070465789976)) (node (node (lf 1053944579064422562) (lf 7748299118475156291592) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 729171) (lf 891806191956049962) (lf 729171) (lf 729171)) (lf 3293509) (lf 15032746024))) (node (node (node (lf 79791760605869319544422404) (lf 123157516714038) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 134702859460773) (lf 90165322481676) (lf 134702859460773) (lf 134702859460773)) (lf 123709958095064) (lf 13086818344)) (node (node (lf 5838921751) (lf 860280997248581652) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860061) (lf 765693307761541140) (lf 68723570860061) (lf 68723570860061)) (lf 16577880247) (lf 918813493921251344)) (node (node (lf 15100813469) (lf 105015977574460) (lf 15100813469) (lf 15100813469)) (node (lf 120410416439435) (lf 8117396144929766834212) (lf 120410416439435) (lf 120410416439435)) (lf 3277077) (lf 981896874993221656)) (node (node (lf 11142328850567594852390) (lf 7969741112153366380552) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48934106587207) (lf 1098976173398556722) (lf 48934106587207) (lf 48934106587207)) (lf 3490139) (lf 15032975400))))) (node (node (node (node (node (lf 155653) (lf 138553498501160) (lf 155653) (lf 155653)) (node (lf 11745419407) (lf 7969759126551875895304) (lf 11745419407) (lf 11745419407)) (node (lf 135804250415303) (lf 7748479288848530505784) (lf 135804250415303) (lf 135804250415303)) (lf 3309923)) (node (node (lf 9664798854) (lf 918836583665827898) (lf 9664798854) (lf 9664798854)) (node (lf 9002857885867424759956) (lf 1098968476816801804) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 876647) (lf 119859854393384)) (node (node (lf 14429905047) (lf 1004411578487455764) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311917) (lf 7453286327881157722132) (lf 68723839311917) (lf 68723839311917)) (lf 2007257) (lf 810727101253877776)) (node (node (lf 352291) (lf 1099000917242314812) (lf 352291) (lf 352291)) (node (lf 8634058124478159274122) (lf 9002857874867945439268) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3490073) (lf 138553498501144))) (node (node (node (lf 1597579) (lf 123157785034796) (lf 1597579) (lf 1597579)) (node (lf 133603213631667) (lf 7748479262460251439112) (lf 133603213631667) (lf 133603213631667)) (node (lf 1794139) (lf 9002983986652628320312) (lf 1794139) (lf 1794139)) (lf 3506559)) (node (node (lf 81000834017453136196747268) (lf 123159664312392) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 9076653869361651925158) (lf 891813885987192844) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7449927719) (lf 119857706909740)) (node (node (lf 12550627475) (lf 1004403882979688484) (lf 12550627475) (lf 12550627475)) (node (lf 516155) (lf 891794095449096212) (lf 516155) (lf 516155)) (lf 16846250203) (lf 1008918476381323280)) (node (node (lf 1368103) (lf 1099000918718709842) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947084) (lf 6789167522324991524902) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 3375405) (lf 9297969746852769595420))) (node (node (node (lf 11074084997) (lf 123159664312364) (lf 11074084997) (lf 11074084997)) (node (lf 64324987412501) (lf 7969939270536971042824) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241869853) (lf 111057922818122) (lf 6241869853) (lf 6241869853)) (lf 100066497314840)) (node (node (lf 9731956873) (lf 972882532000006152) (lf 9731956873) (lf 9731956873)) (node (lf 12416639157) (lf 120952453726220) (lf 12416639157) (lf 12416639157)) (lf 7449731119) (lf 100066497396790)) (node (node (lf 990879889489084564) (lf 105014501179430) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630279) (lf 6789149506826970382372) (lf 1630279) (lf 1630279)) (lf 139104999932092) (lf 4295327768)) (node (node (lf 22542605918217) (lf 74772159496200) (lf 22542605918217) (lf 22542605918217)) (node (lf 12396576851988690042896) (lf 9002812842170206535722) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3350935) (lf 1008926173768138780))) (node (node (node (lf 13355901063) (lf 1135006070465888308) (lf 13355901063) (lf 13355901063)) (node (lf 134702859460787) (lf 81369229328396) (lf 134702859460787) (lf 134702859460787)) (lf 1008927827197264028) (lf 107212853215260)) (node (node (lf 3557007381) (lf 122609640030220) (lf 3557007381) (lf 3557007381)) (node (lf 9224227823600260169882) (lf 738671709997269012) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 13724936101522781798452) (lf 112161125400648)) (node (node (lf 1564823) (lf 972882534818578482) (lf 1564823) (lf 1564823)) (node (lf 5436416009) (lf 6936777502612443775012) (lf 5436416009) (lf 5436416009)) (lf 3178761) (lf 1135007169977434136)) (node (node (lf 24741897609229) (lf 6272631650169745866760) (lf 24741897609229) (lf 24741897609229)) (node (lf 679957) (lf 972870985248866346) (lf 679957) (lf 679957)) (lf 3342667) (lf 123157382332456)))) (node (node (node (node (lf 9518673074317735018500) (lf 819754091852234796) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 1466419) (lf 9002812823478508863496) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 891813886658396216) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3309933)) (node (node (lf 5033517067) (lf 15032975424) (lf 5033517067) (lf 5033517067)) (node (lf 1499191) (lf 91266713174028) (lf 1499191) (lf 1499191)) (lf 1990891) (lf 98966985670700)) (node (node (lf 48929945329673) (lf 972882532805312532) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723570745373) (lf 8117369114535909539860) (lf 68723570745373) (lf 68723570745373)) (lf 135256306548920) (lf 79169669398544)) (node (node (lf 1400995) (lf 1099000917913403462) (lf 1400995) (lf 1400995)) (node (lf 59928820162635) (lf 9002902910864219226148) (lf 59928820162635) (lf 59928820162635)) (lf 3359007) (lf 918820090991149084))) (node (node (node (lf 1089541) (lf 15032909868) (lf 1089541) (lf 1089541)) (node (lf 8929061900174174208146) (lf 9002857859474782650376) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003542139091) (lf 7748542341442337062972) (lf 138003542139091) (lf 138003542139091)) (lf 89619861700624)) (node (node (lf 5301739535) (lf 1008926176989364300) (lf 5301739535) (lf 5301739535)) (node (lf 1515577) (lf 891816085010481164) (lf 1515577) (lf 1515577)) (lf 7315742795) (lf 810743601377476654)) (node (node (lf 33537050976269) (lf 105014366961700) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564855) (lf 945837291111841812) (lf 1564855) (lf 1564855)) (lf 2072701) (lf 918820090991050776)) (node (node (lf 56628540153895) (lf 122610042896472) (lf 56628540153895) (lf 56628540153895)) (node (lf 1802445) (lf 6936777503711955402790) (lf 1802445) (lf 1802445)) (lf 3440943) (lf 1008908581581832220))) (node (node (node (lf 2617319431) (lf 7527091332868290822190) (lf 2617319431) (lf 2617319431)) (node (lf 31339638464533) (lf 972852293551194120) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725718491165) (lf 120953527566416) (lf 68725718491165) (lf 68725718491165)) (lf 112161125400600)) (node (node (lf 5570453523) (lf 122605478772748) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550665754) (lf 1098993765584617484) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7986896947) (lf 107214866481210)) (node (node (lf 270363) (lf 1098983323579875366) (lf 270363) (lf 270363)) (node (lf 117661570228418) (lf 7969741127546529169444) (lf 117661570228418) (lf 117661570228418)) (lf 974959) (lf 138546786959384)) (node (node (lf 1333096278779002888) (lf 6051198663690790535176) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 120410953375891) (lf 7969822195638356869162) (lf 120410953375891) (lf 120410953375891)) (lf 3473729) (lf 102258474057768))) (node (node (node (lf 22541666164741) (lf 9298077846437966217268) (lf 22541666164741) (lf 22541666164741)) (node (lf 103916265447589) (lf 81371108376588) (lf 103916265447589) (lf 103916265447589)) (lf 778327) (lf 10939105320)) (node (node (lf 98966516703378) (lf 12818677772) (lf 98966516703378) (lf 98966516703378)) (node (lf 35738222026781) (lf 7969741118750436147220) (lf 35738222026781) (lf 35738222026781)) (lf 138554908754100) (lf 119859854393416)) (node (node (lf 8191210140627507527822) (lf 105015709139000) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033081294923) (lf 9002812838871671652388) (lf 50033081294923) (lf 50033081294923)) (lf 3244301) (lf 117653516058648)) (node (node (lf 59926403964941) (lf 738665111048454152) (lf 59926403964941) (lf 59926403964941)) (node (lf 729109) (lf 6936804531906789441586) (lf 729109) (lf 729109)) (lf 3211601) (lf 918834384642424872)))) (node (node (node (node (lf 1335429) (lf 123157382332460) (lf 1335429) (lf 1335429)) (node (lf 92487031319406406334308386) (lf 828737103596027912) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9076798001593970114710) (lf 7969903268128231079992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277173)) (node (node (lf 13624369291) (lf 981896874993221696) (lf 13624369291) (lf 13624369291)) (node (lf 101717107957911) (lf 93463857414156) (lf 101717107957911) (lf 101717107957911)) (lf 1990819) (lf 13086752812)) (node (node (lf 84628054252200188107210772) (lf 122605479493652) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 139100905971869) (lf 7748461254658811691028) (lf 139100905971869) (lf 139100905971869)) (lf 8255332443) (lf 810727102059282448)) (node (node (lf 88255274378863047984037892) (lf 122610042732624) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59928551710733) (lf 8117513238520078680100) (lf 59928551710733) (lf 59928551710733)) (lf 3227941) (lf 85766739165212))) (node (node (node (lf 73733) (lf 119852807815212) (lf 73733) (lf 73733)) (node (lf 31339638579237) (lf 8117459179931387346952) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003407855771) (lf 972880880853516348) (lf 138003407855771) (lf 138003407855771)) (lf 107212047974416)) (node (node (lf 13892722831) (lf 860277697908342792) (lf 13892722831) (lf 13892722831)) (node (lf 35737953558569) (lf 108857020432396) (lf 35737953558569) (lf 35737953558569)) (lf 16846250155) (lf 107214061240366)) (node (node (lf 103914386186389) (lf 105014367191076) (lf 103914386186389) (lf 103914386186389)) (node (lf 96718788228421268288241696) (lf 7969939277134040809492) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 68727329366077) (lf 4295295000)) (node (node (lf 88859811084653856798556166) (lf 134153237332076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 122059683872966) (lf 7969822193439333613606) (lf 122059683872966) (lf 122059683872966)) (lf 3162419) (lf 123155771818012))) (node (node (node (lf 4765048839) (lf 819754092523339828) (lf 4765048839) (lf 4765048839)) (node (lf 64325524299813) (lf 738671705165299724) (lf 64325524299813) (lf 64325524299813)) (node (lf 139103053766861) (lf 9003002015344788996178) (lf 139103053766861) (lf 139103053766861)) (lf 117660831105048)) (node (node (lf 14161191059) (lf 105014769303564) (lf 14161191059) (lf 14161191059)) (node (lf 103916399583387) (lf 134148204101644) (lf 103916399583387) (lf 103916399583387)) (lf 16443662547) (lf 13086818368)) (node (node (lf 1319055) (lf 1004418177033715754) (lf 1319055) (lf 1319055)) (node (lf 963883583311200390) (lf 7305676355290286866468) (lf 963883583311200390) (lf 963883583311200390)) (lf 2056383) (lf 963869282075574296)) (node (node (lf 90068884532266470469812234) (lf 7305577260705321746440) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1089988771729391762) (lf 846770195682263082) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3195205) (lf 113254932512808))) (node (node (node (lf 40134926082057) (lf 918834384642506806) (lf 40134926082057) (lf 40134926082057)) (node (lf 134702591025317) (lf 828752495148040204) (lf 134702591025317) (lf 134702591025317)) (lf 1827031) (lf 107214597963816)) (node (node (lf 1237015) (lf 1004392886789505044) (lf 1237015) (lf 1237015)) (node (lf 68723570860085) (lf 7453250299084138692628) (lf 68723570860085) (lf 68723570860085)) (lf 2023639) (lf 702640708586242064)) (node (node (lf 4362346521) (lf 122607895412792) (lf 4362346521) (lf 4362346521)) (node (lf 113813212455051) (lf 828752496758816804) (lf 113813212455051) (lf 113813212455051)) (lf 3375377) (lf 138546787188760)) (node (node (lf 59927477723149) (lf 6936723444023752441864) (lf 59927477723149) (lf 59927477723149)) (node (lf 958485) (lf 9002839868166017318962) (lf 958485) (lf 958485)) (lf 3539287) (lf 15032909864)))) (node (node (node (node (lf 1335431) (lf 918834384642424876) (lf 1335431) (lf 1335431)) (node (lf 100617462112403) (lf 828737105475076104) (lf 100617462112403) (lf 100617462112403)) (node (lf 48934106505241) (lf 1098979471933440056) (lf 48934106505241) (lf 48934106505241)) (lf 3219847)) (node (node (lf 42334217707533) (lf 123159664312384) (lf 42334217707533) (lf 42334217707533)) (node (lf 100617327796375) (lf 93465736462348) (lf 100617327796375) (lf 100617327796375)) (lf 7315693605) (lf 113260637044780)) (node (node (lf 6107389979) (lf 1004393987374891044) (lf 6107389979) (lf 6107389979)) (node (lf 138551150198940) (lf 846758099175309332) (lf 138551150198940) (lf 138551150198940)) (lf 16980599003) (lf 918813493921644560)) (node (node (lf 12080947362) (lf 972892981051457618) (lf 12080947362) (lf 12080947362)) (node (lf 59928820162573) (lf 9002983975657512042532) (lf 59928820162573) (lf 59928820162573)) (lf 3211559) (lf 7527055294175667142684))) (node (node (node (lf 2483200005) (lf 963882476215304236) (lf 2483200005) (lf 2483200005)) (node (lf 33538661834773) (lf 9002920909869565952008) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956382669815962) (lf 108858899562566) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 10939105304)) (node (node (lf 1187857) (lf 1004403881100640264) (lf 1187857) (lf 1187857)) (node (lf 35737953542169) (lf 972888576092618764) (lf 35737953542169) (lf 35737953542169)) (lf 68726792233005) (lf 1135002774548742190)) (node (node (lf 121506840682645) (lf 860285396503117862) (lf 121506840682645) (lf 121506840682645)) (node (lf 1663171) (lf 9002983966861419020308) (lf 1663171) (lf 1663171)) (lf 139104664395965) (lf 15032713240)) (node (node (lf 100067236438178) (lf 765686706262343688) (lf 100067236438178) (lf 100067236438178)) (node (lf 44535523156041) (lf 7969840207837843128358) (lf 44535523156041) (lf 44535523156041)) (lf 3277113) (lf 7600977378459460927516))) (node (node (node (lf 13355786375) (lf 98960878862388) (lf 13355786375) (lf 13355786375)) (node (lf 101716973740197) (lf 828743699054886924) (lf 101716973740197) (lf 101716973740197)) (lf 123709890863261) (lf 89620667007004)) (node (node (lf 7748434236364146507923) (lf 105015977410572) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010609527555859234970) (lf 7305649324896429572116) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16846315731) (lf 15033720896)) (node (node (lf 1269903) (lf 1098983323848310826) (lf 1269903) (lf 1269903)) (node (lf 48933703852103) (lf 8117333094534983532580) (lf 48933703852103) (lf 48933703852103)) (lf 8658067521) (lf 100059853537304)) (node (node (lf 1053937981793255562) (lf 7969660047360073564168) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7852466259) (lf 9002902914162754109482) (lf 7852466259) (lf 7852466259)) (lf 3342661) (lf 138546786959400))) (node (node (node (lf 79174032212100) (lf 102259413745722) (lf 79174032212100) (lf 79174032212100)) (node (lf 134702859460757) (lf 945846087204503564) (lf 134702859460757) (lf 134702859460757)) (lf 1013431976714764448) (lf 112161125400616)) (node (node (lf 12282159251) (lf 1004400583371014164) (lf 12282159251) (lf 12282159251)) (node (lf 35738221977645) (lf 9002776801278559600660) (lf 35738221977645) (lf 35738221977645)) (lf 16577650871) (lf 1134986279256260624)) (node (node (lf 15100813457) (lf 1004418178241675324) (lf 15100813457) (lf 15100813457)) (node (lf 8634058124478226456770) (lf 828752498637864996) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 3326229) (lf 123158993141784)) (node (node (lf 11142328850567594852366) (lf 747672312182259720) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 103367511432038939215151126) (lf 9002983983354093436978) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3539291) (lf 927853678659469352))))) (node (node (node (node (node (lf 90119) (lf 95662343831596) (lf 90119) (lf 90119)) (node (lf 855780147877691534) (lf 765686710691774472) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441649815) (lf 7969840217733447778360) (lf 119311441649815) (lf 119311441649815)) (lf 3178861)) (node (node (lf 9664798852) (lf 1135009369000837178) (lf 9664798852) (lf 9664798852)) (node (lf 9002839869819446395028) (lf 765703198936973324) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 942183) (lf 15033720872)) (node (node (lf 963870385950048390) (lf 105013293219860) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723839311901) (lf 801722102901522452) (lf 68723839311901) (lf 68723839311901)) (lf 2007225) (lf 918813493921382416)) (node (node (lf 417827) (lf 122608834707526) (lf 417827) (lf 417827)) (node (lf 1679437) (lf 891802891542118436) (lf 1679437) (lf 1679437)) (lf 3522841) (lf 85764860084252))) (node (node (node (lf 1335443) (lf 1135009369000722476) (lf 1335443) (lf 1335443)) (node (lf 6863008549520194945170) (lf 7969840191345168711688) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 104576584825608357357961242) (lf 9003002001051137835064) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3539327)) (node (node (lf 81000834017453136398098436) (lf 138553498501192) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 9076653869361651925142) (lf 101160438923276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7986798631) (lf 15033720876)) (node (node (lf 14698373275) (lf 860290893927120932) (lf 14698373275) (lf 14698373275)) (node (lf 516151) (lf 9002902902068126203924) (lf 516151) (lf 516151)) (lf 16846250171) (lf 1008919575892967440)) (node (node (lf 30239724216359) (lf 990910678095855704) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679562) (lf 6936741474914936373286) (lf 1679562) (lf 1679562)) (lf 3457325) (lf 7527091322972686172188))) (node (node (node (lf 11074183301) (lf 1135024762163740716) (lf 11074183301) (lf 11074183301)) (node (lf 33538930286629) (lf 8117513223126915891208) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725718605853) (lf 9002983996548232970314) (lf 68725718605853) (lf 68725718605853)) (lf 10939269144)) (node (node (lf 10805715081) (lf 1004421473286946824) (lf 10805715081) (lf 10805715081)) (node (lf 12416630964) (lf 7248412684) (lf 12416630964) (lf 12416630964)) (lf 1990771) (lf 107214598111286)) (node (node (lf 990895282853224602) (lf 972882534013272102) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 47834058006599) (lf 6936723459416915230756) (lf 47834058006599) (lf 47834058006599)) (lf 1056891) (lf 4832198680)) (node (node (lf 31338833174537) (lf 972852292208394248) (lf 31338833174537) (lf 31338833174537)) (node (lf 1513254010118275088) (lf 6936804527508742930474) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 3375425) (lf 95660598984744))) (node (node (node (lf 13356032135) (lf 123157382496308) (lf 13356032135) (lf 13356032135)) (node (lf 99517816152213) (lf 945837291111350284) (lf 99517816152213) (lf 99517816152213)) (lf 1135030266232520860) (lf 918823944650850332)) (node (node (lf 83417800140907063963435012) (lf 118760074313740) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1548349) (lf 9002749779680795328532) (lf 1548349) (lf 1548349)) (lf 16980549875) (lf 112163272884296)) (node (node (lf 1826967) (lf 1004421476105519154) (lf 1826967) (lf 1826967)) (node (lf 5973286921) (lf 7305712384087305895972) (lf 5973286921) (lf 5973286921)) (lf 3211529) (lf 963872580610506776)) (node (node (lf 59926403964965) (lf 6789140484234552836104) (lf 59926403964965) (lf 59926403964965)) (node (lf 7852417045) (lf 9002983978956046925866) (lf 7852417045) (lf 7852417045)) (lf 3457357) (lf 1135006070465789992)))) (node (node (node (node (lf 1106053) (lf 837768490630152236) (lf 1106053) (lf 1106053)) (node (lf 32439150206995) (lf 6936804508817045258248) (lf 32439150206995) (lf 32439150206995)) (node (lf 8191327264458147414166) (lf 7969885253729721565240) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3342701)) (node (node (lf 11476787339) (lf 138546787188800) (lf 11476787339) (lf 11476787339)) (node (lf 31339772796967) (lf 828755793682972684) (lf 31339772796967) (lf 31339772796967)) (lf 1925315) (lf 100066497314860)) (node (node (lf 48932092846101) (lf 1004421474092253204) (lf 48932092846101) (lf 48932092846101)) (node (lf 103916399665309) (lf 9002812830075578630164) (lf 103916399665309) (lf 103916399665309)) (lf 2056315) (lf 918813493921415184)) (node (node (lf 1466531) (lf 972888583004946506) (lf 1466531) (lf 1466531)) (node (lf 44535388921869) (lf 972867685371740196) (lf 44535388921869) (lf 44535388921869)) (lf 3490079) (lf 1134992876326158364))) (node (node (node (lf 872488965) (lf 138546787123244) (lf 872488965) (lf 872488965)) (node (lf 8929061901273685835922) (lf 891787498379329544) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139083) (lf 972880879511273532) (lf 138003542139083) (lf 138003542139083)) (lf 783715955024183312)) (node (node (lf 5301985295) (lf 1135030265090900044) (lf 5301985295) (lf 5301985295)) (node (lf 35737953558581) (lf 103359462211596) (lf 35737953558581) (lf 35737953558581)) (lf 7315742763) (lf 837765199141748782)) (node (node (lf 51129237020685) (lf 1004418176631062564) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564847) (lf 972858889278717972) (lf 1564847) (lf 1564847)) (lf 68727732084845) (lf 2953117720)) (node (node (lf 56628540203047) (lf 1098997069152944216) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 9002812839971183280166) (lf 1695823) (lf 1695823)) (lf 3457327) (lf 9297996768450533867548))) (node (node (node (lf 4764803079) (lf 1008906383766503470) (lf 4764803079) (lf 4764803079)) (node (lf 64325255864357) (lf 9002983960264349253640) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709890977997) (lf 8117540285406610391122) (lf 123709890977997) (lf 123709890977997)) (lf 112163272884248)) (node (node (lf 10134659219) (lf 105014366601228) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550600218) (lf 118754504278028) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7718199347) (lf 981886984287633466)) (node (node (lf 86441664369572614215221262) (lf 1099000915765919782) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 963883583311200390) (lf 747687705345048612) (lf 963883583311200390) (lf 963883583311200390)) (lf 115457138689183988937637950) (lf 819754091852234776)) (node (node (lf 1400875) (lf 6567707497755597504520) (lf 1400875) (lf 1400875)) (node (lf 133605092909203) (lf 828755797172748330) (lf 133605092909203) (lf 133605092909203)) (lf 3506497) (lf 4295327784))) (node (node (node (lf 22541666230281) (lf 1008923976355463220) (lf 22541666230281) (lf 22541666230281)) (node (lf 103916265447573) (lf 1098959680723648524) (lf 103916265447573) (lf 103916265447573)) (lf 778319) (lf 13086588968)) (node (node (lf 98966046916740) (lf 14966161420) (lf 98966046916740) (lf 98966046916740)) (node (lf 68723839311931) (lf 9002758786880050085908) (lf 68723839311931) (lf 68723839311931)) (lf 2023543) (lf 15033983048)) (node (node (lf 2214830097) (lf 1004418177973239864) (lf 2214830097) (lf 2214830097)) (node (lf 12175328513094859710474) (lf 6936804524210208047140) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 3260685) (lf 15032909848)) (node (node (lf 33538124849165) (lf 7969732104954111623176) (lf 33538124849165) (lf 33538124849165)) (node (lf 7852466197) (lf 828760193340211250) (lf 7852466197) (lf 7852466197)) (lf 3244369) (lf 123157516566568)))) (node (node (node (node (lf 1597573) (lf 1135006070465789996) (lf 1597573) (lf 1597573)) (node (lf 92487031301390908245950482) (lf 7748461248061741924360) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1777753) (lf 909828287046959160) (lf 1777753) (lf 1777753)) (lf 3252619)) (node (node (lf 13624500363) (lf 123158993141824) (lf 13624500363) (lf 13624500363)) (node (lf 135802102669491) (lf 945849385739436044) (lf 135802102669491) (lf 135802102669491)) (lf 133056612024482) (lf 10939334700)) (node (node (lf 84628054252200188107210760) (lf 1098983322371915796) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103916332548252) (lf 7969822183543728963604) (lf 103916332548252) (lf 103916332548252)) (lf 8255135803) (lf 810727102596153360)) (node (node (lf 88255274414891845003001860) (lf 12818677840) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6241787981) (lf 9002956954059747770404) (lf 6241787981) (lf 6241787981)) (lf 3309861) (lf 963856087935975452))) (node (node (node (lf 1409392645) (lf 15032975404) (lf 1409392645) (lf 1409392645)) (node (lf 31339638579221) (lf 891787500258377736) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003407790235) (lf 9002983988851651575868) (lf 138003407790235) (lf 138003407790235)) (lf 918823943845543952)) (node (node (lf 13892706443) (lf 1004392885984198664) (lf 13892706443) (lf 13892706443)) (node (lf 35737953558553) (lf 972886377069330444) (lf 35737953558553) (lf 35737953558553)) (lf 15772246187) (lf 918829992434565166)) (node (node (lf 121506572230805) (lf 122606553235492) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664705601568) (lf 9002956945263654748180) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 114852675792889672658288700) (lf 4832165912)) (node (node (lf 88859811120682653817520134) (lf 134155384815724) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 999912930287337614) (lf 828753598149492774) (lf 999912930287337614) (lf 999912930287337614)) (lf 3424567) (lf 1134992876326354972))) (node (node (node (lf 9597689991) (lf 9297978767246163886132) (lf 9597689991) (lf 9597689991)) (node (lf 64325524299797) (lf 747678904554258444) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733389981) (lf 1098993765584830546) (lf 121510733389981) (lf 121510733389981)) (lf 119859854393368)) (node (node (lf 14161207443) (lf 105015306240012) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393259) (lf 6272631656766815633428) (lf 138001394393259) (lf 138001394393259)) (lf 16443662515) (lf 112163272884288)) (node (node (lf 1564833) (lf 972882534281707562) (lf 1564833) (lf 1564833)) (node (lf 5436416071) (lf 765702101975515172) (lf 5436416071) (lf 5436416071)) (lf 2023647) (lf 981883680853491736)) (node (node (lf 129205167055019) (lf 7453151213295266594824) (lf 129205167055019) (lf 129205167055019)) (node (lf 1089990970752647314) (lf 891806190077001770) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 3227973) (lf 117653515894824))) (node (node (node (lf 79791760533807327459983364) (lf 918834384642572342) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 134702591025301) (lf 846766893925957644) (lf 134702591025301) (lf 134702591025301)) (lf 1827023) (lf 107214866432040)) (node (node (lf 3691192343) (lf 860278798225293332) (lf 3691192343) (lf 3691192343)) (node (lf 33539064438813) (lf 765693305882492948) (lf 33539064438813) (lf 33539064438813)) (lf 2023607) (lf 79167790186512)) (node (node (lf 4362346513) (lf 1099000916973879352) (lf 4362346513) (lf 4362346513)) (node (lf 129207314784459) (lf 7748461263454904713252) (lf 129207314784459) (lf 129207314784459)) (lf 3457297) (lf 927853678659469336)) (node (node (lf 11068532865973856059404) (lf 7305658325498614562824) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12544308438262711205908) (lf 9002857882564526833714) (lf 12544308438262711205908) (lf 12544308438262711205908)) (lf 3391835) (lf 138546787123240)))) (node (node (node (node (lf 1597575) (lf 123157516566572) (lf 1597575) (lf 1597575)) (node (lf 133602945179827) (lf 9002839845076273135624) (lf 133602945179827) (lf 133602945179827)) (node (lf 5973286937) (lf 8117513249515194957880) (lf 5973286937) (lf 5973286937)) (lf 3391869)) (node (node (lf 80999653353768227677749252) (lf 927853678659469384) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 135801968418983) (lf 1098971775351734284) (lf 135801968418983) (lf 135801968418983)) (lf 958565) (lf 113262784528428)) (node (node (lf 10537361547) (lf 860280998322323492) (lf 10537361547) (lf 10537361547)) (node (lf 138551150149788) (lf 7969840197942238478356) (lf 138551150149788) (lf 138551150149788)) (lf 16980598971) (lf 981863889644355600)) (node (node (lf 11074289796) (lf 1004421478253002834) (lf 11074289796) (lf 11074289796)) (node (lf 7315628109) (lf 990882085223497764) (lf 7315628109) (lf 7315628109)) (lf 3424553) (lf 6862999529118679597084))) (node (node (node (lf 172037) (lf 123158993141804) (lf 172037) (lf 172037)) (node (lf 64325524299827) (lf 972852292208951304) (lf 64325524299827) (lf 64325524299827)) (node (lf 1810525) (lf 1098987168514834502) (lf 1810525) (lf 1810525)) (lf 13086588952)) (node (node (lf 44531361882121) (lf 860290892048072712) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638497305) (lf 111057922768908) (lf 31339638497305) (lf 31339638497305)) (lf 13429788191944845590572) (lf 819754099167117364)) (node (node (lf 121508719763613) (lf 860288695038050342) (lf 121508719763613) (lf 121508719763613)) (node (lf 1728707) (lf 9003001981259928535060) (lf 1728707) (lf 1728707)) (lf 139105000128732) (lf 98959536521240)) (node (node (lf 95668720124038) (lf 828737101985054728) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535523155985) (lf 9002956955159259398182) (lf 44535523155985) (lf 44535523155985)) (lf 3359035) (lf 7896125283639350624284))) (node (node (node (lf 11208351879) (lf 918833285130879028) (lf 11208351879) (lf 11208351879)) (node (lf 101716973740181) (lf 846758097832804364) (lf 101716973740181) (lf 101716973740181)) (lf 139103322218653) (lf 783715955829489692)) (node (node (lf 1220629) (lf 108864469516300) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 738671708118220820) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16846315699) (lf 15033983040)) (node (node (lf 1564827) (lf 1099000916034355242) (lf 1564827) (lf 1564827)) (node (lf 44535120453641) (lf 765702103854563364) (lf 44535120453641) (lf 44535120453641)) (lf 3162371) (lf 100060390408216)) (node (node (lf 1053944578863022218) (lf 8117233999950018412552) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5973368853) (lf 945849385739747370) (lf 5973368853) (lf 5973368853)) (lf 3162439) (lf 819754091852234792))) (node (node (node (lf 79174032212100) (lf 918836583665762362) (lf 79174032212100) (lf 79174032212100)) (node (lf 134702322458773) (lf 972867685371379724) (lf 134702322458773) (lf 134702322458773)) (lf 123709958095008) (lf 112163272884264)) (node (node (lf 14429642899) (lf 1004403881905946644) (lf 14429642899) (lf 14429642899)) (node (lf 35738221977629) (lf 6789203541226405904404) (lf 35738221977629) (lf 35738221977629)) (lf 2023669) (lf 702640711539064848)) (node (node (lf 123156108116112) (lf 972882535489667132) (lf 123156108116112) (lf 123156108116112)) (node (lf 8043708269824413548682) (lf 9002839860469435924516) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3375385) (lf 1135019264605519896)) (node (node (lf 11142328850567594819598) (lf 6789167505832317108232) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 103367511432038939215052822) (lf 1098976173398786098) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3318163) (lf 123158993141800))))) (node (node (node (node (node (lf 155655) (lf 918829986595848236) (lf 155655) (lf 155655)) (node (lf 1433745) (lf 9002776794681489833992) (lf 1433745) (lf 1433745)) (node (lf 135804116164807) (lf 846777892263657528) (lf 135804116164807) (lf 135804116164807)) (lf 3244397)) (node (node (lf 2885787659) (lf 9298077849736501100602) (lf 2885787659) (lf 2885787659)) (node (lf 9002857884217955877012) (lf 828753594659684364) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 942187) (lf 15033983016)) (node (node (lf 31338296188949) (lf 122605479264276) (lf 31338296188949) (lf 31338296188949)) (node (lf 68723570810925) (lf 7748434233061047418900) (lf 68723570810925) (lf 68723570810925)) (lf 16443449529) (lf 123154966315024)) (node (node (lf 1351843) (lf 972886383981690950) (lf 1351843) (lf 1351843)) (node (lf 5436448843) (lf 7969885242734605287460) (lf 5436448843) (lf 5436448843)) (lf 3473693) (lf 810733698323644444))) (node (node (node (lf 1597587) (lf 4832362540) (lf 1597587) (lf 1597587)) (node (lf 8929061901273753084066) (lf 8117414143935113560072) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 104576584825608357357895706) (lf 891816085681651772) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 107212047581200)) (node (node (lf 1171471) (lf 1008919579919499340) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651826838) (lf 972878680487821324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6912794663) (lf 15033983020)) (node (node (lf 8043618171440365453450) (lf 1004406082002976804) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516143) (lf 909808493958610964) (lf 516143) (lf 516143)) (lf 16846119099) (lf 810733698323546136)) (node (node (lf 25841275035655) (lf 1004423677678944344) (lf 25841275035655) (lf 25841275035655)) (node (lf 14765629642) (lf 7969759143044550311974) (lf 14765629642) (lf 14765629642)) (lf 3359023) (lf 837755296893321244))) (node (node (node (lf 90169886703749) (lf 138553498501164) (lf 90169886703749) (lf 90169886703749)) (node (lf 33538930286613) (lf 9002956938666584981512) (lf 33538930286613) (lf 33538930286613)) (node (lf 6241755165) (lf 118754504278096) (lf 6241755165) (lf 6241755165)) (lf 13086752792)) (node (node (lf 87970662170760) (lf 1099000913752653832) (lf 87970662170760) (lf 87970662170760)) (node (lf 1531963) (lf 134148203872268) (lf 1531963) (lf 1531963)) (lf 7852679251) (lf 123157517459510)) (node (node (lf 990895282651873428) (lf 1004421475300212774) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12027736546106405347334) (lf 7305658340891777351716) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1056887) (lf 112155286667288)) (node (node (lf 31338833158153) (lf 74774038544392) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728595) (lf 828755795293700138) (lf 1728595) (lf 1728595)) (lf 3408193) (lf 98959536521256))) (node (node (node (lf 1122313) (lf 1135006070465953844) (lf 1122313) (lf 1122313)) (node (lf 134702322573477) (lf 972858889278226444) (lf 134702322573477) (lf 134702322573477)) (lf 1135028616763637916) (lf 123156242333724)) (node (node (lf 810733704834072708) (lf 122610042732556) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35738222026805) (lf 6936723450620822208532) (lf 35738222026805) (lf 35738222026805)) (lf 16443662517) (lf 113262784528456)) (node (node (lf 1564815) (lf 1099000916571226162) (lf 1564815) (lf 1564815)) (node (lf 48933703852041) (lf 801730898994544676) (lf 48933703852041) (lf 48933703852041)) (lf 3326217) (lf 4832362520)) (node (node (lf 33538124898317) (lf 6936714436824497684488) (lf 33538124898317) (lf 33538124898317)) (node (lf 761945) (lf 990885383758381098) (lf 761945) (lf 761945)) (lf 3359055) (lf 100059853537320)))) (node (node (node (node (lf 1138821) (lf 98960341893164) (lf 1138821) (lf 1138821)) (node (lf 63225878454323) (lf 7305739390291907379208) (lf 63225878454323) (lf 63225878454323)) (node (lf 9076798002144061571222) (lf 891813888537444408) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3285391)) (node (node (lf 13624270987) (lf 927853678659469376) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407757334) (lf 846770192460890124) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1925283) (lf 102265520603180)) (node (node (lf 48932092846089) (lf 1004423673115541524) (lf 48932092846089) (lf 48932092846089)) (node (lf 139100906021045) (lf 6936804515414115024916) (lf 139100906021045) (lf 139100906021045)) (lf 8389615707) (lf 927820693310373904)) (node (node (lf 1351717) (lf 1099000918181838922) (lf 1351717) (lf 1351717)) (node (lf 7315497035) (lf 90167201890340) (lf 7315497035) (lf 7315497035)) (lf 3178789) (lf 819740897712635932))) (node (node (node (lf 1409359877) (lf 112155286896684) (lf 1409359877) (lf 1409359877)) (node (lf 1482805) (lf 7748524298456525225992) (lf 1482805) (lf 1482805)) (node (lf 121510733373595) (lf 103361341423676) (lf 121510733373595) (lf 121510733373595)) (lf 837759150552727568)) (node (node (lf 9731956875) (lf 118760074371160) (lf 9731956875) (lf 9731956875)) (node (lf 31339772813353) (lf 972880879511109644) (lf 31339772813353) (lf 31339772813353)) (lf 7181262891) (lf 95668450885678)) (node (node (lf 85837127663781805736280084) (lf 972882533879054372) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806208975238779568160) (lf 990873288056635412) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 70926889558125) (lf 98959536488472)) (node (node (lf 56628003266567) (lf 1099000919121363032) (lf 56628003266567) (lf 56628003266567)) (node (lf 44535523139655) (lf 6936804525309719674918) (lf 44535523139655) (lf 44535523139655)) (lf 3506479) (lf 85766739329052))) (node (node (node (lf 2617368583) (lf 918829986596061230) (lf 2617368583) (lf 2617368583)) (node (lf 64325255864341) (lf 9003001974662858768392) (lf 64325255864341) (lf 64325255864341)) (node (lf 139103322218715) (lf 972892975481421906) (lf 139103322218715) (lf 139103322218715)) (lf 113262784528408)) (node (node (lf 10403094675) (lf 122606552645644) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648939) (lf 1098997064119549964) (lf 103916399648939) (lf 103916399648939)) (lf 16577896691) (lf 123157785894970)) (node (node (lf 1319067) (lf 860290894329774122) (lf 1319067) (lf 1319067)) (node (lf 113263053914246) (lf 6789167521225479897124) (lf 113263053914246) (lf 113263053914246)) (lf 2056439) (lf 98960341893144)) (node (node (lf 32438747504683) (lf 6789068426640514777096) (lf 32438747504683) (lf 32438747504683)) (node (lf 1089990970954113218) (lf 846770193803214890) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 3547567) (lf 4832198696))) (node (node (node (lf 40133852274697) (lf 1135030263480287284) (lf 40133852274697) (lf 40133852274697)) (node (lf 134702859493557) (lf 747687700647411724) (lf 134702859493557) (lf 134702859493557)) (lf 1843423) (lf 107214061027368)) (node (node (lf 810733704834072708) (lf 134153237331980) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33539064504365) (lf 6789167512429386874900) (lf 33539064504365) (lf 33539064504365)) (lf 7986667575) (lf 123159128072270)) (node (node (lf 4362346525) (lf 972882535221231672) (lf 4362346525) (lf 4362346525)) (node (lf 12175328519691929477130) (lf 7305739405685070168100) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 3293453) (lf 112155286896664)) (node (node (lf 59927477723173) (lf 738665112927502344) (lf 59927477723173) (lf 59927477723173)) (node (lf 958557) (lf 7969822200036403380274) (lf 958557) (lf 958557)) (lf 3424597) (lf 4832362536)))) (node (node (node (node (lf 1138823) (lf 100059853537324) (lf 1138823) (lf 1138823)) (node (lf 92487031319405306755432466) (lf 7969822176946659196936) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5973401673) (lf 972878680488017976) (lf 5973401673) (lf 5973401673)) (lf 3449251)) (node (node (lf 24740957921293) (lf 1135019264605519936) (lf 24740957921293) (lf 24740957921293)) (node (lf 101717107859607) (lf 972870983906312204) (lf 101717107859607) (lf 101717107859607)) (lf 7852630117) (lf 13086818348)) (node (node (lf 3959660571) (lf 1099000914557960212) (lf 3959660571) (lf 3959660571)) (node (lf 138551150198964) (lf 828743702544842772) (lf 138551150198964) (lf 138551150198964)) (lf 16980599027) (lf 79169669562384)) (node (node (lf 88255274414894044026257412) (lf 134153237332048) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7315529805) (lf 8117540260117842952228) (lf 7315529805) (lf 7315529805)) (lf 3326245) (lf 123155771654172))) (node (node (node (lf 2483134469) (lf 138546787188780) (lf 2483134469) (lf 2483134469)) (node (lf 64325255864371) (lf 9002902895471056437256) (lf 64325255864371) (lf 64325255864371)) (node (lf 8191345281055680184474) (lf 990895279363031100) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 123156242235408)) (node (node (lf 13892706439) (lf 860278797419986952) (lf 13892706439) (lf 13892706439)) (node (lf 31339772715033) (lf 108858899480588) (lf 31339772715033) (lf 31339772715033)) (lf 137454725709994) (lf 981880387217866798)) (node (node (lf 121508719730843) (lf 1098983323445657636) (lf 121508719730843) (lf 121508719730843)) (node (lf 11806492703664705568800) (lf 8117540251321749930004) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 114852675792889672121417788) (lf 112155286634520)) (node (node (lf 100617059360903) (lf 666607512983797768) (lf 100617059360903) (lf 100617059360903)) (node (lf 122059683872910) (lf 7305757421183091310630) (lf 122059683872910) (lf 122059683872910)) (lf 3473719) (lf 918820090991411228))) (node (node (node (lf 10134560903) (lf 837768491032854580) (lf 10134560903) (lf 10134560903)) (node (lf 64324987297813) (lf 765693303332175884) (lf 64324987297813) (lf 64324987297813)) (node (lf 139103053766813) (lf 9003002018643323879512) (lf 139103053766813) (lf 139103053766813)) (lf 15033720856)) (node (node (lf 14161240211) (lf 105015708942348) (lf 14161240211) (lf 14161240211)) (node (lf 138001260109995) (lf 6789140490831622602772) (lf 138001260109995) (lf 138001260109995)) (lf 16577880275) (lf 113262784528448)) (node (node (lf 1826977) (lf 1004421475568648234) (lf 1826977) (lf 1826977)) (node (lf 5973286983) (lf 7748398213060121411620) (lf 5973286983) (lf 5973286983)) (lf 2023615) (lf 123157382332440)) (node (node (lf 837765199679471754) (lf 666607517010395144) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8929206034056095482002) (lf 7748524317148222898218) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3260741) (lf 119852807585832))) (node (node (node (lf 79791760605864921497911300) (lf 963870381587365942) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915996881045) (lf 891802890870751244) (lf 103915996881045) (lf 103915996881045)) (lf 123709890961569) (lf 10939334696)) (node (node (lf 5838675991) (lf 1004393986301149204) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860077) (lf 7969759133148945661972) (lf 68723570860077) (lf 68723570860077)) (lf 16577880279) (lf 810727101253746704)) (node (node (lf 10805813393) (lf 1004411581171810364) (lf 10805813393) (lf 10805813393)) (node (lf 129207314800843) (lf 7969822192339821985828) (lf 129207314800843) (lf 129207314800843)) (lf 3490065) (lf 963882476215304216)) (node (node (lf 1433647) (lf 747672310303211528) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 9002902918560800620594) (lf 1761367) (lf 1761367)) (lf 3473755) (lf 112155286896680)))) (node (node (node (node (lf 1204363) (lf 102258876825644) (lf 1204363) (lf 1204363)) (node (lf 102816485367955) (lf 7305757404690416893960) (lf 102816485367955) (lf 102816485367955)) (node (lf 15101272279) (lf 9002956965054864048184) (lf 15101272279) (lf 15101272279)) (lf 3416479)) (node (node (lf 81000834017446539126980612) (lf 123158993141832) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135801968320663) (lf 1098976173398310924) (lf 135801968320663) (lf 135801968320663)) (lf 7852564517) (lf 117658683621420)) (node (node (lf 12550643867) (lf 1004400584444756004) (lf 12550643867) (lf 12550643867)) (node (lf 1564735) (lf 846758101054357524) (lf 1564735) (lf 1564735)) (lf 16846315739) (lf 123154966577168)) (node (node (lf 98967120789636) (lf 1004423677276291154) (lf 98967120789636) (lf 98967120789636)) (node (lf 6241755149) (lf 9003001990056021557284) (lf 6241755149) (lf 6241755149)) (lf 3162411) (lf 810733699129049116))) (node (node (node (lf 303109) (lf 1135019264605519916) (lf 303109) (lf 303109)) (node (lf 29140480991253) (lf 74774039101448) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241869901) (lf 972886378411655238) (lf 6241869901) (lf 6241869901)) (lf 95668450738200)) (node (node (lf 10035389081661512728588) (lf 122604673957896) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 35737953443865) (lf 115454224498700) (lf 35737953443865) (lf 35737953443865)) (lf 13429720636300764741676) (lf 123157383241780)) (node (node (lf 121508719730837) (lf 860290894061338662) (lf 121508719730837) (lf 121508719730837)) (node (lf 630857) (lf 1098959680724369428) (lf 630857) (lf 630857)) (lf 139105000128700) (lf 100059182366744)) (node (node (lf 100066766635142) (lf 846751500762972168) (lf 100066766635142) (lf 100066766635142)) (node (lf 44535523123217) (lf 972868786225610790) (lf 44535523123217) (lf 44535523123217)) (lf 3391803) (lf 1008918477186629660))) (node (node (node (lf 13355835527) (lf 927840484519837748) (lf 13355835527) (lf 13355835527)) (node (lf 103915996995749) (lf 891794094777597964) (lf 103915996995749) (lf 103915996995749)) (lf 139103053652125) (lf 837759151358033948)) (node (node (lf 1946361877) (lf 111063492804620) (lf 1946361877) (lf 1946361877)) (node (lf 9224227824150620029082) (lf 7748371182666264117268) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16309182643) (lf 138549404860480)) (node (node (lf 1826971) (lf 1004403883919212594) (lf 1826971) (lf 1826971)) (node (lf 48933166964745) (lf 9002776810074652622884) (lf 48933166964745) (lf 48933166964745)) (lf 3187075) (lf 918834384642424856)) (node (node (lf 8633913991695749628042) (lf 666607518889443336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 761939) (lf 93465736773674) (lf 761939) (lf 761939)) (lf 3293511) (lf 98960341893160))) (node (node (node (lf 79174032212100) (lf 123157785083962) (lf 79174032212100) (lf 79174032212100)) (node (lf 6936804533563976614036) (lf 990882084149297164) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 123709958062240) (lf 113262784528424)) (node (node (lf 12282159239) (lf 860290892853379092) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311925) (lf 6936777493816350752788) (lf 68723839311925) (lf 68723839311925)) (lf 2023641) (lf 7526974222785304559632)) (node (node (lf 303139) (lf 1004421476776607804) (lf 303139) (lf 303139)) (node (lf 8634004080183119200394) (lf 846766895268331556) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3424537) (lf 123159127375896)) (node (node (lf 11745452199) (lf 6936741458422261956616) (lf 11745452199) (lf 11745452199)) (node (lf 119311441748167) (lf 7305757431078695960632) (lf 119311441748167) (lf 119311441748167)) (lf 3514795) (lf 123159127375912))))))
set_option maxRecDepth 524288 in
private def p17901 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x187628784248c3705e423f4619808a068202ac05500ae05aa30bc14d0b19185605580c08c27036426f822a8c230cec654460f992a312a2ffc46919c117f628c85588bf3062466e4333864e330a190c3210665173e0f88cb0866f07ac642403b807631c2108c185042107ee190833683a70c9c0fd41838306074a0e8c18303a10a3e192828e836b06040da41b3830206ca0fec32703f907e619381f8832b05fc0ca419782fe065a10bc185042d084e0c2821286630c84198432f86420cba213c469084d16e62e785b88b63173c2d845858b9e16120a6c5ff029916262ff85888bd317fc2f445c38bfe17e22bbc5ff0aed160e2ff85828017170c00545978b86165a2b8c5c30ae1159e2e185668adf17f42b745ad8c2216b22d2c6110b4917be30b85ee8c07187c30e45f58c3e17d22dfc61f0b7d158631085608be318842f845e78c42179a2dec6210b79180630786128b77183c2dd45ed8c2a17b22b5c6150ad517ae30d85ea89131864244455d8c3215722a6c6250a991636311854c89131804244458b8c0612220a6c58d029915862c5814c80171584005455d8aba002a191c3ab07010b2e19182ca859b0c8c166442588d210921fdc46b07f50ff623583fc876311b41d84871831621c266ac32919bd33460c48cd0999f062c66b4ccb8652332a257c33d19a9022e257808a994b137c6524c7d893631f2649c323192506660228198840b0cb4102419b830e066a0ebc18b03ad076e0c581da83b3062c0ec438386760e0a1bec33b06f90dee19d837a98b7063462d43b588ea0ed21d9c47507650ee623a83b885470cac15142a786560a9a154c32b05510f3e19e83ce85c70ca417142dd86520b7216dc32905b506fe0c481be83bb062c0ee4c5d83163172112c18d044908a60c6822887af0cf41eb43d1867a0f420dcc18903710d4619c8350882711cc209441188e61042207c473081d0a8619582a0854b0cac152422d831a08b2113c18d044d08ae0c6822a83bf062c0ef434f86720d3a1a5c33906950d3619c834c86ff0cec1bf438186760e021eac33d07a9102e239840a881b11cc206447b88de11ea21dc471087510de2388436887311c421c411d8676047223cc46f08f111f6237847c86a70ce41a94cc1867a333a63ac18b198131be2398c6e98d70cac63a4bc1831231aa5dec13f010915fe30b857e96670fcc5be4aeb95d62bb41f58bc08b3b185c2ce45b58c2e16d2574cae9177921c6100808d03b50d4e03283528fdf00540ce47e9803a06f23b3c3e907c20fcc599475d8ece1d7439a82b50fd11d7615f875c8ecf1d9c43882b70fdd0f4e19e83d295d70fa41f98aea95d30f841f98ae899cb061c0ce800d037d338e0b782eb022e04ba670c11b0a2a0f242124cdf8a3a0b7266ec1ff03b1336e2d985d099b3153c29e43d389be0f4a5decaed07c62ef21e9c0d907a5335e19d84b509290b7e19482de99ab034c1ea4cd3802a007403d4cd180b206fa667c47108e60f3a10ac1850429333619e80d307a5332e28e82de99930cf41e9475d8eba0acc3b34cc78cfe193c15f86d68c9b193415f86d4998b010404041bb831206ea661c0a903f90b8619482e0828b047c0a24cc1896a02540ee4cbf8306021c0e94cbd8e361edc04b882e997732ec087810b14b532ee553810914cd32e66348568996f27f4577810b1795022e0c1808b03a517662fe85d88af7170c2bd4a45948a0f845274cb581c604ba199c55b0665067e0c3827d033d32ce1cb8499068132160438c849963126c2568183010e31f40e88caf98d2163a656c5170ab132ae28085589953081404780b906fd16ce30c85b2833f01140cf4ca78166031a652c0d907ad328e019834100ea15962b285d2994300cc1a04c9f8522317a64ec3a11581326e2e285a78c42169a64cc15502ce031a28bc5190a2e12520dec1890379317e0c48c5e9887310c1c8838f1589310e62183a115710ede23a80b9076d325e51f83a1138532561ce839f1589312e56183a11895324e28a811b0595324619485250ab1052623883290a4e15620a3c147029e052263fc48918fe1302647c2bf056e21ca646c077191716442b2c61b0ac9322628e8558990f181c2c94c85805a0e6c05e809e9907157c2e84c81954e0e6460b4c7f8c0a18643004c7d82fe00dc0f8819698f712b40f584be98f30d042608c778baa181e30a860698eb13ec08182a48bc3178430c85d098e707c45534c71893e095c0cb4c6f89f6040c20745798c1e15e2078c5e10c3215a2075c4fd0ab10216078801101d5020e042800d010511fe237847e98db13fc2ac40cf8676033a635c29700c206fa067c4b5012a0dfa066c0cf019a05aa5fac18d04d22fd2632c475076d177e2fe85de8b3f31942cf45dd8c3217822afc55f0bb9179630885e498d318642cf4199830e09c40cc4c6789821784632c6190c09166e30d859a8b3318642cc419d830e06720d0c187034115d6308857498c705dc0a14c6181fe03ec01443a38976026c1d14c5f80ca06fa19ac32106693176046820103bd316e12e80d104512fd606884d50451047608e812107012fae1f783df183d064e0bf819296c7316c5f58b63170608cc5fa4c5b98b60924118824516d52d8e11b824d16c52fae5f58c5b98b608f41298b6098b72df411c8bf297d72db45f5824118111c961e083bb0e49) (ReplayFast.packedGroup 6 0x33fa518c4510c45285650e83e11429229e1b18355146122960ac815102850f3600c80fd07991c9602f816a8e471c9439183bf114d1e0e452841d0f0502c60bb80b102d5355e50089c3147e173c4f548d791ae08fc12b8bf891af235c5984b259aae090411f8b249aaf2c0412b8bf68f3f1364115465382e6044a328c6510ca61252394c72901c6037c3a747298e5203843cf4d5582ee329a6a9c98f1a5e25726a8c4c90429353e12b8243123d353613c819a9a97352c48f825112c1352e11f823b124d35260a084649a7b11cc23a8d3c91df010c0ce42178b6606142448217095223ba6a3cd47046609144b04d4792d208e44af4d4583fe08226a1c01f001e03a26a0c22f010934fe1d78d309a5704fc23784711a5506860228277034134f648d8353125116362c683b09a7711bc69cc473084134de2398475129a0d4c4c54d3588de11c422188aa9a67135406882690455166625085989a63014c25383469a5f11c423a8d2d812a12d41c14d2b8a761192694c47308e23292076c0d101d933be0568cee8bd317a429a4d2787b2238c689c47308e2344a68cc3e111c533062698cc09a27034c1e84ca5867a3292686c26b033532fe02d834c85c3149c09282e08a6f156c2878536996301941a84c67829e32c2477c2c703b923ae0f18a0491d312ac4a048e1896a0e0246fc1ff037901a6034809c91bb02241c9809e91b713cc21048d784822c122e5c0890956172a46ac4ad03d632fa469c291037d172e1c9836c8b3713ec2e54599807e065a2c8c08909560e4c633836c836b032c11c821711de065a003c8d5000e08bc1198d1311ad001e00388db011623a4250803f0f1e0f7c47084d307ce23942838d0d11ae237414681c1094e014c0ca81b50b361642045c27b065204fc69340078a0a346401f84a1032e163c63485b30116234c2ee85990f1e235c14681c1000e08542438485098a13340da88e1000a237a003c78f0012001c06581b511c2120c26988df895e108c1b7838f11d5022e3c782c90116237c694828d11ae141c47283e707b223a447084d3085212ba694c2130422121c004818291df16cc2c748c9919a24f43c7803f09422354464823f019223bc46b828d038206542c785990b66085424284cd036a2384024805311ba24ec1f588e499ef05bc67b4d278a760c62692c38f09561302477c3f307d623bc28388e49a3307bc4754d158012085a42ac2ed101d21263c781810aa60cac19684e10a6614fc4248c7f035a21524a2c329063506ce2cc81b2928712b425f493d927a23244a583e311c112f625684bc927b0cac5fa894b11c20f8447748d391a622dc46f49198f4616842b78d0e8bbf065428a83408b17177c2c548f581a208b2468c429079d1f7668a87dc916f0ca4196880b896a02540ef478f90161e3a38fc72511420ef438f480b86560cb40dd478f927a23d43c78919101608bc68c8943094200fc0cb85950bb222dc4a1839911a125062c98607097d22de1a0835506c6250467d88b6927b251449e4d2387fe348602d83509a3f10a42304d1b8c02138a68cc78f1a3624624a2c3eb0a0625124a5c3290656252606c84df045916c630384bc8ad715ac04f454d8b62153249fc1d7001e06723c7c80b0f1e09dc47a8279127b0fcc4a5478f91a224fc4a48d19127a05540ae832b1a3a23d40a0812b0f1e1e4415987849a3b01140ce494983e6252268cc80b04e609c468c894a9a230bac42c4d0f810e028a3d1c2c9095a32fa2b5c56b0b251e763cf879d05da1e8a686c3ff199924ee1ff83509017343c49d8d0d1015343e0cd89190656343c405c32b1a22066c48c880b1a3725240f888d09a330fcc47a4d1186560b146888d151279345e26984ae9a2b345415982b70e9d345639782b50fbd344e19582c49a23343449d832b1a222464687c2331a1d3446686893b065634444a582371a1d3446686893b0656067c47a82351a1f0b1449e4d0d86520cac11382251a02135400888f50342252c12b8918832714540c943cd869e0f3420944d989ba1362685cb111836095c5b94c8b811e0e9203cc031038e127c126807919160652638cc7103f50b2e08b8511059511ee0bc847a9a1305ec23f4c6189de03e4147421b98c200a410d82a49a0f286c0858b168b97040c20940d781ae03540b545a5823e0c340a045a38652047c0b541f581720ee20e9c1cf05d207d42d185a50b4e172c0e985490669332e08f8cca996b04642218cb49a0b01bc08a4d0389660772680c0d1044933fe08184108b7316e42a64437867a0cec21b4cfd813e15c42ed4cfb80b6331261ac04100aa00a258ecc3507e62c7267cc04101d933de19a81310b121732110c1b7044200a2166c11705f20b3267ac16b05360812679c4c119e315c430644d989b21562677c4c303a533b628d844f0a85335e1828cd6859b14441664ceb8ab614de19a85370bd3180c2e3458d8bd21632674c4590c4914562cb85da884f14541b5842699cf31841534ce18a4e10ea66fc1f11525161e54b81f117c502fe2c380be99bb01640de414b82960b3266bc55b0669330e03880c09963056c0634ca9823211142878426990f07c463e8c87098132560bc845b08f932160928527087131c62bb85cc98971174311462582f611f2311c17908f9160e2c185cc8c430f24212461f898607f22c3c5750b0d)) (q (ReplayFast.packedGroup 6 0x27429e411d9ac614fc04ec519023900ee29c81370ab210240b5400791de14ac0948553116e1a9c003853d0a7e04fc18988c9007625444ad88f912b20e6c12b81f1102100ee464803703c6021c04e85710ade18342ca803b093212f201dc911007626ca003c8b702c605742ab850309ca103c43f845706ee001c0a1487f957a0f52353c91d119a24ac499839b093221fa003c0070d4e07c46e3c1e312b12fbe5f78c2304822dda6e2c4f3082136a624583d500320d3a608cda91821370e13783169b830624102447b88b611ea6c4c05f069915360ba833488db11b419384c30a9a07f234ac6950d2e00a242ac34b06a2017c632480d901a215440a437b89620dea309c10319fe31bc6bb86129b03146c6c04d7d89f236221e6c4f70799332e27d8d7c86230c446654849892e2122034c02d00d136fe23a8caa99eb0cb467a4dbd857e20a26d8cbb50fa1310e6218a85872e2a125efcbdf072e0e845524bdf98320e645544b5583e22d3a55ec011003202023d5ca710f552a3e5aa8bdf158a078c5c74a75839216742e44a7194e229d2542c399070e2af2538c1f303d207bc5384a75950a29d40f28a8e950b07c45424d8d9b1a31ba65cc0130036020259ac76707d60f6459a454189d2150254ac819034a20122c1c1150b060cba53dca951b62079c53d83e115052a560f681e1152a0f8454e4c8d95be32345724adf87c20fcc56f45878b0e32e266fccdf16a12f7e5aa8bde9b7710644004cdf969e07ac5394b5596aa079466f4b5594f207ac5aa4db983da2a6a5dac8290566206a3b0c2bf05661d823f5c7370fe20ad43f54b5993be0fcc52849fb93f62dec5ac89ee93f72ed45ac81c113f52ed650d81c317692d660e381c516992d465bd8aa903c62f3253ec1f114f92a160f581f316a126ee6dc89ba94fb070c54245878b0e2d640f58a7c9b7307ac0f889e299732f8c56681e317311ece19b8cb919ad1e5e3cb87b29b6f01cc08a4db581be338a3d4c7a913c20fac52647a987e60fa44ed45a18f5216826d8cb5f07c22d5a523c3ef07be291a2efc03f0942177a589cb1907c22c4a28ac5990a2a34d2148c28905220a1a6d6c3f307c6307a679cbb503ca2e8a4ecccf313b20f844f04cf387e60f8c5234c8d87c62e520cac1c303292ece1cb8da09763285c5bb81c31765228e45184190ee12ac61758ab093ef27dc5d84b4991120afc3b749f7969227dc4f54b49838a071c5a44bb197622dcc0e18a1293ef07044fb49bb937607944dc4a8583ca2a12475c9c711d627ba0cac04b0329161e0f28586832b00c4646819498ab0f641f48a46989f313c1ec83e918a9313e62c83e1189d21fe01c887e89bf137c6d6427f84fe14ec142487f895a07ac0438cf3013d1ece43f87b2970327f40f289e490ff21fc17a882a9563045c67b47ab95622f4c0f18b808b5b2b1461781e717bd0a3e0b98656832712840c941f9851e16b40fc47979b621eac17487969b6713a42854db186020bac4114daf82a2058406345b788b20eaa179c36b15710bc617882f30f6916b62d685b69b5b03641ea4dab889e14f26d4c359143930f661e83591481053e0a7847c9b4f27b41ae8b868f5315bc04f477f8ee21dfc1dd877a88d70bb43d4432588d60c926d2c0b3076930e64538a3d06b230e243bc0f701ea21da6d1c2e705fa0bfc3d64da1893215926cfc05f069d0246048816a9b3b31641268b989133226444a83bb111536360818d8d0551366e22e86249b2f365c2be4d99802e0d3a02bc057020932d617e8cb49b2f04642b04d9582a2103a350c33d0672166c35040ff854a0a8c07f81bc9b27107c67f4d91823e0c3410c82de881706240c682a28203103c2058101069d363e19e8339081536360c6833d09be12526c5c63b0c7a1252353c6a50d4e12526c4c21d05492da61218b689b0f018c15440fd882203f42054d85906a21041dd883c864b14441924b67877e0f0441c48d782060aa207cc0f907f516e646b8b9115ba090c5b34325864a13bc2dc8c6081fb03f41ea4d8382b20aa2592c5830ca52b6e5928ada9b03113c21c4b8b971628fa6bfc12502460f526bec103054d2f7601f819497ab006403e45b187c22f720c9c03f0325164e2d8859297170d6461d4a0197aa0d64500432182de0c1419045f58bea171a0c9c1931a692d9603081be95b72e2c56d824316c9184e30982a89af735ec1b0836513d535ee4f68363171935e609282e29aef01940de440580c610141a84d75801e005c0404d73972208dc5b34d7185761f326b5cd6b13c935be1c78ca09adb0d5c5c24d6b86b22dba412c7d30f9e0d143ea40d7868a0ff2052c0e10225028606b83d68003029400080a08f331e6417588248acb00cc03b8565194135a66b482ff05ce20926b4c81f05e620b26b3c83f10420bb44144d6382ee05026adc05b069d31e610b85d0836b13340da48e9871623a248cc1f3123108860c68220927b126463c4007927a001a308c32d0c2132261948c889a4b126469247a383d21e8a213c11b084d34d62508d6299af07ac6ad4447888e34d2165c2f9059505fe0b78cd6807705fc01d4d6581660ee26b1c03f068135866b08d630da20bac3344d6385da0c1432f4d618d921b7c17c86609abf0c5c18e8d5d823e0b8a6adc087095a0742034c08900d215726acc045027e09dc0774cff89f6) (ReplayFast.packedGroup 6 0x14be2798d8e8137026c34942f386760e920a7c6d50c620cec625814f0cc61b6404c82f2886f114421b452d89e6107c6c7451382e2191a272c339067602e41da44cb86720cec1da44a5989a0f8462b4437824210da251c2191b2d116627a80fe885f136c1e74423860a013a1e1c04f1b4634421d4cc1b1722091461843878ab210c4051436f8bda0f0a18fc4f31a410ac615d82b10fcd0b0627d8d8c84232cec57082411611036609680d918dd083e2728494841b2c741f583e9164107461848880836b06d459c83e9167d06d61f583f318b106c66e48ac907c22b3a0d7c39900720d020d6c45908f106a60d4838707222b020d4cc4107322aea0c1c2c91a2a060a059c0b318c9069e20f8d08826304c40d3870100e61bd20d3c07100de1cb2098c7cf0e1601b43a2412d89f6235a08dc42f024d041e04a84b503b5028e26b83d4811710a41ea4051822e0be4098404f8f3a368c17887a68093216443182e91029002e4d48329035226b40058963129634cc4cd83e31215002e0058955095a12643c788e5074200e40f58087009224bc02781291a1e15a42b78c690b2a235466b808b032d013e005895511ca0124497804f12fa021c0f58039074212b424c878f00a231a446a8cd70116250463e408b8302083c1068489035e1572028c3290b1e18140cb899f045e14ac18c404f8f4608e4634858f18f9012647280390742002c4aa81a9135a12640248129009e25f4095819f1215013e1948279062901260f583291a1e24642b8897d0c1a09e44cf852b062d002e005803911c9002e005897d065a0ca4405898d071e06a44d6849900922394027819f125d013e04481f3095608e463e8c870b1e16542ee856f06de028c21182f91a2e06d44cd4049801625f419683291016263448580c904760e3c24c878f030223940f980890256028c2b4856f0aba1654024804b032e230c021892e80170cb4194880b035226b4045890b0016251429d83f11349002e0d489ad065a0ca4405898d0f1e2394045890b00160e3c457816302ce0c7c0aa815d0252050c29d812d0a8e0a340d6804f03e20c5c13c892e809f08d414680c9011200e41c784ab0932060405185690ada15c42d985dd091215742bc85bb0c1a08441b785cb0a26132c028804f034e0394692811b0986041c1608616825b14ec1948dc280170cb4194880b0116242c06488e5131a0e3c0d489ad0f1e129c4c3812d0a76251400581b1035e06b2005c32d0652202c4c6808900720e3c255878f0302002c2f183e306de172c4cd8423075a36a40ec41ad86560cb4425845b109904b648588e50f1e05540ae832b065a0ea40a189a5025a1e6c0d687a4811706a44d6855302ba022c21c89a51a2e0f7c4cd41a989321e3c0c088af06520c7c19683e107e60fbc4cd890b134a252c06989630992373c2cf892f007e06a44aa880b131a2394255838f011223a463e81f1190e163c2ca852d0a5e1774244856f0b96129c25284a3013e02ac2c641a98b3e24bc01f83f312160fbc4d283e11336034c4a589631b9e132424c878f030212b40f281970b1e31a42d984890ec6354400481d103520cac3e447638f1e06b466b88e48b3f23941f9890b07de26941f0899b01a635644be85331296258c24c83a103e61d8c4c688b712aa267c2cf87a28ec70fcc48583ef134a0f844cd80d31ab225f40f98039074214cc2a984e10a7e252c4b18dcf099212643c7818102c6059c0aa815d065612ac0448d250b22212463f893d0c160eb413884a70ade151c4c38d5b013e0a34461806f0ec5373e120823d125e35644be4dad86aa2ad2116c4d90459080e10181bc8123156c08c844519ed02360eb808d01212c4e21583ce91d3126c4744a9b9b5a2c4a115c48b045603fa266c4df0b35032e06584cc95032a040f08a9a872b0e5c1ca4dcd83e629ca443c887107e0bb4410488786060ba44434dcb87320e845c74dc987b20fa45654c9d872e3272474c1f111d137060c58dc09b2f13d415242c18ab60b024d8c0350256028a4d3c3290656097411243958c1e0e641ca8ad0819b033467c499f895a1302487c90f136233044cf83d90a06269a487c3f307c2365c4874cfd99fa32826cbcd13133d044e6cb81129b2b113c23c4d81801a0d3a682c1250a4e0b7a269c2bf1001133e46684d3099e340e0b1840e99c313cc2ac4cc389e60402657c47f09e6365204ec09d092931c6279840e8877056c21d48e991d231f25c9c12519c1053e227814f1b01147e28f8523092909960ff8d7681db099407644f789ee12524d9c01901d1098609f8261010925c655e80e88087010c04044cd899a08524b7c71f113d256e19584f50ab1238604a88e08e5f01941a747038e0601bc39749598ea201b438a4951995e065a488c72100da1dca37bc07300e21bda47cc2d51a05089e26c822689af136c26b855891bb0f845c9471b8ede1c6c03687f68bdb17b42ea48cd89a2133c2ac487f8a3a0b8a353c175077e330a06dc2df01b6149c29083ce8c3f02b430f454792e225bc0b5451989e2125225ec175097903c646e80f10b9512f663880c088af05c468244098a8e07ea1bcc3790769047647780c6800f001c01dc45f0755001e0bb80b31aca355402d833918ca11d46cd80bb1a42001c662803b09e603ac2fe8cad0a3602760108380807705dc08e803b0286))) (q (q (ReplayFast.packedGroup 6 0x5bc048809b0a6e00dc120849f12a2235220bc18d0312062c16e82db0a9e360a1d8c18703161eaa1bfc1c51695077e161807b831a0624151402180f60084342407b83be081c0108637004201ec352865700da0ce219ec87f062901ee0ef820700f50b360c6818b1ab900860ef802105990cee19d865b05d61a3a19dc2e90602197a19cc1870316198a0fec6910dbe0bdc364402183fa00842478189031608140a9847d066311341c183a480f7006c009807a859b077c0fe82cd091e00841bf8c4285e7058410242cd83be081c0ef86e30c6a006c0c3818b0026178433d869900e2198a0fec0b91b81077e0ef86b5067e1ac20efc1df0b6e1ae20efc3310d760bcc32e831b00461a2435781fd0ab61adc08c84450bc618b419c8493004a061c0c583d502fe077c29b85cd0b8e07ac0f885890c062d5c09783e505990ce635781730c7d0cc664a86b883bf07f4357855b01221adc01186ad03be1ae2179c18b03fa1a240c387aa83fb1a2435782e906060bec35686bb03fa1aaa166c4450bc9008e092802283fb06340c5830f19a9077e1c2816f05d60cd42e285bd0b9a162408b80bb19d21aec28882cd03be33dc6758ce303d6335c04380350b41077e67484490d7506a600a8cac81af0d142f385f10762152c06b419589420d8c0ca40f987fe32c2060c767029e109a04dc55b0bd20cc203fcc3900fb0d941b08357145901ae17f87c080a3005429085250929009e17c8862804706340c5852705c500765b78b71075e2dca00ac0270182008c0358051003a005404081de80a301f419c86c50c66359410386e70d6602b426181a503fa16ac2da8c610dd214b437640278176008c00e806b002a01fc01381df0d89009e20b8015003a02ec03f81a90182008c03581bf00fa0bcc04d89f1034a1acc0288503004d026e20b8015003a02ec03f81a90a0e026c013c417002a007405d807f00fa009c19e81750dda14b432486e910ee045427789d90afa03a42f8843701f21baa179c023002a007405d807f03bf105c0d4807d0672142421140c1804601ac33981df0c5219e406083bf05e5030633c863900fa105c07a845702e216042ba80c10c2a029c265867e83bf0ce46b2867f082e007400a808103521424318402380d6077c19d864d003a06fc103807d004e008c24680150cf21b1435981a50fde1a540ed83c599e62d0a19dc41700ce0cea0efc1df0c721244324406b80d6005420b801d01020cee28481a883bf077c319806d0cf1077e039806f0c5101ae04d806b078a191c3f484e519a60ce419e859b03be0cec2258073092301c4313444b80fa0ce4211c423141d0cee32486e901ee0cea1e2ccd306720cf42cd807d0922123407981610996077c19d86510c4e193c324807108950cee0b9833b00e601b4319433b80fa105c19c833b141e284408a85810aea108c37383af0c2a18ca0efccd300fa0ce431c86290cf215b42fb406b80d60ce46b2807d003a005431e86a10cda1a74040869700e6112a035c015003a02043f780bb00fa008c246820703b61fa40ef864d0cf219244fd89f700d60e5c65985d30bd60f12326c35900fa0ce41b18c0a8c6301f419c833b141e28441d78a128bef01bc507444b868a283a211c3551425077e5c08a1a817f13bc07c407d83be01f4248848d06721fbc31c86590a5a02fc328864f068a112c0e28071038e189c2118b468897077c246807d092219642968651017e193c1a28015003a020419c833d145e0f2419f83df0caa112c2268a3285e702fc33f41df8c9201f603e8679057e026a03ec4170ce206a42fb807d05e614b43188023091a081c0ef809b057e140c33a856d0cde19340e7866c8ce3007400a80808bef026c15f868680fb082400e801500fa0ce42728051056a0afc66385f70c5219e41df834500de28b2331c9bb11d5193619c833d17ae0f845ed463181360ad415f867301360aec15f86710cc6026c15f82c70c9a18c2331c339067a166c04d82bf06762e4c05d8663075a1a0c3408cd30cf215b403783c9145d198e04d82bb057e0b1c33186310ce1198e272867e8c9b081c314464789ea0a9a089c46901be044a318c7e90cea08642cf46178c2e2afa07cc3c901f1185e1f08ac68bef0ce419e86810b3619ca236c4ef034a11b22f6c305012114be1f483d9183d105e2978419082e1922297c4150a5e12442468651083a1ba22f2c50f0ab614d22f1c09719ed1786103807e8b77057c2ac459f85560a8a2c7c4a117b90a8e27a82a28b1b0d541d781af0bc2172a2bcc11f05b5108e10387e88787108c1e1456d8d020d1433f456989560e3c25f41a9867230e419d83a503521b922aec4991add154e24c81eb097e31dc65045138a9e142a225c64d0cf9109e59d83e318a10e8e1ac8ab285e70ce419d8da4829f105459a409b85e6026a05fc33906760eca04dc6d5067e1b4a028c20700a1026614c81be80a3139436b863106760cf417986d5077a01443658b930db20dac04d833b1571014636e863109ca1b5c17986d5077a01440a786e080a3014436e863109ca1b5c17986d5077a188c331809908962b0a028c6dd0c62139436b82f30daa02fc370851300a102fe31886d5077a053a028c43d09ca1b5c1de80ab0746198c04c80bf00a10e8e21e84e50dae0ef421b86d906d6109c2fb85e507461a4a028c09900a1) (ReplayFast.packedGroup 6 0xf564d1825712590e7e1cf891711e6090447d439f9a9e259c11f8938873b0e741cf88ec878b11bc23884470f7e10fc3e143b1889e18921c9c33b0a150e3623587ae871710743bd436b95a6078c5f4433b89ce00d2160c2c11aee33fa19cc25715f90cce279850a864307ac5d04221888a0882178cc650766054c23f841f06a1006e00d866a828705740aa8142824311540908c6285cf1d2420c884280c7018c3924029816e00a2171cc4b10010b36238845301d633642ac4221823218742fa8320843735dc1db872e841f162c1a341df94960d8c62340e181c20aec20c80f7164a0cba00ac015041d027600a809c831b005428f416f802a13da0a6c0150a3104be00a8ce681e3005410d4097802a0882048c015186901ee00a8516805300540144035802a1252011c4db08560f5a00dc02103ee08240c680130926123c00d82b71b15006e009801b00f602ec011818d0f1e009417280210d22024404b865b02de0cbc2e485c50b6a169c630861f0d3e1a6c23980b3006a146c6704035802a124c247814d0139008e01282e500420c3418780230cb61aa4351869102de05fc22285ed0a6e04642e685c50b12170c2d3812f1952187c01a80f080f70634009802505ca00840fb868b055e08243488091062a196c011816f0d460cbc03d85cc831b004c0c681890d1a077c19982a283bf004c0ef868c812f0094048831a80f7162404b401b80420694009868d00360ccc03d401b802606240c68021034a1a34151801300420694161868c8027004c199807b004206240c5833b05e2064467981a50d79004e01081f70412006c00981a5059a10540ef8d090d8d0b360c3818b0a12161a009c013030e06240c58b41169a07ac537401b8026061c0c4801b168601ec16682e7057e190a00dc0210026069400d82e3059a190c15f82f085c700840fb818d0312062c171401b804206940fb8209002606340c4801b054232e46d7401b8042061c0c582cd0d82190c0e782bf169d004e00d801306d6020419c436b8312062c0e18a7d1752078c5454333804207dc199820886770cec32182bd0d790cee15b82af0c810cce0488025031a06241628315063a13d4154816519110c460b9858285e3061c0c58cde85c70a8407f81590a9e0b8a173c021030e06240c581a505660f12166c021030e06240c586c30c8a069415b83c4859705742dd428f89321632146c473099d07f6391896e83a702ac35341cb8586128a0b6c4db1625052e20f8cae822f03444d340a985ce0bc204bc16f1969024600a80a9012e124c2478091192a188c228809d188632e419c83630dc5024604b817701220094010818d03121bc436d81170b9217142ce85a702961bbc677861f039e069436786c7059a0c342a786bf05520ae40c88daf00ce072a0a5c01b002602046534117804a0b942ad828e8153025c0c3818b151d025e00a8493091e1a9464a8a3101521a62048c02101220e246cd8097039e1a9204bc3891b36063418886ce812300840fb8209031a0c4401283131b36001c35f802505ca008436786db0dde0ae467785a90b4e16fc2e2828f065e15140a54025804a0ec404b4025812e00840488025189606340c58cd50d9e073c08b40978122025c012414d99d21a9208bc187031629c408b409798961a92048c0910cc2025c04883b10cb5025e0c6818b004a335419d4091802a07f40128493091e024467480970d32189422780a9813a310a04bc025031a062c66a818714e20b2c010818b039e0bd45e94091812e06340c5802519aa18ac048862e812f0dac0c6818b004a33540c380970f561a3a04bc39307160dac04b811908d200840b680a9064e074c2b0814d071a17142d785c10d1a15341978c930a920a3419941d3831a062420b868d025a074a1c9c1fd07260f5220bc0f50c750f56012818d0316335467686cc87270e2c04b81fd004a33b435141d38d3e03dc31d409782da008405481870316025c53881d2871b00840548327031a06242b085c50b3e0cba1c5c18d0316009466a86c901221a421b5c36b05d60bd4348436b831a062c0128cd506761b220fec6a5031a062c0128cd503fa0b2e364833b076107f60488666822f061c0c58db916b902460c3818b05ea1eaa012c091022e00940c6818b06060c2c0fe85790cc1045e012818d03161b7c04882e906021b442bc866881230ec4012c389004a024416581291ac21aa4348868f0d4a156c0bf816f0a22045c31285cd0b8e10f422685890b86180c29a812f0d460f9421242cb804a196c64a86a4804b0b2c012836907121a6435180b306d61a6a1c4c02103ee0822165c691004a0244354868f0d32156c17682cb07120e341c58ab1186e1a94228865a859730bc1c98aac804b1a9416580910d221aa432d868f05da06340c480210cd6105c0d2868d025a1a7c00a8493004a123c64a8a3107aa027435183c91855105e00a8493091e06245dc8c9514620272147c28f06690b2e35286a9012204a46b0802103ee06340c386910d1e156c0bf85110b9a17142e385890b7a180c16582090c4a10f4671853501ba090c27082870d150246354818d03160b6c08f80910cb5026e01c8d0e8123024418286908123008404d8091034a19aa04dc4170d1902460c48187168a06345d5818b174a0b6c08f82dd0a1a008c16386910cd61a8c32d82b3088a)) (q (ReplayFast.packedGroup 6 0xf641f58cc1121234ac13a897b02be25b20b4c0ef08de11cc436403798fa00dc2b5416590f20694428415f873a243c695855108e6057c0b282310ed609a427482df0f020bb43b2416588de11cc269889a806334ec01882ab0aaa142c0b28d3b118a33041ec88c082cb11bc69c855500620aac285803102ca071c11d8503069a26ac0c988e682cb06040b2893102d20f641674169830205944988031055608dc1ee892c82cb06040b2850307e624e20b2c181059e140c2294157817a0e64651403182ca14240b282e3030224c446280310b2a09f4077858f0b32070c4a389ab03ca35144ab40319326060449888c5069a00c40b481570bb214144d7849f018e11bc23a871f06810d36212844513110b8e0b2823b05c6141446342e385c60fb445842e39a260f6c46042cf925a344c479427d82d2055c063423d87d60fa448b83d91a26268a11dc23b08de11cc451423b86be0d9c105c425130905961058164846f1554660850a84170f8c4b68cc107e625d20b2c16902ca055c0af88fd0416151c47e8d1312da140c1f089748417344c1ec896c8303060410585551a76142a105c18102d205940ab815f1982082c4b6823704fa140c1a988fc846f082c0c0816902ca055c0af85030a8e08c40cf83d68417140c11b820b198206044ce823b033e108a11dc0ef08e611c43aa83c90ea508de105818104fa140c211890d118a09e44bf815702d2057c0a088e7018e264c095845084170e74487846f02ae057c238820b021e067c118827909d23522118c0ef08de1d5a105c19f198223041ee88b08303066c13581570332057c0a08273073a243c2a8846f08e214fc23240ef830208c468682cf047a08c4117839d121e03bc5de842681df0f6411b82310302082c117839d121e11bc238896512620b8c486813f01a2118c07789ab070a239c00681f1069a234c4c48445088108de118820b045e0e74487823b046e259448680d1027e039a11bc23b047a08dc21383db122d08de11b823084770b8c11e823b07ba0f52171c23d135e095c498419383e20e840c94231846208f62828180846308c411e82cf07b226ba167c509030108f61f08231846208ec49689a304a625ea11dc3c71982344c21342359a52259a0c0c181045e08d44ba823b12d2094c12a89230c3223f211dc181046a25d4118892304ae08dc47e4239803e077211ac18108e211cc105895f194a25b411a88fd02be05a40b28157073d08d60c0816902ca11bc239815702be067c4b9892311b207c428182e70a8d082e0c0820b047a08ec11c82350a0a105c47e4235859e245a105c20b045e08d4171819b1a950b8e11a8243030205a40b2815702be0b8c4ba8cc112da0e7e281835387ba151a171c2351a1a037410582e2846b082c0c08235046e23f468682e38a0a0e7a167c975033224e211bc39d121e04fc6a04235830225a44808235087e06644934235830214144b44181830208c6117819a830308dc0c085030462111a0c0c2370462060415c82bd073a243c695850311ce25fc4d581f30e8508c61ce890f046e33040c082ab02ca11cc2aa8475059e0b8c1e28235048a08c4695897b054e0fe41a98976846b08dc66082cf03020b8c1e2824b08e611d411a835312120fe448142e388ea07140e0892d116a0fe46ad8928859f060415c82bd08e61daa11bc22f059e08dc0688cf905c50f1649683f91a790b8e167818108ae09340e388c6830308bc1ce890f05c60b3c0c0893904922ef4493418185c60b3c11b80d1030208bc12682451a6e260c1ce890f027e11bc2388cf908c6231c4da88f1070a07c41ac8192846f08dc225896685c7140c1ce890f055608bc0b28555078a0a9426a82e301ba113c29d84ea85c706041ce890f198211cc1718931125a23cc69e8d2b07f2249c49a88cf03e61f52171c47308ea0aac2aa8165078a0a9c1a982a509aa08bc12284eb073a243c660822f08e614ec227897f12ee25ec1fc82e301090f160c08cc108e611d4118823506a633441e2890d1212240c45883f9021e1ce21e2c181046208d466882ab198211cc1258931125a34f41e283f90e7108d647b824b12350606155822f073a243c0c0844f059e14ec11a824b046611a447d423585560604227839d121e0b3c29d822f11e608d448f846989aa13aa167c2cf1272093c47942cf8496093448b4181855615540b281a3054e0604117839d121e11bc2388231046e1094234824d048a259c4c5898301a2340425384a1027e08a4167846508c626d4262895d0a560e1425681e518fd11a611884579a2624b4229c3e1127108c6155839d121e2fd46958d47123e08c44934451817a1bca227c44f08a223f4122890088a3092c1288968889f248c4798247124d0d3623984750699112e126891e846f08dc1198938884705a40b2815702be108a223c93104962432222c445118a0d744c940e78082039a21fc43f130608e44b3444586be0d6c45f4441928e23140e18192887f09041298960886f02f467e442788e211cc1cf8ca507aa2422212c47308ea0d2a1c6c38d0f71108e2a388c50212243220bc19f12450f5e28283c511fa043c45843c58216043445d439d873a10f41d5439d878a0e74237847107ae22aa1e2c3c5087a0e742a8846f107a225420b88690626150220bc46f0ef605cc23988a905f603821ebc4411159) (q (ReplayFast.packedGroup 6 0x1ff4085857506c20b5200ec207020e02cc17a81c91b5e32642838d091b8a0d1427c81bb0eba1fe44508559003913e60c58275096611ca1a2c541068a13e461f8367146913e61ad84f8868b30645c78c3b147e071c1a245418a8215840f88549156a0d9c4e0454986b60d742a445619b4e0d9c1ad89e88a8315842a0835f13d607c44e14541970a07c45594507831613fc1a383db0966076217ac18b0a820d2c27983da8393041c6ad83a51886072417a889d0fee2d2428381f885eb356c0c582d505ea14461b08355187d0b565c78c3b158a26540f68357185e14442b041c9820e310c1d28d5b00ce07342b3889d0fee213c67785ab0b3a2d2400e81c90aaa069416a827510e9159e2b385758aea13940f883611b5913961b084e48aeb15846b681f106ae2aca2b3c18b05eb13fc1ed8d7503ad0ba617a82e90f4e0bdc3da454b8a9607cc0f48a928a972ab40f58bce80eb152c2ba807507d62c5a03accb30bb6159c2c081eb150e120403a4581974632dc03ac04b00e915e65e38aa503d630622bac9fd143607ac4de42c189f60b0410586128adb23242b68dc7126515b60f581f1123915ae1b0889e88e70cac01a8473047603fa283c507181d158e52581c7173115865c68c4703e22b022acc55913f6070c0f88a868ab326f44f281f11435155e0f68aa88aab07bc0f88aa083f32dcc55281f1183104160d284c303f102360eb8105011915462a881f303ce2f322a8cc0703d62f122a6c9fd03d6286a2a5cbcb184207ac55342d98656040c27d816b05b20602096c12d0e5e33fa2a4c9ed0a8f07c44e2454596a215140f58b548a8b29cc0f28a8c861730846398b7684bf097c13582a485d30ba418187ac8603221c43e82f7112d0bd6180830b05ea22022a0cd9903ad137626e888d05ee21ea26ec30305d2221221bc4dd050106ce0d98437049a2cc229cc23b0069123e23982a48903123c240453786c62762296c3db062d14861d5844d1a59147e20381808a330f6c0d4831a893b127425084991741145e1f58b3c814302840c0451185aa0d1a283c3af182913e61ae8a4a83bf077c1b28361147d13de50d8359181d13961aa8b8685a70b4c04642d589660b5226cc5271af10dd61d283ab06ea1192082c01702090b5616a81d889af0b3c664403180620d42269c54f05a20aa2267c5390301132e02e81be84872df45b0824315ad128e0c08473037d0f5e14c8180842308441eb8b691735127e1f98ace892b1db420c889a8927236c05180c08923113c4ef810d1495123e65d89b7021a2712246c3e307e62b2a242ca6d07c22992240ccbb13790e461c88b28871f29ac1c78a6088ef04f423b817c88eb07d4696447389f200d2238c4b10301041600f810488df08ec62d42d385a605aa235c4dd0a511116222836306aa287a225c02500f6112a234c22d0505115e4de83591545114e6008363141911460678c42889f043c0848b38889713a429f40778066012c03b41b3886e2b7203bc0770aca158c24081b2888f04140b542579812095c5874445984e0d645104441829a06a221fc35506c62aac6ad89be8877093c5c14439831a0e0a219c4330e2110de125824f172110ce41a83bf1081109e2ab850a868b20043fc83450ffd08a611d822887ab0f542138ab703c62f62213c1e503e22a421c1c4b10705109621982ca884706942ad82b3082f29d40fd43f9831a10e2050c18d01410f6e194805103010f5e1088257047e2fea1eaca77171207ac5a943c596b629fc0f58b9c876b2b6c1ad85b8873f0e146848d84873b0ddc291843b07690e1e66783a486db07fc083435380c201740b5416580660e6421b410b865a0cac0b2878e80c7018c087810b15ad018e4f2810d139500c60188062844f00c4113434d80620e1a051c03101450d1e0188c6c811b00c4046422d806208b2066c03101990b8e018879e859f00c426b427d8062233213ac03112b502c601880b0847b00c4644423b8062136211bc0310b4502460188090846b00c467a405580620152118c0310bf908560188caa835300c40d440eb806203aa105c03119210606018855882d700c40b540a18062135c05041699b761cea0afc14d0a1503be0188063069d000e0048003013d00c601881811a76082a018c475006205a410a8d5b02be0e6401c80ef094208c448183550682176c2cb8c7d122508c61ce890f1a2612840af8215073200e40778d3b046a0d042ed85970b3231f40f682311a5625fc1ec897a846b11d40188d5b02be0d541b08988846334ec6898c4e842b05a44658d131a4e3464473850311e1082e0b482cf07b224c20b4c3e307e605a428183eb041505a611d803d02d2057c11b8cb30ba20fcc118898f1346085411a423b807a05a40af823719661754303849907e608c41b4823b1aa631ec478423b9a5e00f40b4815f046e32cc2ed85970ae208c40778cc112a6238c04381eb18fa26c44968d4d12f508de1f9823d13690856064815f07e611d40188d5b13160ebc0b480ef0abe16cc2ee8d3f046e253411d8214847b33044d04237890e121411b423b8516334211bc36d000a0d1a118c15f07320e5c476420b935e33044ce418191de00c20b4c15f006211cc23a835506c232fc4c4850307e6262a0afc15f1a76264a0afc20b02be0fe44c88cc11a2626641f9890682bf05a41ce890f047a) (ReplayFast.packedGroup 6 0x59c08e87d9193213a4063804112e1031e3c7827f12922a6c0e08adf126d029e2748013003601ec053853c815f0004009801b00f6050c05783471932004c6ba826f0762107c6908d6506fa058c6218db0815f13a4009801b00f614f4189830f014f14ac1178db3084e053427984a91a12081c0098835014e004c03f81df06a200340ce8d7b093200fc2c98196814f03140618d75157a023402a811b096d00060a180130036081c0908d0902f6107c28184ff07b60c6c64a8a310002031c64c8d55014e02bc1a3837d0a1a310c3e88807107e20a440d88391076156c23640018c4a325409f8207002602ec6908d751aca075c1be8c43000104860a180130036048427f83db063609ec1c281770026006c27f83db0a06081c05d83a50756041c09f8455000235540638c99015e0e0c1a34001825208bc4778abd050a08b446480010ae215bc30685950b3224cc48e849918f509ee009801b024213fc1ed831b0a06081c0dd814304f620f43ec82d306ea35946c289f7033a36bc64c8c4300220d34209437582ee004c6aa8d851b3e04744fb42d3802623bc55e8bdf05a604fc67d860f05cf35946c242d3850a08b43c788c90382372a13dc4210243050c16982e70026006c279850b07b609ec273833b0636048418680fd1b520402173c2d30026006c173831b06ea0dba1f6c7cd0e5a0ad43e44325981a2ec4412407582161f644fb836706b601d40e08a0e861b0dc405942e785a60c340bb82070286004c00d883505ce002c0468325067603ac25883a486ef071c0e089f8864b004c00d850b0a26053425b8371069605dc1d5807f026e030c55e805485a7004c137c83d067e20d2092c3770165015e10380c501860c7c6ba8abd1aca015c02a82d3024a0df425b4163882a019c6218310828714242088163028509b66bb8d8706a1058e684801300360c94162826d04d609bc280851902c6002c1f682e71b8a356c64c43ed80160fb405d83ad119206d41b0803901610fb64cb83ed120910460a183130026006c16283258656053e27a81a88287130c0bb81430026006c10385090a021184684831718ce36bc64c8d5501de104415582c3061a0c920a1c50902862af406180c50026006c1038d09074a0eac08384f9027e13742798505029e002c1a680c0829f053c1a683e907d6245227cc4610635137609b82e7001605ac02a829305860c5c0288d5e8287050c261c31b0026006c230c50107b5050e2848d09157a0aac009801b040e14041ed831704da0b0c0a18d65064a04046e28163069a310c41e41439a12356c69080b308c231c41a68d1f028511860b188a5030210b42304325901221042618847105620243ec8843103a208c2ad81a506490c463a3883b01ee1d1c188882889b30f4c06044658e761fcc15a87ec888f111c2dc886106221d5a223c77f0622226202ac055088d088e27d810318d6102c01a8d7d04460c5a1d1c1bd18ce0d4a1b9c37301650dbe0a683da864728ac1f989d085eb009400a853e819727bc0658a0485ab0b544f181e913cd0b560f281ef13fd0a9e3d58a8103ce07b45ae4259958a2e3c0f68c2e83c329e40f78aac83b32a340f48aa0821715845c28b8d06be27aa065c1e1145102c61cb836f1965023e50f835b144901d64fc835b13e900ae66d80ca803b0c7418d825909b1004e103810b1b5e326417a8013011e066c0ce800d001e004402281bd0162007428184ff0a120d1c1ed82a7087208b46aa851905050076058801d011e0674007800d005601140cd8207037a0bd4009810b18ce32646d780bb1a1201d468682150896358c0c684b1039f119419140758c8e1d7403a857881630074047819d001a081c0de82f50026042c6d783a51886072442787f7016213fc28483db054e220c43a81cf034a2e8a058cd09113d023e0ec80b1011d076617a80130216326400e8d5505aa13d4280875d0a8902c617a80130216319c64c8daf003a0d3c1a580b109e60b52047c2f50026042c64c801d1aca023c27f8509068e0b542a28177018e02bc21c81c8811f042c00e8d6505ea004c64c82071a120e8c0ec8501042a0b5421c8177011e031a0ecc1d90a890e8e1d28c43113d0bd60858c991b5e007410382f5030e066c0ce800d002201140de83450a0613fc284834707b60a9c0c6822d050614646aa834f0746028c29b43a3971628040f583a313850d1603f834f06a202cc2798c7103020f6c0d484db086212c429442f582160074174ca8f06c6198a16ac3db0352146417487aa82170b5417a8d5b0166042c00e88ef0a121414009805b010201042b68215096200d416780c085eb042c00988ef003a359416a85090a0234241ed82f51aea10e413a8181058a15b413687ab0896137217ac587151e0e94621856a85ab042c00e88ef040e151416a81c88027004c33b42d5997207663ae8275096211ca0e4c3a51886049e5a487f6821700744778a8f018603140858d5b01660c7c0e4850319f610146918cb907b635d455e856d030205ac0c684b1024e0c8c09b8a7b0f5507261b08586821700744778105951e0d541ea401d840e062c0e6810701660bd400e819b11de24fc1d28c431b5e32641ed81cb0a0e13b4279807f0ede22743fb884f10ea2d2443b8104803b081c08380b305ea062c00e85090a0234241ed81d90966060400583a51886))))) (q (q (q (ReplayFast.packedGroup 6 0x1d7a013c02710ad023e05481d0810f0bac442408180f614fa03ac2310029016e03d8214808b35a44064031808a03b2009c2bf05661cfa003c749083a20d2000c013000e1cb4009800700021f6c018832b0036053a000c0310026001c3e682070f8a000417282ff060a0bb43e387850f9605dc08f8d910432149c29282db0fae21c40e6810705b216940a2823701661f5406e8d1d087a03cc3e983c9083233bc2d5857f0bde194c1fa82ab09c20a02018c00700261f2410387c5064e1f34000872d02e60ad407a80310c4a342420a805b0fb60ec422e87d70f0a0bac08980df0f9602b432987d30afa08f46b285f1080602fc3ea405b9a1210540bd80f50026001c3e682b502e6000417f83050ab60bb43e3878503f61f2c2e4857f00b6194a018c00700261f62003c00105ca004c00d80071a12105404780130062001c4168d090002004c00d84ff104e0f6c40f82f90f22325419f88288063001c684841500020b94009801b011e001c68484150002004c00d84ff083e0f6c04382bf02e60244018808100e603dc03a40918026000400d80071a1213fc1ed8087057e142464a8bdf110d001e00980071055023e03d853f0a06002c075400780020b94009801b011e024400382e500f614fc17a84fd04161e5a048c2bf0572112c39e4007811e001c00082e50026006c03d85430a7e117c28280eb1b0a25aa047c0010026006c103808f02e6202441a884700e60bb42118823103a014413a408f80261d22043c74b05da1d02040c795060a211203ac1150afe17240fd855b0f31016e06e85a4806320dc18287928003004c01887cd0002006c39681730fb21894684841f087a13fc3ea83db01c21f2c3e3844b0fb6156c19a85cd0b12170c2ff87d7146236d43c240418a2a279a01bc05b038e07145a24031808200dc00080130036081c05d80310336067464c8daf001a004402281bd0c8e01d404383450a0613fc14183db045901d62298a95175d00c60188087088a35dc4fb836300b7279c0e089f2806330045b68a0d08a6301c01f80b1038600c2020cabd1aea23bc1038cdd006e0004009801b011e0244040805b09ea04bc66582a307b6010469082e300ea140c144405b800223bc01b808f012202046ba820719ba004c00d805b1aca01d41a38439074a031a040c78f0382249203ac07509ca07045dd8357176d016e000803711de023c0488abd0026006c6ad8d21063e016c05981a707b60204020809d0a060a241128b6310250276285828d006a12c41b880eb176a26041cb8978812330041b08355180a2ffc2818cfb1a46302458783e51805023e6ba88ef040e337401b80010026006c05d8827100a1d1415f8c0116da2f7c6038baf007e02c441781a5075a0e9440c843904e9021e41382bf0e89015e4e88ae703862b6201bc0010026081c28485011a1200dc02b82c50582021c1a588350122023c1b3835d1851021e13a832b0026006c10380b31aca12c429c826c80af00dc2848d090002004c02b8835010e06746c08444810f004c2848d0900ae021c41a4091944230b41af8c26810f08bc01b8509000202ec0438445042a004c00d818d069e0d2c00c80a31985015e01b85010a1202cc6b28057033a32646d7800d00220d441a6840e80af004c00d8d6501660004225822f006e142468480bb010e08540c684b100ae0dcc6aa81ce810f1e3c49288bd032a25e202bc18d096202741c084db002e36bc6388350806f142468480130036118428085050556081c03380c519ba23bc6ba8abd006e0b14160832b04ea3484171818d1aca0aa41c180f302b20e946218091088e20bc1da8810806f081c009801b08c235d40eb88ef0a1234242808505000202ec11782c3106a015c6b28075087e361428884e5073e0e9401b8439010e253c10a4075985a0d5c6134057957a348402d808100820a1c11689491a0500c63a2882701fe2012000c03100261f3400087c70e5a0aec0b9832f0b8a169c03a814300ae029407980f50c8e1f22052c7c7057605cc19785c90afe029203ac013040e02bc3e240578026105468487d880770cf418e40318002050c0cd803b006201563c780a7038a070445940318002004c00d803109ea06a42964031807600040cd81430026006c10381bb13ee00c402b807b19d211040d48347061a13cc41a834b00a9015e000819b028600ec4fb80310026006c18e831702ee355464a811f07b603bc46d883509e60156085807506ee0c92018c013003600c403d8441035203ac1a38cd91a123614092800708c500c6009801b063a0c5c0bb811f00a20f6c1a384f31a1200c4173403b8002050c009801b040e2af401d84f508e60f6c115403b80aa015c194831700760c5202bcabd01860314009801b023601ec67481a901d60b34066849280ab066c009805506521e3c18b83151b36001c6c2896b038224aa02acabd01860314009801b023601ec22081a909e6015402b831501d604dc66c411b863a0c5c08f83db09e6015207fc1730c3e326c19740c798862ed2057c1a31aee187c6b287d2814f1e3c45c81c3124100060a180130036081c000832b04ea13d423980ff0a3212c41318513082a0e940bb832b014e0e8c6d78646814f019c66e8c4319961f444148747057e0c42000c1430026006c000830f062613a403d853d015e33a4053834702aa) (ReplayFast.packedGroup 6 0xd8400a40b3800e11ec0ca800b000211e4098847f035a11340a880b30026046c32381b7022902ce50b8a1306c2209c3c9883710660f641104015997a0552005c00b034a00546a681a1033a142c00884f309ae030200ac00708fe054c0a884790c36002c0ca81f700420694059807b04ea36540d6853b002a06a424584f3079e030c3ae833f0121030e297830a816706540fb8021063a0c6c04e81cb03aa081405980c30219002e0058d1d033606540d2800708fe05440a980ff0a160a0c27984d881ff07dc01080ff04ce365c6724115832a07dc010847f074a054c04e84b1096a0454102400b800e062c0ca81f70042069423f815102ae06cc0ff800b0c8e12d40cfcc430121062e0ca81f7004206940ab83a5096a002a0bec4b30a510236397808c82ab1c6c4de413995e229740f58b1e826707045f640558316074419d8062801702740a680630a15001e003800b02660eb402a80010262292c0008131147a006c1178499072e0274254848b097e181430685dd0b2e16644f6819d1a3a271400889db0b960fc41f18a391492022c5214133801600040988433147904be0fa819482270ee405b81bc800f002c00340ff86760744102408d99960d2a005c08d00aa002c059c0e90b0e055467282790a2609d2005c05500020e2404e808d001608bc059819d1a3a003408980ff00fe0d44279850b03a209e40aa40ff81fe04e409981c502fa1cd207fc001071202742458ccf039102ce059848b01fe161c09783870ff905f665d844f021207ac57b4169893e299a0aac15502d22f8c0f38c3282d307cc0f58bd082ab2a5c56681e9155d04e652589c503d6280a099cba7177e07ac5444113954e308458a81f3180a09e41f98c2281ff320407f410f8172081207fca1716ee2ec42ef8363182d03a60ff8194811b01540008389013a03fc27e810f033e09e404681a508e20e940748c4307161dba087c0010712015407f808d013a06940e88663151e043c1b3877081ff142c279851304ea03fc04640c398be073c1ea8a8f06b61d72046c055034a0234061827900020e2404e81d10399030e285819d1a3a13c4279801102250236000838900aa02340d2809d03a21512046c1b30a1613cc0b484f10a2609d402a8427011a1e0c061805509b20a12061c169018615144fd8ccf09760e940aa40c3837e0034061813302720d4a046c00106260c3c0be80010a8a333c04681cf13ee0edc1d281fc821b06ec0ea854481d3043c08680e9090207cc4e841d9801a26ca0ebca8306422d7a0e8c4b301d507362a881d9155106ce0e681b30aae2dea0e7c1ff037507360d985551b9903a62488d068187350c0748019018606fa0a2c2531801050e0a181448383306c1208b72824304840e0874f05661d320e0c2bf056e214a0c8c73d00da1c22097c3770399018e27e812e80ab018c3ec80631026018c0c880010262285c02a81d68323001c031c1910fc6018c0c881e10e750646031819103821d5a0c8c063057a0ae43b6407583be32c2031c06303360c2a031c075039e018a03ac1d100c71fe443287710336064403a80630322066c44582fb177a2db20efcc6f18be2d9420641d1833607440c881de825f06a413e84ea80eb04bc03a8055833600041c4805509a201ec275405589fa01540c041d1883a1d5a03ac12f0002074427e8389001601d400584eb09a206020f0c2bb0fe5077e10389e483af2934126824f13da18644ed412f825e075c50b819b16ee30840008c730261075e097819b0a2614f400081df03c2082410587150ea2219c03681d684171bdc50e8a19143614c443741df8262077a104c5130a7a07840c88b7d13ca2de45bd85311222081e1b38b7283c31fe4289853d0e761c1c401806f03ad077e42381d7943a28642988a1a83a31fe40e7c41d0e7504be09780010a26066c29e81cf0fc6158c0e881c70dee2e6c5cb853110cd07465248a4d0a621d6415f8862839f144c29e812f0002046c0cd8d9d039e064415e89ed17362e5c29886fb00e21dca0e7c513084e060427a8464839b0dfc4f641c1857e2182097c5130a1609d427980fe8247095c5b6411b825e048c08d41b395422db40f88c06834f31940fe41a5865a0656000820882f731d41db417787560e94216838282cf000404141658a420e920a7c14f08cd058e12c81e103e207cc5bf415794e20a9a035c06b10ba1e84182886a80d701ac44b83090f6101ae17e806a82ab22a420c877a827b23841db40dd82b2037209bc13d026e05aa0a7c18d0301051639882ad0e65050e15e82b082830e3c1d08390825f203c39e82bf0f8d0496238838082470af415c874282430af415c82af0eb503ce0798d34823f0e0c13a411d88520f4208dcd710e59045613a81be81eb03d4083411399920302085c7471b7a1f42061c4f50185004e00983ec81ff12543b0816881eb07d406740138026205c15b874281e7320c69840f186620eaa077c3df18a103b6182887a812302443f540e182aa050206ec1510281036e1b18164819b0d8c0ab40c7874212b42a940c58246036a061c40b01e102fe1288253163102ee1c28450816732745668399188d02be1f380ae81632bdc1f98be4815f0fa428b40ad8366342a054c18d08cd02466478090814f123c0c482a0814b0b3c207401588820054213409d829a0e4a048c7690566)) (q (ReplayFast.packedGroup 6 0x32820c1c4c90305059605e8b1a80ef09ac13882730a120832006c27304e20024135825b045e091c0068aff01d22b9c477819d13a2059452e800f032e07740ed82c703ee2c6c1d084c9030a125c05e8363196601dc2e885d70b66180410981ab091212e4271419791fe12cc10a400d83e609cc138800904b600342648a58801b09c40f9825b14b209cc138800904c60fbc0c2824701d206940f9849714aa29a40ce804b001a00441f4819704ce299c49d842914be2984531835d094e0ebc255820e84cf028c0cb426383e609c447789b6848f09c41358139827207a40f98a56847b07c44df42079372081c4f74117822e11ba11cc4990ad1046622181188407017410140b5816a0de20bec17d09ad03fe24c80fe838331540e04081804a020201ec51b1b5500b611c87f50fca0bf43c6400980122bec5368b3f095a059c4f0803303d608f4598400980122cfc0b389e1166203a45368aed017a091a004cb31167e059c4f08009163229b41cd81c515da1264131803d04cd00265988b3f02ce27841378aed03862b945368d0d005a2c840f9827915f606740cd800f045e096c24c80db047a098c65980cd0012120c2438c7884f3059c4f0826f15da070c5728a6d167e343459081f3005a2cc4256823c84df059c4f0819503ee07fc57d8b31167e1ecc536426781d22bea131c36302ce278212cc347042a001a01ec4ad14da00f40f580fe84af08cc0664255883e3712129c161054a132a0f3ccb1021e36240f3425191de0052102c20517d63092102cbeb07c230720d0c361196501261028194808b0684024852b008a0bdc1818856849f13fc1ed4143828607ac30b424b852a072a122c3a11b4103361228bad02ce282c02580cd16d6070c5fc84a106c6092c2b280bd153d092e5fc8399153d09261b181ae848b09140b38a0a848b2ff454f8249032903361258a9f11de282c5fe824517e612640668d1d1619033608480cd17f1092e4778a0b153e2ff4026804b17ee2eb46bb824983ee2fe43d980e91785091e02581d4848b066c1388b0d07d614245fd423d89320e5c1b180fe847308e418483050fbd08e63c382ff0f1100f601e803914d904ee092801f014503860ae80e0814f029c0df801481fb03f409d423793b232340e18ae8846b020c00a423180de1c1204dccf1013508b600083890a02016c296411982321882115c0f7083636da114ca4107e6275a06bc0ab0c2a035c2b94227812a055a10cc2190301089652b8a6b03ca294a110c083000d087e14c81ba843312cc0ed420b8796119a0aac23b02aa0602062c21f018908060498201059505ee0bd81a684131334635420783e6279a100c435070107e61ac8b22804307dc01041e7996208120f0c1e5153905260a482951a09077e2a585ac83b30e5c4e341cb839608a20d0c1a11ad107561b18bb283430bec1778307110104f60d08180824704f408740bf817e0754091843b15b1048e124824715c902fe09180bf16fa095456b4145828a0ea4124824d16fd05161d4814516e507561258245049a2c820e8ca471489073e1db8d77076507360088bd4805300a41dc41cb865208920e4c01b0181070652683e1148504ee1e780c081db0b3c0e0408f826a0762043c3ff07a5013e1c6808701da0b1c17c838c804f009c02783c3011d009e1e18027009d00a605a8028826b04ec09a816a838312bc215851f036d06b60d681c0836f0b3c66640ef81de06da043c0871119070646e8b9e81df0fbc1f380ee83670b8426f81b2836f12941f483d918a506ce16e82db09b635fa0d6c3ef07be2e520d3c1f518be043a07fc0ff097d068625982d7047208b20cfc4ff00020e241ed831a832f1234242410d821a1ff20b2c03d006627420a1c5b117c104561e08710818703441714015800e13fc061801500020e241ed81a5032a06040b28115028631d42588610822b00041c481148187001c27f80010712005420f8503034a06040c6842f0186347454d40c380020e2400384ff034a06040c68015083e10bc0d483db0a06065400a800117be059406181970636188c09f8a9a832f06cc0988a0c82cb0e9463a84b1021e05920c5cb1b072e2c7a0b2c3ab02ca0cc4645820482fb10041a6416f86aa274a0aac2d702f9032e16a80ca82870e940cf412186aa28da00ac00709fe00041c481a50302065400a81158546191c11d815902a2058401a84b3046900560008389000e13fc0d281a907b6140c00a800b03360c5c1138b630366204a00ac195000e13fc0d2818100020e241ed8503002a048408a819d001e23e408781770872067a08ac0070242004c3ae84ff00020e240d281a907b6140c0c080150636065408a82e9012231d462141218a0600041c484ff07b606940c08015032a2f7c090819d001e23e4087817703fa15e441e412197be13fc0008389034a06a41ed85030302005418d8195022a20f42a281f918ea08040d3411580020e2427f83db0a060eac1d2813f18ea11c42108285021e00d41e6822c802b00540ce8d1d002211a200ac43700290276256809c821b0f0438340ff98ee0d02061c3011acd02ce151800a814b00d40b780a4813b126c4a0819680370b3c1e74015850223d4144400b8242050c3ee40078166001c005801b034a000430d80150026042c08d84f5188611c404e4015801604c45ef8a171426) (ReplayFast.packedGroup 6 0xf6c0418d7d006a12c410d83a51886049c08583010889008e151864702aa05840244011802600041c480d701c2063400582ab032a0044151864702aa0bca008c2ab0002088428180130712035c070818d0106002c0748153011a04ec1048277033a097c0a3800f002205f408f80231886049c085853702862e2a0a9c0e904060654632804b02b6088c0f3413b800208842818389031a0234104813b1b2e0a140a8813f08fa108209dc0e9040606540fb822f0002020c1c4821d053600d409b84b10c460e9c0fe8105951e04c46ab40138eba004c09d80e919ca317c082413b80020aac11a40d78002020c2a780d4801700041c480d701d613d400540d78626112a037c0f702e201bc06b40ab886204ea052c7bf0e56000437f87b700de064c3e080a50f760efc055878b0f62156c15f84bc814b06a43db872b08fe05440a987b118ca0ee41a186650f160afc0b987bd09e6056c05241a98e56000437f87b700de05c420a841f0f7a03dc06b87bb0a1201cc0d2ccb1009502de63280b705e1064e3328193032f01ec09e40d7877e035a0c9c7b70e56107400086ff00de19943d8878b01060afc02d8a16831723bc00341878a1200520bec8a5080a116c0be4185938e26e40f789be83072b841f98b9a82030404207816118c90496070818d024905960b2815d01460fe42008424815f30945bc824117e1010e0578043013e2cda0c0c12b02d212bc200842b01c1051e452825f028d05f622a8209084105ce0b980f70456106c2be857f0be2172420483fc8117022c0ab40cd844a07ac0f88ad48013090c0be8009047e03320bec241067105be0d2822c8277069409d4155834a05520b5c1a507ad05a60d281b6811f069404740ed834a03b209ac1a5026905960d2817c814b0694052401b834a006a031c1a500c505760d284d6829f06940a74055834a0152092c1a5024904de0d2813682b70694238405b834a016a0a4c1a5099d02860d280a081470694051413d834a0d1a09cc1a505c504ae0d282ce823b06946df4117834a08ea089c1a5042903ae0d281a881cb069407540e1834a060206ec1a502d5036e0d284a2813f0fc404f40d5834a0962064c76900da1fc2062c00103f9030e0d280d104ba092c064813d042a030c062829309a503160d2825d042a030c28e81a504ba03441258117018605240aa409b8416103a049c3e907d6002202bc28700060a0a025c1f502250016002816713a1001604d804b00ae2b6458f849914ba0e8465085db0ae22c6c05e80db066e001457881d501d2024c573404b963e012c07481388097015c56c8ae7005e012c0e28b0e80972b9c0258b1f14ba0594122406780ce001a02bc18f0066019c58f849903162c6c1b18cb30baa181c06281c700ae2c3c0648af103ca250a064c1a511be07fc00b821f0431031658f819314b9027e1f7800881370d8c58d4093838a00bc587402d857e00b2044c759060a1c9a03fc855076501de24c81eb0136250a039c001046901a625680fe80b30164662404f8e3601c403986f8805f066c001c0d50a1209cc13881b5011209cc001836506c63122001c00307d6027c13882730006013c049808900ee00bc06481850086030406f80dd0ba2176c062857117ca01fc5678c4503e601a204fc27104e6000c0278093011201dc01780430182027c622807f17ca03142e880dd99663122062cc690f4605a204fc00301260324117827104e6022403b802f0aba176c2bd80e5025605a2044c00311de09ac139808907e628aa044c0c5000623bc13983f3013e23bc139827104d6000c0278093018a02241f98a07059207a44ec81b31041022600188ef04e602241f983f1149d0226062804f000623bc139827101aa27244ec807f14760e840f98089136215c43068238818b09cc47780c481ab0fcc00140c584e22d6204fc3971481024e001825b04e60fcc066407f88522382027c04f0586061c23083a518ea317c0ca8049034e367a027c8ef04d6096c1398271030e024c284809f00fe112c1d5804f01ba038422a8dc50391027e02882de809f013c1064093813e024c1d2409f82ba056c1dc81770429010e1f980af07e2315a001c27304e2000c28481b4801b00341b181f8801b05bc4eb400384e609c400483e900862cb40cb804304e609c40048077013e0f841f783a100060034135825b045e2cbc5958b0507fe060c08e8af501aa031463a41978086027c1d0800300ee00341398271001209ac12d822f160a060c0458af4808709cc1388009013e0fa41d084970086065c477850913b5010e117827304e2002403b85330086125c68d85d682830d241fb88d0813f09c4139800907d21424533408b98ea041c68284748087121c006827304e2002424b80770a66096c2648a590742130430585d9098e2c1c262800300720fbc1f4834116162c24468808b07fe006458080430355000e1398271001201dc299800d092e096c0a08003090e13242608a591606182c0448591007215bc2ec809f06820efc58241ab86b22732001c271028209cc00480770a66003424b825b045e06ac5308b03164e060c57981db0ba2176c2ea85710c0e13042418167033a275400780bd0006085a0edc24902ce27520d5c27104e6002403b8533001a125c1178d251a3618220c1c533092e12b44cf860518d216cc0c1419786c6))) (q (q (ReplayFast.packedGroup 6 0x24e010836e811f000423b4087800210ca041c02107b501ee000813080cf00840c640658042053201ac0210069018601080ea80b30004389405580021c12028c0010e1d0106000870a807f000438c403180021c32010c021032900960878194800b009400289e701f204740cd4025800a279c01880f9064500165108a29072e00945068505145601645108a29072e009450685051456063c03383f3000a00fc50482410a2a0fa41f0844500aa289201fca2114520e5c0128a0d0a0a28ac1f98005137e128401f85d50c0e030c63d89fe807f28845148397004a28342828a2b137e128401f81af0342111451283e1010e288a012c051004a09342ef83e907de0f841f98445144a289c5118041000901560208a2280a303e4515404d83ae032c1b54045830e186a021c0c5006f013407c80010712059c0ca81f700a2035403d8037002a07fc0218104806f000401b82c3008a0c5c0b18131144100de2848001006e05ec02a810d151e31d405d83a5009d01560008131147a0fa4520405388b206ea026c02f04a233940748d1d0336023c47780010712093c27f80eb009a097c004831a809b03e400081df026208a201bc0f9006e2b041f48ac6806f013428180370c2d0136559805514f2014c2818509158e2a940268167138501361ac804c80ab046468e805480a7059c02989c300c22a940848a631582140c563861707de2b0c0c08ac080c3014c2848ac080ab0fcc531405387d20462021c22f015a01840a280d10105008e37e87170e4202a438e401383ea0152006c167001a2bac01185010025008e04987a9007e06d4060804300ca327c62f8099178203fc46f82030002038421580a3004605bc10681ef01f5008e060804302da024c0da8291029204dc04d8385018e008a009c0c1008604ac070842b01f9003605881c30346014c04f8167046e00dc006801280a7047c05881c300a6027e0b387a880a700fc04f81c30346059c11b812b006e042c1f989df13ba274c1cb8cb3094e014c07985d1075e157c0a089d4821700fc51b8a51149e129c0298397196603cc2e8810b0abe050208fc0b10386059c11440b18162142404940b1966602c2049c0930305009e18c80270009047668e80568077056414d82850075046607c8ac6821b00bc0b389eb03e228fa07fc093042103ee0c887c681f31414281805c81cf056c1d240e5802e05da004c00b001100ce0ca80330091035e00080d6801b0fcc00640ab98de0a64055816a80f3000403c40d78712035c075405d82ce001a02ac1b900ba0152028c05101a9038e000838908c1032e0eb81f103c102ce0ec8c96815f05e420f847e80c304cc0308d72815305fc2fa8ca880c70f1403181e503e22a62050cc95010901be20d806e813b056c100408f805e062a041c1cb053a046a03cc10d0ff101de6908cb1002901a608f89590fc1016e3bd87690c96016c27f80690ef20634070405b8002192c03b805b044101de000804f0ede1cdc37c876902ea192c3be855b00ee07ec20b85cd034615dc03981d30eea047423c861b015101de2ad82ab0016024405284f5060a05fc224850b0b8e038427086030a1a14d2034c001009e020c39b86f902ea192c20f85090eee00540d181970efa156c28784170016029408c85f502fd0136026807880cf061410381f103da28a2031cad103c62f9a030c0b3026500e600a80071436284c1cb8061137a00e41aa8503141e03e450a406186da09945088a0f051e26f201cc9fd0072286c2a6806880bf0ecc0fe40559aee0ee2020c4051276017c047403787fe24ec00c8cc909b604f2012c18f006e071c02080550466009450440559452063c02a85990b2a176401f8503144a06845104041838e063c01b8a2b049a28a411e8a21072e00fc0c78041013a111413289fe80b30fbc513402580c609a4012800480ab03a40654025804a135401a850301ca289429184df07ba288a019c10f1b3d00ae0338a1703162ddc01f8c811842000460b8aa7061600ac5e58077013a038c094822f01620734073402b96ee00fc0008389005603fc25484ab18260dbc63a402b80ce285c1aa8c0d1a4201541994009801201845e0816102a206240df8103053e00ac0508503153500ae0008bc10441002603081bd037e040c14f80591782001c28184051a3a0a6c14581f711be00240b081510312028424e854500662f7c0158d6b1822115c27b85cf07c22f22015c51516ea2d840158340801301840df829b045e2f0403180af03360022057c22f00c2018c07d81bf05362f0430c808516c62df409f83ef015d03ee03081bf053603ec081822f1782063c0318b6300122ef405783e702722fba031c18900c504e611786190a06057410280b30359013e38d804f04621cda009c0131879048627f8124819b03341128ae303c62be208fc6f70e05046e07082d10271042e51d83af146d031e0f2809c8167093412b40b19622296c0b389cf06c602c457780c7162d02c60b380e9002900ce01c8033007e26e2011c0930161004e1b18120802305d40b887428017035c000838907b600440cd8001071203840c6801300160c5c0ab811a8027038400582ab02aa12cc2fc80b280230aac005800101ae0e24070818d0026004401182210a06042c14d82831a3a0a02085c2ab0002002c06b838901c2063400980110046) (ReplayFast.packedGroup 5 0x6c07c83a5038206c41b480bd0001004620a8167001a0d2c03e400d800611fc0a88479089a09540a5834f1b52005c07840038006007428081130a12018430d8010800700dc00e8003001a002c00f850100be21540768100803f000c0218c65006e017c014800d001600740cc850501de04ac20384af01c232142918c5d003e008a014c00d00160074282816901dd003600e802f02ce00dc00e85050006017c03c821b10aa0aac00683ff046d007601b800302ce01cc0e78a850055000e0b38003002a00c400e8029196200dc20f80228053012c014403180060172008c47900ce119a001c0290556059c00e807b032a026c3e880310006035c008883f0ab6105c0d18045021d008e01188348053007401b8029105e01041de88308057013c001805b00720afc09387fb077e015200ec01d005e059c00e802b000d007601f8505008e055c0268043003a0dec089401d946200f400e404d808e00fc0ab819502ce198c01b81f5034e02e408781e7052e13ec04e80dd009a023c1ca804e809b011c01f8195021e069c0fa80ab03cd011e01f804581c631d201fc167000e002c01f8095019e03d463a8107002a011c03b8013012e31aa01fc0070016140c040402b833a003c060402996ce00c41dd8050803f01341f780628007016c444803f01ae2254001889100de223c0b3807f034a0114052802b09da13bc07080ad02b6020c439806708d6003c00f812304da00a2015c03f01ae225c001889100de223c20d80f70fe201b40b8802b0b0a037c088402b800601fc1b488910be617ec1fe83fb19520d0c1e38893073a02d403280ac8007059c01f88890fe201c4015800309f622546c9841f01ae0164046872f025a0b0c06c806b0236001202cc41f020631c413a812b006a12c405b402b815e2252001c00300b610744444003912a021404880590056059c001841f13da292c2a38828805700ac44a405981222254162802b883e00aa013c86100b2216c01b83c1077e217442f85b7192a028439480b7004e0dc40494085819200fa040c0cd07e60132009cc5f0025002e28484ff02ce0054281800b01020e940ad80350176020c08b82031a3a02c4042831b0501020600584ff02ce005428180b304c2020404c8203016102ce27f8167002a094c05d80990163002409a400b8016059c28183ab009e074406980b08017310c1c2850917be002c6a180c0813702cc1cc8c968047026c41e40018002008a034c00100d1017e000805e804300840af40c18042048205dc021032d02c60108164815b008409240a98042036a04fc021049d00a601080288137000408a404f8002013a04cc021029d)) (q (ReplayFast.packedGroup 3 0xe941b88035025600140718c750a1201d401940058006059c00280bb027a027c03383a5002a0dc4025801308d610146cb4005800603e4199802106e201fa000c003000202dc1b88035012604ac63a814b034a0092000c005002e000400184ff074a056c07840058002000c002800d192a16dc0cf400d8a1213fc001800b0a06059c2db8057074a0eac00a815b089a02a404f846a800b0004284800b0a0600340cd8004801b000c64a85b7013e0c62002c00302ce32542db80bf00d2009c01c8005005a0222000c00102ce004401b800d0696229a000c001000500460088003082a000623c844d02ce00dc64a85b7001a) (q (ReplayFast.packedGroup 2 0x5dc1d28227010d002e0898067000634b41d2400982ce142400a813d00ce13fc04185090a0602ec0068167000a0004001801108d6014c0ff803702ee0e940058087001e005c0ce80a7037e022c004803a802313fc0738002801b00141a7834b003213cc070806701461cbc1a58167030e330a002c12f0006) (ReplayFast.packedGroup 1 0x280030012017408980010586001c07281be800f0014004805d0226000c0bb800b19160122000c00902ce00140008003000e00bc06a816f006e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17901 : (runProg 6 (evenMask 217) (s17901,get4 s17901 0) p17901).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h34 h42 h48 h70 h76 h84 h86 h88 h96 h104 h106 h116 h120 h124
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u98 := (R u34 Z1712 34)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u120 (R u116 Z2678 116) 120) 124)
  have u114 := (R u124 (R u120 (R u116 Z2684 116) 120) 124)
  have u100 := (R u124 (R u120 (R u116 Z2690 116) 120) 124)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u116 (R u88 Z2892 88) 116) 120)
  have u118 := (R u120 (R u116 (R u88 Z2898 88) 116) 120)
  have u128 := (R u120 (R u116 (R u88 Z2903 88) 116) 120)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s17901 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5299 u48 48) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1158 88),(R Z6786 u104 104),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2218,(R Z7636 u104 104),Z2218,Z2218⟩,Z3765⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z5662 u96 96),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1336,(R (R Z6915 u70 70) u118 118),Z1336,Z1336⟩,(R u49 Z2509 49),(R Z4232 u84 84)⟩,⟨⟨(R u79 Z556 79),Z6128,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1514,Z7098,Z1514,Z1514⟩,(R u124 (R u116 Z3106 116) 124),(R (R Z4768 u84 84) u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6526 u118 118),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1922,(R Z7246 u118 118),Z1922,Z1922⟩,Z3436,(R Z5046 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5354 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1273,(R Z6832 u104 104),Z1273,Z1273⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z7680 u118 118),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,Z3881⟩,⟨⟨Z271,(R (R Z5764 u48 48) u100 100),Z271,Z271⟩,⟨Z1388,(R Z6971 u70 70),Z1388,Z1388⟩,(R u49 (R u34 Z2551 34) 49),(R Z4292 u86 86)⟩,⟨⟨(R u79 Z648 79),Z6186,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7127,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z3163 127),(R Z4867 u100 100)⟩,⟨⟨(R (R Z915 u86 86) u114 114),(R Z6668 u118 118),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨(R u34 Z1943 34),(R Z7292 u118 118),(R u34 Z1943 34),(R u34 Z1943 34)⟩,Z3524,Z5106⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5393 u48 48) u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1297,(R Z6868 u104 104),Z1297,Z1297⟩,⟨(R u42 Z2354 42),(R Z7798 u104 104),(R u42 Z2354 42),(R u42 Z2354 42)⟩,(R Z4066 u76 76)⟩,⟨⟨(R Z378 u24 24),Z6008,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1416 u60 60),(R (R Z7017 u70 70) u104 104),(R Z1416 u60 60),(R Z1416 u60 60)⟩,Z2778,Z4422⟩,⟨⟨(R Z718 u70 70),Z6258,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u34 (R Z1735 u33 33) 34),Z7173,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,(R Z3226 u128 128),(R (R Z4940 u76 76) u86 86)⟩,⟨⟨Z972,(R Z6722 u70 70),Z972,Z972⟩,⟨Z2043,Z7391,Z2043,Z2043⟩,Z3595,Z5164⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5538 u48 48) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1320,(R Z6893 u70 70),Z1320,Z1320⟩,(R Z2395 u106 106),(R Z4146 u96 96)⟩,⟨⟨(R u42 Z475 42),(R Z6078 u70 70),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1497,Z7048,Z1497,Z1497⟩,Z2965,(R Z4552 u96 96)⟩,⟨⟨(R u79 Z751 79),Z6408,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u34 Z1829 34),Z7215,(R u34 Z1829 34),(R u34 Z1829 34)⟩,Z3327,(R (R Z4987 u48 48) u76 76)⟩,⟨⟨Z1081,Z6747,Z1081,Z1081⟩,⟨(R u42 (R u34 Z2144 34) 42),(R Z7473 u104 104),(R u42 (R u34 Z2144 34) 42),(R u42 (R u34 Z2144 34) 42)⟩,Z3661,(R (R Z5225 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5323 u48 48) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z6807,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2235,Z7642,Z2235,Z2235⟩,Z3814⟩,⟨⟨(R u1 Z201 1),(R (R Z5708 u96 96) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1340,(R Z6927 u70 70),Z1340,Z1340⟩,(R u49 (R Z2524 u33 33) 49),(R Z4254 u86 86)⟩,⟨⟨Z579,Z6148,Z579,Z579⟩,⟨Z1519,Z7102,Z1519,Z1519⟩,(R u124 (R u116 Z3117 116) 124),(R Z4785 u86 86)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6584,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1926,(R Z7263 u118 118),Z1926,Z1926⟩,Z3456,(R (R Z5062 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5364 u86 86) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1285,(R Z6837 u118 118),Z1285,Z1285⟩,⟨Z2326,Z7700,Z2326,Z2326⟩,(R Z3984 u84 84)⟩,⟨⟨(R u15 Z308 15),(R Z5803 u48 48),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1393,(R (R Z6980 u70 70) u118 118),Z1393,Z1393⟩,Z2700,(R Z4310 u86 86)⟩,⟨⟨Z671,Z6200,Z671,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7150 u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z3175,(R (R Z4910 u76 76) u96 96)⟩,⟨⟨Z924,(R Z6682 u118 118),Z924,Z924⟩,⟨(R (R (R Z1975 u70 70) u98 98) u118 118),(R Z7305 u118 118),(R (R (R Z1975 u70 70) u98 98) u118 118),(R (R (R Z1975 u70 70) u98 98) u118 118)⟩,Z3538,(R Z5128 u100 100)⟩⟩,⟨⟨⟨Z88,Z5430,Z88,Z88⟩,⟨Z1301,Z6874,Z1301,Z1301⟩,⟨(R u42 Z2367 42),(R Z7826 u104 104),(R u42 Z2367 42),(R u42 Z2367 42)⟩,(R (R Z4084 u76 76) u100 100)⟩,⟨⟨(R u1 Z414 1),(R Z6030 u70 70),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1452,(R Z7022 u70 70),Z1452,Z1452⟩,(R u49 Z2921 49),(R Z4470 u96 96)⟩,⟨⟨(R Z723 u70 70),(R Z6286 u118 118),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R Z1789 u33 33),(R Z7181 u104 104),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u63 Z3234 63),(R (R (R Z4948 u48 48) u76 76) u86 86)⟩,⟨⟨(R (R Z995 u24 24) u52 52),(R Z6730 u70 70),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R u42 Z2084 42),Z7428,(R u42 Z2084 42),(R u42 Z2084 42)⟩,Z3616,(R (R Z5195 u84 84) u86 86)⟩⟩,⟨⟨⟨Z146,(R Z5555 u48 48),Z146,Z146⟩,⟨Z1324,(R Z6897 u70 70),Z1324,Z1324⟩,(R u63 (R u15 Z2417 15) 63),Z4186⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z6086 u70 70),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1502,Z7062,Z1502,Z1502⟩,(R u124 Z3004 124),(R Z4568 u100 100)⟩,⟨⟨(R u79 Z755 79),Z6452,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1871,Z7222,Z1871,Z1871⟩,Z3372,(R (R Z5003 u76 76) u96 96)⟩,⟨⟨Z1085,Z6755,Z1085,Z1085⟩,⟨(R u42 (R u34 Z2150 34) 42),(R Z7488 u118 118),(R u42 (R u34 Z2150 34) 42),(R u42 (R u34 Z2150 34) 42)⟩,Z3686,(R (R Z5237 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5331 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1256,Z6821,Z1256,Z1256⟩,⟨Z2240,Z7659,Z2240,Z2240⟩,Z3830⟩,⟨⟨(R u65 Z237 65),(R Z5719 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1369,(R Z6937 u70 70),Z1369,Z1369⟩,(R u113 Z2537 113),(R (R Z4270 u86 86) u96 96)⟩,⟨⟨Z587,(R Z6162 u118 118),Z587,Z587⟩,⟨Z1536,(R Z7111 u104 104),Z1536,Z1536⟩,(R u63 Z3128 63),(R (R Z4795 u48 48) u86 86)⟩,⟨⟨Z875,(R Z6632 u104 104),Z875,Z875⟩,⟨(R u34 Z1931 34),(R Z7277 u104 104),(R u34 Z1931 34),(R u34 Z1931 34)⟩,Z3489,(R (R Z5077 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5374 u86 86) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1289,Z6851,Z1289,Z1289⟩,⟨Z2338,(R Z7717 u104 104),Z2338,Z2338⟩,(R Z4008 u96 96)⟩,⟨⟨(R u79 Z331 79),Z5960,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1397,(R (R Z6990 u70 70) u118 118),Z1397,Z1397⟩,(R u113 Z2743 113),(R Z4330 u100 100)⟩,⟨⟨Z695,Z6216,Z695,Z695⟩,⟨(R Z1628 u24 24),(R Z7157 u104 104),(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z3194,(R (R Z4924 u76 76) u84 84)⟩,⟨⟨Z937,Z6700,Z937,Z937⟩,⟨Z2002,(R Z7336 u104 104),Z2002,Z2002⟩,Z3543,(R Z5139 u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5469 u48 48) u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1305,(R Z6883 u118 118),Z1305,Z1305⟩,⟨Z2378,Z7836,Z2378,Z2378⟩,(R Z4098 u76 76)⟩,⟨⟨(R u65 Z440 65),(R Z6038 u70 70),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1480,(R (R Z7032 u70 70) u118 118),Z1480,Z1480⟩,(R u113 Z2943 113),Z4510⟩,⟨⟨(R u79 Z743 79),(R Z6322 u104 104),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1815 u100 100) u115 115),Z7191,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,(R u127 Z3255 127),(R (R Z4969 u76 76) u100 100)⟩,⟨⟨Z1046,Z6737,Z1046,Z1046⟩,⟨(R Z2131 u106 106),Z7439,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3632,(R (R Z5199 u84 84) u86 86)⟩⟩,⟨⟨⟨Z160,(R (R Z5598 u96 96) u100 100),Z160,Z160⟩,⟨Z1328,(R Z6902 u70 70),Z1328,Z1328⟩,(R u127 (R u79 Z2443 79) 127),(R Z4200 u84 84)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z6100 u70 70),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1506,Z7071,Z1506,Z1506⟩,(R u127 (R u124 Z3045 124) 127),(R Z4718 u48 48)⟩,⟨⟨(R u15 Z763 15),Z6476,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1900,Z7230,Z1900,Z1900⟩,Z3380,(R (R (R Z5017 u48 48) u76 76) u100 100)⟩,⟨⟨Z1095,Z6767,Z1095,Z1095⟩,⟨(R u42 (R u34 Z2154 34) 42),Z7574,(R u42 (R u34 Z2154 34) 42),(R u42 (R u34 Z2154 34) 42)⟩,Z3716,(R (R Z5259 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5342 u86 86) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1262,Z6825,Z1262,Z1262⟩,⟨(R u42 Z2246 42),(R (R Z7671 u104 104) u118 118),(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3866⟩,⟨⟨Z262,(R (R Z5728 u48 48) u96 96),Z262,Z262⟩,⟨Z1376,(R Z6942 u70 70),Z1376,Z1376⟩,(R u49 (R u34 Z2547 34) 49),(R Z4278 u86 86)⟩,⟨⟨(R u15 Z622 15),Z6170,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1549 u96 96),Z7117,(R Z1549 u96 96),(R Z1549 u96 96)⟩,(R u127 Z3152 127),(R Z4850 u96 96)⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z6652 u104 104),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u34 Z1937 34),(R Z7285 u118 118),(R u34 Z1937 34),(R u34 Z1937 34)⟩,Z3498,(R Z5087 u86 86)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z5382 u86 86),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1293,Z6858,Z1293,Z1293⟩,⟨Z2345,(R Z7777 u104 104),Z2345,Z2345⟩,(R (R Z4056 u76 76) u84 84)⟩,⟨⟨(R u79 Z346 79),Z5982,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1405,(R (R Z7009 u70 70) u104 104),Z1405,Z1405⟩,Z2762,(R Z4354 u48 48)⟩,⟨⟨Z709,Z6232,Z709,Z709⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7165 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3213,(R (R Z4931 u76 76) u84 84)⟩,⟨⟨(R Z964 u84 84),(R Z6714 u70 70),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2028 u104 104) u119 119),Z7345,(R (R Z2028 u104 104) u119 119),(R (R Z2028 u104 104) u119 119)⟩,Z3579,(R Z5156 u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5531,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1315,(R Z6888 u70 70),Z1315,Z1315⟩,⟨Z2388,(R Z7848 u118 118),Z2388,Z2388⟩,(R (R Z4108 u48 48) u76 76)⟩,⟨⟨(R u65 Z452 65),(R Z6056 u70 70),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1493,Z7042,Z1493,Z1493⟩,(R u113 Z2953 113),(R Z4536 u96 96)⟩,⟨⟨(R u79 Z747 79),(R Z6342 u118 118),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u34 Z1822 34),Z7197,(R u34 Z1822 34),(R u34 Z1822 34)⟩,(R (R u127 (R Z3263 u119 119) 127) u128 128),(R Z4978 u76 76)⟩,⟨⟨(R Z1071 u86 86),Z6742,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u42 (R u34 Z2138 34) 42),(R Z7459 u118 118),(R u42 (R u34 Z2138 34) 42),(R u42 (R u34 Z2138 34) 42)⟩,Z3639,(R (R (R Z5204 u48 48) u84 84) u86 86)⟩⟩,⟨⟨⟨Z165,(R (R Z5613 u48 48) u100 100),Z165,Z165⟩,⟨Z1332,(R (R Z6910 u70 70) u104 104),Z1332,Z1332⟩,(R (R Z2501 u104 104) u128 128),(R (R Z4216 u84 84) u100 100)⟩,⟨⟨(R u15 Z531 15),Z6110,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1510,(R Z7080 u118 118),Z1510,Z1510⟩,(R u127 Z3057 127),(R Z4742 u76 76)⟩,⟨⟨(R u79 Z788 79),(R Z6506 u104 104),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1912,Z7234,Z1912,Z1912⟩,Z3417,(R Z5024 u76 76)⟩,⟨⟨(R Z1151 u24 24),Z6774,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2191,(R Z7617 u104 104),Z2191,Z2191⟩,Z3739,(R (R (R Z5273 u48 48) u84 84) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5309 u48 48) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1161 88),Z6788,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2223,Z7637,Z2223,Z2223⟩,Z3773⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z5663 u100 100),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1337,(R Z6916 u70 70),Z1337,Z1337⟩,(R u49 Z2514 49),(R Z4236 u84 84)⟩,⟨⟨(R u79 Z557 79),Z6136,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1515,Z7099,Z1515,Z1515⟩,(R u124 (R u116 Z3111 116) 124),(R Z4770 u84 84)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6532,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1923,Z7247,Z1923,Z1923⟩,Z3437,(R (R Z5053 u48 48) u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5359 u48 48) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1274,Z6833,Z1274,Z1274⟩,⟨Z2295,Z7681,Z2295,Z2295⟩,Z3885⟩,⟨⟨Z272,(R (R Z5775 u48 48) u100 100),Z272,Z272⟩,⟨Z1389,(R Z6973 u70 70),Z1389,Z1389⟩,(R u49 Z2607 49),(R Z4294 u86 86)⟩,⟨⟨(R u79 Z656 79),Z6188,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7138 u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z3164 127),(R Z4872 u48 48)⟩,⟨⟨Z917,Z6672,Z917,Z917⟩,⟨Z1948,Z7295,Z1948,Z1948⟩,Z3527,Z5114⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5404 u48 48) u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1298,Z6869,Z1298,Z1298⟩,⟨(R u42 Z2355 42),(R (R Z7801 u104 104) u118 118),(R u42 Z2355 42),(R u42 Z2355 42)⟩,(R Z4070 u76 76)⟩,⟨⟨(R u88 Z385 88),Z6010,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u124 Z1424 124),(R (R Z7018 u70 70) u104 104),(R u124 Z1424 124),(R u124 Z1424 124)⟩,(R u63 Z2826 63),(R Z4426 u96 96)⟩,⟨⟨(R Z719 u70 70),(R Z6266 u104 104),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1765,Z7176,Z1765,Z1765⟩,(R (R Z3227 u118 118) u128 128),(R (R (R Z4941 u76 76) u86 86) u96 96)⟩,⟨⟨Z973,(R (R Z6724 u70 70) u104 104),Z973,Z973⟩,⟨(R Z2053 u56 56),Z7422,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3613,(R Z5183 u48 48)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5541 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1321,(R (R Z6894 u70 70) u104 104),Z1321,Z1321⟩,(R Z2396 u106 106),(R Z4148 u96 96)⟩,⟨⟨(R u42 Z478 42),(R Z6080 u70 70),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1499,(R Z7051 u118 118),Z1499,Z1499⟩,(R Z2987 u60 60),(R Z4554 u100 100)⟩,⟨⟨(R u79 Z752 79),Z6430,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u34 Z1831 34),Z7216,(R u34 Z1831 34),(R u34 Z1831 34)⟩,Z3351,(R Z4990 u76 76)⟩,⟨⟨Z1082,Z6749,Z1082,Z1082⟩,⟨(R u42 (R u34 Z2145 34) 42),(R Z7481 u118 118),(R u42 (R u34 Z2145 34) 42),(R u42 (R u34 Z2145 34) 42)⟩,Z3670,(R (R Z5231 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R Z5327 u86 86),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1235,Z6817,Z1235,Z1235⟩,⟨Z2236,(R Z7653 u104 104),Z2236,Z2236⟩,Z3816⟩,⟨⟨(R u1 Z213 1),(R (R (R Z5713 u48 48) u96 96) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1341,(R (R Z6930 u70 70) u118 118),Z1341,Z1341⟩,(R u113 Z2534 113),(R Z4258 u86 86)⟩,⟨⟨Z580,Z6150,Z580,Z580⟩,⟨Z1520,Z7103,Z1520,Z1520⟩,(R (R u124 Z3120 124) u128 128),(R (R Z4789 u86 86) u100 100)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6600,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1927,Z7264,Z1927,Z1927⟩,Z3460,(R Z5064 u84 84)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5369 u48 48) u86 86) u96 96),Z35,Z35⟩,⟨Z1286,Z6838,Z1286,Z1286⟩,⟨Z2327,Z7706,Z2327,Z2327⟩,(R Z3986 u86 86)⟩,⟨⟨(R u15 Z309 15),(R Z5807 u48 48),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1394,(R Z6983 u70 70),Z1394,Z1394⟩,(R u49 Z2706 49),Z4314⟩,⟨⟨Z688,(R Z6206 u104 104),Z688,Z688⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7152 u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z3177,(R Z4912 u76 76)⟩,⟨⟨Z926,(R Z6684 u118 118),Z926,Z926⟩,⟨(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),Z7321,(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118)⟩,Z3539,(R Z5134 u48 48)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5434,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1302,(R Z6876 u118 118),Z1302,Z1302⟩,⟨Z2368,(R (R Z7828 u104 104) u118 118),Z2368,Z2368⟩,(R Z4086 u76 76)⟩,⟨⟨(R u1 Z426 1),(R Z6032 u70 70),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1470,(R Z7026 u70 70),Z1470,Z1470⟩,(R u49 Z2927 49),(R Z4472 u96 96)⟩,⟨⟨(R u15 Z726 15),Z6290,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1812 u100 100) u115 115),Z7183,(R (R Z1812 u100 100) u115 115),(R (R Z1812 u100 100) u115 115)⟩,(R u63 Z3241 63),(R (R Z4951 u76 76) u86 86)⟩,⟨⟨(R (R Z996 u24 24) u52 52),Z6731,(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨Z2122,Z7429,Z2122,Z2122⟩,Z3617,(R (R Z5196 u84 84) u86 86)⟩⟩,⟨⟨⟨Z155,Z5558,Z155,Z155⟩,⟨Z1325,(R (R Z6899 u70 70) u118 118),Z1325,Z1325⟩,(R u63 (R u15 Z2420 15) 63),(R (R Z4190 u84 84) u86 86)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z6094 u70 70) u118 118),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1503,Z7063,Z1503,Z1503⟩,(R (R Z3016 u106 106) u114 114),(R Z4572 u100 100)⟩,⟨⟨(R u79 Z757 79),(R Z6466 u104 104),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1873,Z7226,Z1873,Z1873⟩,Z3375,(R (R Z5006 u76 76) u96 96)⟩,⟨⟨Z1086,(R Z6757 u104 104),Z1086,Z1086⟩,⟨(R u42 (R u34 Z2151 34) 42),Z7567,(R u42 (R u34 Z2151 34) 42),(R u42 (R u34 Z2151 34) 42)⟩,Z3690,(R Z5238 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5336 u48 48) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1257,(R Z6822 u104 104),Z1257,Z1257⟩,⟨Z2241,Z7662,Z2241,Z2241⟩,Z3847⟩,⟨⟨(R u65 Z238 65),(R Z5720 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1370,(R (R Z6939 u70 70) u104 104),Z1370,Z1370⟩,(R u113 Z2538 113),(R (R Z4272 u86 86) u96 96)⟩,⟨⟨Z588,(R Z6164 u118 118),Z588,Z588⟩,⟨Z1545,Z7112,Z1545,Z1545⟩,(R u63 Z3136 63),(R Z4815 u96 96)⟩,⟨⟨Z887,(R Z6636 u104 104),Z887,Z887⟩,⟨Z1934,Z7279,Z1934,Z1934⟩,Z3491,(R (R Z5078 u86 86) u100 100)⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R (R Z5377 u86 86) u100 100),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1290,Z6852,Z1290,Z1290⟩,⟨Z2340,(R Z7725 u118 118),Z2340,Z2340⟩,(R Z4012 u100 100)⟩,⟨⟨(R u79 Z335 79),Z5962,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1399,(R (R Z7002 u70 70) u104 104),Z1399,Z1399⟩,(R u113 Z2744 113),(R Z4332 u100 100)⟩,⟨⟨Z703,(R Z6226 u118 118),Z703,Z703⟩,⟨Z1629,Z7158,Z1629,Z1629⟩,Z3195,(R (R (R Z4926 u76 76) u84 84) u96 96)⟩,⟨⟨Z940,(R Z6710 u118 118),Z940,Z940⟩,⟨(R (R Z2024 u104 104) u119 119),Z7338,(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,Z3553,(R (R Z5144 u48 48) u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5510 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1306,(R Z6884 u70 70),Z1306,Z1306⟩,⟨Z2382,Z7839,Z2382,Z2382⟩,(R Z4100 u76 76)⟩,⟨⟨(R u65 Z441 65),(R Z6042 u70 70),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1481,(R (R Z7036 u70 70) u118 118),Z1481,Z1481⟩,(R u113 Z2946 113),(R (R Z4516 u96 96) u100 100)⟩,⟨⟨(R u79 Z744 79),Z6328,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1817 u115 115),Z7193,(R Z1817 u115 115),(R Z1817 u115 115)⟩,(R u127 Z3256 127),(R Z4973 u76 76)⟩,⟨⟨Z1048,Z6739,Z1048,Z1048⟩,⟨(R Z2133 u106 106),(R Z7442 u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3633,(R (R Z5200 u84 84) u86 86)⟩⟩,⟨⟨⟨Z161,(R Z5599 u96 96),Z161,Z161⟩,⟨Z1329,(R Z6905 u70 70),Z1329,Z1329⟩,(R u127 (R u79 Z2446 79) 127),(R Z4204 u84 84)⟩,⟨⟨Z512,Z6104,Z512,Z512⟩,⟨Z1507,Z7074,Z1507,Z1507⟩,(R u127 (R u124 Z3050 124) 127),(R Z4733 u76 76)⟩,⟨⟨(R u15 Z764 15),(R Z6488 u118 118),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1901,(R Z7231 u104 104),Z1901,Z1901⟩,Z3392,(R (R Z5020 u76 76) u100 100)⟩,⟨⟨Z1096,Z6768,Z1096,Z1096⟩,⟨(R u42 (R u34 Z2156 34) 42),Z7577,(R u42 (R u34 Z2156 34) 42),(R u42 (R u34 Z2156 34) 42)⟩,Z3724,(R (R (R Z5264 u48 48) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5343 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1264,(R Z6827 u118 118),Z1264,Z1264⟩,⟨Z2251,(R Z7672 u104 104),Z2251,Z2251⟩,Z3868⟩,⟨⟨Z263,(R (R Z5739 u48 48) u96 96),Z263,Z263⟩,⟨Z1381,(R (R Z6944 u70 70) u118 118),Z1381,Z1381⟩,(R u49 Z2548 49),(R Z4282 u86 86)⟩,⟨⟨(R u15 Z634 15),Z6172,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z7121 u104 104),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,(R u127 Z3153 127),(R Z4859 u100 100)⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u114 114),Z6654,(R (R (R Z912 u84 84) u86 86) u114 114),(R (R (R Z912 u84 84) u86 86) u114 114)⟩,⟨Z1940,Z7286,Z1940,Z1940⟩,Z3500,Z5093⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5384 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1294,Z6862,Z1294,Z1294⟩,⟨Z2347,(R (R Z7780 u104 104) u118 118),Z2347,Z2347⟩,(R (R Z4058 u76 76) u86 86)⟩,⟨⟨Z353,Z5984,Z353,Z353⟩,⟨Z1406,(R Z7011 u70 70),Z1406,Z1406⟩,Z2773,Z4366⟩,⟨⟨Z710,Z6242,Z710,Z710⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7166,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3222,(R (R (R Z4933 u48 48) u76 76) u84 84)⟩,⟨⟨(R (R Z965 u84 84) u115 115),(R Z6716 u70 70),(R (R Z965 u84 84) u115 115),(R (R Z965 u84 84) u115 115)⟩,⟨Z2031,Z7348,Z2031,Z2031⟩,Z3585,Z5157⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5532 u96 96) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1316,(R Z6889 u70 70),Z1316,Z1316⟩,Z2389,(R Z4126 u86 86)⟩,⟨⟨Z455,(R Z6058 u70 70),Z455,Z455⟩,⟨Z1494,Z7044,Z1494,Z1494⟩,(R u113 Z2955 113),(R (R Z4538 u48 48) u96 96)⟩,⟨⟨(R u79 Z748 79),Z6346,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1823,Z7198,Z1823,Z1823⟩,(R u63 Z3268 63),(R (R Z4980 u76 76) u96 96)⟩,⟨⟨(R Z1072 u86 86),Z6743,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u42 Z2139 42),Z7460,(R u42 Z2139 42),(R u42 Z2139 42)⟩,Z3641,(R (R Z5207 u84 84) u86 86)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5653 u96 96) u100 100),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1333,(R Z6911 u70 70),Z1333,Z1333⟩,(R Z2503 u128 128),(R Z4218 u84 84)⟩,⟨⟨(R u79 Z550 79),Z6120,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1511,Z7081,Z1511,Z1511⟩,(R u127 Z3063 127),(R Z4750 u76 76)⟩,⟨⟨(R u79 Z793 79),Z6512,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1918,(R Z7236 u118 118),Z1918,Z1918⟩,Z3420,(R (R Z5025 u48 48) u76 76)⟩,⟨⟨(R Z1153 u24 24),(R Z6777 u118 118),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2212,Z7626,Z2212,Z2212⟩,Z3741,(R Z5277 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5317 u86 86) u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1181 u119 119),(R Z6791 u118 118),(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨Z2224,Z7638,Z2224,Z2224⟩,Z3810⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z5671 u100 100),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1338,(R Z6917 u70 70),Z1338,Z1338⟩,(R u49 Z2515 49),(R (R Z4238 u48 48) u84 84)⟩,⟨⟨(R Z562 u76 76),(R Z6142 u104 104),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1516,(R Z7100 u104 104),Z1516,Z1516⟩,(R u124 (R u116 Z3112 116) 124),(R Z4775 u84 84)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6576 u104 104),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1924,(R Z7258 u104 104),Z1924,Z1924⟩,Z3439,(R (R Z5057 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5362 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1282,Z6834,Z1282,Z1282⟩,⟨Z2318,Z7684,Z2318,Z2318⟩,Z3886⟩,⟨⟨Z273,(R (R Z5785 u48 48) u100 100),Z273,Z273⟩,⟨Z1390,(R (R Z6975 u70 70) u104 104),Z1390,Z1390⟩,(R u49 Z2609 49),(R (R Z4298 u48 48) u86 86)⟩,⟨⟨(R u79 Z660 79),Z6190,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7144,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z3165 127),(R Z4879 u48 48)⟩,⟨⟨Z922,Z6674,Z922,Z922⟩,⟨(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),Z7296,(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118)⟩,Z3531,Z5118⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5407 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1299,Z6870,Z1299,Z1299⟩,⟨Z2358,Z7811,Z2358,Z2358⟩,(R (R Z4078 u76 76) u96 96)⟩,⟨⟨(R u88 Z396 88),Z6012,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z7020 u70 70) u104 104) u118 118),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,Z2912,(R Z4432 u100 100)⟩,⟨⟨(R Z721 u70 70),Z6274,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1770,Z7177,Z1770,Z1770⟩,(R u63 Z3232 63),(R (R (R Z4942 u76 76) u86 86) u100 100)⟩,⟨⟨Z978,(R Z6726 u70 70),Z978,Z978⟩,⟨(R (R Z2056 u48 48) u56 56),Z7423,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,Z3614,(R (R Z5193 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5547 u48 48) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1322,(R Z6895 u70 70),Z1322,Z1322⟩,(R Z2397 u106 106),Z4154⟩,⟨⟨Z480,(R Z6082 u70 70),Z480,Z480⟩,⟨Z1500,Z7052,Z1500,Z1500⟩,(R u124 Z2992 124),(R Z4556 u100 100)⟩,⟨⟨(R u79 Z753 79),Z6432,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u34 Z1833 34),Z7218,(R u34 Z1833 34),(R u34 Z1833 34)⟩,Z3352,(R Z4996 u76 76)⟩,⟨⟨Z1083,Z6752,Z1083,Z1083⟩,⟨(R u42 Z2146 42),Z7482,(R u42 Z2146 42),(R u42 Z2146 42)⟩,Z3675,(R Z5234 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5328 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1241,Z6818,Z1241,Z1241⟩,⟨Z2237,Z7655,Z2237,Z2237⟩,Z3817⟩,⟨⟨(R u65 Z232 65),(R (R Z5716 u96 96) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1343,(R Z6934 u70 70),Z1343,Z1343⟩,(R u113 Z2535 113),(R Z4262 u86 86)⟩,⟨⟨Z581,Z6152,Z581,Z581⟩,⟨Z1532,Z7106,Z1532,Z1532⟩,Z3124,(R Z4790 u86 86)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6610,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1928,(R Z7273 u104 104),Z1928,Z1928⟩,Z3465,(R Z5072 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5372 u86 86) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1287,(R Z6849 u104 104),Z1287,Z1287⟩,⟨Z2329,(R Z7713 u104 104),Z2329,Z2329⟩,Z3990⟩,⟨⟨(R u15 Z320 15),(R Z5813 u48 48),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1395,(R (R Z6985 u70 70) u104 104),Z1395,Z1395⟩,(R u49 Z2707 49),Z4322⟩,⟨⟨Z689,Z6212,Z689,Z689⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7153 u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z3182,(R (R (R Z4921 u76 76) u84 84) u86 86)⟩,⟨⟨Z935,Z6686,Z935,Z935⟩,⟨Z1977,Z7331,Z1977,Z1977⟩,Z3540,Z5137⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5439 u48 48),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1303,Z6877,Z1303,Z1303⟩,⟨Z2376,Z7833,Z2376,Z2376⟩,(R Z4088 u76 76)⟩,⟨⟨(R u65 Z434 65),(R Z6034 u70 70),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1471,(R (R Z7029 u70 70) u118 118),Z1471,Z1471⟩,(R u49 Z2932 49),Z4494⟩,⟨⟨(R u15 Z741 15),Z6292,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1813 u100 100),(R Z7186 u118 118),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u63 Z3247 63),(R Z4966 u76 76)⟩,⟨⟨Z1023,Z6735,Z1023,Z1023⟩,⟨Z2125,(R Z7432 u118 118),Z2125,Z2125⟩,Z3618,(R (R (R Z5197 u84 84) u86 86) u96 96)⟩⟩,⟨⟨⟨Z158,(R Z5573 u48 48),Z158,Z158⟩,⟨Z1326,(R Z6900 u70 70),Z1326,Z1326⟩,(R u63 (R u15 Z2421 15) 63),(R (R Z4192 u84 84) u86 86)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z6096 u70 70) u118 118),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1504,Z7067,Z1504,Z1504⟩,Z3018,(R (R Z4576 u48 48) u100 100)⟩,⟨⟨(R u15 Z760 15),Z6472,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1894 u33 33),Z7227,(R Z1894 u33 33),(R Z1894 u33 33)⟩,Z3376,(R (R (R Z5008 u48 48) u76 76) u96 96)⟩,⟨⟨Z1093,Z6759,Z1093,Z1093⟩,⟨(R u42 Z2152 42),(R Z7571 u104 104),(R u42 Z2152 42),(R u42 Z2152 42)⟩,Z3691,(R (R Z5243 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5339 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1259,Z6823,Z1259,Z1259⟩,⟨Z2242,(R Z7665 u118 118),Z2242,Z2242⟩,Z3854⟩,⟨⟨(R u65 Z239 65),(R (R Z5721 u48 48) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1371,(R Z6940 u70 70),Z1371,Z1371⟩,(R (R (R u113 Z2540 113) u114 114) u115 115),(R (R Z4274 u86 86) u100 100)⟩,⟨⟨Z590,Z6166,Z590,Z590⟩,⟨(R (R Z1547 u86 86) u96 96),Z7113,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,(R u63 Z3140 63),(R Z4816 u100 100)⟩,⟨⟨Z888,(R (R Z6646 u104 104) u118 118),Z888,Z888⟩,⟨(R u34 Z1935 34),Z7282,(R u34 Z1935 34),(R u34 Z1935 34)⟩,Z3495,(R Z5082 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5378 u48 48) u86 86) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1291,(R Z6854 u118 118),Z1291,Z1291⟩,⟨Z2341,Z7726,Z2341,Z2341⟩,Z4014⟩,⟨⟨(R u79 Z341 79),Z5964,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1400,(R Z7004 u70 70),Z1400,Z1400⟩,(R u113 Z2745 113),Z4334⟩,⟨⟨Z704,(R Z6228 u118 118),Z704,Z704⟩,⟨(R Z1630 u24 24),Z7162,(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z3200,(R (R (R Z4927 u76 76) u84 84) u100 100)⟩,⟨⟨Z941,(R Z6712 u118 118),Z941,Z941⟩,⟨(R Z2025 u104 104),(R Z7341 u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3575,(R Z5147 u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5520,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1307,(R Z6885 u70 70),Z1307,Z1307⟩,⟨Z2383,(R Z7842 u118 118),Z2383,Z2383⟩,(R Z4104 u76 76)⟩,⟨⟨(R u65 Z447 65),(R Z6050 u70 70),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1482,Z7038,Z1482,Z1482⟩,(R u113 Z2947 113),(R Z4520 u96 96)⟩,⟨⟨(R u79 Z745 79),Z6330,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u34 Z1819 34),(R Z7195 u104 104),(R u34 Z1819 34),(R u34 Z1819 34)⟩,(R u127 Z3258 127),(R Z4974 u76 76)⟩,⟨⟨Z1064,Z6740,Z1064,Z1064⟩,⟨(R Z2134 u106 106),(R Z7454 u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3635,(R (R Z5202 u84 84) u86 86)⟩⟩,⟨⟨⟨Z163,(R Z5608 u100 100),Z163,Z163⟩,⟨Z1330,(R Z6906 u70 70),Z1330,Z1330⟩,(R u127 (R u79 Z2447 79) 127),(R Z4208 u84 84)⟩,⟨⟨(R u15 Z518 15),Z6106,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1508,(R Z7075 u104 104),Z1508,Z1508⟩,(R u127 (R u124 Z3051 124) 127),(R (R Z4735 u76 76) u86 86)⟩,⟨⟨(R u15 Z766 15),Z6492,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1905,Z7232,Z1905,Z1905⟩,Z3395,(R Z5021 u76 76)⟩,⟨⟨(R Z1100 u24 24),Z6770,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u42 Z2159 42),Z7587,(R u42 Z2159 42),(R u42 Z2159 42)⟩,Z3735,(R (R Z5267 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5348 u48 48) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1265,Z6828,Z1265,Z1265⟩,⟨(R u42 Z2257 42),Z7674,(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3874⟩,⟨⟨Z268,(R Z5753 u100 100),Z268,Z268⟩,⟨Z1382,(R Z6945 u70 70),Z1382,Z1382⟩,(R u49 (R u34 Z2549 34) 49),(R Z4284 u86 86)⟩,⟨⟨(R u79 Z646 79),Z6174,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1552 u86 86) u96 96),Z7123,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,(R u127 Z3154 127),(R Z4863 u100 100)⟩,⟨⟨(R (R (R Z913 u84 84) u86 86) u114 114),Z6656,(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨(R u34 Z1941 34),(R Z7288 u118 118),(R u34 Z1941 34),(R u34 Z1941 34)⟩,Z3510,Z5103⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R (R Z5386 u48 48) u86 86),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1295,(R Z6864 u104 104),Z1295,Z1295⟩,⟨Z2348,(R Z7781 u104 104),Z2348,Z2348⟩,(R (R Z4060 u76 76) u86 86)⟩,⟨⟨Z366,Z5986,Z366,Z366⟩,⟨Z1408,(R (R Z7014 u70 70) u118 118),Z1408,Z1408⟩,(R Z2775 u56 56),Z4370⟩,⟨⟨Z713,Z6246,Z713,Z713⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7169,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z3224 u118 118) u128 128),(R (R Z4938 u76 76) u86 86)⟩,⟨⟨(R (R Z966 u84 84) u115 115),(R Z6719 u70 70),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z2034,Z7387,Z2034,Z2034⟩,Z3589,Z5159⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5533 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1317,(R Z6890 u70 70),Z1317,Z1317⟩,Z2390,Z4130⟩,⟨⟨Z459,(R Z6066 u70 70),Z459,Z459⟩,⟨Z1495,(R Z7046 u104 104),Z1495,Z1495⟩,(R u113 Z2956 113),(R (R Z4540 u48 48) u96 96)⟩,⟨⟨(R u79 Z749 79),Z6348,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1825,(R Z7200 u118 118),Z1825,Z1825⟩,Z3317,(R (R Z4981 u76 76) u100 100)⟩,⟨⟨(R Z1074 u86 86),Z6744,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u42 Z2140 42),(R Z7468 u104 104),(R u42 Z2140 42),(R u42 Z2140 42)⟩,Z3642,(R Z5222 u84 84)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5654 u96 96),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1334,(R Z6912 u70 70),Z1334,Z1334⟩,(R (R Z2504 u104 104) u128 128),(R Z4220 u84 84)⟩,⟨⟨(R u79 Z551 79),Z6124,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1512,Z7095,Z1512,Z1512⟩,(R u124 (R u116 Z3099 116) 124),(R Z4758 u100 100)⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z6514,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1919,Z7237,Z1919,Z1919⟩,Z3432,(R Z5028 u76 76)⟩,⟨⟨(R Z1154 u24 24),Z6781,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2214,(R Z7632 u118 118),Z2214,Z2214⟩,Z3756,(R (R Z5281 u48 48) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5318 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u120 (R u88 Z1218 88) 120),Z6792,(R u120 (R u88 Z1218 88) 120),(R u120 (R u88 Z1218 88) 120)⟩,⟨Z2229,(R Z7641 u118 118),Z2229,Z2229⟩,Z3813⟩,⟨⟨(R u1 Z200 1),Z5679,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1339,(R Z6920 u70 70),Z1339,Z1339⟩,(R u49 Z2518 49),(R (R Z4240 u48 48) u84 84)⟩,⟨⟨Z577,(R Z6144 u104 104),Z577,Z577⟩,⟨Z1518,Z7101,Z1518,Z1518⟩,(R u124 Z3113 124),(R (R Z4780 u48 48) u84 84)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6582,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u34 Z1925 34),Z7260,(R u34 Z1925 34),(R u34 Z1925 34)⟩,Z3455,(R Z5059 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5363 u86 86) u96 96) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1283,Z6835,Z1283,Z1283⟩,⟨Z2319,(R Z7698 u104 104),Z2319,Z2319⟩,(R Z3976 u76 76)⟩,⟨⟨Z300,(R Z5792 u48 48),Z300,Z300⟩,⟨Z1392,(R Z6977 u70 70),Z1392,Z1392⟩,(R u49 Z2610 49),(R (R Z4300 u48 48) u86 86)⟩,⟨⟨Z669,Z6192,Z669,Z669⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7145 u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z3166 127),(R Z4907 u76 76)⟩,⟨⟨Z923,Z6676,Z923,Z923⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z7302,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,Z3536,(R Z5127 u96 96)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),(R (R Z5414 u48 48) u86 86),(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨Z1300,Z6873,Z1300,Z1300⟩,⟨(R u42 Z2366 42),(R (R Z7825 u104 104) u118 118),(R u42 Z2366 42),(R u42 Z2366 42)⟩,(R (R Z4080 u76 76) u96 96)⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z6028,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1447,(R (R Z7021 u70 70) u104 104),Z1447,Z1447⟩,(R u49 Z2920 49),(R Z4454 u48 48)⟩,⟨⟨(R Z722 u70 70),Z6276,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R Z1788 u33 33),Z7179,(R Z1788 u33 33),(R Z1788 u33 33)⟩,(R u63 Z3233 63),(R (R Z4943 u76 76) u86 86)⟩,⟨⟨Z984,(R (R Z6729 u70 70) u118 118),Z984,Z984⟩,⟨Z2083,(R Z7427 u104 104),Z2083,Z2083⟩,Z3615,(R (R Z5194 u84 84) u86 86)⟩⟩,⟨⟨⟨Z141,(R Z5550 u100 100),Z141,Z141⟩,⟨Z1323,(R Z6896 u70 70),Z1323,Z1323⟩,(R Z2399 u106 106),(R Z4174 u48 48)⟩,⟨⟨(R Z506 u76 76),(R Z6084 u70 70),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1501,Z7057,Z1501,Z1501⟩,(R u124 Z2995 124),(R Z4560 u100 100)⟩,⟨⟨(R u79 Z754 79),Z6448,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1836,(R Z7220 u104 104),Z1836,Z1836⟩,Z3359,(R (R (R Z5002 u76 76) u96 96) u100 100)⟩,⟨⟨Z1084,Z6753,Z1084,Z1084⟩,⟨(R u42 (R u34 Z2147 34) 42),(R Z7484 u118 118),(R u42 (R u34 Z2147 34) 42),(R u42 (R u34 Z2147 34) 42)⟩,Z3680,(R (R Z5236 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5329 u86 86) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1242,Z6820,Z1242,Z1242⟩,⟨Z2238,(R Z7658 u118 118),Z2238,Z2238⟩,Z3823⟩,⟨⟨(R u65 Z233 65),(R Z5717 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1366,(R Z6935 u70 70),Z1366,Z1366⟩,(R u113 Z2536 113),(R Z4266 u86 86)⟩,⟨⟨Z585,Z6156,Z585,Z585⟩,⟨Z1533,Z7107,Z1533,Z1533⟩,(R u63 Z3127 63),(R Z4791 u86 86)⟩,⟨⟨Z864,Z6628,Z864,Z864⟩,⟨(R u34 Z1930 34),(R (R Z7276 u104 104) u118 118),(R u34 Z1930 34),(R u34 Z1930 34)⟩,Z3488,(R Z5075 u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5373 u86 86) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1288,Z6850,Z1288,Z1288⟩,⟨Z2330,(R (R Z7716 u104 104) u118 118),Z2330,Z2330⟩,Z4002⟩,⟨⟨(R u79 Z328 79),Z5935,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1396,(R Z6987 u70 70),Z1396,Z1396⟩,(R u49 Z2719 49),(R Z4326 u96 96)⟩,⟨⟨Z694,Z6214,Z694,Z694⟩,⟨(R Z1627 u24 24),(R Z7154 u104 104),(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z3188,(R (R Z4923 u76 76) u84 84)⟩,⟨⟨Z936,Z6688,Z936,Z936⟩,⟨Z1978,Z7332,Z1978,Z1978⟩,Z3542,(R (R Z5138 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5464 u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1304,Z6880,Z1304,Z1304⟩,⟨Z2377,(R Z7835 u118 118),Z2377,Z2377⟩,(R Z4092 u76 76)⟩,⟨⟨(R u65 Z437 65),(R Z6036 u70 70),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1478,(R Z7030 u70 70),Z1478,Z1478⟩,(R u113 Z2940 113),(R Z4498 u48 48)⟩,⟨⟨(R u79 Z742 79),Z6306,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1814 u100 100) u115 115),Z7190,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,(R u127 Z3253 127),(R (R Z4968 u76 76) u96 96)⟩,⟨⟨Z1025,Z6736,Z1025,Z1025⟩,⟨(R Z2130 u106 106),(R Z7437 u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3620,(R (R (R Z5198 u84 84) u86 86) u100 100)⟩⟩,⟨⟨⟨Z159,(R Z5583 u48 48),Z159,Z159⟩,⟨Z1327,(R Z6901 u70 70),Z1327,Z1327⟩,(R u127 (R u79 Z2437 79) 127),(R Z4196 u84 84)⟩,⟨⟨(R Z510 u106 106),(R Z6098 u70 70),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1505,Z7070,Z1505,Z1505⟩,(R u63 Z3037 63),(R Z4634 u48 48)⟩,⟨⟨(R u15 Z761 15),Z6474,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1896 u33 33),Z7229,(R Z1896 u33 33),(R Z1896 u33 33)⟩,Z3378,(R (R Z5012 u76 76) u100 100)⟩,⟨⟨Z1094,(R Z6762 u118 118),Z1094,Z1094⟩,⟨(R u42 (R u34 Z2153 34) 42),Z7573,(R u42 (R u34 Z2153 34) 42),(R u42 (R u34 Z2153 34) 42)⟩,Z3710,(R (R (R Z5258 u84 84) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5341 u86 86) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1260,Z6824,Z1260,Z1260⟩,⟨(R u42 Z2244 42),(R Z7668 u104 104),(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3861⟩,⟨⟨Z261,(R Z5724 u96 96),Z261,Z261⟩,⟨Z1375,(R Z6941 u70 70),Z1375,Z1375⟩,(R u49 Z2546 49),(R (R Z4276 u86 86) u100 100)⟩,⟨⟨(R u15 Z621 15),Z6168,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z7116 u118 118),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,(R u127 Z3151 127),(R (R Z4849 u96 96) u100 100)⟩,⟨⟨Z889,(R Z6650 u104 104),Z889,Z889⟩,⟨(R u34 Z1936 34),Z7283,(R u34 Z1936 34),(R u34 Z1936 34)⟩,Z3496,(R (R Z5084 u48 48) u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5381 u86 86) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1292,Z6855,Z1292,Z1292⟩,⟨Z2343,(R Z7728 u118 118),Z2343,Z2343⟩,(R Z4034 u48 48)⟩,⟨⟨(R u79 Z344 79),Z5966,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1402,(R (R Z7007 u70 70) u118 118),Z1402,Z1402⟩,(R (R Z2750 u118 118) u119 119),Z4350⟩,⟨⟨Z707,Z6230,Z707,Z707⟩,⟨(R Z1631 u24 24),Z7163,(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z3201,(R (R Z4928 u76 76) u84 84)⟩,⟨⟨Z960,(R Z6713 u70 70),Z960,Z960⟩,⟨(R (R Z2027 u104 104) u119 119),Z7344,(R (R Z2027 u104 104) u119 119),(R (R Z2027 u104 104) u119 119)⟩,Z3577,(R Z5148 u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5521 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1308,(R Z6886 u70 70),Z1308,Z1308⟩,⟨Z2384,Z7845,Z2384,Z2384⟩,(R (R Z4106 u48 48) u76 76)⟩,⟨⟨(R u65 Z450 65),(R Z6054 u70 70),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1491,Z7041,Z1491,Z1491⟩,(R u113 Z2952 113),(R Z4524 u96 96)⟩,⟨⟨(R u79 Z746 79),Z6332,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u34 Z1820 34),Z7196,(R u34 Z1820 34),(R u34 Z1820 34)⟩,(R u127 Z3259 127),(R (R Z4975 u48 48) u76 76)⟩,⟨⟨(R Z1070 u86 86),(R Z6741 u104 104),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2135,Z7455,Z2135,Z2135⟩,Z3637,(R (R Z5203 u84 84) u86 86)⟩⟩,⟨⟨⟨Z164,(R Z5611 u100 100),Z164,Z164⟩,⟨Z1331,(R Z6908 u70 70),Z1331,Z1331⟩,Z2493,(R (R Z4214 u84 84) u100 100)⟩,⟨⟨(R u15 Z519 15),Z6108,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1509,Z7077,Z1509,Z1509⟩,(R u127 Z3056 127),(R Z4737 u76 76)⟩,⟨⟨(R u79 Z786 79),Z6500,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1911,Z7233,Z1911,Z1911⟩,Z3397,(R Z5023 u76 76)⟩,⟨⟨Z1129,(R Z6772 u104 104),Z1129,Z1129⟩,⟨Z2189,Z7604,Z2189,Z2189⟩,Z3738,(R (R Z5268 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5352 u86 86) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1267,Z6830,Z1267,Z1267⟩,⟨(R u124 Z2274 124),Z7677,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3875⟩,⟨⟨Z270,(R (R Z5757 u48 48) u100 100),Z270,Z270⟩,⟨Z1387,(R Z6970 u70 70),Z1387,Z1387⟩,(R u49 Z2550 49),(R Z4290 u86 86)⟩,⟨⟨(R u79 Z647 79),Z6184,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1553,(R Z7126 u118 118),Z1553,Z1553⟩,(R u127 Z3162 127),(R (R Z4864 u48 48) u100 100)⟩,⟨⟨(R (R Z914 u84 84) u114 114),Z6660,(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨(R u34 Z1942 34),Z7289,(R u34 Z1942 34),(R u34 Z1942 34)⟩,Z3517,(R Z5104 u96 96)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R Z5389 u86 86),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1296,(R (R Z6867 u104 104) u118 118),Z1296,Z1296⟩,⟨(R u42 Z2353 42),(R Z7789 u118 118),(R u42 Z2353 42),(R u42 Z2353 42)⟩,(R Z4062 u76 76)⟩,⟨⟨(R Z377 u24 24),(R Z6004 u104 104),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1411,(R (R Z7016 u70 70) u104 104),Z1411,Z1411⟩,(R Z2776 u56 56),(R Z4406 u48 48)⟩,⟨⟨Z716,Z6250,Z716,Z716⟩,⟨(R u42 (R u34 Z1723 34) 42),(R Z7172 u118 118),(R u42 (R u34 Z1723 34) 42),(R u42 (R u34 Z1723 34) 42)⟩,(R (R Z3225 u118 118) u128 128),(R (R Z4939 u76 76) u86 86)⟩,⟨⟨(R (R Z967 u84 84) u115 115),(R Z6720 u70 70),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z2037,(R Z7390 u118 118),Z2037,Z2037⟩,Z3591,(R Z5161 u48 48)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5534 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1319,(R Z6892 u70 70),Z1319,Z1319⟩,Z2394,Z4142⟩,⟨⟨(R u42 Z472 42),(R Z6070 u70 70),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1496,Z7047,Z1496,Z1496⟩,(R u113 Z2958 113),(R Z4550 u96 96)⟩,⟨⟨(R u79 Z750 79),Z6404,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1827,Z7201,Z1827,Z1827⟩,Z3318,(R Z4982 u76 76)⟩,⟨⟨Z1075,(R Z6746 u118 118),Z1075,Z1075⟩,⟨(R u42 (R u34 Z2141 34) 42),(R (R Z7472 u104 104) u118 118),(R u42 (R u34 Z2141 34) 42),(R u42 (R u34 Z2141 34) 42)⟩,Z3649,(R (R Z5224 u84 84) u96 96)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5659 u48 48) u96 96),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1335,(R Z6913 u70 70),Z1335,Z1335⟩,(R (R Z2505 u104 104) u128 128),(R Z4224 u84 84)⟩,⟨⟨(R u79 Z555 79),Z6126,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1513,Z7096,Z1513,Z1513⟩,(R u124 (R u116 Z3105 116) 124),Z4759⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6516,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1920,(R Z7241 u104 104),Z1920,Z1920⟩,Z3434,(R (R Z5032 u48 48) u76 76)⟩,⟨⟨(R u88 Z1156 88),Z6782,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2217,Z7634,Z2217,Z2217⟩,Z3763,(R (R Z5288 u48 48) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17901 ok17901)
