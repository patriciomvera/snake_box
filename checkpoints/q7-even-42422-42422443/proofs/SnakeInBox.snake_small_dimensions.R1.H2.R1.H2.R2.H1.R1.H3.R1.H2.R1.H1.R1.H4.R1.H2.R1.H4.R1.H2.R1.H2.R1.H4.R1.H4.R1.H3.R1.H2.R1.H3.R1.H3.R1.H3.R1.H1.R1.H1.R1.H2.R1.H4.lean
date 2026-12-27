import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s26950 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 57349) (lf 57349)) (node (lf 30239724199943) (lf 918817895189413912) (lf 30239724199943) (lf 30239724199943)) (node (lf 133605092909203) (lf 1004413776973873164) (lf 133605092909203) (lf 133605092909203)) (node (lf 16644980916) (lf 8707836061681529323540) (lf 16644980916) (lf 16644980916))) (node (node (lf 1812045835) (lf 109964249595950) (lf 1812045835) (lf 1812045835)) (node (lf 65424767508503) (lf 1117005965339246638) (lf 65424767508503) (lf 65424767508503)) (node (lf 136904298930377) (lf 882810542271004722) (lf 136904298930377) (lf 136904298930377)) (node (lf 1007735) (lf 107764085456946) (lf 1007735) (lf 1007735))) (node (node (lf 7748434236364146507923) (lf 927851487487967304) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 614467) (lf 123157382824032) (lf 614467) (lf 614467)) (node (lf 876647) (lf 14765514844) (lf 876647) (lf 876647)) (node (lf 3178789) (lf 8560181070686570725444) (lf 3178789) (lf 3178789))) (node (node (lf 14698373275) (lf 900819985864507408) (lf 14698373275) (lf 14698373275)) (node (lf 99739700883462732043010058) (lf 1008916275210747976) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742763) (lf 1062968266563715080) (lf 7315742763) (lf 7315742763)) (lf 3359055))) (node (node (node (lf 1204359) (lf 13087703056) (lf 1204359) (lf 1204359)) (node (lf 12550758539) (lf 109963242962990) (lf 12550758539) (lf 12550758539)) (node (lf 6241689621) (lf 12819005460) (lf 6241689621) (lf 6241689621)) (node (lf 16712130743) (lf 12616957988) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624500363) (lf 100067639058486) (lf 13624500363) (lf 13624500363)) (node (lf 66524279136281) (lf 837769598329110582) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139091) (lf 1826872) (lf 138003542139091) (lf 138003542139091)) (node (lf 1958079) (lf 12616958008) (lf 1958079) (lf 1958079))) (node (node (lf 5838675991) (lf 117660831416406) (lf 5838675991) (lf 5838675991)) (node (lf 8412634141899923931268) (lf 8265042165009354391606) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 76968229961736) (lf 1990851) (lf 1990851)) (node (lf 3359023) (lf 111063962566726) (lf 3359023) (lf 3359023))) (node (node (lf 990895282853200020) (lf 900803493190025240) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1679437) (lf 1117005965608026190) (lf 1679437) (lf 1679437)) (node (lf 68726792478797) (lf 909804095509299212) (lf 68726792478797) (lf 68726792478797)) (lf 3391835))) (node (node (node (lf 4630683653) (lf 89620398587928) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594819598) (lf 1116992771199516718) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798002144061571270) (lf 516132) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775456473) (lf 14093533220) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1679501) (lf 136351522422851) (lf 1679501) (lf 1679501)) (node (lf 94905178124557991190806554) (lf 109963242963008) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725987057741) (lf 13154902084) (lf 68725987057741) (lf 68725987057741)) (node (lf 3187075) (lf 1062958370958917688) (lf 3187075) (lf 3187075))) (node (node (lf 31338296188949) (lf 918817891967762448) (lf 31338296188949) (lf 31338296188949)) (node (lf 118211393151111) (lf 918844280247222336) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449944167) (lf 882798990016725000) (lf 7449944167) (lf 7449944167)) (node (lf 3277113) (lf 120960372670546) (lf 3277113) (lf 3277113))) (node (node (lf 1269911) (lf 1008905282778824728) (lf 1269911) (lf 1269911)) (node (lf 130306960629963) (lf 12818087944) (lf 130306960629963) (lf 130306960629963)) (node (lf 7449960527) (lf 7969903243938975268876) (lf 7449960527) (lf 7449960527)) (lf 3309923))) (node (node (node (lf 13356032135) (lf 107212585173016) (lf 13356032135) (lf 13356032135)) (node (lf 133602945163411) (lf 123151745286190) (lf 133602945163411) (lf 133602945163411)) (node (lf 8120967257) (lf 14966636582) (lf 8120967257) (lf 8120967257)) (node (lf 16846119099) (lf 120957419880486) (lf 16846119099) (lf 16846119099))) (node (node (lf 1224996691971784712) (lf 1008908582051905594) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1548475) (lf 1008918478797406284) (lf 1548475) (lf 1548475)) (node (lf 1827023) (lf 1004418178912763974) (lf 1827023) (lf 1827023)) (node (lf 3326221) (lf 8560172059089269456956) (lf 3326221) (lf 3326221))) (node (node (lf 118757994471574) (lf 123151745138704) (lf 118757994471574) (lf 118757994471574)) (node (lf 57730333745161) (lf 1117015860944044096) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642343) (lf 945863679390810120) (lf 66528037642343) (lf 66528037642343)) (lf 3342661)) (node (node (lf 1319065) (lf 981868287690801176) (lf 1319065) (lf 1319065)) (node (lf 131405532717255) (lf 120959097602056) (lf 131405532717255) (lf 131405532717255)) (node (lf 8255332403) (lf 972858889278357524) (lf 8255332403) (lf 8255332403)) (lf 3539313)))) (node (node (node (node (lf 155655) (lf 3408255) (lf 155655) (lf 155655)) (node (lf 15503646887) (lf 8265105198911463276568) (lf 15503646887) (lf 15503646887)) (node (lf 1089988771729391762) (lf 1004421473555382284) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2023543) (lf 97860293378084) (lf 2023543) (lf 2023543))) (node (node (lf 2885902347) (lf 113262784528430) (lf 2885902347) (lf 2885902347)) (node (lf 93696104730989123407855638) (lf 1117010363385823278) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1117015867454570696) (lf 12819251250) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2105595) (lf 8117459203021131530290) (lf 2105595) (lf 2105595))) (node (node (lf 1243006692703223812) (lf 109964249923656) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1663171) (lf 12080611440) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 15570108511) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309861) (lf 8117477227315245695044) (lf 3309861) (lf 3309861))) (node (node (lf 14832328845) (lf 112155286831120) (lf 14832328845) (lf 14832328845)) (node (lf 120410416455883) (lf 109959485194312) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846266603) (lf 7969660049559096819724) (lf 16846266603) (lf 16846266603)) (lf 3162451))) (node (node (node (lf 1597579) (lf 10939269136) (lf 1597579) (lf 1597579)) (node (lf 1548459) (lf 123157382692910) (lf 1548459) (lf 1548459)) (node (lf 1761367) (lf 1062954525352886292) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 909834881834975268) (lf 16577781943) (lf 16577781943))) (node (node (lf 42332338626565) (lf 12080930880) (lf 42332338626565) (lf 42332338626565)) (node (lf 1405189058262908952) (lf 1008906384169500726) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 8191345281055680184474) (lf 129755190755384) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658067569) (lf 891820483057057848) (lf 8658067569) (lf 8658067569))) (node (node (lf 10268893319) (lf 119859854671962) (lf 10268893319) (lf 10268893319)) (node (lf 47834058006599) (lf 8265060179407863906358) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258181) (lf 972854491231649800) (lf 7047258181) (lf 7047258181)) (node (lf 3506479) (lf 127556637229126) (lf 3506479) (lf 3506479))) (node (node (lf 270363) (lf 981868287690653720) (lf 270363) (lf 270363)) (node (lf 59929625469003) (lf 1008923972597448790) (lf 59929625469003) (lf 59929625469003)) (node (lf 68726792429645) (lf 103363488743436) (lf 68726792429645) (lf 68726792429645)) (lf 3277149))) (node (node (node (lf 13221666949) (lf 837759151089598488) (lf 13221666949) (lf 13221666949)) (node (lf 11289668611578869858322) (lf 918836583665713198) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9076798001593970114710) (lf 115461539381284) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956185305) (lf 15838576676) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3154255887) (lf 900827140072210486) (lf 3154255887) (lf 3154255887)) (node (lf 7010609527555859234970) (lf 123157382692928) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101305051) (lf 1004418178778546244) (lf 15101305051) (lf 15101305051)) (node (lf 3293443) (lf 14496235576) (lf 3293443) (lf 3293443))) (node (node (lf 31338296188937) (lf 1008889885857349648) (lf 31338296188937) (lf 31338296188937)) (node (lf 8486466154191170060422) (lf 1117002666804314176) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 108856349229064) (lf 7986798631) (lf 7986798631)) (node (lf 3277117) (lf 127557845188696) (lf 3277117) (lf 3277117))) (node (node (lf 1237135) (lf 7379517368183718068248) (lf 1237135) (lf 1237135)) (node (lf 121509793800333) (lf 122607492284424) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407344877774) (lf 118756651761676) (lf 131407344877774) (lf 131407344877774)) (lf 3309929))) (node (node (node (lf 40133852209159) (lf 100059182383139) (lf 40133852209159) (lf 40133852209159)) (node (lf 8929061900174174208146) (lf 918844280247222318) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8120901657) (lf 1062972118746890278) (lf 8120901657) (lf 8120901657)) (node (lf 70926889492573) (lf 7305793452179133595690) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 5570207763) (lf 112161125400640) (lf 5570207763) (lf 5570207763)) (node (lf 516155) (lf 1008919578309034062) (lf 516155) (lf 516155)) (node (lf 106390194929471084095537184) (lf 1062972120894373958) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3490065) (lf 8560181066288524214332) (lf 3490065) (lf 3490065))) (node (node (lf 6107127827) (lf 100067638165520) (lf 6107127827) (lf 6107127827)) (node (lf 128106595147973) (lf 136347764326464) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 13288128520) (lf 66528037642313) (lf 66528037642313)) (lf 3260743)) (node (node (lf 319523) (lf 7527172385566955733016) (lf 319523) (lf 319523)) (node (lf 999912930287337614) (lf 860268902083624972) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2056435) (lf 7231970434992514236436) (lf 2056435) (lf 2056435)) (lf 3424633)))) (node (node (node (node (lf 548883) (lf 3539327) (lf 548883) (lf 548883)) (node (lf 1900710) (lf 9150593950447406153752) (lf 1900710) (lf 1900710)) (node (lf 5973368901) (lf 1062972117002059788) (lf 5973368901) (lf 5973368901)) (node (lf 7986896983) (lf 990889780730806308) (lf 7986896983) (lf 7986896983))) (node (node (lf 9597722763) (lf 123151745310766) (lf 9597722763) (lf 9597722763)) (node (lf 135801968418983) (lf 1117012562409111598) (lf 135801968418983) (lf 135801968418983)) (node (lf 1117015867454455960) (lf 1062954527366152242) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2105535) (lf 115460666966066) (lf 2105535) (lf 2105535))) (node (node (lf 10268876933) (lf 1117004870861127756) (lf 10268876933) (lf 10268876933)) (node (lf 6778593349) (lf 918834384642506806) (lf 6778593349) (lf 6778593349)) (node (lf 1876163) (lf 15839518828) (lf 1876163) (lf 1876163)) (node (lf 3227943) (lf 120959433146436) (lf 3227943) (lf 3227943))) (node (node (lf 14832378005) (lf 1117002666804314128) (lf 14832378005) (lf 14832378005)) (node (lf 120410282221707) (lf 8265123241897275113548) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943787) (lf 9395535884) (lf 16040943787) (lf 16040943787)) (lf 3424597))) (node (node (node (lf 872488965) (lf 113262784528400) (lf 872488965) (lf 872488965)) (node (lf 1548429) (lf 837769590141796398) (lf 1548429) (lf 1548429)) (node (lf 103366625961301253300994070) (lf 12818251812) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528440295481) (lf 990899676335603748) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1207006482449645572) (lf 112163273736268) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 33539064487963) (lf 102266661503034) (lf 33539064487963) (lf 33539064487963)) (node (lf 1810525) (lf 12617244732) (lf 1810525) (lf 1810525)) (node (lf 8658034785) (lf 972885277557686328) (lf 8658034785) (lf 8658034785))) (node (node (lf 14429642899) (lf 10939760752) (lf 14429642899) (lf 14429642899)) (node (lf 98530627489893313900199942) (lf 1116992771199991862) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778560549) (lf 882786895388639240) (lf 6778560549) (lf 6778560549)) (node (lf 3227955) (lf 115462277578826) (lf 3227955) (lf 3227955))) (node (node (lf 516123) (lf 83571205586968) (lf 516123) (lf 516123)) (node (lf 51132458639373) (lf 136347764326512) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429788191944845590604) (lf 107761535320076) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3440993))) (node (node (node (lf 1543577607) (lf 900827138058944536) (lf 1543577607) (lf 1543577607)) (node (lf 102816619602099) (lf 1008908577555300398) (lf 102816619602099) (lf 102816619602099)) (node (lf 8120901719) (lf 129755190755364) (lf 8120901719) (lf 8120901719)) (node (lf 8389615707) (lf 11140530214) (lf 8389615707) (lf 8389615707))) (node (node (lf 5301985295) (lf 1008913531129298998) (lf 5301985295) (lf 5301985295)) (node (lf 9224227823600260169882) (lf 918844287226576968) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 1062957271447273535) (lf 1826911) (lf 1826911)) (node (lf 3227913) (lf 972892974139195448) (lf 3227913) (lf 3227913))) (node (node (lf 84628054252200188107210772) (lf 12079972368) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 57729259987013) (lf 981896874993221696) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 882808885621522440) (lf 15638257863) (lf 15638257863)) (node (lf 3440961) (lf 129757942218856) (lf 3440961) (lf 3440961))) (node (node (lf 8191210140627507527822) (lf 8264961083723387158552) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1062962225558880396) (lf 122608834625544) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657386792662171752) (lf 8560262104693537964044) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3342701))) (node (node (node (lf 40133852274697) (lf 102258474074147) (lf 40133852274697) (lf 40133852274697)) (node (lf 12148170901) (lf 109958679560238) (lf 12148170901) (lf 12148170901)) (node (lf 66526426767385) (lf 882798991828877354) (lf 66526426767385) (lf 66526426767385)) (node (lf 14020102025499227553852) (lf 8560181056392919564330) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10403094675) (lf 117660831105088) (lf 10403094675) (lf 10403094675)) (node (lf 1564855) (lf 1008923976355545174) (lf 1564855) (lf 1564855)) (node (lf 123709890961569) (lf 1004418179181199434) (lf 123709890961569) (lf 123709890961569)) (node (lf 3408153) (lf 120958896275516) (lf 3408153) (lf 3408153))) (node (node (lf 1269907) (lf 112162266251280) (lf 1269907) (lf 1269907)) (node (lf 127556839325892) (lf 927851481917931592) (lf 127556839325892) (lf 127556839325892)) (node (lf 15638257865) (lf 13556596744) (lf 15638257865) (lf 15638257865)) (lf 3424585)) (node (node (lf 1400995) (lf 9150485864056349065240) (lf 1400995) (lf 1400995)) (node (lf 1728595) (lf 860280996711710732) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 8560172037099036901396) (lf 16577880243) (lf 16577880243)) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 89620398407696) (lf 1204357) (lf 1204357)) (node (lf 58827831861259) (lf 1116976278794076184) (lf 58827831861259) (lf 58827831861259)) (node (lf 5570600981) (lf 1004410478975811604) (lf 5570600981) (lf 5570600981)) (node (lf 7986667575) (lf 115454224302116) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476787339) (lf 8321876003) (lf 11476787339) (lf 11476787339)) (node (lf 1107989974220062870) (lf 123153624596526) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 104576584825608357357961290) (lf 122608834625592) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2023663) (lf 129754318340146) (lf 2023663) (lf 2023663))) (node (node (lf 1237015) (lf 981902379597906006) (lf 1237015) (lf 1237015)) (node (lf 125907840344261) (lf 100063074844726) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 1062972121699680338) (lf 1892547) (lf 1892547)) (node (lf 3195179) (lf 8560262135479863541828) (lf 3195179) (lf 3195179))) (node (node (lf 14832279693) (lf 98966247424024) (lf 14832279693) (lf 14832279693)) (node (lf 8043708269824413548682) (lf 1117004865827897420) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9224444023324234301610) (lf 91268860657676) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473751))) (node (node (node (lf 1409392645) (lf 123158389325840) (lf 1409392645) (lf 1409392645)) (node (lf 25841409253391) (lf 963870381587218478) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311441748167) (lf 108864469516324) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872528070710259286072) (lf 13556596772) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 13758472331) (lf 123158390014048) (lf 13758472331) (lf 13758472331)) (node (lf 67623924949035) (lf 1008908583192756282) (lf 67623924949035) (lf 67623924949035)) (node (lf 8389369947) (lf 909834889686761540) (lf 8389369947) (lf 8389369947)) (node (lf 8657838145) (lf 13288128568) (lf 8657838145) (lf 8657838145))) (node (node (lf 7896026202252887867526) (lf 819738698689216528) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 118211393167559) (lf 900822187572265018) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941733) (lf 294920) (lf 1941733) (lf 1941733)) (node (lf 3359031) (lf 129755928952906) (lf 3359031) (lf 3359031))) (node (node (lf 1319063) (lf 900818891721736216) (lf 1319063) (lf 1319063)) (node (lf 12249124504285601103884) (lf 1826879) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 130307833233612) (lf 8707745985290935238668) (lf 130307833233612) (lf 130307833233612)) (lf 3539297))) (node (node (node (lf 11208351879) (lf 918841536568459288) (lf 11208351879) (lf 11208351879)) (node (lf 133603213615283) (lf 109955995140142) (lf 133603213615283) (lf 133603213615283)) (node (lf 66526426882121) (lf 1004410480183771174) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846315739) (lf 108862791794726) (lf 16846315739) (lf 16846315739))) (node (node (lf 9346855575561) (lf 107214866481210) (lf 9346855575561) (lf 9346855575561)) (node (lf 1423205656265465914) (lf 1117002670831239240) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 778319) (lf 13289119814) (lf 778319) (lf 778319)) (node (lf 3178765) (lf 7305793462074738245692) (lf 3178765) (lf 3178765))) (node (node (lf 87971199107220) (lf 109955994992656) (lf 87971199107220) (lf 87971199107220)) (node (lf 57729259986953) (lf 112158508154944) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 1044938474622779400) (lf 16577781959) (lf 16577781959)) (lf 3547567)) (node (node (lf 6509830169) (lf 8264979098121896673304) (lf 6509830169) (lf 6509830169)) (node (lf 1695823) (lf 778248) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 81367618846740) (lf 1990771) (lf 1990771)) (lf 3441009))) (node (node (node (lf 9740205143287027277830) (lf 4295344163) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 31339772796967) (lf 1008918473160097838) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709622509721) (lf 14966669354) (lf 123709622509721) (lf 123709622509721)) (node (lf 14020102025498287898684) (lf 129753781469226) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 14161207443) (lf 10939662400) (lf 14161207443) (lf 14161207443)) (node (lf 11806492703664705568800) (lf 1008926175378800730) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1153045214564941984) (lf 14966997074) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359007) (lf 8707908141265799938108) (lf 3359007) (lf 3359007))) (node (node (lf 12550627475) (lf 12080513040) (lf 12550627475) (lf 12550627475)) (node (lf 1663051) (lf 963880279742267464) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425608) (lf 14764703752) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3244363)) (node (node (lf 1315106069256880132) (lf 8043699234030272217112) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7718264915) (lf 1004410478438940684) (lf 7718264915) (lf 7718264915)) (node (lf 16712097973) (lf 118757188632596) (lf 16712097973) (lf 16712097973)) (lf 3391869))))) (node (node (node (node (node (lf 90117) (lf 3539325) (lf 90117) (lf 90117)) (node (lf 10847144907794593103878) (lf 8265069170114444247064) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 133605361344659) (lf 12818939916) (lf 133605361344659) (lf 133605361344659)) (node (lf 136355684057268) (lf 11140382756) (lf 136355684057268) (lf 136355684057268))) (node (node (lf 2885787659) (lf 112155286683683) (lf 2885787659) (lf 2885787659)) (node (lf 30239992635415) (lf 981902372551442478) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622395033) (lf 882803389875388466) (lf 123709622395033) (lf 123709622395033)) (node (lf 1007727) (lf 8707746006181656166450) (lf 1007727) (lf 1007727))) (node (node (lf 1220629) (lf 963880284506996808) (lf 1220629) (lf 1220629)) (node (lf 680003) (lf 1117015864970772576) (lf 680003) (lf 680003)) (node (lf 942183) (lf 14764728412) (lf 942183) (lf 942183)) (node (lf 3195173) (lf 8707755023276515573828) (lf 3195173) (lf 3195173))) (node (node (lf 10403094669) (lf 1116992771199516688) (lf 10403094669) (lf 10403094669)) (node (lf 99740291179273090748661770) (lf 9150593976835685220424) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7181262891) (lf 1062977062656868360) (lf 7181262891) (lf 7181262891)) (lf 3457359))) (node (node (node (lf 1597575) (lf 107214597963792) (lf 1597575) (lf 1597575)) (node (lf 15772115115) (lf 112162266251310) (lf 15772115115) (lf 15772115115)) (node (lf 12544200349672228290580) (lf 9932890132) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 16577880279) (lf 972880879511109668) (lf 16577880279) (lf 16577880279))) (node (node (lf 7453250302387237781643) (lf 102266662314042) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524816023577) (lf 100067638247478) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003542139083) (lf 122609640030264) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445859000902036996286) (lf 945859281344233528) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3691175955) (lf 1008926174237950042) (lf 3691175955) (lf 3691175955)) (node (lf 1026930679425286276) (lf 900819988549009462) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990819) (lf 882782497342062600) (lf 1990819) (lf 1990819)) (node (lf 3408175) (lf 115462009143366) (lf 3408175) (lf 3408175))) (node (node (lf 990895282853200012) (lf 918817891967942680) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 51132458688581) (lf 8265123247394833252438) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930661) (lf 9395699724) (lf 68727060930661) (lf 68727060930661)) (lf 3473755))) (node (node (node (lf 4630814725) (lf 107212584632344) (lf 4630814725) (lf 4630814725)) (node (lf 91277957943849737030778894) (lf 100063880069166) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8191327264458147414166) (lf 1564708) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249018089) (lf 14496235556) (lf 17249018089) (lf 17249018089))) (node (node (lf 1171471) (lf 12080930940) (lf 1171471) (lf 1171471)) (node (lf 138001394393267) (lf 112162266251328) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369933) (lf 13154115652) (lf 8389369933) (lf 8389369933)) (node (lf 3219847) (lf 13556596792) (lf 3219847) (lf 3219847))) (node (node (lf 31337759285257) (lf 927825091356721168) (lf 31337759285257) (lf 31337759285257)) (node (lf 8486466157489772093634) (lf 981894675969933376) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7986815079) (lf 11408850952) (lf 7986815079) (lf 7986815079)) (node (lf 3309881) (lf 127557442535506) (lf 3309881) (lf 3309881))) (node (node (lf 1269903) (lf 98966247964696) (lf 1269903) (lf 1269903)) (node (lf 121509793849485) (lf 122606686879752) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449731119) (lf 8117477196528920117260) (lf 7449731119) (lf 7449731119)) (lf 3342691))) (node (node (node (lf 891803995751956615) (lf 1116999920173121560) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 6863008549520194945170) (lf 7516717102) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6510288921) (lf 1004418176765280294) (lf 6510288921) (lf 6510288921)) (node (lf 1130536563082215610) (lf 129753513033766) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 1224996691971768328) (lf 1008913531397734458) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1548469) (lf 112162266546252) (lf 1548469) (lf 1548469)) (node (lf 1843297) (lf 1004421477447696454) (lf 1843297) (lf 1843297)) (node (lf 3375377) (lf 8707746011679214305340) (lf 3375377) (lf 3375377))) (node (node (lf 118757994471572) (lf 7516569616) (lf 118757994471572) (lf 118757994471572)) (node (lf 12101460469257547055112) (lf 123153624596544) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 62129454243913) (lf 972885277557686280) (lf 62129454243913) (lf 62129454243913)) (lf 3162439)) (node (node (lf 1843361) (lf 1008889885857677336) (lf 1843361) (lf 1843361)) (node (lf 113813078204559) (lf 127556167467016) (lf 113813078204559) (lf 113813078204559)) (node (lf 7718199347) (lf 97866467393556) (lf 7718199347) (lf 7718199347)) (lf 3424627)))) (node (node (node (node (lf 286727) (lf 3441023) (lf 286727) (lf 286727)) (node (lf 15503515783) (lf 9150548914451132366872) (lf 15503515783) (lf 15503515783)) (node (lf 1089990970752647314) (lf 1004423672578670604) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147507) (lf 846774590507466788) (lf 8121147507) (lf 8121147507))) (node (node (lf 5033385995) (lf 117660831105070) (lf 5033385995) (lf 5033385995)) (node (lf 93696104730989123407757334) (lf 117656066375726) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1008925627905540248) (lf 11946156082) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2105591) (lf 111062620389426) (lf 2105591) (lf 2105591))) (node (node (lf 10268876947) (lf 1117002671837872200) (lf 10268876947) (lf 10268876947)) (node (lf 1728707) (lf 136351522455672) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 15571083368) (lf 1892581) (lf 1892581)) (node (lf 3326245) (lf 8707773037675025088580) (lf 3326245) (lf 3326245))) (node (node (lf 14832607387) (lf 123151745286160) (lf 14832607387) (lf 14832607387)) (node (lf 129206509478091) (lf 1117002667073142856) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726091) (lf 76969572335628) (lf 15906726091) (lf 15906726091)) (lf 3227987))) (node (node (node (lf 1597587) (lf 13086752784) (lf 1597587) (lf 1597587)) (node (lf 1400973) (lf 12080513070) (lf 1400973) (lf 1400973)) (node (lf 48934106587207) (lf 122606686879780) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577650871) (lf 13153894436) (lf 16577650871) (lf 16577650871))) (node (node (lf 1206973497100812292) (lf 12080144448) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1405189058732695576) (lf 100067638640694) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 9224371956933029675162) (lf 891817742196850748) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067553) (lf 909834881834975288) (lf 8658067553) (lf 8658067553))) (node (node (lf 12282175639) (lf 123158389456992) (lf 12282175639) (lf 12282175639)) (node (lf 47833655336967) (lf 9150503894947532996662) (lf 47833655336967) (lf 47833655336967)) (node (lf 7047258149) (lf 1044912086343319560) (lf 7047258149) (lf 7047258149)) (node (lf 3522863) (lf 129755660517446) (lf 3522863) (lf 3522863))) (node (node (lf 270351) (lf 1008889885857529880) (lf 270351) (lf 270351)) (node (lf 51132458688525) (lf 1117010363654537302) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429788193594314408036) (lf 7969840193544191967244) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3318163))) (node (node (node (lf 107762072780933) (lf 83567178965016) (lf 107762072780933) (lf 107762072780933)) (node (lf 11289920815357227327522) (lf 927843783054671918) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1777753) (lf 122609640030244) (lf 1777753) (lf 1777753)) (node (lf 1153058410315186392) (lf 972892974139195428) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 5301739535) (lf 927848737836482614) (lf 5301739535) (lf 5301739535)) (node (lf 9224227824150620029098) (lf 12080513088) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853197) (lf 972885278027612228) (lf 14832853197) (lf 14832853197)) (node (lf 3318163) (lf 14764703800) (lf 3318163) (lf 3318163))) (node (node (lf 48932092846089) (lf 83570400100368) (lf 48932092846089) (lf 48932092846089)) (node (lf 8486466157489704943750) (lf 109959484866624) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6912794663) (lf 458760) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 129756868477016) (lf 3350935) (lf 3350935))) (node (node (lf 1564823) (lf 7527091320773662916632) (lf 1564823) (lf 1564823)) (node (lf 130305886822541) (lf 107764957872136) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946281) (lf 120955675049996) (lf 62129856946281) (lf 62129856946281)) (lf 3342697))) (node (node (node (lf 13745036271621) (lf 100066497314862) (lf 13745036271621) (lf 13745036271621)) (node (lf 8929061901273685835922) (lf 963880277192015918) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526963769417) (lf 860285396771553322) (lf 66526963769417) (lf 66526963769417)) (node (lf 70926889492541) (lf 107763548586026) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 5570256915) (lf 112155286855744) (lf 5570256915) (lf 5570256915)) (node (lf 516151) (lf 113261778174030) (lf 516151) (lf 516151)) (node (lf 12987084341976450695200) (lf 13557555274) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3522833) (lf 111063291478076) (lf 3522833) (lf 3522833))) (node (node (lf 3959644171) (lf 102266661453840) (lf 3959644171) (lf 3959644171)) (node (lf 128107668906183) (lf 918844282663174216) (lf 128107668906183) (lf 128107668906183)) (node (lf 13282160193960349040712) (lf 945864778902454280) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3293511)) (node (node (lf 352291) (lf 7896107267041817853976) (lf 352291) (lf 352291)) (node (lf 1071978770998050958) (lf 105012755988492) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1990867) (lf 103364025614356) (lf 1990867) (lf 1990867)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13086515216) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 1008889887736987672) (lf 1400875) (lf 1400875)) (node (lf 5973368853) (lf 105013292859412) (lf 5973368853) (lf 5973368853)) (node (lf 7986896951) (lf 103358120001572) (lf 7986896951) (lf 7986896951))) (node (node (lf 10403029131) (lf 123158389325870) (lf 10403029131) (lf 10403029131)) (node (lf 855784546461073558) (lf 119855089664046) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1794139) (lf 103360468844600) (lf 1794139) (lf 1794139)) (node (lf 2056439) (lf 118759201898546) (lf 2056439) (lf 2056439))) (node (node (lf 12147957909) (lf 963883583041880142) (lf 12147957909) (lf 12147957909)) (node (lf 4899512325) (lf 927841584031465526) (lf 4899512325) (lf 4899512325)) (node (lf 1876131) (lf 1004421478253002834) (lf 1876131) (lf 1876131)) (node (lf 3309863) (lf 127556503011396) (lf 3309863) (lf 3309863))) (node (node (lf 14832377997) (lf 109959484866576) (lf 14832377997) (lf 14832377997)) (node (lf 120410416439435) (lf 9150566957436944203852) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250187) (lf 972854491231846412) (lf 16846250187) (lf 16846250187)) (lf 3359063))) (node (node (node (lf 1409359877) (lf 117660831105040) (lf 1409359877) (lf 1409359877)) (node (lf 1941693) (lf 100059853537326) (lf 1941693) (lf 1941693)) (node (lf 103367511432038939215151126) (lf 105015977410596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926621024313) (lf 1044942872669356068) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1207006482650996740) (lf 113262785364046) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 33539064422427) (lf 900822192135667770) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510321755) (lf 1044940129527726140) (lf 6510321755) (lf 6510321755)) (node (lf 8658034753) (lf 990899676335603768) (lf 8658034753) (lf 8658034753))) (node (node (lf 12282159239) (lf 13087244400) (lf 12282159239) (lf 12282159239)) (node (lf 98531217785703672605851654) (lf 1116992771468492854) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906709733) (lf 9932275720) (lf 15906709733) (lf 15906709733)) (node (lf 3277107) (lf 118760812511306) (lf 3277107) (lf 3277107))) (node (node (lf 188431) (lf 819754098428919832) (lf 188431) (lf 188431)) (node (lf 59928551661581) (lf 105013293342740) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788193594314358860) (lf 7969876222341210996748) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3473761))) (node (node (node (lf 2617319431) (lf 918817891967852568) (lf 2617319431) (lf 2617319431)) (node (lf 100617462112403) (lf 102262098051118) (lf 100617462112403) (lf 100617462112403)) (node (lf 5973401625) (lf 129757338239012) (lf 5973401625) (lf 5973401625)) (node (lf 8389615675) (lf 103365233573926) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892706443) (lf 107214598438966) (lf 13892706443) (lf 13892706443)) (node (lf 1548349) (lf 963880283500363848) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 1062972120760156228) (lf 794719) (lf 794719)) (node (lf 3293449) (lf 990907372917112888) (lf 3293449) (lf 3293449))) (node (node (lf 84628054252200188107210760) (lf 100059182383120) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 40136939708425) (lf 1008918473160097856) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 891816085010481160) (lf 15638257831) (lf 15638257831)) (node (lf 3473729) (lf 8707836095766389784658) (lf 3473729) (lf 3473729))) (node (node (lf 1318945) (lf 819738702581776408) (lf 1318945) (lf 1318945)) (node (lf 1062970472097464460) (lf 111063492804616) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1657395039200723052) (lf 8707836057283482812428) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3285391))) (node (node (node (lf 9739988966106397196292) (lf 102265520603182) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12685058197) (lf 1117002666804314158) (lf 12685058197) (lf 12685058197)) (node (lf 103972048137830297584074776) (lf 891817740988891178) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 14020102025499227422780) (lf 111062083518506) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12013707411) (lf 119859854393408) (lf 12013707411) (lf 12013707411)) (node (lf 11806492703664705601592) (lf 117659824685142) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1153045214564942040) (lf 1004421477716131914) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3424537) (lf 127555966140476) (lf 3424537) (lf 3424537))) (node (node (lf 1269899) (lf 117659824472080) (lf 1269899) (lf 1269899)) (node (lf 1044953874296258756) (lf 8265105225299742343240) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16712016101) (lf 972888576092618760) (lf 16712016101) (lf 16712016101)) (lf 3457353)) (node (node (lf 1466531) (lf 900803496679899160) (lf 1466531) (lf 1466531)) (node (lf 6107619411) (lf 860285394758287372) (lf 6107619411) (lf 6107619411)) (node (lf 16846315731) (lf 8707745989688981749780) (lf 16846315731) (lf 16846315731)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 107212584452112) (lf 1335429) (lf 1335429)) (node (lf 10994736881380318601250) (lf 100067638165550) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 6241853509) (lf 891817739512496148) (lf 6241853509) (lf 6241853509)) (node (lf 16712130803) (lf 118753161838628) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624270987) (lf 10939760686) (lf 13624270987) (lf 13624270987)) (node (lf 9076653868811560468630) (lf 136347495825454) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961242) (lf 111063492804664) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023647) (lf 8117540267814424346674) (lf 2023647) (lf 2023647))) (node (node (lf 1677910035) (lf 1008923977362178134) (lf 1677910035) (lf 1677910035)) (node (lf 112713432342661) (lf 100063880151094) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 1044956072647655516) (lf 1990891) (lf 1990891)) (node (lf 3244331) (lf 8707836088069808390212) (lf 3244331) (lf 3244331))) (node (node (lf 14832607381) (lf 819738698689396760) (lf 14832607381) (lf 14832607381)) (node (lf 8634004080183119200394) (lf 112158508449868) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941613) (lf 93467883945996) (lf 1941613) (lf 1941613)) (lf 3490135))) (node (node (node (lf 2483134469) (lf 13087146000) (lf 2483134469) (lf 2483134469)) (node (lf 11142112669538808283150) (lf 981884780365135918) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 119311441748119) (lf 122608834625572) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445145505848) (lf 972888576092618788) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1155205) (lf 12080930928) (lf 1155205) (lf 1155205)) (node (lf 67623924949019) (lf 102266661896250) (lf 67623924949019) (lf 67623924949019)) (node (lf 68725718605901) (lf 909834883244310596) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249018081) (lf 945864778902454328) (lf 17249018081) (lf 17249018081))) (node (node (lf 1253401) (lf 837753097467133968) (lf 1253401) (lf 1253401)) (node (lf 127007486189767) (lf 900822188377571386) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906676933) (lf 115454224138248) (lf 15906676933) (lf 15906676933)) (node (lf 3424567) (lf 8707836091368343273546) (lf 3424567) (lf 3424567))) (node (node (lf 1319055) (lf 918833290231250968) (lf 1319055) (lf 1319055)) (node (lf 121509793849541) (lf 1564767) (lf 121509793849541) (lf 121509793849541)) (node (lf 1957999) (lf 108861046964236) (lf 1957999) (lf 1957999)) (lf 3162467))) (node (node (node (lf 13355835527) (lf 963859940656201752) (lf 13355835527) (lf 13355835527)) (node (lf 133602810945683) (lf 112155286831150) (lf 133602810945683) (lf 133602810945683)) (node (lf 48934106505241) (lf 1004413778718703654) (lf 48934106505241) (lf 48934106505241)) (node (lf 16846315707) (lf 7969885243834116915238) (lf 16846315707) (lf 16846315707))) (node (node (lf 18143082815497) (lf 900822190994817082) (lf 18143082815497) (lf 18143082815497)) (node (lf 173731159187514) (lf 109963243389000) (lf 173731159187514) (lf 173731159187514)) (node (lf 1843423) (lf 13288333382) (lf 1843423) (lf 1843423)) (node (lf 3195149) (lf 107764756545596) (lf 3195149) (lf 3195149))) (node (node (lf 972865490711134356) (lf 112155286683664) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 57730333745221) (lf 1117005965339246656) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 1062952873400696840) (lf 16577781927) (lf 16577781927)) (lf 3178821)) (node (node (lf 4362346513) (lf 900803493190172696) (lf 4362346513) (lf 4362346513)) (node (lf 61028197556295) (lf 1826824) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986896979) (lf 882786895388770324) (lf 7986896979) (lf 7986896979)) (lf 3457393))) (node (node (node (lf 9740205143287027277828) (lf 10939269166) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 65424767508531) (lf 112157702848558) (lf 65424767508531) (lf 65424767508531)) (node (lf 136903762043081) (lf 1044940128319766570) (lf 136903762043081) (lf 136903762043081)) (node (lf 1056891) (lf 846774590507515954) (lf 1056891) (lf 1056891))) (node (node (lf 12013756563) (lf 13087146048) (lf 12013756563) (lf 12013756563)) (node (lf 1597507) (lf 119858847940698) (lf 1597507) (lf 1597507)) (node (lf 1153045214564909216) (lf 14497079384) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3473695) (lf 108864805060676) (lf 3473695) (lf 3473695))) (node (node (lf 14698111123) (lf 136351522422800) (lf 14698111123) (lf 14698111123)) (node (lf 50033081294923) (lf 8265123239698251857992) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925227) (lf 15570108424) (lf 1925227) (lf 1925227)) (lf 3342667)) (node (node (lf 1315106069256880132) (lf 8265060162915189489688) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 63227757748243) (lf 891817738975625228) (lf 63227757748243) (lf 63227757748243)) (node (lf 16711983285) (lf 127553281785876) (lf 16711983285) (lf 16711983285)) (lf 3416479))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 155653) (lf 155653)) (node (lf 10847144912192639614982) (lf 9150512885654113337368) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1089990970954113218) (lf 9396019212) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16242213044) (lf 11408850980) (lf 16242213044) (lf 16242213044))) (node (node (lf 5033271307) (lf 112161125400622) (lf 5033271307) (lf 5033271307)) (node (lf 65424633258023) (lf 1008923970718318638) (lf 65424633258023) (lf 65424633258023)) (node (lf 136904298930329) (lf 891817741525762098) (lf 136904298930329) (lf 136904298930329)) (node (lf 974959) (lf 7453376416366379712562) (lf 974959) (lf 974959))) (node (node (lf 1677893651) (lf 981894683016511560) (lf 1677893651) (lf 1677893651)) (node (lf 1614019) (lf 123157382922336) (lf 1614019) (lf 1614019)) (node (lf 876611) (lf 14967079004) (lf 876611) (lf 876611)) (node (lf 3227941) (lf 111063828348996) (lf 3227941) (lf 3227941))) (node (node (lf 12684845205) (lf 900822184887795728) (lf 12684845205) (lf 12684845205)) (node (lf 99740291233316286277107722) (lf 1008916276016054344) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 109412288176133265261412394) (lf 666609713080860684) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3490127))) (node (node (node (lf 1204363) (lf 102265520603152) (lf 1204363) (lf 1204363)) (node (lf 15771984011) (lf 117659824472110) (lf 15771984011) (lf 15771984011)) (node (lf 1531274456747098132) (lf 14966489108) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 16577880247) (lf 1062952873400696868) (lf 16577880247) (lf 16577880247))) (node (node (lf 1155085) (lf 102266661527610) (lf 1155085) (lf 1155085)) (node (lf 1405158271937331224) (lf 900819993112412214) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 138003407855819) (lf 120959097602104) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105473) (lf 972880879511109688) (lf 2105473) (lf 2105473))) (node (node (lf 5838921751) (lf 1008926176385433690) (lf 5838921751) (lf 5838921751)) (node (lf 1026932878448541828) (lf 9150485880549023481910) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8929278100447367282850) (lf 891789696731021320) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440943) (lf 118760544075846) (lf 3440943) (lf 3440943))) (node (node (lf 990895282450497676) (lf 927825091356901400) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 59928551710789) (lf 981902374833176662) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722662989) (lf 1044912086343680012) (lf 62129722662989) (lf 62129722662989)) (lf 3490139))) (node (node (node (lf 10000375941) (lf 98966247333912) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 102258876825646) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 778276) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249018073) (lf 14764703780) (lf 17249018073) (lf 17249018073))) (node (node (lf 1140973579) (lf 837769597188259894) (lf 1140973579) (lf 1140973579)) (node (lf 102816351084699) (lf 117659824472128) (lf 102816351084699) (lf 102816351084699)) (node (lf 12839492374438441861196) (lf 14966882372) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3227907) (lf 1062960569982206008) (lf 3227907) (lf 3227907))) (node (node (lf 48929945329673) (lf 963853888912556048) (lf 48929945329673) (lf 48929945329673)) (node (lf 7896134315035445444742) (lf 1008916274136809536) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7047274567) (lf 11945787400) (lf 7047274567) (lf 7047274567)) (node (lf 3359035) (lf 129756465823826) (lf 3359035) (lf 3359035))) (node (node (lf 1564827) (lf 1116991673835913240) (lf 1564827) (lf 1564827)) (node (lf 130305886871693) (lf 105014769303560) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943823) (lf 8707773006888699510796) (lf 16040943823) (lf 16040943823)) (lf 3178857))) (node (node (node (lf 13745036271623) (lf 89620399226904) (lf 13745036271623) (lf 13745036271623)) (node (lf 8929061901273753084066) (lf 136347495432238) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8120901705) (lf 1004421475300212774) (lf 8120901705) (lf 8120901705)) (node (lf 68727732019293) (lf 8707836071577133973542) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1204243) (lf 102265521045562) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 1117004869854494796) (lf 1564735) (lf 1564735)) (node (lf 12987084341976450695256) (lf 1004423676470984774) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3440913) (lf 108864268189756) (lf 3440913) (lf 3440913))) (node (node (lf 1269787) (lf 136347495284752) (lf 1269787) (lf 1269787)) (node (lf 12101532535098123517960) (lf 136347495825472) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 66528037642341) (lf 1044942872669356040) (lf 66528037642341) (lf 66528037642341)) (lf 3211591)) (node (node (lf 15100813465) (lf 83570400428056) (lf 15100813465) (lf 15100813465)) (node (lf 131405532717199) (lf 129755190755336) (lf 131405532717199) (lf 131405532717199)) (node (lf 13651140118578511626290) (lf 882786895388934164) (lf 13651140118578511626290) (lf 13651140118578511626290)) (lf 3252619)))) (node (node (node (node (lf 155659) (lf 3473791) (lf 155659) (lf 155659)) (node (lf 1035927981061849222) (lf 963853891463200792) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8929206034056095482002) (lf 1044940126306500620) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 909824986230177828) (lf 8121147479) (lf 8121147479))) (node (node (lf 5033517067) (lf 119859854393390) (lf 5033517067) (lf 5033517067)) (node (lf 93696104730988573316399126) (lf 1008926169741606958) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1117015867454570648) (lf 945860937054306354) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2105583) (lf 7969903264829696196658) (lf 2105583) (lf 2105583))) (node (node (lf 99516071190675) (lf 109964250021960) (lf 99516071190675) (lf 99516071190675)) (node (lf 1613893) (lf 837769590544482358) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 15839256684) (lf 1925349) (lf 1925349)) (node (lf 3162407) (lf 115461874925636) (lf 3162407) (lf 3162407))) (node (node (lf 10805747853) (lf 136347495432208) (lf 10805747853) (lf 10805747853)) (node (lf 113813212455051) (lf 8265105227498765598796) (lf 113813212455051) (lf 113813212455051)) (node (lf 15906726059) (lf 882782497342259212) (lf 15906726059) (lf 15906726059)) (lf 3342675))) (node (node (node (lf 7158066364012550996100) (lf 109964249595920) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1941675) (lf 136351522422830) (lf 1941675) (lf 1941675)) (node (lf 65426781003847) (lf 105015306240036) (lf 65426781003847) (lf 65426781003847)) (node (lf 2039929) (lf 945863679390810148) (lf 2039929) (lf 2039929))) (node (node (lf 9887797105876965343236) (lf 109963242963011) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1531963) (lf 1116992775226589238) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 12616982588) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067521) (lf 13153894456) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429659287) (lf 1117015865977405536) (lf 14429659287) (lf 14429659287)) (node (lf 47834057990151) (lf 9150512902146787754038) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315693637) (lf 1062926485121237000) (lf 7315693637) (lf 7315693637)) (node (lf 3162419) (lf 8560262136579375169606) (lf 3162419) (lf 3162419))) (node (node (lf 221207) (lf 83570400280600) (lf 221207) (lf 221207)) (node (lf 59928551710733) (lf 1008926171620704346) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429734148749317144652) (lf 7305793435686459179020) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3375457))) (node (node (node (lf 1105927) (lf 89620398735384) (lf 1105927) (lf 1105927)) (node (lf 11289920813158002606098) (lf 963872580610506798) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510288983) (lf 122610311200804) (lf 6510288983) (lf 6510288983)) (node (lf 2056315) (lf 1062968266563715108) (lf 2056315) (lf 2056315))) (node (node (lf 3154239499) (lf 963877534855512118) (lf 3154239499) (lf 3154239499)) (node (lf 9224227824150620029082) (lf 136351522422848) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305037) (lf 1004421477313478724) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 15570108472) (lf 3350935) (lf 3350935))) (node (node (lf 84626873552489231146975240) (lf 1116976278524854288) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1646665) (lf 927853678659469376) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 115454224302088) (lf 16040927463) (lf 16040927463)) (node (lf 3375425) (lf 127558113624156) (lf 3375425) (lf 3375425))) (node (node (lf 1826967) (lf 7600878297068635340824) (lf 1826967) (lf 1826967)) (node (lf 130306960629901) (lf 107758515421192) (lf 130306960629901) (lf 130306960629901)) (node (lf 70926084186217) (lf 127552744914956) (lf 70926084186217) (lf 70926084186217)) (lf 3539307))) (node (node (node (lf 40133315338245) (lf 100060054863918) (lf 40133315338245) (lf 40133315338245)) (node (lf 103915996995733) (lf 981894675969933358) (lf 103915996995733) (lf 103915996995733)) (node (lf 53332287234073) (lf 105014769418282) (lf 53332287234073) (lf 53332287234073)) (node (lf 68726792364093) (lf 8560172049193664806954) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5570453523) (lf 112163272884288) (lf 5570453523) (lf 5570453523)) (node (lf 516143) (lf 113261778272334) (lf 516143) (lf 516143)) (node (lf 12987084341976450662432) (lf 13556768842) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3277077) (lf 115461338054716) (lf 3277077) (lf 3277077))) (node (node (lf 6107127819) (lf 12080119824) (lf 6107127819) (lf 6107127819)) (node (lf 128107668906181) (lf 9150503904843137646664) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282196222757368004680) (lf 972886377069330440) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3342663)) (node (node (lf 417827) (lf 8265042148516679974936) (lf 417827) (lf 417827)) (node (lf 1071978770998018190) (lf 122604942032908) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1990835) (lf 107762072190996) (lf 1990835) (lf 1990835)) (lf 3473785)))) (node (node (node (node (lf 1106053) (lf 109964249595939) (lf 1106053) (lf 1106053)) (node (lf 32438747488267) (lf 1116976278525575192) (lf 32438747488267) (lf 32438747488267)) (node (lf 6241804357) (lf 1004393986301149204) (lf 6241804357) (lf 6241804357)) (node (lf 7986798679) (lf 107756703383588) (lf 7986798679) (lf 7986798679))) (node (node (lf 11476770955) (lf 10939662382) (lf 11476770955) (lf 11476770955)) (node (lf 1107989974220161190) (lf 123152819290158) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 51133398278219) (lf 107764957872184) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056431) (lf 120958225186866) (lf 2056431) (lf 2056431))) (node (node (lf 12147925125) (lf 981897981551394894) (lf 12147925125) (lf 12147925125)) (node (lf 5167947781) (lf 981884780365217846) (lf 5167947781) (lf 5167947781)) (node (lf 1925351) (lf 1004423677276291154) (lf 1925351) (lf 1925351)) (node (lf 3326247) (lf 129755526299716) (lf 3326247) (lf 3326247))) (node (node (lf 14832607393) (lf 927853678659469328) (lf 14832607393) (lf 14832607393)) (node (lf 129206509461643) (lf 981896877275037772) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250155) (lf 990868890009763852) (lf 16846250155) (lf 16846250155)) (lf 3408215))) (node (node (node (lf 2483101701) (lf 119859854393360) (lf 2483101701) (lf 2483101701)) (node (lf 1941645) (lf 900819985864507438) (lf 1941645) (lf 1941645)) (node (lf 103367511432038939215052822) (lf 107764957872164) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66527500640313) (lf 1062957271447273508) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1155211) (lf 117659825102934) (lf 1155211) (lf 1155211)) (node (lf 67624059232299) (lf 918836590645182522) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725987057755) (lf 891820491177246788) (lf 68725987057755) (lf 68725987057755)) (node (lf 8657969249) (lf 1044942872669356088) (lf 8657969249) (lf 8657969249))) (node (node (lf 14429642887) (lf 83565970915344) (lf 14429642887) (lf 14429642887)) (node (lf 98531217821732469624815622) (lf 981886979388473402) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908965) (lf 3758391304) (lf 1908965) (lf 1908965)) (node (lf 3309875) (lf 120959835799626) (lf 3309875) (lf 3309875))) (node (node (lf 86441664369572614215221262) (lf 837768496938434584) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59929625468941) (lf 12818571320) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906726093) (lf 8117450174931155845132) (lf 15906726093) (lf 15906726093)) (lf 3490145))) (node (node (node (lf 4764803079) (lf 918823944382414872) (lf 4764803079) (lf 4764803079)) (node (lf 133602945179827) (lf 1116994970222805038) (lf 133602945179827) (lf 133602945179827)) (node (lf 53332287348809) (lf 122606687027238) (lf 53332287348809) (lf 53332287348809)) (node (lf 8255266875) (lf 7969840207837843128358) (lf 8255266875) (lf 8255266875))) (node (node (lf 13892706439) (lf 100066497888310) (lf 13892706439) (lf 13892706439)) (node (lf 68723839311931) (lf 1008916279774150728) (lf 68723839311931) (lf 68723839311931)) (node (lf 778331) (lf 909835989198389318) (lf 778331) (lf 778331)) (node (lf 3326217) (lf 990910671452045368) (lf 3326217) (lf 3326217))) (node (node (lf 119307280507029) (lf 102258474074128) (lf 119307280507029) (lf 119307280507029)) (node (lf 57730333745223) (lf 112157702848576) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911047) (lf 12616957960) (lf 16040911047) (lf 16040911047)) (node (lf 3506497) (lf 8707908156658962727000) (lf 3506497) (lf 3506497))) (node (node (lf 2214797329) (lf 819738703387082776) (lf 2214797329) (lf 2214797329)) (node (lf 8707854107422429315212) (lf 122609103093768) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657395039200723048) (lf 8707854071681992327180) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3375473))) (node (node (node (lf 9740205138888510980100) (lf 102259078152238) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103366241173652) (lf 109959484866606) (lf 103366241173652) (lf 103366241173652)) (node (lf 123709622509769) (lf 909832139498405930) (lf 123709622509769) (lf 123709622509769)) (node (lf 114852675792889672121417788) (lf 118758665027626) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161191059) (lf 123156241842240) (lf 14161191059) (lf 14161191059)) (node (lf 96718788228421268288241696) (lf 1117010367412633686) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1013431976714764448) (lf 14094426194) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3473689) (lf 129754989428796) (lf 3473689) (lf 3473689))) (node (node (lf 1532059) (lf 119858847760400) (lf 1532059) (lf 1532059)) (node (lf 127557845983430) (lf 963880278936961096) (lf 127557845983430) (lf 127557845983430)) (node (lf 15638241481) (lf 14093533192) (lf 15638241481) (lf 15638241481)) (lf 3162443)) (node (node (lf 160531180961796) (lf 7600977376260437671960) (lf 160531180961796) (lf 160531180961796)) (node (lf 7718232147) (lf 105012756152332) (lf 7718232147) (lf 7718232147)) (node (lf 16846315699) (lf 108861583835156) (lf 16846315699) (lf 16846315699)) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 13086605328) (lf 1597573) (lf 1597573)) (node (lf 10994736874783047434250) (lf 102266661453870) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6241853461) (lf 1004411578487455764) (lf 6241853461) (lf 6241853461)) (node (lf 16712130791) (lf 127550328602660) (lf 16712130791) (lf 16712130791))) (node (node (lf 11476885643) (lf 8322048046) (lf 11476885643) (lf 11476885643)) (node (lf 35737953558553) (lf 8322416686) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608357357895706) (lf 1564728) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023615) (lf 882808885621522488) (lf 2023615) (lf 2023615))) (node (node (lf 1677910023) (lf 117660831318102) (lf 1677910023) (lf 1677910023)) (node (lf 1026932878649893058) (lf 7527172402059630149686) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925315) (lf 1062977068226936936) (lf 1925315) (lf 1925315)) (node (lf 3260715) (lf 8707854102468317904964) (lf 3260715) (lf 3260715))) (node (node (lf 846764701211852940) (lf 837753097467314200) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 8634058123378647646346) (lf 1117004866096398412) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727060930667) (lf 97865930522636) (lf 68727060930667) (lf 68727060930667)) (lf 3293529))) (node (node (node (lf 4630618117) (lf 10939760656) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594852390) (lf 1008906378532012078) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 135804250415303) (lf 111063492804644) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130793) (lf 990902974870536228) (lf 16712130793) (lf 16712130793))) (node (node (lf 13758472325) (lf 13087703152) (lf 13758472325) (lf 13758472325)) (node (lf 94905178124558541550665754) (lf 1116994974249844794) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321741) (lf 1004413780731969604) (lf 6510321741) (lf 6510321741)) (node (lf 17249009888) (lf 972886377069330488) (lf 17249009888) (lf 17249009888))) (node (node (lf 31337759301653) (lf 83567178874896) (lf 31337759301653) (lf 31337759301653)) (node (lf 113812943986823) (lf 8043699252721969889338) (lf 113812943986823) (lf 113812943986823)) (node (lf 1876165) (lf 118753161674760) (lf 1876165) (lf 1876165)) (node (lf 3178809) (lf 8707854105766852788298) (lf 3178809) (lf 3178809))) (node (node (lf 1564833) (lf 963869286505037848) (lf 1564833) (lf 1564833)) (node (lf 130305886871749) (lf 105012755791880) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584211023) (lf 8707754992490189996044) (lf 7584211023) (lf 7584211023)) (lf 3195235))) (node (node (node (lf 11208417415) (lf 963877532842246168) (lf 11208417415) (lf 11208417415)) (node (lf 102816619585683) (lf 117653516058670) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526426882073) (lf 12819152934) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846250203) (lf 111061815083046) (lf 16846250203) (lf 16846250203))) (node (node (lf 1224988445433233416) (lf 900827140340645946) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12685107381) (lf 927853685504589900) (lf 12685107381) (lf 12685107381)) (node (lf 1827035) (lf 14966898758) (lf 1827035) (lf 1827035)) (node (lf 3244301) (lf 7969876248729490063420) (lf 3244301) (lf 3244301))) (node (node (lf 972865490711134356) (lf 117653515911184) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 48933166948361) (lf 119855089664064) (lf 48933166948361) (lf 48933166948361)) (node (lf 15503777959) (lf 891820483057057800) (lf 15503777959) (lf 15503777959)) (lf 3195205)) (node (node (lf 6509830161) (lf 918817891968090136) (lf 6509830161) (lf 6509830161)) (node (lf 12322920488879339945998) (lf 115461539381256) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986896947) (lf 9932406804) (lf 7986896947) (lf 7986896947)) (lf 3482023))) (node (node (node (lf 1138699) (lf 4496818222) (lf 1138699) (lf 1138699)) (node (lf 31339772698647) (lf 1117004865827602478) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441666201) (lf 97862910672946) (lf 119311441666201) (lf 119311441666201)) (node (lf 1056887) (lf 882803388063350834) (lf 1056887) (lf 1056887))) (node (node (lf 14161240211) (lf 10939760704) (lf 14161240211) (lf 14161240211)) (node (lf 565315) (lf 1117012566435889242) (lf 565315) (lf 565315)) (node (lf 843877) (lf 14496292952) (lf 843877) (lf 843877)) (node (lf 3490079) (lf 7748524331441874059332) (lf 3490079) (lf 3490079))) (node (node (lf 12550627467) (lf 12080611344) (lf 12550627467) (lf 12550627467)) (node (lf 58829174300683) (lf 981894677446475848) (lf 58829174300683) (lf 58829174300683)) (node (lf 8255283307) (lf 15838576648) (lf 8255283307) (lf 8255283307)) (lf 3391821)) (node (node (lf 1315106069256880132) (lf 918817894384107544) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 102158438020456222074355730) (lf 1004411577950584844) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16644980964) (lf 129752305074196) (lf 16644980964) (lf 16644980964)) (lf 3441021))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 90119) (lf 90119)) (node (lf 12282290311) (lf 927825094444171288) (lf 12282290311) (lf 12282290311)) (node (lf 981902380672499858) (lf 14966423564) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16644866228) (lf 1062942977795899428) (lf 16644866228) (lf 16644866228))) (node (node (lf 2885804043) (lf 112155286855726) (lf 2885804043) (lf 2885804043)) (node (lf 65424633159703) (lf 117655261069358) (lf 65424633159703) (lf 65424633159703)) (node (lf 136903761928345) (lf 909832140035276850) (lf 136903761928345) (lf 136903761928345)) (node (lf 115457138689183988937637950) (lf 108863597101106) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1677893637) (lf 1008916280780783688) (lf 1677893637) (lf 1677893637)) (node (lf 1630403) (lf 136351522422896) (lf 1630403) (lf 1630403)) (node (lf 942115) (lf 15570821224) (lf 942115) (lf 942115)) (node (lf 3260709) (lf 7969903274725300846660) (lf 3260709) (lf 3260709))) (node (node (lf 14832328853) (lf 109955995140112) (lf 14832328853) (lf 14832328853)) (node (lf 99740291233317385788735498) (lf 1117002666804641864) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040960235) (lf 81373255860236) (lf 16040960235) (lf 16040960235)) (lf 3539279))) (node (node (node (lf 1335435) (lf 107214866432016) (lf 1335435) (lf 1335435)) (node (lf 1053944578863022218) (lf 119858847760430) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1531274456746983444) (lf 1044940126843371540) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 16577781975) (lf 891820483057057828) (lf 16577781975) (lf 16577781975))) (node (node (lf 42332338626571) (lf 12080119843) (lf 42332338626571) (lf 42332338626571)) (node (lf 1405189058732695606) (lf 918834391621926966) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 9224371956933029675210) (lf 127556167467064) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658067577) (lf 1062952873400696888) (lf 8658067577) (lf 8658067577))) (node (node (lf 10268893331) (lf 119859854573658) (lf 10268893331) (lf 10268893331)) (node (lf 1630279) (lf 900819989354315830) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 9395339272) (lf 7315726437) (lf 7315726437)) (node (lf 3457327) (lf 120959567364166) (lf 3457327) (lf 3457327))) (node (node (lf 990895282853150860) (lf 963853888912736280) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 42336231399437) (lf 9150593984532266614870) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930637) (lf 1062926485121597452) (lf 68727060930637) (lf 68727060930637)) (lf 3539291))) (node (node (node (lf 13221601413) (lf 98966247596056) (lf 13221601413) (lf 13221601413)) (node (lf 32439284424723) (lf 900822184887795758) (lf 32439284424723) (lf 32439284424723)) (node (lf 9076798002144061472918) (lf 1826852) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712016089) (lf 15570108452) (lf 16712016089) (lf 16712016089))) (node (node (lf 1140973575) (lf 878304194132918326) (lf 1140973575) (lf 1140973575)) (node (lf 138001260109995) (lf 119858847760448) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709890977997) (lf 945863680263340100) (lf 123709890977997) (lf 123709890977997)) (node (lf 3285391) (lf 14093533240) (lf 3285391) (lf 3285391))) (node (node (lf 48932092846101) (lf 981868287690473488) (lf 48932092846101) (lf 48932092846101)) (node (lf 8486430125394151096454) (lf 109958679560256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 107756703383560) (lf 7047274535) (lf 7047274535)) (node (lf 3391803) (lf 120960775323736) (lf 3391803) (lf 3391803))) (node (node (lf 1826971) (lf 98966248063000) (lf 1826971) (lf 1826971)) (node (lf 130306960629957) (lf 105015306240008) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911055) (lf 115458116829196) (lf 16040911055) (lf 16040911055)) (lf 3211625))) (node (node (node (lf 40133315338247) (lf 13087703086) (lf 40133315338247) (lf 40133315338247)) (node (lf 8929043885775664726162) (lf 8322023470) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973286937) (lf 1004423674323501094) (lf 5973286937) (lf 5973286937)) (node (lf 68727732019261) (lf 11408965674) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3422724115) (lf 112155286831139) (lf 3422724115) (lf 3422724115)) (node (lf 532543) (lf 112162266644556) (lf 532543) (lf 532543)) (node (lf 12986944728738600517664) (lf 1044943978019749958) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3457297) (lf 7969885255928744820796) (lf 3457297) (lf 3457297))) (node (node (lf 3959644179) (lf 8321875984) (lf 3959644179) (lf 3959644179)) (node (lf 119310502125765) (lf 8322416704) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129454227529) (lf 1062957271447273480) (lf 62129454227529) (lf 62129454227529)) (lf 3227975)) (node (node (lf 303139) (lf 83571205734424) (lf 303139) (lf 303139)) (node (lf 1071978770998051014) (lf 129757338238984) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023667) (lf 9932570644) (lf 2023667) (lf 2023667)) (lf 3375481)))) (node (node (node (node (lf 548875) (lf 3506559) (lf 548875) (lf 548875)) (node (lf 1908903) (lf 1008889886931681304) (lf 1908903) (lf 1908903)) (node (lf 6241853523) (lf 1044957718492545036) (lf 6241853523) (lf 6241853523)) (node (lf 8121147447) (lf 11945787428) (lf 8121147447) (lf 8121147447))) (node (node (lf 80396297311661228071944203) (lf 123151745138723) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 100617327796375) (lf 119854284357678) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117012018962432152) (lf 1044940128856637490) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2105567) (lf 8560199075189475590194) (lf 2105567) (lf 2105567))) (node (node (lf 12147925139) (lf 1008918479804039244) (lf 12147925139) (lf 12147925139)) (node (lf 5167980613) (lf 900819985864589366) (lf 5167980613) (lf 5167980613)) (node (lf 1990885) (lf 15838576735) (lf 1990885) (lf 1990885)) (node (lf 3211559) (lf 118760409858116) (lf 3211559) (lf 3211559))) (node (node (lf 12684894357) (lf 918844280247222288) (lf 12684894357) (lf 12684894357)) (node (lf 129207314784459) (lf 9150548943038434689100) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943819) (lf 909804095509135372) (lf 16040943819) (lf 16040943819)) (lf 3391829))) (node (node (node (lf 1089541) (lf 112161125400592) (lf 1089541) (lf 1089541)) (node (lf 15906201741) (lf 12080611374) (lf 15906201741) (lf 15906201741)) (node (lf 47834326425623) (lf 122607492284452) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440295513) (lf 972885277557686308) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1207006482650996746) (lf 109964250480712) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 33539064487979) (lf 100067638738998) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956382669815962) (lf 12819333180) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658034801) (lf 945863679390810168) (lf 8658034801) (lf 8658034801))) (node (node (lf 12282159251) (lf 123158389555296) (lf 12282159251) (lf 12282159251)) (node (lf 98531217821735768226848834) (lf 9150593966940080570422) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315693605) (lf 81366276538376) (lf 7315693605) (lf 7315693605)) (node (lf 3195187) (lf 8707908146763358076998) (lf 3195187) (lf 3195187))) (node (node (lf 221199) (lf 1116976278525034520) (lf 221199) (lf 221199)) (node (lf 59929625468997) (lf 1117015860944175200) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429788193594314408012) (lf 7453367388276404027404) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3408225))) (node (node (node (lf 1006706695) (lf 83567380529176) (lf 1006706695) (lf 1006706695)) (node (lf 11289920815357025861650) (lf 981886979388424238) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 5973401673) (lf 127556167467044) (lf 5973401673) (lf 5973401673)) (node (lf 8389615731) (lf 1062977062656868388) (lf 8389615731) (lf 8389615731))) (node (node (lf 5301723147) (lf 981891933365026870) (lf 5301723147) (lf 5301723147)) (node (lf 9224227824150619963546) (lf 12080611392) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123160135155916) (lf 1044942878508122180) (lf 123160135155916) (lf 123160135155916)) (node (lf 3211529) (lf 15838576696) (lf 3211529) (lf 3211529))) (node (node (lf 84628054144109948558278664) (lf 83571205406736) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 48933166964805) (lf 963882476215304256) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577798375) (lf 118753161838600) (lf 16577798375) (lf 16577798375)) (node (lf 3408193) (lf 129757136912476) (lf 3408193) (lf 3408193))) (node (node (lf 1564815) (lf 8043600154838469885976) (lf 1564815) (lf 1564815)) (node (lf 990904631520952460) (lf 108864469516296) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13577380161132323242088) (lf 129751768203276) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3244397))) (node (node (node (lf 40133852209157) (lf 107214597963822) (lf 40133852209157) (lf 40133852209157)) (node (lf 12685058227) (lf 1008916274136809518) (lf 12685058227) (lf 12685058227)) (node (lf 66526963769369) (lf 882810541734133802) (lf 66526963769369) (lf 66526963769369)) (node (lf 14020102025499227553884) (lf 8707746001783609655338) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10134659219) (lf 113262784528448) (lf 10134659219) (lf 10134659219)) (node (lf 1564859) (lf 981902378591273046) (lf 1564859) (lf 1564859)) (node (lf 141302345474265) (lf 14966931530) (lf 141302345474265) (lf 141302345474265)) (node (lf 3293461) (lf 118759872987196) (lf 3293461) (lf 3293461))) (node (node (lf 6107389979) (lf 109963242962960) (lf 6107389979) (lf 6107389979)) (node (lf 118760746303684) (lf 918844283468480584) (lf 118760746303684) (lf 118760746303684)) (node (lf 16712016103) (lf 1062958370958917640) (lf 16712016103) (lf 16712016103)) (lf 3408201)) (node (node (lf 1368227) (lf 900803495874592792) (lf 1368227) (lf 1368227)) (node (lf 8781650092016033906830) (lf 1004393985764278284) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 7969876226739257507860) (lf 16577880275) (lf 16577880275)) (lf 3506553)))) (node (node (node (node (lf 1138821) (lf 10939760707) (lf 1138821) (lf 1138821)) (node (lf 58827831894059) (lf 83571206127640) (lf 58827831894059) (lf 58827831894059)) (node (lf 6241804309) (lf 882810540257738772) (lf 6241804309) (lf 6241804309)) (node (lf 7986798647) (lf 458788) (lf 7986798647) (lf 7986798647))) (node (node (lf 13624254603) (lf 13087146030) (lf 13624254603) (lf 13624254603)) (node (lf 1107989974220161174) (lf 1117015860944044078) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 50033349713947) (lf 108864469516344) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056383) (lf 127555295051826) (lf 2056383) (lf 2056383))) (node (node (lf 810731505810817156) (lf 113262784806990) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 97926681079912863791333380) (lf 1008906378532094006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 1062964973599031378) (lf 1990887) (lf 1990887)) (node (lf 3162411) (lf 8707809066472044118084) (lf 3162411) (lf 3162411))) (node (node (lf 12684796045) (lf 1117004865827602448) (lf 12684796045) (lf 12684796045)) (node (lf 8634058124478226456770) (lf 1008918475039309900) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15772246187) (lf 1062926485121433612) (lf 15772246187) (lf 15772246187)) (lf 3424599))) (node (node (node (lf 4630585349) (lf 123156241842192) (lf 4630585349) (lf 4630585349)) (node (lf 129754989936780) (lf 918834384642424878) (lf 129754989936780) (lf 129754989936780)) (node (lf 103367511432038389123694614) (lf 122608700391460) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13872528070710259417176) (lf 13288128548) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 13758472331) (lf 119858847760419) (lf 13758472331) (lf 13758472331)) (node (lf 32439015923739) (lf 963872586918969402) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869901) (lf 1004411581708681284) (lf 6241869901) (lf 6241869901)) (node (lf 8657969217) (lf 1062957271447273528) (lf 8657969217) (lf 8657969217))) (node (node (lf 14429905047) (lf 98966247243792) (lf 14429905047) (lf 14429905047)) (node (lf 98531217821735768159698950) (lf 7527172404258653405242) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241477) (lf 107756703219720) (lf 15638241477) (lf 15638241477)) (node (lf 3326259) (lf 127556905664586) (lf 3326259) (lf 3326259))) (node (node (lf 1319067) (lf 98966247571480) (lf 1319067) (lf 1319067)) (node (lf 12249124504285601153092) (lf 107764958093380) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906676941) (lf 8560172032700990390284) (lf 15906676941) (lf 15906676941)) (lf 3514795))) (node (node (node (lf 4765048839) (lf 918817891968114712) (lf 4765048839) (lf 4765048839)) (node (lf 102816485367955) (lf 102262903357486) (lf 102816485367955) (lf 102816485367955)) (node (lf 53332287348761) (lf 846767995786592294) (lf 53332287348761) (lf 53332287348761)) (node (lf 8255135803) (lf 107763280150566) (lf 8255135803) (lf 8255135803))) (node (node (lf 113259295359110) (lf 102265520652346) (lf 113259295359110) (lf 113259295359110)) (node (lf 173727132655674) (lf 109963243290696) (lf 173727132655674) (lf 173727132655674)) (node (lf 778327) (lf 1004413780866187334) (lf 778327) (lf 778327)) (node (lf 3522827) (lf 1062977062656868408) (lf 3522827) (lf 3522827))) (node (node (lf 119307817394325) (lf 4295344144) (lf 119307817394325) (lf 119307817394325)) (node (lf 48933166964745) (lf 1117004865827602496) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911015) (lf 972880879511109640) (lf 16040911015) (lf 16040911015)) (lf 3522881)) (node (node (lf 4362346521) (lf 7527109335172172431384) (lf 4362346521) (lf 4362346521)) (node (lf 1062970472097415308) (lf 1564680) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1657395039200706664) (lf 8707908114877520871436) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3408241))) (node (node (node (lf 9740205143286557491204) (lf 107214866432046) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1499191) (lf 963882476215304238) (lf 1499191) (lf 1499191)) (node (lf 136904298930391) (lf 12819185706) (lf 136904298930391) (lf 136904298930391)) (node (lf 14020088513050138345532) (lf 120957688315946) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12013723795) (lf 123158389325888) (lf 12013723795) (lf 12013723795)) (node (lf 11806492703664705601568) (lf 117659824783446) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9445746397716005191840) (lf 14093639762) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3490073) (lf 8707836083671761879100) (lf 3490073) (lf 3490073))) (node (node (lf 1794203) (lf 123157382692880) (lf 1794203) (lf 1794203)) (node (lf 127557845983428) (lf 9150548940839411433544) (lf 127557845983428) (lf 127557845983428)) (node (lf 16712016073) (lf 14496235528) (lf 16712016073) (lf 16712016073)) (lf 3195211)) (node (node (lf 160535408844834) (lf 7896125281440327368728) (lf 160535408844834) (lf 160535408844834)) (node (lf 5839151123) (lf 882810539720867852) (lf 5839151123) (lf 5839151123)) (node (lf 16309182643) (lf 111060607123476) (lf 16309182643) (lf 16309182643)) (lf 3375485)))) (node (node (node (node (lf 1138823) (lf 12080930832) (lf 1138823) (lf 1138823)) (node (lf 10994736881380117200906) (lf 12080119854) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5973254165) (lf 909832138022010900) (lf 5973254165) (lf 5973254165)) (node (lf 16712130775) (lf 129749620293668) (lf 16712130775) (lf 16712130775))) (node (node (lf 13624369291) (lf 13087244334) (lf 13624369291) (lf 13624369291)) (node (lf 66524816023607) (lf 136347764326446) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733439179) (lf 778296) (lf 121510733439179) (lf 121510733439179)) (node (lf 1958111) (lf 891816085010481208) (lf 1958111) (lf 1958111))) (node (node (lf 3691192343) (lf 1117010368419266646) (lf 3691192343) (lf 3691192343)) (node (lf 918844288368394372) (lf 7896107283534492270646) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925283) (lf 666609712007053320) (lf 1925283) (lf 1925283)) (node (lf 3309867) (lf 8707908145663846449220) (lf 3309867) (lf 3309867))) (node (node (lf 990879889287708812) (lf 83567179055128) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8634058124478159274122) (lf 8265123242996786741326) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722712141) (lf 882782497342423052) (lf 62129722712141) (lf 62129722712141)) (lf 3359067))) (node (node (node (lf 2483200005) (lf 13087244304) (lf 2483200005) (lf 2483200005)) (node (lf 11142328850567594852366) (lf 100063074762798) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311441649815) (lf 122609103093796) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130777) (lf 1062960569982205988) (lf 16712130777) (lf 16712130777))) (node (node (lf 13758472325) (lf 136351522422819) (lf 13758472325) (lf 13758472325)) (node (lf 94905178124558541550600218) (lf 102266661994554) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389402717) (lf 13153894463) (lf 8389402717) (lf 8389402717)) (node (lf 3162371) (lf 1044943972181000248) (lf 3162371) (lf 3162371))) (node (node (lf 31337759301641) (lf 900803493189845008) (lf 31337759301641) (lf 31337759301641)) (node (lf 127008023060679) (lf 9150503897146556252218) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 945847186716147720) (lf 1892455) (lf 1892455)) (node (lf 3211577) (lf 118761349382226) (lf 3211577) (lf 3211577))) (node (node (lf 1826977) (lf 981883685014552600) (lf 1826977) (lf 1826977)) (node (lf 112713566560397) (lf 122604941836296) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584210991) (lf 111060070252556) (lf 7584210991) (lf 7584210991)) (lf 3228003))) (node (node (node (lf 13355901063) (lf 1008913529116033048) (lf 13355901063) (lf 13355901063)) (node (lf 133603213631667) (lf 119852807749678) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510288969) (lf 11140849702) (lf 6510288969) (lf 6510288969)) (node (lf 16846250171) (lf 118758396592166) (lf 16846250171) (lf 16846250171))) (node (node (lf 1224996691971784716) (lf 963877535123947578) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12685107381) (lf 963882482523619404) (lf 12685107381) (lf 12685107381)) (node (lf 1827031) (lf 945864786217418822) (lf 1827031) (lf 1827031)) (node (lf 3293453) (lf 8117450201319434911804) (lf 3293453) (lf 3293453))) (node (node (lf 118757524684948) (lf 119852807602192) (lf 118757524684948) (lf 118757524684948)) (node (lf 57729259970569) (lf 123152819290176) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 13153894408) (lf 1908841) (lf 1908841)) (lf 3293509)) (node (node (lf 6510092321) (lf 927825091357048856) (lf 6510092321) (lf 6510092321)) (node (lf 12322920488879339913230) (lf 122609640030216) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255332435) (lf 945837291111481364) (lf 8255332435) (lf 8255332435)) (lf 3506545))) (node (node (node (lf 1006739467) (lf 13086752814) (lf 1006739467) (lf 1006739467)) (node (lf 65424767508519) (lf 112158508154926) (lf 65424767508519) (lf 65424767508519)) (node (lf 136903762043033) (lf 846774592856358962) (lf 136903762043033) (lf 136903762043033)) (node (lf 1056879) (lf 103366038880306) (lf 1056879) (lf 1056879))) (node (node (lf 14161436819) (lf 13087244352) (lf 14161436819) (lf 14161436819)) (node (lf 581699) (lf 119858848039002) (lf 581699) (lf 581699)) (node (lf 876645) (lf 14967046232) (lf 876645) (lf 876645)) (node (lf 3522847) (lf 7969885260326791331908) (lf 3522847) (lf 3522847))) (node (node (lf 14698111115) (lf 100059853537296) (lf 14698111115) (lf 14698111115)) (node (lf 99740291233317385855918146) (lf 981894678251782216) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7315742795) (lf 1044953867785797640) (lf 7315742795) (lf 7315742795)) (lf 3490125)) (node (node (lf 1368103) (lf 9150503878454858579992) (lf 1368103) (lf 1368103)) (node (lf 120410953375891) (lf 909832137485139980) (lf 120410953375891) (lf 120410953375891)) (node (lf 136355684057268) (lf 8707809040083765051412) (lf 136355684057268) (lf 136355684057268)) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p26950 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ae47db4fed8b063fb27eac3091fa93f5e1848fd6881b17dc2064fc386123f0a815c52f03f93ed61748fb49f970c247e54f99860a3e62191c53706450fbe27083ee9b0b0c246c24321860a0c82253c4dd094d0c76182831c873f0c241cf439986120e621cbc309072d0fa627083e887cf13841f343ed89c20fb214ac2f105290a66178829885370bc414d440586161012168c2ef05a10b2617782c8841b07bc106426383e6098a133c1f304cd101e185840686930c1c1a4444989be1122223c4df088d111626f844485270bc4149429785e20a5a135c1f304d509960f9826484d307cc134422783e2089a1a5c30706950d1e183834686870c1c1a14345860e0d121cdc30907350e76184839c88170c2c205444189be1102221c4df088513de26d84f6895f137425744ab89ba12aa254c4dd095112b626e84ac9d8b0c2476244f589b613d2279c4db09e513e626d84f8a03f0c1c80f5001861640027cfc4df1f3d3e8e1788fa2a05301247c045ff8a6a17fa813c7b10de71fac37950258896120c58184bf201d1e6e3db879a8e771fac39d502382ea0672810c06106e5407e030855d06954076178862102560a5a80dc4d30d7213a2204c30b0811403e0ef900ea03305bc32b83f3093513b626984eca02f11a4230845114114056178812b05251b9e26986b10dce18dc3d887e98fd61fa2809c1630eb510262fb8408a02305cc05a819c867f137c313833f088d102607f8408a01f134c35c84e91f720bda806c3090b2e14927d0c0471f410b3617782cca01706dc0e08158864b0eec1925009837e07340ac50079ffe07840e081a0a00b03d4205500389be136c246500189ba137c202455b8ab6155c351424d83da09327ffc1e102b13ff618580f508113fee18584089f23151402a856d00ee1f24369c7ab0da51c867c887209e5b032412046cd8a9217741428509040a1b343e142cf85de0b3a6eac17503453716294856c9b8707ac041821e9b6b36d478c83591dfd36d61af83531e5936be6d78dc31b6a0e946ea4dc39b5e370c1d18db89b870ea46d7cdc51b860ebc6d749b393663fec55182a315593fee14e82a1159926ce4e289b3053e26da7fcc6930d12192a7fbc6a90ce53fd609684449fe70eac1d38f1c9fe306dc7f7c1c102b50b2e17785e90bda0b2a7f6c1eb011a087a3afc7ab0ebd3fae0db81c102c11bbe3d586ee9fd314e42ff471b8a2a145c33146e788c213a2091c1dd0d6a134c2df82ed01920ab43d687b3100e1f7437c8721100a1b9c3ed8fe70482037c07085d30baa084c2a38053010600c42c08527043e1c7c38d87ab0fca1b243df87110026142410281230c2606d434381650c9a0b3a7f3c5bf05da032411f4fe58d5219442d384bb0cea174c3fc87fb0fad3f8e26986b509d53d5e05a8f5700b200b27f0c7170e013f7e18384e109be0d2a6f2c14b028a3792396c08d0439058e3f9872c82bf057c0dc8162881b03fc206428985d60a227eec6cf0eb93ede1738fb69fb700dc18b4261805a3dc413082969fb33c3c1d98dc89faf025c1cc4fd582ee05cc1cc4fd3900e1c827e8c12d02c13f3e7c887809f9b163c2e44fcb812e0e6a7e2cfc91e2a3f147824fc99f920e9c1d28dce9f933ce41d98dbe9f8f357c6be83a51ae13f161d683a51b613f0e04b839c9f83357c6be83b31a4d3efe7df8f150762373a7dfc3af076a36c27decdcb1e9e0ecc7884fbb89a6077c7db84eb1f731d543dac7b70f693ede0ef82f89f6b195c0b782bc9f67137417786610d45069e2f385250c3a180a0d2c1a5036e069a0fdc52b03f53ec60fc8faf80ea3eb638186cf8fea1b3a7d5c7cf0e093ea6360875a83ef079c0fb41fd83ce00ec0fe45ad8afe16b27d3c1e102b91f3e3f287ce8d971d7c3658fa58e1207e27d1c62b026e0a5a3bac7750fe61d6a7d0c3c906493e7e315813708893e7638386ed8fa61bb27cdc63d0c861a8a7ccc04706413e5e31d8f958dee1edc3f744fb89b613ea7c5c6410c921a8a2d9c3091f1516be2d984ff0b5d3e2e2cb80a107350c8e182836d064503c6280856a81df03c407781d08e1b15b47c5870c863f0c1418f4f578306063405a81d101de07bc0168183031a3d5a7b4c1f304e23da238ac12b02b10fae27083ea8d9b1b3438a4f938e261dae3d5876a9f23201c3ea4f8f8fe61dd23b1c30506491b0636087629f1b1d8c7c5c7f30f893e2611a8e4c9f030c147c047178fe61c5a7c3c7650eed1f1e09681d08e67151419946c38d861f1a363c6c70e651d9636187648f171de43f2878a8e5f0c14191470f8e1e1fd43974f858d5217527c1c7f50e1d3e0629e83249eff00d40188d908e331c3c3fa87189efb1fcc3864f7b8e1a1fcc39e47318e623de63f2871a9eef1ecc7bac7dd0dcd3dce098813500593dc6099812f00593dbe09481270059181e06480e085ef0b9c17b46018c0e143c3004f6d88c611847b5c44d14153b46768840f08363aba768ceb1082a3b427b4c0f30bda099a7b3c1b90382068a7b2c1e11ec704ac0b04ec582e605dc1ce4eab9ec63b141d98eaa9ec70eb41d38eb69ec307bc011851904193d7e0dd81c3034535b61a8835f06b635b20fcc1e703f13d760f7851704be08327adc0591eaf01740e84d85808e3d5a68fcf591a3e00c401a8d849a3f3d64697803b1a3d3d660198039007e34827abc3bf0649) (q (ReplayFast.packedGroup 6 0x118c80d4afd864e0fa2572c65f04460b3a566c2ef21492af6379875105f12ab619e83e8945b05dc26481a2938b14344bdc51b0c0523063cb87b0917f423c1ee454996162c1c56686ad0a92030457280a512f6076c85e8a2c90231e843d7454996162c1c566897b03b627148498b0303c643145728811157a37542648afd0ca213542d38acd0d5a25ec0ed82e7118222fc51680c90b7e42f42e980a9014e1f7c3ea87e10dd23f4c3de87570c0e0904304854905f2014c0ff827f155a081414c87130232004c0b486c8a18b078c4e284cd034637540bb8abd15fa0b5425c8ef0a1873f4c860cfe7042608da85fc5bd0196202285ec5a7212142ee0b88173005942e608f8152a16f17ac7fe50b5851e099a859cf750df142c60ff82988fa31b843e850af844e08da849cb0712f628b456684bf03ba271446088bf205a410c0919092a15b1ab416a906490231adc4e285a70ca60b5484084b109762042855c6230d4542a61bd90a78b860f72852c65b059a17c62f886a2a147170c11f50a18ada427e3618702a13b1d543da84eca13700f405850999fa63f9a84bc595044d425632f82cea1270b5455e48119022068a848c0c90b7e2022847cfdb01bd423606480dea1171aac27550898a7a1cba3e3c4df0f8d421e356908185ee19d482ac7d30e9d4096088810b005927164e2897a88f311e47e849c5938a2b9458382d316161aa42d38acd03b641524e2c97b138a076c5664ad980e203824e2cb0716161aa41d082d3159a412c3aa874d0ea61ba47e987db15b2271451685bf20ce181c7f387a50ba6175403580710106168c2a38af5816215b436186da95b3420426681e3160e2c2c35482d3159a412c27a87530fb61d347e987550dd20b8455e865305ce0e8446088bf204a11e456c8af509ae28b42df90670c0e3f9c3d285d30f7a01b404182170a92168c30880b10dc21bf2842c1df2085420e0ef82d3208540de81b85d2a1032c2c58182d312f6077456684bf208541fe023831ea0fb1c2c3b0507b80e211b40718f7709d941e67e986e2a0ef07240ac50759ee20a62839c0d107bd41c633084aea0df07fc145506d8c32049421a506b82560a5a820c5bd208141a606583df06b21752833c0c920cb0bdc82480dea0c705bc24e506182560a627ddcfbb09d5417e29d831ca0bb078c26684f8a0b705dc25650598b7a0f7282bc55d0691415617b874f0ea61f4c3ed85d30d06130c33a50538e962002828c52f2056413e7d585b0a09b0e240c08661095919fe19c83e88baf1a6422345d18bae19fc2e8504b8d6e0bda824c6e90ea9411e35c82f6a08b1ed439450438d720bdc7dc84eaa083032c1ee503f9eea038281ec7db0ba940ee3ab87e0a073079424184faa06f406427650358dee1d52819c4eb20331ed43ef4ff3900e03827edc7810dc53efe2e182408937194424d4fbd839205827ddc6751f631f4c3d74f91a05a3d5e7bb80e08df71d7c37d4f2d82420542408c17715f9203e25884f8901b004c37d480b836a1f02404c0df0ba6201e37587e0900b0ce422347fb819603823fcc0ff0bee09a2091c2ef02451fd60228f5684c30bc413047f38a7216e2373c4610dcd1b360f486cc8fd70d647c847e5806a3ec23f1c2e71f751f767df8fbc8f6f135480c47ab875a3fca192c30906491e961768f2c8eb30bf47ed472d8b061cb2399c2ff0e6507ee0f381fa849307b412441f583ce07d217cc2e705f108fe176823e843707ac10d421f83d6087a10ec1eb04390e1e18083868c0f076c30344eb89a613aa197c2ff065d0cd617f833485170bac145420583d20812101c1e904050906176824084770bb411d438386020e0a146c2eb0519090e1768242847b0bb411e424f83da093a125c1ed04950bd617382f485e70b9c179431785fa0c5a198c2ff06610cce17f8332866f0bfc19b43fd86060ff224ec4d509390f7626c83dc8933135424c46d78eb21b5a047c759011d1d5e3ac87568e571d6439546eb8eb21baa0dac7b703691dfe3db877e8f0b1edc3c2474b8f6e1e92374c7b70dd11bde3db86f68e171d2c38546e18e961b8236ac74b0da91cde3a5873680271eac009479d8f561e7236fc7ab0dbd1f6e3ee87da8f071f743c147738fba1dca393c7dd0e4d17963f585e48f231fac3c847978fd61e5a3b8c7eb0ee11f4e3fd87f88f431fec3d0478f8ff61e3a3bec7fb0ef91d1e3fd87468f7b201c3de46c9900e1b223cfc8070f3d1e4e40387928f03201c3c04745900e1d1239cc8070e711ea63e987a88e931f4c3a447418fa61d023bcc7e50ef11b763f286dc8e7f1fd439f46ff8fe61bfa35fc7f30d7d1e263f987888d0f203434347cd90221a1a3e1c8090d0d1f0640786868f7f202c34347bd900a1a1a2f2c7e30bc916163e685848a131efc28447bb8f7a142237fc7bb0a111bf63e185088df71f0428441b58dfa06d237cc6fb03691b5e37f81b48d931be40da408f8dae023a009c6c900251b1636280128d7f1afc009503187ae0e72817c0490ec50b0617482c0857b0ba415e42bf85d20afa24dc4d5093510ce26b8432886f135c21b443189ae10c221ac4d708690f7e26c83de87030c041c0438586020e121bfc30106fd13a626984e889cb134c27244e789a6139a80dc1df20353e861828fa09feb137c7fa500d83e24032802c30b200940b60ee8fe29f6f) (ReplayFast.packedGroup 6 0x45b46478c0d178e08bc1a9897b194e2fec1168c7a97f72fec1198cb292f7010c4bd422f981a010c8b68ce706be07e4384875f062e08bc639916d192e2fec1198caa97f70bbc17882af15622a84559829f053a0dcc2a48487136908be117917317c72fec1d38cd4978f45b45f18bcf178e323e8b68cb5199e2f2c2a282f1006a0d6402a81f90e121c0c36986c300ee15b409d862d136632524bdc5450a720d640fc87030d8615b4316897b0b71321601e8317211e44ca60dc0150042045a606d17722da346c6478bc7808607e438186c3224e18b430046cb8e061b0c893432f85de0bc43658d07181a2f1c197802117bb17b4135432f978e45b417782f1041a145c13580f3065e32d461a8c1703ee00fc64a87090da62f2c2cfc055028601da197c2ef05e2083428b826b01e6451c8b6859f065e337c20c8c1a8b3f345c20c8c28865f0bbc178820d0a2e09ac07980250a7e14548a3832f18921064609432f85fa079c02181fb0e021c2438187330d821d7c361917f062e15ac5e9859f07362f7437f83d907ea0cba5e3d16d190232146168c91008607e43998bc6a2ef0bbc1788d1d84ca098c28b80210419346e17782f1226e3212606d16d181a32d4613c359179530368b688bf86a20d7c5e746cba2da22fc6678ce7189e34740218be306a6309c60683b30d961d62613d16d19ce0d4c02a804303f2329c38486d30ebe01dc3ac8143075e309c0cc8d1a917f22fc8be8bcb17ca45fc5e9917322ee16045e25177a2fe2f4c8c085d90bc62f76021916d05e22f3c5ee835103f21c243af8317075e0ecc5f091771779460602182fd230207b48b2d1650df946068b68545179d45fe1d2804322da07e4384875f062e0d445e7517d978222fe45f9178a2f71b2c18b5179a2da336245fc8bf188545de24f809708160e7401091758a2a0832399c03706b21c243af875907660e9439948bf998245d41ac88bf0eb145d601a86ca917f00d468683b3074a07e4399c54506b2015438087090e061b0436986c30e6601dc03a856b03aa032c2e588bea2e70bbc8b8c5970142089a2eec54500aa07b42c081f90e021c2438186c10dfe1b4c3618733066a178c2f085dd00ee15ac2b685bd21f61abc3cd87c0839f14f40e7516f806a07ea850c5810dfd32361078c5c990f27fc63acb2b053a0a845ab4c3d841a00543b141cf839e31725ffc52b214207ea5f8c4d901a206d25f5c939053e24f20e7d16d05de1a840e782f10ec60c7400a8017003200bc0248047041a145428b853f0ae2089c5f583ed07352fae17782f104d62fac5f88301010a30845eb8cd9069a310c02a82ef05e209ac0f38bff0d821afc19a80e901ce10a47fd8c8c97ff1c048874bf1983e335463a8bd3187a321c17f81eb01060154073916f221d2fae6068be917f62fcc5ff8bbd17d62fc417f81ed01ce015404681fb22df004c384516d85e245ae2ae916980c208328b3c58b1f85459638581f8a2c71c2c0fb5161829601da8afc7090dbe02c28aec545065d456e24f8fc2a2b3021405851578a7a3e828aac2f122a728cc150899ea2a30f2c3b146ed8dda1c1c887514f86da0c728a6c5eb0bf9452e1b691498a6e0c728a3c2ef05e2451607f85f704d5450e2c585b8a283011c3b14b6580920c8a2d5c7cf0b550c861e58320800b000c002821f0e62093a58ccb6505422c6289fc7d50ba944f62df823d0e561f3289dc2e5027e052489e82a114ca44ec4c6513d85ca0bc4519897f227703247f387270df144e60a187eaa26f17b413251358fa202c2899c083016144c62c08dc2a25f1b74382512d8bd61812895c53b078e0c72894c3590a8a015419a511b839606f488d836d02c1446e29b81cb037a446a893c3510a8a3712892c4391ff9448e2a88348a24303d408b49bf937e12d44e3511f85e2447655289b9053a2b0288dc72f0092056288cc5eb2009445e2df85d2a1f7117487d511585d2194c3de51138376070c867511195820b5455947398e721d32832c6b703b64192200c401089117c62fa85f08ceb194c33a425b84b617ac080510f807e07d222cc60d08b218da886c5bf0ba9429e06890a6a21704b40ad50d583ba032c86a84eca21301dc883cfad03f144160c086610955440e35d84f2a093412417c51018d7243fe0ee84eca1fb1864092828aa1f704843068432a1f33dc40168253052d43de230845f13e143d609b84489e7b183431c4f3b82e20672784cdaf0f563c241d98f3c81f303f407c81d09ba73cec6e983a71e3543ce0ba82df033943c6177817503a143be26484f8a1db05d4167438f82ee0e3c25650b980e242e2875c4bf08c6403a85acf5d21690a260928288831f063c07750e98092045a873c2bf05ee43963a3874e96172c2c18b504783be411a831c65720c5180e2f68602a1c7076c7f390e18d6e3f4c3a682f8a1bf3ddc06f50b3a166037a86ec0530409436e0388152a1b3194433a50d78d2618943158ffd09553ec625f8fb0a1ab0f74869c7830f65434606082e11ba9433e060819ca19b03cc1314ff7826e111a7d8cff71f6240b285fc1d5217d3eee3558fbaa1970c2c18484a8a19305d40d042898c320a22863c39102fe12b2862c38921893f6e7ed80e0a18b1a2434684ad03860faa852c1ff0f49424e029854710191eee36187baa11f1b843b04b0b8ada2c1e361875c9607))) (q (q (ReplayFast.packedGroup 6 0x13748b3c4bf15fd458e05281bf038e067a8adc52b03f945562f680f304e209a28a8c0570a960cca8a3c0470a76454289dc57f075212541bf512789b613741e684ce87970f2c814511f878e14ec81750f589ba1384856c0a10b2e0e7a851c5ed04d142061dd907d89ba13841cc8397002e14343b15057852e0a6412a903d84121492800c5ed0c093f8606890a29f4b3e0c2754d1b9a360be27c3c6b5205a3e0e80c85d48d8b1b743624f3d8d6e0bca68dd03d0ea5345e82a86729a0f441c03d4c0f89be13745fe4bbf977e303a600c5eb20012ff607a8406881b0c2c2064bbf9802341c5df8529062e1d8438581f917d92fbe5fe901f17dd341e0218bec98030e8467a8c0119ce302a67ac4dd09c2162c1cb4ce789b613742674bbf86be2efa600c3a30762300266fc66103020b3a66cc6ad0ca2420266ac06120ad32361ad85291919333e02b8202857702141d582ba99731b7c7d24cb58b2e0e72056c085075a02b2659c143021132be18180eb01021afa655c177099d329e2678c9d82ee12ba64bc4910c3e122a64ac08522be07e21c1c0850afe0e0a648c54506b201541994c818a8e4372637c54506b215b21c1c3ad070531762c081f91fc2370a60bc3b3062d2fde31590f497e700ec01a8d2297e308840be82c897d303b41278aa103f12ef61388602976f07e41028f830e0522fe2f588a5893e401239bc6b305ea1cdc31c42018402229445f4aa182c61c0245fc23117ed22961008c43117e023c021853104622fcc5f480e717ea09e40fc87011efa058c1268503040a014c5de47f18a62010c0fc4201840232ba172cbf10f8108e629c8604840306f40e2819d188622fc3f88c1704ea22fc64080e7007e2edc04781e905de0b94178822b18de0abc4528a1d15622a8411c82830402443c38086bf12d6022462e4c89828a01da3f8c2750fe12ed6006824e9767076c35c907a8fe3322404782ef05e21fc45d9827915422a8c16a8aae976708ac63647f18a62010c04782ef05ca0bc415781f9143a2ac4550870104720a0c38b87f1176608d44b58c2903b6160410f808921651fc615782ef05e22a840478a1d050609e411c820115620bf40f482e501ce1afc0448bb518ba25aa39bc7570fe10f0e1e1915a8dfb093c39b86fc991f1acc31c87f10eae0be2639c50d0a3617f262ec1db2165313e06481db215931267be8202984f145c287857898430a7c151899a961b2c340474bbb80a601da45fc2f11ed222fc6104b0d83fe084245fccc1228e106467a43c5878a459a2eec70b03f50aee24a8384811f2f5c15d8d0d188631242958c5d03ee1c043608c730e061b0c384875f0da61c5c8b68cd90a8a17740f3808f06b20154613856b0ada0ccc03a8cc10d5e16f41de85850e5a33aa3e4c5170419177615d8d0d045a31da15dc5dd22e631748b68cd918ee160415d45dd98ba45b466c8ceb0afe0aee15d8c891892151417f8c430a56079c0fb87010e121bfc36985d90f92308401f8c9d17ae050c1ac8bc68577310c624852b03ce023c62e916d03961a5c0e2869d189e22fc15d8047077e0f242568c9105fe15140fc87010bba33ac2bf86ff0bb2178c67a853d080a1cbc2fe847b088d177645f808f05760f2c68642bb991e313c6218c490a560bbc17282f103f21c0438487030d821b4c3618c9105fe15145dd8bd7193a0d6402a80770bba15b42b5833502760a8c150862d0c1a18cc8aa913b161a0aec89e4c91a2f23172647cd0d011e08b463b8c4f1886312429583a103f21c2436f91331805323631a856c917f33046278c43189214ac0fc8c43189214ac04783a118ba45b4384875f117e0c5a63dd07d03f531ce62180431982310c01d808f0796300a627cc43006a2f5a613cc43006a023c1d08c26989332346834c27984e0c5a002c2af000930d62a2856a98673e1c1c1471f8e3e30b636f9132984f323462e916d06be0d4c6734bfb9f5a443a5f1c5eb1ff52f3e010801504e6045a5e5c35319b1023e62e820f011d1d7658782a11691163628d8226865f191c2bc422f806e1d843ae86d50d8601dc1508dc4839f1b4c5e3408f839e023c117852b0a5230d2117cccf0a62313a047cd0718ba073c047822f065e45b45fd862d0a7217e45e58cb5184e16325e5d16d05e23d840f7804303f21b2c384875f179e0d7c3ac8bcb0a7e14942c5823517c52f3e8b68bce9797010c0fc86cb0e062f3c361835f1b891e0e3c187988b1b31748b681cf196a15140f3859b05e207dc38087090e061c5c36986c30ada15ac35785b90a2a162c2c6820d197231bc026872d179616fc01a858500e91f2e8b187ca981b03b435f4bfb98ba073c158832e86fb142c1be47c985de0bc4079826a8cab048479e85c19f2a05422c2d1170e421e921bec5150b71023e197822f186a023c158c5390bfa146c2dc42198a7217f2047c62d22da30e4627859b186217e45e083510a8a0bf401b80550fd6449c0a187c50f92304c36081630da61d7c138827306660cd403a8317185a30cc065842903da3ff462485e301da1bfc12786bf0b8208641be86550562029c0478584862b127c202422fa2da1a4434e822f186a313c61c83510c0218b45fd813b0c96121c56883150fd62f025fdc22f22da30e461a8c4f06a230c41b8911e8d97010c36581f8978f015403b497b807e050c884422f865e) (ReplayFast.packedGroup 6 0xc0c37e4be98bc62fa232ac45d0ca9318e0ea907a98c3163c81842618a4209823f1c7e31e250cb6259832c8e6714b439945858b7e1612365c5290d95316e02e90b498b3075485c4c5583b6419a5e4c54d17911a3e3f1868e89a3405c268442b83ba10aa629c03f03f1313606890a89897076c8464c3f83ba410a61bc531186d2e9e0998ba697e7010c5f944018c46100261dc1e321dd0e3e265838e945b078c516447983ca11e2396c1eb0e5930de0218316985f14a46344c2b893e0e72581c4b3160530561c680d307d1303e3158ff69817079c604c6bf0e0207d25f7c5371f312f9e0bb84aa97bf078c27a4bd5838206e40cf4bc98b0e14cc2924bc38996102a5dcc05b03a12e9e103829895df117c231893e916f21745c284671425217622f846313e5216e42d885d0fc60d64789485d8d1e357a42dc85b0d1e357242dc7e31df520361a88e368fc70d7c1a98f288d1f35ec1a88d6880e7441c03945dd8be209a20a8c1d702a1139e42d885d0a4913467b68a111eda114c5d344c78b7a032c3aa87530dd21e143ed906901c112562e28524885f131c1c490c509f206dc0dd84ad0d2a0faa215c0c921be40b21e5c6b90fc50efe06585bd07bd0cd62f685fc865b11343db881109cd033e14f829d1421022e21984310c2a0cb4406400b916e002c600808b22ae34142078cf880172f0c193855f00162fbc6128c0f06e61a6c2af868f0c9632f467f84df194218d42158b76811733fc005c00b198a2fbc5e18bdb06b2157c1e58d110a7a157c6129029074217745e18bdb00aa0d6460083c509a233e46508c471772301c01a8fa1077e3414677857f092a07ec38087090d823e3c3698335070a2f1c03a842f0116052485980cf1921002e00588b797de157c63c43f98f261f9a005cbc300162fbc1a885290abe30941e58c0f1a32312c02181f90e662f7a005c00b17862fbc1a8852909b6137c2af83cb18a6010c0fc86cb0e1218b4369848d02762f1c5f3400b97862fbc20a8c250016010c604400b882a0d4429482ff078a13745ea8c0b0d820fe437f800b03ce07b419a8c2f07e609c445b43f986a20f1426f84dd07ea0fe42f1833515de01541388bc898171c040fc8c09833231325eac5290af615fc6e28c3f03f21ccc5ea46e182761b82215c42b19f12fbe6008c1517de2f0c6048cc90826302c6664c09980200fc295841f083230246894c15982a30046254c099946040c5ef9009181130565f78419186d302e081832709b6137c2af900906e2122a604d003028618b43f54bef8a7a2f0c5f78fa117b6040c68f9081188e01541ac82ff0a5630248838bc6981314ac0f383c50276051408281f90e021c0c35f86c30ada18b48018cf3010a30225f7cc0117de34123b5c76b0e11167e019859e97df105c67c4bed89be138462c4bc389c2137c630901f19b91b863169002878b15142a3855f078a31945e185dd17de2fb4370840f0822319c8ab8cb697db2f0c6078c24978707340df83c5020605742a2854718ca302c0a3869b0abe1a3c325863509b6284426f8f6a8dc3137c2708c63203e33821e2c3c5182a1b842a28cdc8dc3151c29f84df09ba138480f83431fbe0d9c0108cb70832101c63143c58a8e151427e853f17da0f1409d86e1006a07e438486d3178633725e8c04d04192f0e26f84e106863f7c1a6804d00ed1b8626f84e117a2407c5e143c58a8e15142af810317da17745f784db09be122c1a683c50dc230ac0218035196e0d9c5e84c2b869a151427e81f90e121d7c6158cb706ce3372615c4fd09ba138418b83a1074a3f5c62d4c0b89be138464c901f18a92fbe26f84e117dd2fb626f84e118550f2e61285dd181e0f146258bed0796449c61b841518992efe61285dd1876302a1e2cd0b0a56309460785dd09ba34540218bbf03f20f14384875f062e0e846738cf1082a3412847c03500a6442268acc250bba34548478bf89a2b0f2c6624cf19a2a0e8c678508f984a17741e58c06864314ec02383209b8b13742708097073d33a6023872e877f137427083bf1fad32f61aa8351199931e62ee8c0698772efc88f8bf8985b07ac29390a08dfb03b42f186fc8bbb17746234b07960e37122eecc3b0bba3442370c4df09c2151c2a286e08bbb31e42ee8d0b185a0ed41d98d0521023312616c03b197a30b43844c798bba43d463c4cbd807632f261dc4dd0bba13842c5839f00fa33d401d8d0b0a5632e41d0803b016117762ee8d11187633bc04283ad22be311c6858d11187632f629381f898d30d7c3ac4c3b8076311a370cce9203e31a2117c35f045d17768b18c25223e342c2ee8c3b0dc214a461b4c3b807a30da370d163184a177461d87610dc2339c1d080b1010a30fa61dc4db09ba30ec1d084ce9877177488f8d0b187630da2eed11f1a16136c26e852b0076133c1d085dd0ec230ec65e8085016244bc8ad4c3b862e0d7c5ed45dd80761772615c5470a8a30ac80f8c3a99c717b4138823899af077c35c82f91f72406a60ed08f062d305626f84e10a8e151460a901f1839316e26f84e10a8e151462d901f19ad32de26f84e10a8e151462ccc59203e32da632c4df09c2319480f8ce299cb03cc1344c6789be13842a3854518ce407c6725163a2e6458a80cd0190ba545ce6778d05180245cc24a8cf8a2e702940df81c70346136c26e827315f2)) (q (ReplayFast.packedGroup 6 0x13da904c1db23b9481e285872ea403078c26684f5018213349019200a40b076c17b520385c6044c0d25201890a1802263c1db0d6e131c17b47218b7e174c3908240965f1abc59751ff8b86429c8f78240a3fb412406f51fb860a0c1c42d4f9d807e07e47ce810884b71484291825b005947e62f58404a3ef145c2bc51f58aa215e28f9c4cd17bd439e1a1834900b60faa5dbc29d176d0c7e024831e96ef164c1cb47478d5e2dda391c6b70b7e1c8c11f81ab035e439a391c7231fa61d1c3a682bf0352412a8f8cfe1214e47be3c287288017002c68551ed83ca12148f5c6bb09f530260f38053181147a618391e896cf1ad43558b669933173c64c863698b703dc62d50678442419a8efc59123bd393e2988e4e96bf1abc5af42558c4a0952839c5c320e5458e312916284b3196c12c50098c564022200c13108010e3e32e838ea27b0bb489e51d5a3aa41a28f4c5550a49479e7678da307663ab26ffc1d91bfd47968f28efb06aa3c4a8f2c34f06b63ca28f1cdc91e660e9c787454d8a9a1722607c339181d47861d18dbea0cf05f48df50198d6a406483350338d6a40cc2e951dba3b6474a8efc5570b91477682591dba07647328ecc2af17d1475e7d681f49c9f14b42948e4ea36f14ac29785311e3d01ce02980729f9b1244244812d08912dce5b9845313d93e9635a8fa4939b0a7c4e64e1b9bc2050c70d4ef987c23f32771cdef02863ac272ccf6f02c117de2fb91b69c4b00fc6984d5b8a5e07e263dcd5b1df23894771803718f630ba505c05500a639624e8ca0b13a1475635a8f82a33311f47e8518382b2057c096848896270a845894cf383ae0a8c8e940f981f2101a5bbd0690ad23e0a597c5690ba927468cc846908a62dda067c0cf165e0a8c4e84a1199e6460c4f684651421474e35b82f8a3a314c47ee51cf853e0a8c4e551cd8d6e174a84ed09d1f6d40de35a9036a397077c8e4c6b909da3ee482351a78a8e2ffa82bd03b209540f68be90569e1745f409b900904aa40f2784c307060a0dca6d7c307060a0dba597c0cf165d2cce50c829d1665180e29c86028d4307040e480a31edd1a7e350869f0b22089c8d3809903a11eae6d78f090f560ed41d88f0aa38f015c10251c58b4e19d219fc33f0a49470e264905aa38311d47cf51bf85ba0b3a59ac651166946f60ef84ec8487084c12151bb82ea0b8416651b98fa619ba8dbc0ff081546162a4896d054624da7d0c1131ffd2fae34a869905ba263612891850599260e7d084fa92ff260c5f582a3054225fa4c1c98d129a0a744c151b58682018a8d9c1e309f546c652d85a714cd460e2349182a35f0cf403151919aee464476451ad85c6043c0ce51ab86a230d25f8c2dd04a22fc28d4c2210145469e04e9196a34b124476442f58d660bd27ddc5a71f75468e5628ab10f6e2b1a5afc6b10d662d7a598c0550fc9274e4e9829f13c92c665988b18a34314bc4bd4faf806a3ebc0fa4e5b80aa014c72d519f9aee3c941ac8f48a33b2d1c5c382a313dd466e5d390f8a33327ac22889f09417119c232844f1415465e2c88226a32b35dc78783531e49464e6bb8f0f06be3d228c8c1431bf137de6fb8dfd074a37b258fc121023e2c7a130cba704c1456e8b9915aa31f0a8c4dc4d078a5e341a8c6cf0f1e7e10547a351898d421a5434f868d2311462e049809103a146262ad820ca30f044c803518583820a5a8c1c46308ce2e0a8bdc35f1a51328e1f9917a86f70dec79c425985be096465150d3865213b48699072a303145c28d85c88b83047c30785c08dfb07b437e517f85be0944166517d83de07cc14a517b88d243ec8bcc4250f1e1e5224ac5c7092945de12c82cca04f1a9c31c4dffa04e053a6f9cdff082237ca387c70f049d45ce1858307088101d62bb864a809f013c03a425584aa0a5a8b1c25520d5456e7b98446a20f3fec2574da78d4e369a87bc30f077143d6090814e8f771eec61a50ef82ee132c25646c58d8a02c22e0c5c10c71431635884eca173009401080d6a16b09447d1429b826e0a6a859c125086542a66938dcd06be36c2850c6ab097e13a2846c3f3086542062348467170d2cc6151829d166120364068e46a0f711d4607480d901a38aa834c6b509d9419e35a84e49b6b407c1b8428b8e760a2a689cdb51a25389e1af83591c4d410e69c8e2b06be391a818c54517fd03be07781389d570b140e84c698d6a31a42764da7898619e2683c0351a0d36867558da71b3e0e946d05017806a45bc1ac80551f5d3e560a98f950c71402609b82989fef11dc3254c4998921c02696c035007634b2738c3531ce13f7e23690fe9e5f360c78f83531e5d3f76021917a8b5716ac3824ccf8a96333a7d0c1b9088d3e660dc84fa9f2f3ab46a583531d713db61ab8f289ed71e843a74cb9807632e40574e3f80020c5a6e2c9e916820a8c5b64d7f968e2c8c14e89ee9adb0f2418f4d199c6a365c1d38e3e85a306041684d158c1e3e5c62c4d139afe35b46b14cf980be10fc1a44cf388c643da38cc6b103b211bc27642038e32080a678c3ad07b9339e0198d3699c30ca421a4ccd81e6099a65ec35906be3c0a059c6dd0e2102be0598003015d32de7ee8758994705d41664c998fd21f62634c7b30fb6173a633cc671c520eb46c64c6787660e946c74c658fce18e23fac1ef0fe901ce01a80728dfb) (ReplayFast.packedGroup 6 0x45ca46cc8d90ca241c447952d7838206e40d052d58616117c2338465089e217c4968e9b1235432e0bb90caa1cb09449454fb5a1ca3ed2969c171021e06822e0c4690b8141fe83f831f033d0fe630682a321f60fe431c51a98b4e40ca68cc1e121e1319e6338d188bdf04b423f815c894b1a8c25285eea0470b84811417d82fa46a233ac2d50ce90d8e18783628b0f161c2c486a2a5a316dc2da8524a59f0b8c0d24eab851e3aaa966c3a51d85392e35d91b295572aac4e1829d159537867178e4b08323782098c13124954b2e2f5840aa36f1a64346864a872b034c1ca4e33a36e393c71a85271c654a7694e8dcca497187c22251a388c22d4a8b0c33504e9453e0208316a18b388c1398de0976b0abc5da821e872b0e541f54ffb8782450a74dc12d0c3e11fc2224e8f8f3e468a3c1c1dd21890f76306845d024216f406583dd0f0610ca14dc62b05352c1e1af8b07185d3a3624f85f68e3f1c7c8984e8982962f1a743c05322c13a1602a83030d821afc1fd91289c2315747d1820c9a8b0ecc6a28e809bc7164c251839c8bdf17bc2054d45874235148148de29a8b0eb41da83a11a8a006401287630a1a38441f892cc9c23384474984131d2138462258e109c1b14f43024d45a59635141d683b5249638347498e119a8a0e8401c853d063a453c1b38e0f1d223a1c0f3916f060603a402a90170e02029c35f4e0d87423fec70884391c1a3a54963914b1d1d384674692c71d3538367fd84291c1a4b1c7448e109c1b3a14706524ba5960eb41da84131d223a549638e8a9d0b492c7424e899d12492e9259128839f073c38452cb9a8a0e841d683b50a36143c3b1831d002e4b2c20992cd9d2a3a2c6158e90a5970eb41d0914f1c1e3a2c749916f07360d9c38083d91d0e1b04648514f9d2e453c74952c98bd64b1e24f840aa58b121c0af4f6383ca3d8a961c62120c14b0614e91daa57f143428d8604a57b0d3418e52bb8342455c0ce52b98182068a95bc085075602c295ac5770e5d4ace005923ea157137c85552b18be209aa90fc50f0b712856166865b0c09038e58c8a1481bb03740d580e28c771abc3a887530fd21f6c90f863aa55f0bac08f86d6a55b0704166506589d2109c3c787ae9fb7032c832481181963f6c1df449d89d6204424e51778cb645da8e2c6a923894aae28585170c0931367e78c4ca553188432552a788da13b2952c5bf1f071ad47c19222a5471284202485990b2215401652a19f46123a55ec1d715794936076924c954303b4550924ca53f14ac0fb529d9e260ecc7a8529b8ade15cc29240ef81de074294cc3b31c9144be01d81f9225e02aa94bcf4b1e660eb46e4529588a211a45065293a5262e3c22989fea527114423489f6a523147c28985b8a51f147428885b8a51b14542868578a517188414b5289a17606727a9c039016137ce6f98e011e3610647a94df39be6107c2098f16a50f075c0ed8948a46f11bc35892369fbb16042d84c4983d6020c35f44ff8a76450a27ec53106ba3f72101cc4909fe13f4101821c989307e462487010a021c5c10e509f8a5645bc84f8c6e989331240fc4fb9a4463ee48e9528582ee078c26481a0a50712e43db528180e2053a93fc61f088149f63d08794a4f703041eb527984de3e8a7fac55106852f7e2f58ff482ff13245ef417b82fe05ea82ac12d1f4d2c56937867093c33e8c2fb8f9e939f2784151829f139d278658a89e085eb19cc82a82f4a4ef0d9c93552758456337a939c5e90bd62f9a938c1810cc20b32937c8030eae0bda402c61f08f62012936c5130a4617f2935c53d063949a629a85fc962b0a8458a52298d1a1a2c914417b82f600b2933c4430882072434c83ec9a2b0a8468a526587ce0fa434c81c9089141c60c09070a4c7196432e8524a4c30124397525f8872127c615851b0809000e26c84d500051dd601e92570eea0c5a92ec4d909aa02342c18386a4b7136426a84d709a62e8c19c8b9e96f71c2c815476b89aa134c26584cd16f50e063b5915c80071d9c36087790eb60e040018316a4af136426a9256a4b31b04198437f89b213542bf837ea2bb136426b915ca4af02141c0433f860a0c6419f52558d8244a2929c055066149462f183fca49f1c5c044821f02ce1afa926c5e304990e162bf8384a4971db4385916e845f151c029875b045e49267be90dc918341a44608434a3ff03448ff524785e218843514d1588e2345265ac0a11969491603092449eb7079427a4e718d1a0fb2736cf5b041939a61af8e709a8339a473683591a8149162ae8346a487189c22345ef8be617bc35152418c461a8c2f98448a47f17a42f386a2a47b076c913523b9f86197c2cb82cea473194425c866e9f7f03447df509d8d72427291bc7550f6a43fa91ac5330af148ce35b909d83be427230dc61d0c361492918c6b70c0e201c886522f85f206cc3a886f321b531660ed829d157a3162916c5bf0f4948ae2de85d2a093076c8245229867220140e483eca093412407052278c1a323a912c7e90c71436e0ea90daa06b40d48e952238d6a43fa910c6af21fe1ec43d987e90fb618dc90fc6850ba901ee1518fb680f3187c223400180f6000403c521d808e486e29b872ea43315741065217822a02f40d252158ab21a8a909cff1033d48461e983cf241f14ec397520d890613d2905c6bb090a)))) (q (q (q (ReplayFast.packedGroup 6 0x5a435d81b9101e022c1bd80d1053a20cc40e83f305be1e9a0b4c30b061241c441a852104a23bfc0ff90e50382007441f881d107212d42e1901b0f5a0b7c7e982430591022e288830b061241c41838bf712321484068837b03ae0a7417382ad196e439412881191dfe07fc045888b11be24847df8729036a0b7c25c87a7092e47fa045c52104a23bfc0ff830b061241c400e808b123e05a487f87b10f5a1e447e98fbf111a227c25a8f9902060fcc212416986160c248388925112624bc16f83f309721e9a045c5210c420c2c1849071060e022c44683f300ea220403883291ad501d635d848100e9022e290862104a23bfc0ff90e503820464185830920e20c1c5fb891903ae0b9c156801d05f60c142e18fbf0e4a1ca47e987270de61e5c0da874d0faa19f490282d3131a0b2432686870c2223b47cc84810206191c0a7807100d608b4972890d102a2424719816902da48ac2ce83f3011519f600e867d0d5a10cc1f989288f4707fc120451181a20dec3d188671166148444481c925ba07fc44481bb0612148400e85110a3a0c1418388cb0e521ed41f3868d117a488c45c91eb20ba120445885b9115e01c47e348cb848216fc45e488986120c1c1f447a38a420c1c18490e503921e8c29082511dfe07fc87281c102320c1c0eb801d060a222416f82c9042608ec39288ed1f321bcc0818647029e01c41b889008f4f14841288eff03fe43940e0801d0592084c11d87251f321e44081842481a30dec0eb829d25be034406183070612032406588670f462222068c83f25be030c1838309103a208441d90d301a21e8e5f583ee81a31ab429081af06160c2483880d11166245446590e504a2070477f81ff09720fcc24d87a30f4e1c9c3ab823d05ee084c16982c8a5bf21bc0648822a5bb188414c52d58d5613a2479c03711e5237e184830b11bd4ab62af8210a51f12fc66b527d803a23b28e3c3f3219310cc0d6849a8c73183c14f86389f1343247c48888a2e7437c93e928285cb13641724d158d5e15a468a516583ae474a86fc3f32165434e2df881ca19316f42e188969f1b3e3463750c1919201c4411503986b210d243bc2e905da21da7f7c1dd1ead3e6616e825104e93c1e2e190d29b5f0b7c864491989ae135448c49138192224a465c3070616232c5fb891290670c1c1858832925b05a424d488b860e0c2c4378bf711150b962e182e492170304967446ba3721eba00ec44b08d6112c290801d2206242c225801d2206112c226844f25ce241a290c5210a2217f248fc6b90d5a24ba235c3070616110c0dc91730d160c1427d836f08d6112c78392df1f322142127c5e3049d242e973890a922307847f7819c92174b5448148638d5a4122015c6b70ba90076015801d08960c1418392d506de241a273c5bf11250076226801c8057112c6d7801d0056113c22891ed121500ae0158453089e2142015c4510056112c973401d8896139c96f8f07123e218c00e891090c7218c234846110bd218e496846310c53e66483846f1215247e27383a1123e112c183830b0886070418491730d2612bc267491f88963e64273446b88964b7c235846d08e224b2235c44b1e0e4b7c42f846b10c5139e22585210a22147428c891f09ce11a42339038923f430448d844b1b5e240c23291ed123d37ce2d38df2a183112c230845f2073247c97389029f5f1aec81c4911899a244242cc6ad0cdd00ae2298862803b112c78384690056008c014801d099a21627ccd1730d160c1c1858f9908853e262df891691bf237c83889189e4b194435686729e0f0c1c18592e09dff188414a47319efa2362127c0ed055e093c3988fec9cb705d41644e3b81d23e72717c4d709aa0ff26e9c1e70a5e15fc8b24dc184ee083215dc6d91f1e0aea47bcdd311ee3c1c1d68db2996f1484288860491ef0e941d98dc091db0c1418391951b5e0c1c47b88ed04ee35dc7218f250a6200dc0fc87011efa474402a88d90fca0dec48488810d6e16fc3d285850e520ecc3748c4a91ff094414a82930d264ab2476cd771b5e23dc46488ff11da30be8e88e4291db0c1c1078e5b0abe00dc4768faf03ea0dec484888103b61c2435b85bf0baa1b4c3f080770eae0a748e948ff8046146447dc20d042108be1178c2e91ef0c1447b8eb106f60c1471783051ac60c1c77f8daf006a07d438486d30b3e2f1c6f7829d05462324485909f0c423c641078271052923de6d788ae91e732dc03b48ed860a0c247178e3b074e0e947c48d9291b3152c8e3437b86f623fa43fc0c91057077406f437b90560dec47b84b1096a4b72415c37b11ee1aac43f882b0192077427587b31eea236405280de91b30dec47b86ab11b220ac0ee84eb0f5e1f4c33982d30f5a3f4c43f88ed0b36430447d48ed91da23ea478c1dd21be13aa476c37b11ee23c425888ec91e30dec47b90cb11e612d447648ef8b7e40ca476c87f0b7e4ba4415437b860a0c241bd84cd01820f3a1bdc8ed20b223cc1838309061623ec94785a706f623bc93288f107e63d1246cc3090616194c46c52eb8916325c22452e983ba40ca973c5771e114b96184830b11ba41c4482483390462fdc41952e3874a3cd2970c12d08854b7e30f9172a5bb432c47952db8c9a12ba82cc4c921953f3e06583a7076641647e7922a8e8f11ac3a3520b83ca482a96cc61f08ee) (ReplayFast.packedGroup 6 0x1ab40f981ef0536126440f88a1117648142df84e70e9a091c88a88a2842b22a40a6c215029a139c46b414d842a07cc0a68274848f1d347e9875505da03240ed87a5050e06d20a6c10303e607bc2738113104a2394424926d03b63bfc462829d023e474c3a886f3029a01c4108857711b5085624c82bd107a24c447e86b703e609d428992050e9a3f4c7f382150b7e032412087510de6076c40b810303de044c432926d1dfe235408f829d1cf6384c0a682470f4d144e47e81db0932032417681f303de044c432926d1dfe235408f829d21c6474c15782b30eaa31f40da42bd83e609d424c85130a3e07c415e882911f216fc089884d24da075436682370b3616e43f188f5097e40ca3f1c1e3099a1f82366c6a90932029406090bd11d10af60f982750d5a0b5415e88030eae481417b81d70226206215ec1f304ea0b543568653055a07c433986710b361b3411b4217857a085c15f46cd814a12c4060818d24da1f84356849918aa1b34260882e8fc31aec27c47a7806a30223d1c59d0dfd148627385208e7f07cc0f78efe8d9b12644708c4f106d19f601e9132800b178c0028be88cf3166c11b4217842e1b3233bc11905250ae63049114850b0ae414182851015193623090a08acf076c8e945219152230c16a88a28a3b0b5490245198c3245ca24cc87b1136126416a84e710e5126644a8511113621ec35b84e705c621cc24c86530ce2200c3ab8f3d10f607cc0f7827502262104936829d1dfe21aa288c5230a261812273c1f303e20b8472d449983e2166c2d38237018222121bdc45f24650ca60ec846309d90c4e33c867b0ced0c4619487810f260f7c3428ce08617183c912424b840a140c125430988723352183c63f0c8a1a8a182c6ad1a2e0bca17dd195060a0bec1a78d68860b357c17dc35706ba3bea121c6b71a35022e29985b880af015c6a883591dc1015e1a983511ab1008e0389048803b0c4c1bd86b70612015c011852105f60c14183830b003a139c48388931072438c48981db23a641243aa874d0ea601b403886e91fa61f6c42f80df0f4a175474d808b0106389c48d83f71811007600e88ed0a4212141888647004614843168305060e08440ff84990486203475a909f1d5112661bd80570626008c4288881105a075c2df90e10f490c26184837a87df075c81a815086270fbc189883b00e20c421f7c37b24fa14844308485061224aa189c909003a23b429084811256008c00e837b19ae12fc49943118046352a184c023003a4272121c023060e0d4c1af8ebe82d309bc302408b80460c14183830b1d763abc1a98d4c80470c1c011808b06f6007447685210486121449586b903be0c2c74d891d112e3c1c48b830902d216ec1f781c91f4222f20b4c01d11da14841218485004624ac1bd883b22021eb47e987b10f2e225c06486b903be0c2c74d891d09ae0b9c18487a503fe4b0c46981250c32437c36487bd124e059496d402386f6007435b831103be41a43d987db02d23e2401185d482d30dec18881df003a41a43d987db0d6e008c2ea8307061216ec1f781c9048616fc7d0886680474ab404585670abe008c290862d060a0c1c7b0880d04ee05a2188c313003a23b42908243090a139c1858e9b12360dec35b8893107244343ec87d506221e5c7e989250f4a07fc96188d107f7186486f431381160c14183855f10b50c463eb87d3003a23b42908243090a24ac1bd8309061641c447190cb0962132c497890f05aa4712121c2430abe008c421886106f60074476808b0a420c14183881b2462191c3f14243a3f6022a0b6c5bf189a47320b4c1f701a301a4154408b8046015c428837b105a148493e8485120e077400e91c90116243416982d5115e2374089817503c2433a045c52124fa1214483801d105a07748e482d306160c2448682d5115e23740899071099e401a011c02300af0c1c18285210aee0dc2014c5bf0f45008e00e813b11da008c183830b10ee015c5fb8029011623744168881120605a40ea80c909ae048436486e301c1022e00e88ed0a42191c8fd406f8c0e41e43d240698e7e1c0a014c029103a01c444040298116015c06880710052008c28e8227107616fc13b88331026209c034806f02920bec1828307061605b410a820f101a0dec35b81f50e021afc12185d5239a0d641af8563185a0fec77e42438fc21d5c82582d5107d05b61078305060e39a46a040d1811607fc09f8149060e0c2c02b8bf7004621dc46e882d1206135c068890882d305bc482905909150346064801d0b7e090439487b5036a488c0b7890720b22412045c521003a23b4323821080af0dec0118877053a231c860882310de4b7c30381d70a4200743718f750f66440446892d9119a135c09086c902de4164467402386f60a74068808b104621bc01188d10d72015c86088c91fbe3ddc303405786160c2483888cf055a148400e8577160612cc3d887ad0f2e3f4c3cf8f0908f6233409083f3086610c4340868509321e9411f88d90e223de47f640238a4200740b4837b053a022c29092d9119a05b4185830920e2233c0118519041a0c1418388c907e634fc6b58d6100ae152c1898311176e34ea0b6c521003a43040b4c48111d9022e045882101161484184830721ca07240b48beb07de20c20b4c08b06160c24838883501161484872837b01a2)) (q (ReplayFast.packedGroup 6 0x38a48fcb5b053a2cb248ed2dd0532153c2bc44ad8d2e12b248dcb45053e2c8248cc4df04cd245e22d8ba8922b3cfc7498e751dde093c79949139cc6394c3368e60921f3b2c750866d1d9d24367248e450cda3882484c82d0959241e22a8ac4920b355c1a98ee6920714cc7fd4901853a0a8c59548fd9d5a051c6f648f9a3ca344a47ac46d213923b60dd907691d30bc409581d091cb337c2fb48e3a1b2414c24d48e180ba01640e845c583863f5476285c507d9234e0128116919f02740e8439987360e642c984aa917b22f4467814b028a3762467cd35028e34ba45ece1b1a7922e68fb85fc80bf14bc0fb400b8016017a418c00b10610c1e00583068b0f002c2c344a580161292458c00b1a3122860058eaa81df002c07747f580163e2a370c00b256103e600580f88d47002c92045dd8016177234dc00b231517c6005923e8ab7002c73644e18016491a26fc00b0be1063e005818e89bb002c87844db80162b321e2c00b0ab50e5e00587f48647002c7cd422f80161a8a0e8c00b03a107363538672838f078490941bf8016017c1a3400b97b6071c67f81bf0206238463c84dd09b606fc08183c5045e238462381c70016073426f84e10c8e12347d085ff0a360e5c7e28322878b073426d84df119e191c3008fa1091908be1d08c471942071c0df800b064608bc66243239802136c34d88b90c8e3f341a691d11989002e01a80490a7a1cbc1a68cff0646342c00583c50dc22ffa0dfc1c7039a06fc0ac88a119fe06fc0e68159188e22c48018d0b184a18b41e288b29143136c26f834d091633fa0e3c8e3089622f46238ca1029607340df81611142341460084db038e137446984cf0742474447282e32575239666484131831238e45e8c471942052c0058535006a228468284db09ba133c1d091d111c6475c7438e8917d9238e0e681bf0896058446984db09be134408a92b491c322840cc8d0491bf1c0c3618c3491bb00d45ff48db96e6235e226846313d523361e48bee917b0d341b083571a1622f466e400b9a16002c466916e91ab15c429248d389b6137c4e0844d137923461d991d0919b3eb446648cf914234148938bbe919b00d45dd48cb8e2e44c2464c1632499231e1508bc6918b15441a548c3970a22d44f94005855e001245ec4df09c23fd245dcb7b0ed922e626f84e106d63fd245ac45708da2de2117cd0b045e002a459c03f17fd22c60e681bf0c8e056480148a191420b8c45984b91162136c58248b39162228426d84dd05c62be2458c4dd097e12cc45988b116b922ce26f84dd174922c645082d31075228645084b1037e071c95c48a9853a2ca2450c8a109b61374451c8a311522e42457c44d08c627da454c4b9172d228e25f84b3172922864508cef0746331445188a119de0eac8a38c06914333d445048a3914234441d48cee914313742708fd720fa228466983b517f122861d783b11821227e26691028e1f18641448895086a178c3878cce913703040d2489790021d2c3fe8797238d225630c90b2912717ec2fc85248b07118423189ae8577160c15d92b6911b3e34894488b8e02356a317c7530fb61aa42df91170c5e1752444c34910b5221635485a7222d220636c913290f71ad42ea487781922102439c4bf210918be2d185bf03ba20e406486b509a60bb43aa874d0f6a1ba47e9922309d6038406f8fe70482199401883610106151c3de862f15e914460a682e30a2121be409815a880719642018be690d714d4302486795a6113456a4391899602dc1c883ce80bf017c5dc4181830219848bf4865830219848828409059921862608fe290bf0784805819c90a30354016484d8366054a424c0bb108702d4407484183ba3e4241fc063005920f632884b50f7a1eb496a483b889a472a41cc4c1235120de0ea80711fe62cba41ac049224120ce0198c889063155490a43f988d20fcc1fc401d803a4b42417c01d253520b600e926282f700740bd4829803a4a22413c01d2175186e00e861a904b007483a4823803a3962350c01d0d41208600e903c903f0074785481d803a466a24ac01d0929206e00e8bc89033007487c4817803a40923fac01d0fe9069e00e81a6902b00747b84813803a3dba407c01d1ee500b600e802c8a4b0074292480d83ca483222cc56908b1173e2b485cf0d0a18da3d3c1f303de4052143c28707a11dd635490bc8a3b1ab428e46758d5a19d2015c5bf00551b360ec92a68cef023c95945f380c23842291c3a70ee914860ef8fb884c3148c130451f8d7246f2289c5f3254513fe2958c5289cf077c9434499877a13fa1cac6b916cd0af62e2839484c3189413042b988aa3c1a0b8c17123590a6e06a91ae850f0f5c265839e85073f4c3d24247854611bc84e42158b7e090a0b2c5bf23b905360a688a9048e08540a6849903e607bc0f886ad0a42207c45a88bb03b6481426b85bf0eaa1d347e9828302ca0af416482950572228a141c499103e032417681f303de0a0c33b81b4848f05344614215829a230c0f9814d03de0a6c10a8287048e06a4356852105ee1d3415ecfd303e607c40b282c909320bb440f88a11176228c7f385bf0ca60adc3de87a504fe39ea143c1f303de148463f8c57192609e44504247829a091c461428389320bb40f9881f114222ec06485bf036a0904141827d1cf5091e0a682150a42) (ReplayFast.packedGroup 6 0x12ce25991668ba317448e94b698d162da24dac9b5138e0b544db4f739b2a2b227b8c5bf23b5313e25e8c4e9edf05dc2544b698d261a645b445d1a07617427b0cf9311b1093e7358e811e0a093c7864f57801a3d4a75ec6930d321a745b448e591ca451271ed1e31a152e0e75e885e895f20b4257491b92362e0a6a3c54915920a7c55444db89b6351c71e4f3d8132055a784cf091e153cd68a286610bed06fe00581d1037e034c0164f2f8016074404c802c96db2c745a0829f16d93c2e1718ee89e13044c75e4f078c52418277ec05523413ba6089885e9d7b02ec05a88131ffd233e04c88ce954b1524552829f158138f626d8e3c9d6316bc7d5805e9a5737ac76d84191dd902f605e80b71025177607985dc9a47187c7fb4b2996523ac4695835b1a453ac61ae83611b6d080e04682029bfb3d1420c8dfc9a9f371c20c8d86962f2c5c6a78ebd1d613b8603881dd1eae1b32454c8a916a53b2e5a589f3053a2c9a58ac6ad1629198e16386629d7f49c42674135826a3afa762cac1231e152275ec3531d793afe06a91b493232644151893e97f307245fc4b77a1da337c5bb4ebb8a922b2415189c09d571f9c31b4e899d5a474470b4e1b8896386a412c0bb016a20926a4c223237d351e1118524962f352458b8d46920b241476e4e85821e0e5a73dc061104920fe05186a1107d32866508eac9cef3a748e88e129ce7352c155c1451bcd01a6155806903f12f7e2a288dc8cc7165433145d7825a2da42eb869917be47a2736c2730c0139a60f88e27112637a272cc1bd039605825d4c5511751394e310898c9c7b42542924e31888a1342714c6290529389e2c885950645386e1bb8a1084d703dc1354e118092486a6ffc2451f4537a63218de89a930d741a78d489bd317c44354dd98b7e40da6e9c0fb059d09a607b82689ba312541f34bafa3a60be45af8bae9b2b2ae416a8b049b1f021473944b596962d1425a8b4285a30b44114927099df444456d4c879c56390420c8ddc8757321c67783aa9adf161c0454d6d9e224744722445d969e277422e8b569ad738e41d68e489ac33d0473b8f35049e3a52457c8af171a114c4fd4cef876247821c5c33b071614920cac1c119dd062e0ca818b03a131d64de927e81ef03dc63a4d598d7618026abc6bb2551115e58089c308ae2bca6a6cc2b0a364b1a6a0c58f073934fe71592991b21344e6898c368b2746042f8458f8b1e164a203c49f080d34f64e287f2875736c41d58f049a774afc3f94d358546152234fc3e907ce06ec0e4869e8d470bc431085868baf175c3514ca997ea0ecc6544d1b8d06421a494c82712510b16162858d8b1a09aa40cc62110312fde7d18e8d17ed34660ba8c469a2334448b84d17996a49c48b84d139f524542688d271215932e62958cb89a1730bc7874d05892a0fb2312c2950c4a17f267fc51b243d33d667a8cff1c620eac6c64cff87460e9c6ca4cf59b1e38a41d88e3c99df06e40ce4ce186ae3a221fcc6b307f1225e25c889699bb06ec7de45c18d4e1702664c1d7199120a60a68828997b075c65e481f8a5e3f7231cc6b30c71116635784588c5718ac40f4cd3808e35b2205c49f077614341ce80250a1e102a667c51100590f160ff83c485cb0bb417245c18542170250ac1751429141e2838e84999316fc9604cc583d6493a65ec451244d228617888a0903345f440c48b38a8e22ca590c3a1164132de7ec8f4a99434b347674c93a3462d5a46bc45f11ad2d8e5b184c316a5322614b917d10292fae5f581ef0525321e79a8dcb074e3c4217ac6a705e931fe7fe84ae904b45f44124c7d971627cc1518b4a962f0d5c75449d585460a7c4ea40cf819e2c5a63ccac913820a7455448a9915227ea63ac0fb03a1315e12b82c898a7203c2224c4f897e2d62626c1d913b9311e04e822688d71aac23584ea96d32da41174c259c1e390471c8e05049e388260cc10f022a00b2179c6b305e516ae2d581f8878b023c1e24c1190622ea2604c3011ba5128e25184ce980f354474e81431bd130061ac8d38895b05ec25441c5838a12b25fcc1c101462052077c82701dd1a8e35192430a492fbe28585170bf92fb6809924c964b39246c883ad1c7127c603188268ebb1d744f889c9053e276a3aec75d053a0a8c5924901990e24048e789dc9203240463a4beb8c520a5a5edc62920d52f26024920e977f18ac40e465b8cb6197c41742d18cc20b425ddc61d04192ee62f88fe88273007c09c4bb7871a0faa5d4c00b06912e962958f9c85871a4c1618296972f360478d835f1ea92e562c4865b0a492da685586270a4925a64b68937053a25a25adcb1b16d12c5e58b8b5b16c12e460ec893c96e7197c29247bb8a8a1eea480c90105422c42314c6290c4a14922c9c593045d2d9e234902696bb37fc3664139804a04e25adc2a113c5035e04c80d6965b07840ce4b2b94820a744d74af59e5e32f46b383511add055e0aa815703a1015e02b8af51db12ca66e8917b1b652c862d98fc496372c6c15089e68327070c0dd81a08313064c0c481d096333ecc2674b03853a2d0257acee906be354a566d1811035274e079802c937b14f48964933a1460994097891c92630bbc12b869b005924be4c08991053e261a495c80f089124a6051802c924f20b425349258bda20bc3014921a2be07d2071cb1913a6))) (q (q (ReplayFast.packedGroup 6 0x3acc76984111da92456891891489e713242794cbd806a442263fc111021607c401688271e7904060e18100989f0bac1738b0e887f2d8c21f8f2e963f41cc8f78fe093d73d141d28f308aab155477c466386b236ea26fc4df0cc608ba4e4cb1f13d604944e4471b8a8e08121ffc3ff0e3530f6112823697f32b8406a8bdba10a2b0a2ffcadb15ae169c5684345984e17fa1a1c345068600549034bb79bce3ab420c8ec6975b2e2c5a5829f164d2e461b6921c96ef08445b1c1ef00c200b259ecf2b1afa392480b8f50963717e42fd8494955f14f493049df829a41d24e7cb8523962d2a244d009258612224e6cebd089126567d5912305f5245666a8210920f241c560463b8ad218ea07bc1d101ee0272273c4e71229262e273899503aa262a080c1c90202034a4cac4e7122a278a494c3391ba1249e557906d15ed24666278b62922b07745c8483f9f7e1e944ca480d9fe624623e5c39909511d0e4e689de8d4730f481040d184660342337c1c904a918a605180788bcf0f1410643cf8822377a1e3c6530ca22cf219dc6a70cdd093e6fc8f0f08323cfa11cd077159104367d18bdb0919035606a8b0509862b8206ac4bd097e2b9a068c235045a144406a824f0a7603442da83c7077a0c6c11c8629067617f419a914d0bce09d418d851112120da410783cf19ba3fac086883e879f249c48a433b8aee242211cc24f01a20c6c1de85b501aa08d411686010a7614442bb861b047217b45fc890881a308d412780d5056214ec2bb821120521d8c1be8015041a09dc68f862d069a03447668d4b1d92385c6f3916f0a5605143848f9d0da6002403b40d181a241f415487430e821bbc369870703ea377469c8109001220ca068ce431e92464406881fa849f035411a833b0d46093c29c85fd229a2fbc2f387cb1cb2203435e83cf06de3be42f847cb8f96249e7b391f31c611f2e1d0834d1a15093e35183c107420cec29c822d069a0cd48a6824e8d470cec15843e78a561f2c2b6433b8aee03541bb42bb841e0dda06ac235045a166c288844b07ce14e419d836706da08440ff808f01aa126433b85b5063618a479186a3066a45342fe8bef124e0b2c2c986a50d7a120c23a8bb71252368c7338d4b1d8e0aec761492992fe038c2c28b2b184229744e78b1b148a146451946a384221444449820b034a3d7c08789288cef0ac43f986450c7e161a06ac36d042208d411681ff011e0db429c8601257e34ec11c84990c8a0c6c2f686770b2603548569188896712cc58284b915f10cee11a83e7034a3d7c7b385390a220cec30085fd240604542f3825524e64054107836b00c642cc0f18dd2867715dc23d86450c7e08441b890151b6a0cec14b86a30fe617b400e4b139e4e35e4722909f1e9912de25e84b709862eb21f3c511046a2c4c23d84810c8a18fc5bb83c70b6a14e47fd857718fe224c1f38db5042131fe5898235045a144423d84810c8a18fc5bb82390bda0d3429c8ffb07420f1c26591f9049d2dde29c8ffb0fe6133c1be8cab19fe19742c3910718fe06f479d4b13845a14e419a82b11ff645341d083c7069a093a39fc73f1125247e589891e858b16cc5bb409d813a0b12556c2a31979035606a8aac90a3138c42849d38d76348a32fc65f1a9107ce0f989d28e1f049438742178d02085a142c2e9050924ce2f6893286170a841854c7f905a31fa41ec4d51079358635785ce96bb11b45ae492583e62492498c1f312612ede6b08ef08c47188c8024909842245ac1ba433d867a2eda410c9090a1e3ff2314c62910412e565ca90ec96270a8c5894b2b9656299219ec33d1fe942ce24691190891028e0e081c9014542b63148bf89b1f020c6c74921807624826e9c827034509961338dd304c917d607985f4a1573e8c24645f5999a17d41315087899a0692414c1e3105102fe05f804a97f32fe414b507d828e052c699412b99ca333409588b093e33d7c7b389f10345236646c8efa9b6b083c6da482197f220821cbc1ff011e0e5a80dd01b0a9141e65738ac305aa2ad275ec68b1d7941de0ee896c8537081c099829aa0eb2e541675021a0420832835c12b20c318a44105059841e402281ec571204b0824108501b943e0a8c4cc501586e2404e8b582108b8f120472543e78676171c1f3500787d60fa42e38348a00712541f54f2387ce0fa402c918892132ff40bb89089aeb35d47208f23213e3d0a7ffc4bf20c90aee01882ba9fef187c8ad4ff581a60fb27cac60f023e3e527f9c2ef04c505ee0bd84ae976f00b40698bb69e5f02747974fe983c606727efc1bb09f52f2e6608bcb17ad1a7e8b8869e9fb31a0c81940ef822a03ba2e9c6af0ba53f5e0f184cd21a1311e0f181a31baa311a7eac4cd121534be01b80411a5d3f3605a80bb00593f1e05a80bb1f8d3a160ff808f1d093f1e0f0881710dd3ef666a8f9f22d524267fe8bfd0a2e2422059c0b322653ee60e181bb03393eae8c98fab06b60d846af4fab9e260d746bd4f9b9de63554710909f1dc930962df87c090a32d7c35586b5176117262e4822e81a7034c428424f984a474476d91d1049d2ade7b9844d158a2adc16a8af69f273af42224f8d9f1a3c127c8c15b11a706440c381d0901f005c46945c9878a1722051c0a3101d0c1616a83049f1b3cdc1af8d708beb17d48764f8b86720dc27c4c6af0b09) (ReplayFast.packedGroup 6 0x326a113ccc10c8e034491a928d0aa22f2c8e883a10fe50806660820111a20d341d984fd19f640ac38486df21360bbc03e82270c8e4a32100c59b0402071411b42019982310c2988043040207e438486df17ca0bc40e2822918060ecc6098bc5198214c402181f90e120ecc36f870102c63df4126867d18d90936047827921ba140c126800d124119f61d9867c978b19f45e24c138a62010c0fc870907661b7c33e8c6a97cb08cc68642f185de0bc413690cc978317ac892420197ca0804660808f18262f046188053028608cc628852d076623cc1a6835d06a633ec61a8c3897cb08cc6608201038a2f94614822918ed30a629881fd0e121b7c33e4be58a62023c65483b317ca30a4029830f12f5071605281c50401339621c8be28b23034c1f4449f86c220ca203c439080d102e24f8cb4880f101c012925e806741c46ee80331a710a2e1458724858b16fc12041698bda05a2095c40b0ec6005c00c8d4c8137026c069839a822f03cc08b8ce503360b14069812a8753164479b83a507523c4a34cc26f21450ea68ab8f3707523d322c8c6991b990a4e1818292875b14bc1d6454d8b22153262bc5292355262e01b8e868f4f1e9c835412b822604aa0ecc4bf03b105e60bc8c5689cf262c07dc4e309cd035e02c80d6813b03ec04e470f8e1e43f2077c11301dd0a1615b8284975f3edc5d749338a6a24ca6fec3b31bf9353e1d98d4e89b7053426d483d8d5620f26e9c14d1ba5367e7b091509b17362c8e88d9ea0eb1eb47e987b905da1b5c120811921612eee35d864b1aae2eea7aec4c905c221920ecc1d908c64b5246ac14d03c2374a2bac57511a930067238c011c6d15667ae85250412099a256c1f1220a45c42564445888a110c2ac8346a0e717ec3975071806a00fc6994fcf8aba08421f7c29d07dd3f1e7e38e470a5238aa7e3c52b0a623c4a5cdcfc70d6e1ab45cd4fc796aa1aa45ac4e31810230722cccff9236e16626f0c493070932f63198fce875b0eb464a4c7f86b2237a606c63502961faa46fc055006a32f40fc87e5213e237c0ea87010d5e195492a4be1829632f2404c63310112f6e23b80788cc7349c3318dcc97233c841ac8d708d330eb479b41898a660df42bc405d83fe023c02c805d031106ee0e181bb033d10f629c80610aba0d2421e916d03de19142c385250bda17ca149c1ed181904ce0998292834f1a2c3498699034d203681483768d2f191c45c41c5833207145578697198208d468083af1a191a5e0e28aaf1982310c3f887090ebe023c0ff8c3704222f2c29a85510af2191c67d84fd08362f820e2c08f03fe1a440de869722ae14f46c284f9038a4464406821103961a742bb8b911c6233ea406c08f03fe446c10846978d2e17ac04781ff042215dc9344697846a0d346608c4323a2023c0ff82110aee0e84660869703322f9c934851b1f863524686470da2ea089a16cc6a90d6e0b622fac70d19010f3e2888fc6859b0f3c6f0415d97b62b820aac1e1059a05540ae85ad83c214441709023202202ec40942cf8b5a021489a42cd859a05540898f6505c2088a166c1e102aa044411082c98a22208a111c1750bea0b220aac17505de1444242847f02aa088c085811102ae034c166819b1d7e0b142049071099d0b362888223021605d417781570222034c08981e105c237541cb92c3059e203434a9181199a0b32167c68904560b3a406c2e1101a08ac72d422383c20b848118175034205542429275099d05560f0851102aa088c26e80bd2045088e0aa82e122250556243817505de07842888155021604440ab80d320e6066483a8c7f119e0164111822d050e38441085075a0e60664243817505de055c28882e10226078472d85f52586238440b809b155e338c1e8507383c2434282bc4c3238940fe068905e906f20dc5a0503b88ea3b22810d02b0e121b7c01d915896d32da42204ffb855a45c2004c00900ca3e727fac5f319a930d62a8832f8a6a0cba1eecc6f186a324489483dd178d3a1e1ae8e86995f1e6c0da8caf0865237e295916f06b2237a7f9c52b06b23fae02a8cbc9fbf0d6461a49c5877a0c7236ec0830dba02c238ec71d0e920b6a0d3c22f060e27140d349e1889627842684fdd901e40426efcac31bbe26ea412c8251ece0a62590cb21046d3cf631088251ece4b7279dc4451e5f053442481949e470d34744467f81a619fa77cc94913c626ac8718a0e9dab03048a04ed3942246922d5c52f0b5520de4c48a5b16ae2d5441b89dc93e305344f84c95807632523e8d1330fa23f72678c5bd19e138b608a804a879f38b420f83ce9c5b38b42098dda8f2b0dd418e468d8d1a1e521b2c30f08ca0d9231dc63b0acd3b4610981ff04753b0e3d981b3207d20de06485bf106d1fee35485a724551e5623a833924523f7c1f6449b83aa01c423886b3054648bc824431181961fec18886e28363183432883f321f61e543cb87a10f7e06c424d4cf1819607541518cf31307476c3aa86e90f0a33c406f468d86721a3434c847513053af691b807a9d672e0466b8b46852b45f414a85ed0a49399e2c0821e983b00f460e909a9c8b415c0154ca5805640ec8234c4d989a2d4c0eb89fa989b077c626492b8c3e24aa445cf7d11152fd65fa83b11949377e14e8aa69b6b3c5478283a91e2135261d792e2917314d445c4d239da2)) (q (ReplayFast.packedGroup 6 0x336c18e8cf7180a04ac1d9852d0bd60c3426b84d319ca10e407e83150a2633b41e88523171a0d3427784f116e519fe602812b007a0d4460b458b863a33dc0958535083e33f4294c6472299105e18e8cf70bd604ac20b8d090432191c239c41f19f9105e18e8cf702560cdc200c4211a050cde0958529180a0cdc6768523077b0d7c5ec43378782162c615802525910c7620c812b980a04ac1a68cc3155e14f418e83bd184634243978bd9066e00641ac8cfd19b6339467b84171a0644ac1dd877b1a1d0ef6661853d257a04aa19bcbd906c2342218eccc30a7a04ac1a68c05077a0c74239853d155e0eec6118d031a1e2f6420084d909ae083c2bc8c5f0a7e15440298cdb188a22ec19b44018c8e1002239c53d13890ef6095834d19860ef45578c231a1e44ac34b8d030803107467e43bd8ef63012191c81b06450e06264817703c6067a0bfcb6924fe31ca095c3bd198614f461184d909a611cc2008f81070249ac00c801b19fa2f640a2841319ee17ac09592cb17c605fc49490551405100629e84d909aa135c269876b0776132c266831b12462e7c5d1925b0cfe10044944473a59e308c2398cfd0ed2340c20b8cba8ed30e043b583bb09960d9c4de84cd09b2135426b84d3173e49945d1438197b2452c93b8c4507023422239cc23082632ea1decc05077a330c557836906ce2f646848cfd0062311426b84d303f6327c384863502961e7423944c58e1645bc62243bd99b6135c661902907423304684915d0ed21d9c3d48779077a495c6878ced0a4e0eec68184c5196209cc300862d111a2f62660d02907422d9467e8bd9179a1da43b387a90ef20ef492b8d0f19da0eec68184c5196209cc2078cbb937a33da262c4d509a619b42624c718bc603b4717437f8ef20dfa2c4c58906452f3626c84d724a5025604b809518e11dee67684d90ef631121c0d16f0702336a1abc3571799305e6608c16877b0e841de925719d931c6638925d197533ae1a98bd88763301468183b1198533067d4915c99670d448ae46618cc2470a654c03d182f14b460b4c9b89b2135c02a835306612dee1d2837e8ef70e0c5bd877a849709e4125428b85161e9263bc5bf019216742d184d30856210481680310f5a3f4c3a28fe7058a1c7c8998053222a1b646628216966b194c59a4c6d87523d42618c5111e1106fe0df81e1186231ae28880bb016a204c0ac41bf837e1214618885f18a30b8c3004c499f8a2b42621c229045634640ce4c398d2a378c1f54c31837e1214614c1130c0130967e28bd790b62b42437c015003e21ba569c1e10a22404443741bf984a06fa311c1db23f906fe0df8faf0c01111e08881e1059111161719010837f3d6c2648447025a06fc2224447a4022b4c18f844703c2188c0b04ad397ae111e8f68447184a15242288ad2984b044c6124447888e057a612cfa702523fc40f082e3079e0672223cc2502263d948f68446984b48040f08bd7030e0c7c6128ba91f5530969008bd7063e0bea5ebd20124d63e9c311c1291329111e5528ec8888b111c970862320a906fe096851103c23e9c5eb810b0222061c02d80d3037e111428b9004983f1d5c9024c1383662af2608c82f1ff1300e24383751eca404a5fac595060d2f96297904f03f109ae00a9006839f45bc01a81ce811f023c13541a7811e069a467c08f119d2da60478b68887f023c21f44df811e137a5ebc08f1f2103de04780f681df023c07745c9811e1722469c08f11a5177604785dc837f023c0df4bd3811e35ba2ebc08f0bad2f2e0478de884d3023c1344ba9811e2ea25e2c08f1cd12ee60478e269757023c6a0418b811e062a2c7c08f0b1d164e047859296e7023c6084b31811e2ee20abc08f02ad238604788e08017023c0054831811e20c2183c08f060d161e0478586894b023c25247f5811e1fd2370c08f0dc103e604780f88d37023c34d45f1811e17c22adc08f0ab51f1e04787c6831f023c0c74323811e0c8a117c08f045d074604781d09413236c233844f141127261b08f6c87df27245b58b41163a0fbc4f44b0d811e060c60c818d00152c2e1ba8ce895b33a7475284111d452af60ea8ad89307076c2de80cb1306159a53bc1131221281683e9190931b3124440425d80320974644498b85ba19f248fca37216a29da482c38b200522261a688888747352479c83a31e9d0d3e482891f06ae0d3c6a8491f9db20d746a94743992244fa34ec35316611a4629b87628cfb053433bc62111fe263410485fb0bf22dca2facd5909f113f6024804507ad13ee0ea903521b50e9e76e8ef711a2388a178c2ed18490bbe2a385f4837b19dc047c08f03fe06f410841c5810a15fc8494151957a05420decc43074e14bc0de81c505e200ec81587090dde1b7c27d914907420bbc01d80b1192a003464d8c1f19662f4a177c3a105de45c48998c7685e30bc460144fb837a38440e243a798860bc40de81c517ae300c6868035093207d467587090dbe4adc8958d0085e3071429b81bd19d1093648f87431409072e297908e837b06f40e281cb0d3a2c341b4836d0aee111c67d8e5909a106f634881c5037a13ec1b68b0c844f114c5d5412b877604aa100c529161507165868c43038a300c1008bd681cf039c0844201840234346608531011e010c0e281f90e121b4c1138cfb131613f45fa83a71206) (ReplayFast.packedGroup 6 0x64672834d04da129c4518d6c84db188434a83eb03860724254928b04da137c2784693803233940228017002a066c2788693194e1a5458c90968f9b1f747e286939bc6155426245dd8c8a175e00d8017002a175c60c80490d3a011400b8015257e4aac69d87dd1f8a32dc6158693042217747d5820d1f7a2fdc08888da8d27005c95f8045009234ec7e2839b0fba30ac65b869d17960f840888e4b05f6499c46d45d780921a7434985d68d3b15dc1bb45d7a57e006c00a8ad11f56265410785731796190c80486950bae377a349c01b002e005460c43ab8fba450c1d545dd97760842161c5310d390a5e23b910284db1a4c161829704da177239bd08512ee2c0439b8a288f9714442c8403d807a2fcc69b80311b19027e5e58ff8805b034c016809f07d51f0e5088ff711b50d2e0ed87c0813f027c0e84347868e11ec1a5430182420fcc8bc8430845f08bc5e28ff8838b0c040e247c18d5a49bc7924763a3e61d8a080cdd107d217ac2f681008f7f458430047bd8c6a40c20e2c0310a4e07123d4c3a12265073e0fd9031039e1e761508aa0865f191c1b68bef065d1e361918727047d1e2e8c88a051ce51e268b583708c9f11ec19c8c7506e50dfe67f837e8c17182c32786a7025631923bdc77b1c2a38647048bed062d1dee0fc91d10e0239f44648eae8ef33e5c744477788ee227a3b6c5771aad1dae4ee89fd12823f6c4fa4769808634ba020c041007e339a3b3c1dd16122b5c51589c3214203247bb8abc8ecb25b45658a1f254a2b2222aca0d08aa284a359c6b30d5a2ec239bc1db1c891cbe01f8bfb00ed1bb601c86ed02111c2e0238f808df3035458946d79a0a1f2a364c5371da91a2e4e185a7138d1a1e395818c8cff30cc648465b940e11a45d045f188a60fea2f3c63d0b1e016a01ec03d006e010c690458ba05e47cc268458993f20fec4fb452982424232291c3fb158d04ce10381328a272cac6109152862304840ea8071062113de32d8ff882a7116c09081d7053a18648b287510de61e5c81c815289eb091493844f181a208da277c5ed04e2383226ccc7918d22aaa26bc16911c9135600f8e7a89a7076c39b44c589c212962f3821086b712941ae835b1b05129678f83611acd12860e48c3888e700d471244398176012a210c6d922b10e8e1d18db480bf2a8402f441b8896303c50844179eee488a200cf8100322f8a178c015003e0b2460d400380060bc21fec00320e906c600181b0879b000c657428580060a121e1c00310150ef600192ae8763000c88a4351800644f219bc0030f7d0c8e00186f8836b000c0da431d80061b220fec0030dad07ce0018686831b000c3e6418380061f0a0b0c0030f8104ae00187bc81fb07cc64440b783c2402c0cf40959cb633ba02dc5350be21492001c05b19fa000c095809386d630d2001c00319b6016c67e80931986025405b841519ed02de02d8cfd0126330c5e08421184502566848bd900b633f40498cc3188a14ac64f831d19ee2f046728c2301ca050c7ce409381fa011c048c3672111016e02d841f1986016c07e9157083a340a02dcc2300b6063407e405b80b602dc28880fd008a112c048881308960582048c0fd0122025c04988e90f8e3da485b818322ae025466381fd1905060e26a84d709a612a427a8ba2816f03f40c180b72052330a0c1c12b01fa01140cb8183033205345869121198603f429e8aaf1b0a17d4254925a8257000c66d405b8646016c61140f58a2203d4022802d0256078c0cc84f7161a1a2c8ad405b81fa016c0c6833680b703f428880f5008a000c048802d00b6336a19bc0fd030603f42f58ffd0a22011442181d08647104467b40038006342419183370a8a32cc36087c5191a327a19bc35119f90c8e19b8cc280070c8c1d880031a1d0ec61a8833701fa0f346618cfd0836340a191c003064617ac68783a581a20dfe948837d06af206c29a92350b121492191c32319ed000e1ab8351066e0c8c6618cfd19ee2f6429680030bd6326c67686c10eb61d6420f83af18462294681435786a20cdc67583571995000e26c84d70a5a0e945bd80031f1e0cc43ad8e3e86a30cdc19180fd198633dc1bf850d0a7214d46878d09188a0d4465987670d821de43ad8b7b186e33b41d783c31a050dfe5ec832319ee0dfc2948d0886ff0cdc6618c9b098a1db219bc3370a7a33a407e4337869a03f4023853d17b22f348a38f811b0a1d9c68783a106fe33b2191c0fd0646011c844833717b20d343bb876517990c8e1918cc2866f03f48ab8d030a7a13648a38d851a1e44ec6764323882a0c7620c8c2301fa06646814023853a008a18ac61f0c8a129422441fd8f1631c2095c1bf183503f609580fd18460c540fe8c8b0bda09c41de886b1a110c5618e8d0f180a04ac1d991d1188907f6602831d1a1e0c540fe80e501da33dc964877a83fb301418e8d0f062a03f4611812b0a5a31140fe87010ef61e2419188bf19ed0c8e26a84d724a10c7618e83b119ed0c7607e8315063a053429c8c230bd6446419b914d09420c8c68443b181fa308c6718c8b0256135426b80ed0bc60ff43c6870b0fe2311218ec19b18450c56681812b082a33dc20d8cfd01fa308c2f5912519b60c341d88ceb188a04ac60284d909ae14c461b8c1d0eb6001c92c40fd825610040958473082e343c2c58d090cfe))))) (q (q (q (ReplayFast.packedGroup 6 0x114c294431188b60c42094c12902b1135635b86b288e7005426a4043808611ca12ec02504b9193e2c985248ab307bc2ac41b1897206c221fc1ef087d17760a68b948baf22143ba87d5014a430a2c4c5a7098615d668d91dc89f713047dd444f8b7e01ba1acc07110c606cc27d4123940227741ac82d513ae268c169844f033a31344fd89fd10a6215c7f181231281113e500819d097e27ea1acc19d128228044ee89fb097e30fa0cec9dd128226ec4fe89a30b7e0b9c0f1835913d22804354885505c606744eb865305aa1474391874d042604ac2788609014a02ec05a881d0ed6272c34685dc833b0b8c42a817504b2197c2ba858909e20674110844f1831162642a81750cbe09642ba82e3045605e47e6844f91c208421acc9dd1282076c4fe8a010d52268c2df83591c8a175416982d50fbe1f544eb86e91fa605d462587a51fce2b9405281ff04260844045823686b325044d180c913ba076c4fe855f0ad227fc4e989f7089e0d6407086e50dc63dd43cb8fd30ea63f9c82585d704260b4c3278cdf0b12272a1acc55f13fa15a44ff89d313ee113c4d185bf12820d6437089cb20da1e64108872721491b864d189fd128227743f9864f94020b544dd898b13ad06a666c81a911c5177630c89f68baf27744eb851d1401172693585770b9214f48149141259e49ac2e385c91f02084400d801920524b1429e85f9099e32ac2eb847b0c7e19145f184af1126155c81e8fb30dc214561718274895f14542c784ae8baf32ac25887950f1615744fd8a0113ba149484282d50cbe275a2e4c62d0b92175c93b85dd1d9a385c75c909f1a9517762eb926b0902121c385844b205214f46ef8ae120024a2c56191cb05a606522ebd02902be17244de902924d60d3431685d71d923d247218df91bbe00fc6ab8f9f13762b7c5708ae320622ffc626813d0a8623022ebc5c90bae377c6ab8f9f115d175e8148de708263b1a2e4c57724d5097e96b88cd032906b6764841f1bcd035e46c8e56805300a4517895102ba044402286010bba1be4014899908c61ad419487b90eae06b407d84bf0b9211ac00d86010052044437c89990bae0a7450d804502ba177435a83290f721d5c28e8a1d0206118c3d88791035a0b4c0ba8ae504be12fc3d98f750b3608dc21280d71f460b4451283f3144d035e1088c5b09fa132c4698a270186035c1f98abd144a193c51045d78052287a12fc20f105e097c77f45c98d06199c81b41ada08e287a014c0450092057408886010bba1be435a80fb074216fc2e481ad0bae03243f980290d2603840a5884f097e31dc97445d78bae21cc49e45d7a1d625b22e4c97d09c60324014844b0d3a22da1fec0c9005106b6022815d022218042ee86f901f618b41d08103035a06cc06485bf05da1ad449b8329097e118c3d887b51f4a40643798667029e05848328543160d06b6022815d022218042ee85bf0df21ad407d862d0742040c01786930bae0d343e685c9126e25a457786cd0c420ff425f91d5035a158c5ae8b0720c91f364b6845f0051175e022815d022218042ee86f90d6a1a4c16980fb0f9a175c07080290296212c42789b5097e048c8164029a54a488c2af80290f59175e49e85d7130d1f36022815d022218042ee86f90d6a1a4c16980fb074200bc2e4896f126e175e2eb90450651172616a82d30d6a21fc0708767029626d44238845024617223b3d2231bb21eb438f90988df3057430087e3160a1be4022804902ba044430085dd0ece1f343f986b701921a4c303880b027e052c55e82d31896076c17383a102062b5406885770bae38cc10887250e5207fc3c881b50e4202043368c1d084d202e16989b50a1627023f9c0c903b61adc9028e450e9a157c014cfd3005208423e6c7e314511d9e0ae86010fc625da37cc15d0c021f8c56446938b7e1b8c3748fd30fbe0b142ea867983fe4ab22eecacb13862c24515897901921f8c58090eb03b2118c16987ad1fa61d9c2ebc57709e23b4410845c9897e13aa285c1e3099a375226fc34d13291316109867882bb057402480451c5a1802242c2f720961aca1f7c19b0fb905760248045020600542eb844b02ba1314108820d22d6142c28a85b909be1204242847725563da413982371a2e3f1442d83ee89bf005400d80171832137a2a6c62d1f35137e0ae84c509be18b4108916b0df1137e00a8211041a145c28a850b0092011400b85b9099e38b40cd8ccd05a242ba262c6470bad05762eb8045002e0054310815d041e15cc2bb8649123a40249618eff0372072424584f9033630ec5e98bab046e401c2a684de82bb18842eb8015042208242ee815d0b9213143e684770092011400b801511121a4a3e6c045002e262c1399197037a08da349c481257e30ec3f98bab1891172600a85d702ba120423b89150c4217740248045002e06f42e48c3b175630922e4c045002e262c1399097046d129e1148c4684db169c354858482bb04440ae86210bba08442eb8049008a005c00a848b1f46455413892bf05c21fcc11b82c7098a172413687dd1f8a1f345fb426d9f8e2b445eb904321520f8464a8f8c82bb18842ee82110412175c2258049008a006c00b801501a20dc43e6826d0b1e2eac2aa88931f662b8483c91cb12320572136c5d70c42084410485dd00920dc43498015002e011406887cd068e) (q (ReplayFast.packedGroup 6 0x161c323836b069a14d45de82798a5a474410782788c2b16942c3836b06da0d3432385351df6357c71580550a5e25ec6f68bbd041e035a2d2c05b06da0d34223454b8a5a474413ccd391c6e380c70787590a9609e4924875a81af357c7158e571d0200d413c888b01ad161e1b68f228adb4a4c76445558996226a29dc0c1046d074605281d08a6f04440f087148a0b044448844d983ba1b347618b5c88ab045405f44318cf61a0c2ea4289864214ec895828886ff230c22a88b5122d0d5e0888834869f079c0f68e0e86474b3c30042018a8e0802144d26103490a1629b836923e907ae088885e81131adc142829d03d61d4c902812103b60b9c0648323056602220f5c0c90d6e3dd439387db157a181c1629117005616941774089850a0a240f587930dca02220f5c2850d6e1e5c0448f750dd21d4c3ef834f2409022617381db01920484144831d01123f4c162878103d60a7455e8c4b0c0e02a40a5806506ae437438987111ef2087c7f685052082004c6cf80eb08610d5e30a854b08690d162d38344869f0b9c0ed80c902420a2418e80890d6e445c44283458e3a399a144c6b70dc61d343ea8c4b240a445c442871d22610a1606486b70b7e076c2b391db21c6188c82482430ea21d342d280710e763f4c162854705de15b414487c5050a232a165c74d1fa619e43d2425f9bba37d46fd8ff31a65016e068805b04be0b2c2b78bee859748d42fc835684bf08cc0a6405b8466016a0abc11102bd016e06883450c86191c8d980d1068a190c323856f0c7a161c29a814d105e08b416582350bd6016c0ab927f1d363e4c2aa80a3069e2abc12f434f809600a456c8ec9136a118c7b9415781a20d1432186470ade18f42c38535029a20bc11682cb041e0a5402d85bb0bd624941bf83a10b36157c3ba815709ce1e541a79123183634ac3c589b4869f2c5c1a78ab709b11e5688e80951ced1dd61bf8aaf2256226a3b5c6310a862ffa3b3cd9d1a8a3a6239bc0bb016a20620e3c111038d1c3e7b5851c8df340ac8b78f508dc312c484146b38d6a1a4c43f419d837e0672350c0e11eea0c8a33bc5bd0d6a435232ec3ad1e6d196694f87f1221e37c230bc6590cba3042309c5512469153e2a792348ac703cc08890e88a670b7c33b43058ca60c1228cc7970a511426265904c89cb241468244c785423e52244c1e308ee47aa076c289112a03b438744479c92474478a4393822207840d0439185c64a12178c11117050ae60df8c3115910a1e3f483368447044496240b7822202da0e8c5bf0e4e1f6c7f384c52399061617189b282b714444374157822207840ad8ad301760652089c8211edd0446614815503a20614243847f0216044408981bf0a222c145678abf145e2b6c57b86b903be0ae41968aed15fe034c0bb8156830b074461481550c5a061408981bf03c204ec7fc9155044640745828acf12fa28bc0ef80c9161230fc81685bf085621043d892e91f4a00c43cb85271fa21fac55b892683a30bc46148287089607443558155022606fc8e5896d047222ac5588a1f159612fc3298dd909f631da178cc2902aa0a1c243844b03a218b408984bf19de1aac08181bf059213943d98f750fb60bc416a896d0472287c3b280c9110a158c4208b071ffd0bc6558896b143a077c43f8607110a00c43b3428783a230a40aa8185022606fc7fc91550446407414382c905e22ac44b58a1d03be40b406485bf08561eb442092e910723f4c018871f047d0bc6355865305aa25b411c88ab114e2a8c50f902d019216fc215846b0f5a210441c859d0b463f4c1d88031047e185c30986dd0a110b2656582d515750a1e1438653156230fc4b542878d5619cc143896d1f622b2a143c8030eae077c17b41d1985205540c28113037e25dc5648ab91ee61ab432981d108963fe41118673183e200a111c111022606fc0f0822283a306fc0898ac90d5a30a40aa8f73157225dc08581110a2207449618aa9050e121c23f8ad515e214645808af9098e05dc57480d302ad0a1e0df811315921ab461481551572194c7b98977030a04440f08ff9240a1d3c3e98673044712c425980d5218e0b220e8c113185205540df8f73159207fc0df811312ee28a406492050e9a3f4c1628b0083130e341e84185830a15dc61441858216044c0df876b030a066406083970312112c244822b01aa088c3708ef08313061405a8446830b04440f08189059207442888189102e016408581850ed63d7c258811101a606fc90d855f0226112c24487650e6e1b840aa8ae50446309c1168ccd050e3afa0c4c1d10ed63d7c25881e10a22042c08880d3037e072446782370a662b3466e844b05e20624267837d105a1fd2178c20f0222486c29981d103920784467876b0abe044c0df8511072216d478382230dc21aca0e8c76b030a044490d8113037e07840ab81d10f8e1be416482f1175202d446a83930d420e844338d0a8d43144456887751f8a08b43504775920616cc11b4393982a0fa41c984ce8ed708cc0cb819b05a6044490d8113037e0f5c3ee8bf88df3055c3e38ba905f50e9e1d38daa830b05cc08881e10a22061437c8822830b05dc0c28187022606fc2598ef08df305dc0ba8113089606fc25986e18abe3dcc1ca876509ca1ecc3ed86e105aa2c248868a2e8dc32aec8868a1c8d6712cc39b87648a53) (ReplayFast.packedGroup 6 0x9ec2f08687048102ae7158035002214bc62e408d9c5600d401f80110b0214bc0fc85ab0e021c5c8988db10462066476d866d1e2100fe00885811c5614bc6f6803f1d5a152c0fc87010e121c5c377821f001a0422008cead025e0ab48aa8e2b0a5e04d40168f131c5604bc15691551bda160401f808d0b56172c2e6852f015636c407382b509fe1c1c3a08701048a32fc786914504ee152c7ce82a9002218c42b083370bca30b2046ce2b0a5e02ac6d8812f01ce0acc15a82ad22aa37b40168f1309fe1c1c3a087011f1e1c5c2c0866d0cd60b5478881351e1a451474685f704ee3c1424982a5054e02343968387028204f431882e4826b37b4715854b1c7504be0558db11d020abc073c2311db502ae715902b0e121b7c09c80ab010600ec052859b07de02c2055c1391c5616040418ead20561c0438b821d0e121b7c377803b014a0ab42cd8ded026a44cc05583a11f8a03240738e810d3209bc89b87f9004a04bc7868de30316104c85c8f0f0c020f9418340e7997e0adc07380b903aa050c3504139814a131209ace2b007602943ee80b0817304f4756409381060d1438f40739df63c4c42d903080db414c7924067879a1f7a031c68b0245016e0da8729058900b605c802780b600b40a6802700ce00cc29a88b90c021efc586836e80b71b24016c53500ce17f4300805b18e6009c12c90ae804f019c04980330a6a157c00b8027005a01b4039836f0d223054031833518e6083c714824d01c616f405c87bf23e6162c06780fb23a902e60338c5080e7019c45c406d80ce22e4019806d005a005c29a876306dd01b60198ec9005a009c03380930a6a018c268402d80ce0a142a8805b005a01cc29a806d0af20ce404980330ada02e40c4402d80ce14d42a8857900da0ce40498027057a083c29285ed1c5204e402d8285002e009400f8135030a06244808fc507c2078c016418583c61a6a09ac0270aa214d429280670126083c2f68e2901c615e419c855f019e134428992a512fd01ce650809723cd01b60338551003e231482c805b0a6a15e41a68285064e024c2af806d1d5a3b3c70b88d123a2368c04b8ca080db09344bf80e30b7a0efc3c087d51f0a175435b8b5a80cf019c036807304e6016c11b819900da024c033805b04e601cc11b856f0aee2abc321863d0a22224c2c785f9006604d4802861720b504d605a80450a22440c58682fb0f864632098c2e3046d019e03380330f1614445e580730ade083c2bb805b0c7a190c04980330a6a2abc60d880f257e20bc14a864f0bd617b40988237033649cc63087ab07aa377c69141318a2215bc2bb80c11f9a0664098840306922eac1d184df07b101ce288856f0c7a190c04980330a6a08bc5dc8893105e17b4114806d101e28548cb406d80ce00cc3c540678326144409a856f0aee190c049855f00ce01b403985e70b7626e449b845f1f0501ce09a819300ce01b42888073012600cc2af81851f0e16fc4cc4185898226fc091861721dd01ce09a819300ce083c2bb805b012600cc039406d8a2215bc107857700b618f432180930066157c4498bb90b1e01b4039caef1aee397c7a58e430b4601ca036c06d030a117c4d0406da54a35dc72f8e431cea3ccc02980350405019e0c98511026a138c2b7820f0aee18f432180930066157c0db889313e6253c45b8bb90b1e4a946bb8e5f1c8639d4799806d00ce080a0dbc093138d064e0498a17026a1aac04989e5026a15dc4a585110ade083c02d89ad019206dc84283cb11e20b4c052823703262ee444941b7897e285a0c2c6b50b7e0324952887b0d261f5443f8fd3014a3f9c109823705a6329422f89da826b024c09a818505a6283c4f189490fe626aa09ac1850269064e31e85351556247477f8295038224cc5dc9094830b00cc72541358126157c507813509ce278c10a89aa826b15bc10785770c7a18b404980330a6a04d413b8ba720b2247414a834903822ee484a89d913c60aa45098a090e7a0b5472a87311dcd04d60498a0f029a15bc02d8a1318f2224c5dc894909ce08dc4d580c10bae22a2085c8d71411024e088803302bd018e8a6817e806700cc32386008067083c34b834d065e024c02d80330742018c3bc844704e214b472b8d5f1c56152c0e540d7939a1232031c697069a0cbc049805b00660e841078779088e09e406b40418082376a019c69706d6018c01980d10c8e14d430085fd04b21a7c17186470a6a161c11b4063830a191c29a85fd0d7a164a019c033030a14d4323914d01a20db41d5851106d602ec05a81b70216171430082e3230e083c09a819325ae3414031825a826b123409a8c18821716440809265021612320dbc3a3012e17141cc418580660dac1b686470a6a016c0c287dd0ae216948a685fd18e617a47e184ab036e070c73884f88b4b31cc7e54571806606141b6805b074506162b8805b00660db429a81850b4a3f1411b900d0bda345a2d2c1850c8e14d42c3c1990f7d0616323805b090600cc1b68535041e08c42c3818523cd161e19a86248a97357c0a18dec87b30f64107858701ae152c7958e491a26398a06bc0d71e2914b68e88e491a7237742968a0b028623ca2c3cead1d72385c6898e50862f16fc35785d480670dac1a685870b4a1854296867b00660c5c3b086d523a2167e69c8e370b3e377233dc6150b4a))) (q (q (ReplayFast.packedGroup 6 0x45340288f511afa3cac74c8f45006a073a028c66d1e9a35e45898f271d2a3d0402f82a11fe5009e00080b9069a011400680d1004e14f4028866d1e8e021c19a914d1d2a3d04487890d0a5e07dc034805f0e1218d43698f4d06d235e47938035118d021e05c80010c5a003402280d1004e01443368f4700d3243c336890d1af214bc0fb87070e821c24369866d069a052c01a8be1211e2f1c154804d1cc23c9c13b921880a30344013834d1aaa3bbc6568ef10cca19a4028862d121e052c486852f006a341c5f080551dca0da47798bff0a82150c095874d240a01a2028ceef1aaa0344013853d069a0cd48a68bef1cfe3bb4487890d029614bc01a81cb03f2244c380870902c61b4c926807704ee2f42013d0290a7a009c88c90b70bd6053476a838f1ece0cfa013cf4f1e96103c7a240018172011400680e70002447c02480f3004e447c724852b0332373c81483a11929000600680450172039c013855f009204bc0cc853d09de0c940008dbf1b22367401a916f0e02058c0288dc70bc6493460482770a7e151c0438d988003009c293812f0abe012429e8325223e13bc1a7834d000238e474586f90e021c0c0b186c300a23cc418185e3249a09dc05687a30ad502b62af853f0a8e3974043c0870419014681484cb223100060978031004e149c81483a109de045c1a6813900020b3c06d80508003390c01880ad0db61b3c000814b1c2d01467078085006240a41d091590db23e3c02883850926125c88c8e4080a30364620808500623e3c1c2838309260efc88c87871c8207f4028829282730e842938c94825f40a41d080490a7a0c948ab80270a4e349c6b88c951a71009e88f8117004e3d441b48f2a804f40a41d080490a7a0c948ab8027025d045e193802706e9039e00680b900920db4073853d2052455c19283a1022e04be79b8dcd2042391a08bc00d20520e84024853d064a455c05c80e706ce149c08b8f211b76325471b4117801a02e407380490a7a0c948ab834d0a8a045c6938d711a720f9c01d812e822f00348ab8f7f001a02e407380490a7a0c94277834d0206045c7458e39026b149c8b790171fe640c446f87010e121c0c15086c10da61b0c02f83dc822f151400680b901ce455c29e834d022e3644818812f981218b42ec85fc822f003405c80e70a4e40a41d08c951882385c00684ef008a02e407385270afe04e481483a1010a19fc1ed81170cd6199c2588183026a1e841a7812e8273151417f863118de22343e28429085a184485b8e9103da1bfa097c57f0a8a0bfc293812f0dfd04d60188420825f015417f8f8f0d7e141c4968384822f039c1b68ef30a4e012429e902922ae0c941d08da91dd6325471040e781ce03f61d0902881cf447c02480e701e73ce429e832481cf447c1b68f5101ce14ac72440e7a23e03cc38580e681e7447c1e480e79b9e325472440b9955e0032022c00d008a2aba055cc010cc60eb45c88f36808b003400780ab008902be32e8e46815707bc024853d04e605a40d38e6d090e203c5e78c890f921812022c00d001e011429e827302d23a4c02283571e7e083c1ba8d771e92390c01a81fb0e02058c926808d84ee45aa043c06106e901161198e6d08962abc01683751ff2044413983572052066c95f90e917ce203c0cb83d3031e0f8c1cf40118a4e3922007c02d042100367568045001e39ac114800d074208ac0088fc51a2e1f740f8807f8bda09c4039c15d022d011600683a1001e39ac11580111f8a1f742058f0d1c5600b47e38ded1c76152c756400d80223c54715800f1cd608ac6d8902b0e0e1d2438486df04523b6c0168fc7197e01141e89171055a021c33580731bda3d4c05782d7000e003403f808103b61bb405c81b5063a1d54371808d05f101ce0078e6b002208ac02283d122e20ab41eb80a1007a00b47e38e2b117e3c345f48e811ed209c4300862d0c4201cc7568473005203f2043c00f1cd608ac008804507a245c415680aa808b38ac0078e6b045636c40168f131972003c73580451e0a45c415680870157004478a8e2b001e39ac1158db120561c1c3a4822905b63b6a043c00f1cd608a40228f051a2e16cc8b8859700223c54715822b1b6240ac38486df007a3b6c0168fc7197e19b478880b1000e003403f8081010e37b462186ed03a602e418e86e31d5a02360708abd12f5021e0088f151c56003c735822b1b6240ac3808f7d007a00b47898f6904e2064413b86010e3618b472b807307c62282022c0111e2a38ac0078e6b04560eb46d8403f85e61d443f486388023003c1168e6a801f003c78a801104663b6a008c00f1e2a38ac0088db1007e00b4789929f0e021c5c6e1857b007a1c2436f85390f5216e201fc0111b62020c715802d1e264a7c38387410e121b7c15682af1d0245546f68f53074237b40078f151d5a00b47898539042606f4787863511fa104c1548f0d04ee135a008c00f046a3c52007cd5f015636c40738e2b002200d42978ead03f21c0438b8fed011a160410d85bf043e021c03e800f000e1c1c3a481631efa1b0401f80ab1b62011465f82d9025e3a0407981350272140c1028e5723fe09045b18fd30e863bea09cce2b006a14bc0fc87011efa01140f386ff027200b478941398e36151472b8b631df504d613b8f68825f087c043800d000e086c5da82490496) (ReplayFast.packedGroup 6 0x68c0d092d3072e20920c6c1dd03aa2d140df89da81e3114c796403f95ae065c078803f0d7641745c48b470d5a06344f781d7007e14445b584c30bf217ec0c782f9060a1d4459c879702ea197c30d81750cbe00fc07886bb0a2214cc4178b230c96274c2258b751eba0fec5be418f831a27bc0788b471712075c01f85111afe18842998ba716721cdc16a818e831b00fc8f680f1968e03c40c6803e81e3064c5c089ef01e212fc5c441939702064c5c484bf13de118c01f8511168e35fc8078ad705aa14cc59c4193807e06345a3403f970e00fc0df8b8108c2067c0c98b80833f049c29b803fa33a2e1c4f7908117123b242478491168e075c647803f0c1e0b545918b39216a2b5a01fc9ef05e6075c647803f0e9a1d3c3408b231fa61f4c0e69009098612e40ff8b6b16fa10bc5b88fbf14e1065e1718ad6832742745a3418f945a2df45c484b90f81061616a8dea829b0534068859b0b7e16143908987127e06ac0b28cc923b626044c8867d130a0b544c9414d81a21adc3548b4a803300141d08289001a3f1c6428018826b216c81f83a110b61a3c60084990012363c490412f8bb6177c095407f83d20712039c4a3060d01a629e87be806f06148cf40118a56004200cd1d11c09001601b8009061a00cc8548dcd1a4e364429880051fe647448478dbb074236640f78da300320c247fa8dc70bda106420a8d871b9609c467180731f9100666c8800500120c3401990a91a4e14c48478d991b9a3fcc6dd8da322d609dc0f791d1074200646c38bc11b8e10546e580d11b9e3f2402f807f1b3900de016812f0012349c6e4835d1b2214c4002830d06ee00dc034908f1b0e36646718ff4825f00246938dc906ba364429880051fd636ea034c41f001100de004835d1b220c348e88411083e3f243ee8dc7117e361a00cc0091b2247441d081bd025d001600284691b92006401980091b2214c4186803d000a368c0fc870102c60a843168d270286361c0348371178200da034c0331b9a00146d180091b22349c0a18d870a620c3401e81f90e02058c36082a10c5a04ec2478429225236ec18480379b8e49340348d9c803300cc10840058032372409d8d271b22368c0a18d87026a3734002819b001214c46e58037082a371a01bcbc1216e36ec214888c800b37346c880090d9636ec0028dcb082a063a002cdcd00120c348548d271b2236a401b91a71b321b2c6dd806117fe14fc28091d10742053429881931b8e06f47e281970a9209c46ce800517d23fec6cd41978c7e19141a3858f07c60f844498307101e30e20c9c3a1224a101c28d850f0b723f2209ac0331b9100666d1814b1a4d00260168d911b9a00240c98dcf1b6204d46c38f5901d237240fd87010e12104c20e8f8f0da642249358dc71b96349c00c83a107760d8441992cb1b7e001c6f04193826a361c0748dc91b6244ac20e8dca801303441a68dcf1b22373429581351b0e3d640748dc91a4e064c0a280091a0d04d60748dc91b6202e400080d1069a373c81483a11b2214bc0fb87050f9e16c4280802d1b9a065c1f340e99b6203a45b28dcd01720d9c6dd85451a4e03446e7834d020614f42778d9d033e17f42ec8d91006a302409a419f96ca37341b38dbb0a8a349c1a6862d11ba3642074cd87006637346938d910a5603a46dd866300aa25ec6d140e99b0e36c4048801919ca371c07480331b9a36446938da302862e920c9cd27032607ec7d6849e832f18d46d14193805a37320c7cbc11b8d06365c081550222078459c8b890bde0b5441d8b7483130bb43c64127831a1d740c4875d03c204440948511154a3e840938fcc831b29645a3875d0b7e0ae40df818d168624bc0ee8b49161e183c6278bad096a20f431a8f86831b1d7449781dd022216fc5528bad10722db4265890a831703240c683c30e5609f43d24189837e07ac05b86e1123506164e48d6906aa35ea0c1c59f1c2d05a63f881f5253e00ec6db415d82f20ffa09ecbc901a204f20a0c29d21f904f6119912b0642069208ecaaf04e902be0f080ab8222057c24380ab0a220564805819f017a41fa055c0af0aee02aa057c0ab090e46dc29e80af009213bc192837519ba0fac108811b8be6407a057d2c5015702ac557815e815700cc23f80ab155e23b49359089077609aa055d12b19a602ac08e80ae8157334c186912b0172347c23f8343027618b40558e491c6e149c3f58d388157334c18680b91a3e14ac23f8343027618b40558dbb0fd6349a055ccd3061a02e468f852b08fe0d0c895813b0c5a0474055811a823b0eec935411b9e561fac6be40ab9a3e02ac1d690311e4102be6e680af1ea1004e08d811d002504e63078160825f373c1868fc50fba0e84081841f1a9e3724203802d06e1045e7ec846a81e70b7c6ea40f19702118c75940e7853a290a056cfbd08823e7c22186270382156a043c02d1aad01a6138860080a301c426c40278a4e03c42d5400181720d34022800d004e0db41b380011aaa3bcc77280d11dea14f42a68545066a453473f8eed1d42388401a8d5b11ba1e747f9400181720344000802700d202e4240847b090e18b4006836706da112c1a680450206243c29e90b700a2158c50a8f7309ce1aac7ff405184e224340288f511afa2f7c7954069804e000405c8045001a0d9c1b6834d01a2243c486853d066a)) (q (ReplayFast.packedGroup 6 0x2c4452d82b9033a08045a0868d169a2d545cd823f1202047c2e1898916ae183c14581d516b2032417585c108d22d9c26381050c161fbc3f387ed0dd21e1409587db01be429c218807f245508fe0098201168208e630f80748403004c24489890026067403881d516b22c445ab86a708e2131a0acc03100ca1b12041c4672501004e52d8b5302b2048c4c488eb11ce2d5423185bf01920bb40ee90690492376495281c30f5a1ee4032806b1fa63f9c3d285810106004c0f2ccc51101004e1de831d1902004c389415b80a607920accb5302b62d5452d85bf1312032409d81dd20d2092495281c30f5a3f4c7f387a500a607943a3835f02b22d5a0f2c03100ee1b74368415b8896056c5a08c93015f02bc34e415b88be2d4a0acc5c9001902f60f29198816f180405b85c715962b2411c8a1f0b7e02f45618839159d02f605b80bd044626da05ec0b70c5a2b3c1d08acb143e16fc4b680c915921ad411c834d115603040028463065212fc3b282490f5a01ac0328fd302b208fc100898d020a419205bc0b702b61aec0458acf15822b2c0f1905d158602f42d3830f098613240bb907f1e39056e4db896d15822b24236807104b62b2a0accacb12da48b450f40b7837e02da05ecac315962b1c56784bb0ca2169c3548a1f110a46e43eb40b7817a04440f080b702b60f3a05ec0b7159208e428281c709622b3c355908b0f5e1f4c25882d30ce6194c1708ab0816f2b2405e8ac1090e1524358844b047213b43d787d30f621e5c23e8ac50c1a04440f088a7115604b405b8ac3097a05640f5811905a610cc21a83f5159e369c37385a70b5216843dd40b788fa2b14225811103c21c5405b8aa30996148a096c11103c231aa05ecac904d2099c0f081110e2a2a8c0ac812d158a1864132823909da1ec43cb8119086a0d4c05e834d04d749ac0064269869a04440f0844b2216241a133cacb159225b412dc267049102f65648265069a04440f0823902be0564225812d017a13b412d80b70f5a055425884cb1d1d099e0648a1e84cb1aac5674017802e00947c081c52111098e035871e84b707840df9182837319240dc422785ba089a126c0bb1c5900a608a8028831b076c0c6424b822216b2117c1111659073e2298300839308ac253409f8d2a027a0e0c41b09a106c635381b082bb2fd40d3413985d604e202dc2ed04fe0a0402d4079812a0704117822d046a034411985b5051211540e4802d0422073c0ae80790aba069a0aec22f038208b411a8233012a03441448455039e00b410881c91dd2057421e92ea839f028c1e08f6682bb03441198235012a00b4108822f0b6a07240d385570c8a0f1421e85f90512115411681c1087605745e18315242107261198235012a0344774822f092228442db85b5038218ac12541c3882e20aa0e0c02d01a208cc14480d1042233541198235045a08bc42d8018812b0344045c601001e022c29c8033200204f4119822d0c5a10f47cd885b012906e63208bd281171804016862d037208b40688233001e45ac0458037012a3e6a0dcc1b9039e33fc69e83a51aad06e60458fa30a7203442da81c317d633540e081b90c020344316802d046607247cd803719dd06e629c808b0b6a06e40e141c98a1e145c126408b81160724133850f0a2e098c119822d0bb90936116823313bd0726045800f0042083468e91890a2e08b411982650d1207ec598408b81a209340458d570c0506e6104801c8117021c946808b246a154c2a782990372309c0e48fd704d10936117802d0bda409400e424b89ce166c76480e30a26376406742499fde488a117c1bd039f0ac4068905f0a7200b48db80d1228616e41be8235046608b469d8a771f5608bc0e7810b1c79073e0e78079022a3cba117d0e7045e4914108422f87d60af41a081ed1f7102fe18d80be844f45dc32f8072843f3cbc224421d85da03240fe421b9eaa393470088b31cc9010e7f484ce80831da40218040842b3a647a28e491cf2476477a40d78a22035a089c5110225081628887c28203144408042038a222c6a0fdc51109ed07de2888fcc83e31444178417f8a2205fa0f7c51109c907b62888c188137144404d41e98a2227320e7c5110c510736288892a8147144405141cb8a222efa0e2c5110679070e2888e2883771444830417b8a2205ea069c51101a503be28880ee836f14441c540bd8a2202f20d5c51118a5069e288889283431444424401d8a2200720cfc511105d065e28888268307144440e410d8a222052039c5110a4900be94a82271431006e8d88a62801314f493580090902067a004c1a1032e49ac1a68f81005e006c00b81bd0e1600cc29e830d099e32ac086862d0c7e191423d8401095e060c2fc889300e614fc0048c6d17fe35aa0c1d26b021a11ec20086450c5a06841a68f81005e00540de870b006614f493b90290c0a40042f48d750ece129413b924d0e6a1b1c369870703ea060a039c39b092a01ca086c53d17de0cd46398f8100360054019810d11f5068629e85c9033f180481482e30f7d065e0cb85c920521c2c19141978e1640a40cb853d20521c2c5ea81bb016e3e0400d8017006649dc93580d708f610040cf862d096e2c4a0cfc17724e61b5a06bc53d229a31cc06b419783c64b3c2fa419385fa1bec654418f85c6078c0bb84c9031e435c0d0418f85c6) (ReplayFast.packedGroup 6 0x2542025c02b0046025405b81df1fc61ee43ab803100f230fc2b382d3145e0b5450e815513320a7450d862104ba2e9c0fb823705a6188412e8ba703ee05d45728221199e00a40ca82992516156429e804a8057024c01184bf0046025405b807901aa25f425980c123960b4c0158379071219dc57640318046016c25e84bf012a02dc4be80310127008c231844b097e12c406a80c1038e271a018c0c903be16fc28f82491f0637640e187ad0062149c7e987d11fcd016e04a85bf004601e405b81df079642147d28fe305a61eb47e980030cf208f4109897d107214ec4b840039fc61eb47e987b50f7216fc8198fa50d6a10ac43b8fe70f4a00c404982b3056a0874001805b027e18c41548f7b1901025605b80951386008c35c8979161221cc0f0811105a60b241258175204622c41c980a5018612c4478409580461ae44bc81dd027602542a480ab15e6115c27687b10f5a1ee43cb8fd30eae1ae44bc8a2b0192481477082d3007e15dc58482c912f228ac064821103fe1e9411d8685042614a466f8afa815702542a4813b00461ae44bc83290f5a3f4c0558aab201204dc0ff8a2b01923efc7708aeb100a00fa055c02308c6427204ac247004501be1f980948057132c0bb81a509520d5c1ea402392ee02dc0ed8b010d6e008c570802b05ee1d4c3ed8b05110a28a2015c2d312ee02dc0ed802315c22c0403c8b050bae28a2011c977160202dc03780ab1382008c0dc82a3053a0d3451481650b7e052c0a1813f1d7615dc1d08b05042207fc3d281b51fa61f5401541b5819216fc0ed86b705ce1e9439087250e52149c33687910dd206d42138e31189505962df81db0d6e0bdc0b28e450e9a149c1778282815702ac03785371a8d02ae4bb8b01015602dc3f98a28815705547b940538f4a014c01881e4813f39348e88f1a80df2c044bb8a290b7e02dc0ed85670596090a011c97715aa02dc58086b700de2aa4055802280df28a44bb8ad5160202dc24d854900e2075409d85bf0c0e01bc3718f7503fe3f4c3a990091fce412c10982d31b2a43b4245809e837302dc58086b712ee06e451480c90d2506e605b89770c0e28a2055c0c9145102563c9879f2191018e05b86b700c647b405b81db0d6e16fc05580952412424416980a503d502ae5708ae70c5e14740aa8ab4812b032413e81e1015600341d983af11e1018e06485bf00c6022404a85ff1dc209f45704095816e07540e88ad515a220e403b408980c6075406485bf012a02dc04481d115b606e456841d1957a201c8e64089816e1adc031862d019216fc2ff8071157a008c03786e31eea07fc7e9875309123f9c902821305a6022456f8aa720f2078c1888f3d25ba43b47ee84a115b902262d3808915ed018e09185bf016e076c04a89c700c606e690482d30bad03e62fb8fa301f219bc202419b801a37dc20c89ea831703447a7405b8b7e0324176805b031504d65ad89d5166500768e8800c8033034400c807923e6392c15840198466007411a822d006604d400c81bc803b022c0cd8fcf19f200740cdc0790c261aec82e81b8803b06f400e825522d20842027c2c50f4a013a0c4cdeb1dca3bf4750415b81821c2a0abc2a3024504b610191de81e307ec833407780ee2e1407881bf13e503c609680f1027631f4765898b15b505167e9922c825b2cec03b8b8501e204ec63e848916f204845a58adb05463b2c4c981d5007e063c53a8b7f0b7e03240b7818901121f8c5b740f1932600fc5a585670eaa1d4c37480f114ea074462540f181e2112c6a581451bce01dc5c2819b220611a45c540f1969603c45c5803f14ea16fc4c985670e9a3f4c3d281ff0ea21fa45568b79201218e459340f195b6264c01f85670ea21bcc53a90e303aa01dc5c2862d1d9211dc5bc808901e22dbc0818fd480ef2d2c03b89f3132600fc0968ecb02ae052c1fe8a7482af01dc01f899309c6055c1bf8249019229d20abc993007e40240ff844f14e904b603b8b4b10ba427203bc07702ae11fc5bc899303ba055459d832d16fe05dc22584e3139e0b4c096822e80ef2e2c0ad846100ed056e0938a75171600fc35a899303ba138c2df80c916962ebc1e59049048e188c8ed90e30e9a0ed47e9815b058901de13b8993007e2e2c3c187b30fb63dd43d68fd303ba29d406482c510fe0c5c0708053190200c438986d316963af403b428b83ae0be43a886f3109a4122144c4cd11350a1671a8e8317d23c5a140c031181909f658285a7160109ee06380e084f30ae44cf42699d6a387476b88d11b49099e1b988f9007d099676481451a95044e138928b21550426138900081671bbc36f8f570211025e0ab84e680ff00e489940138166004c27182b9106e2624009819d03aa02cc03f84e3057211745aa8b5716b21a9c5a780b703622d44264817705c64a1451681030226195404b90b7120207b414d839883631a9c30685290362225c91c87930b963aaa12dc4c910c902ce0598b410b8e004a11fc65f034d08062b7861d0c9502ce00991ed14b626240918b5501922af43718fd3058a07fc007407f80fe04dc00980b30d7611dc92584f30bee4a2a059c9890026138c15c812303aa2d6403f827716ae1a9c5aa88370d1a41ec5a68327019616f440883df00d61e1c3c0872b0dd61f5406f85d50ac2296c41f8fe10166437203fc01309c6)))) (q (q (q (ReplayFast.packedGroup 6 0x382a097c30d05d20ec409786310326362a09cc2e309c601e40608237042621e443e804b1f3215541228a45166a022c16041379862008a077c2e703ba1aac230864d097e42748e5811724421eb431886670b9604aa018d02d0f5a1e7c3d8879714ca1ed40ee86ab08c2045c91086670b9604e451990b5030229740188a5e81a7169c03b40a182960aaa04cca5d1946299201ec1990962008c0818191030e034c1a680d109e2084447081ed044a028404c88cf02ce04dc26684c908ea2ff40778277051e40a401e8e3306e205847e2877b064e06741518b8f039e2e4a09bc0d3004608440cc84f1030e064447081ed044a026446781670222123409b8bef0419059e0c3819111c2008c23d80ef207a1cfa069c023030e064410888e103da01f408a810f0332006405c800502ce08dc06980a10f9610fc80341679c9e0c34922885b164230720b2cb5f09aa21445b04161945a133465a8fc50025056673791d11c0d0436719826923a231fc7544045861a0112079c4770902335400740d5861a0d3405c406f80de1f9a061c2e3051200146fe80090019021660e8081010a127205bc44d07f502ae16e802281472f74025409b89920344060905d07ae28b41c0868905c60d5c5f3409585c6008a049c0c50d89022e0d7816702d6070c0ac824881130754609808280c71aec27984771eb9016e00c8d7c80b30d6c5cb40539b2e36f46969030809709d4011404380b20832018c60d08a2471a005c023129e010c171800b018224f40f184cd0a1628b44a781a3242e24ec4a3803102e612e43bb8305039625fa005c94f0246002c4a484c11296169c49e80530f5e1f4c33a80631275002e17181231296253c2d3804b0d7600c4261800b00c6187c23b893b09e6194c82b894710021fdc02d816f0e961d141f882bf20c6492c79d821306f2068408a80a280972534171894b0246169c0058da70ffa1ffc3f487db009624fc0688ef48063018c49d8653001624f4173894b0d52251404485a702460304045894d0c1a01b44a38a2d085e0b8c4a191850b7a0a1c018408b8112252c2d387e3024501b625c806d0f6d02264a280631276002c04486bb0046078c4a5905d0246130c82b88010e964a0c4a384c902ee062c49f907f061e0b8c76f408980c624ec329800b127a0b9c4a586a9129a183433887f7011204aa031c00b129624d42df80431fae048c0318fe5128d018e0ba82e115ca13240e48cde8087002c49e88731291002e4a586a905a6002c03c894909ce12fc0458043128613ac3d68fd3046e084c7f089348087022c0058949097e018c2738079127a0b5449d82d300460964173894b0126169c0918509128e24d42df8043127e2bbc834837b0e8e20f43d6894d1fa6262c0988939042609fc11e4043929207bc18c85fb129a010c23082bb1d9223fc4bf40938016252425f84e7129623bc49a408b80162524273894b0182048c41c80898b7e24d2031c0c309ce252449e82d51276008c16982e712961aa449a85bf09d640cc1e587ad0cce3f4c095824103fe09fc47f8938801724f416a893b00460b4c4a581e31fae048c2d389350016018c8798a2d02e204544a380d302da250a031cfd7024605d4572894b0176018c069809b128605b4330894680c7008c11581788017252c16982d5127624d42df8fd70246169c0f1817505ce1aa426e8119001602ec05a81a1021a251412d89390c32251c91d865102da0fcc0b089430f362bf421b400b83c60b5449d894b1fae048c2d3817505a62b940118a2d128e05b44a18063003e002c1ce83e880c7078c87980f31fae07b45f8822102fa04c41be890311f5016e4a586a9035224f2029c94b1292139c430404b88ca3582021c48d00663e2a011c023016d00c63068451204d008e01180310b8e1802018c0530a9200c43f180228063008c02985490086012c8f68031145d012e02180530a92008c0df804b006300c404480228097008c029854903c606fc02d80430d6e00c40ed89991446119c2c4835918b20b4c16a8a1b1fba28743108ba70095016e02985490062010c02d802300a61f8c2a4405b80c62882029c0310046014c03b849b037e271a029c0430d6e00c402d92050ea21d4c3f487db00a615a4597868508ca18da029c023037e26e445680430d6e00c402d92050ea61f6c3a687451fa61d54374808b1566194c51085bf062e445c442860718aa1c8c3d283b10aca16740328053042d022e4dc80430062016c1568a210d6e48143a987db0e9a3f4c3aa86e9222e22143038c5504c63f9a02dc62d0062010c0ed802300b633bc0df8fd71d8a17fc7b88a2080b700c4011849b037e0b4c01880430046022c0ed89b51fae06742eb8998808700fc021854900b6270c24d803080b706fc0114043804647b4018803f138601c40118b090d5a078c0218aab0c4228ac5d386071eea1d4c90282d305923f74025c25d03ee333c0149022808700fc4e18467006201c458486ad051500c64bc802312fa012c4b885a70c0202dc01881d703c6130c2c482d305aa12244a8896b12e616fc2e3817504b6114c8e6896f12ea1f643ef830f07e61e443bf83b90846029408180431ba9012e01187e30c0100c6300802323da24da015c02d1ff1008e0158031012a008c05b81df1fc61ee43ab804b12a230fc2b382d303e2406a025c04b0062) (ReplayFast.packedGroup 6 0x96432f8953033e0a744e985d102a62572031c06500c629bc040c3a100ca0c3c1354063822201b40ed85a700ca02040df89a10b120b54011806b02ea262c03182590cbe28d4536819f053a274c2b391db14d61d443428518810301b408881db0b4e06fc2c482d5004601ac0ba898b00c6096432f819f13a6101405789a90102269a057c1110d6e119c62c8a3b147202061f9807580323d12036ca9900da1f8c53f406d80ca01dc4b391ed1362044435b81e308ce0c3c62c8a43004618840c78ba7010e03e439b80190172030a032c11100da076c04a8577010201d40428223015e12fc08b85a700463fe47298065024603c48dd827104ae02fc5bb837480cb118c03240af844601d4042806d022226c42318521053a008c4c58a4280eb020405780750b8e26aa03ac06d0aee044401180e700ea1824076829d023e159c3a8873b20de0842076c0810d7608042bb89d30eda02545218a3908a63bbc16a806b02ea08fa073c081012a2a640738265053a050c51e867d00d60b546aa40e7812a2a642bb8081022201b40ed834d0c5a1adc17380e7150a114c764829d147a19f4035865305aa147458a8ef3218a1d342e583e70a8604aa073c09515320204073829d147a19f47d1806b04e20612073c5770bf6379c10881090be60dd2040c023090e1204225806d0222020454c89b1010a14844c580e6810311ec2438481022201b404a857701a202044d58a85024208440ff80ed147a188433e8ba700d60b5428e8d550eaa1d3c3a587d32506415c5468a79024a050c6f590b70e6e132c08a84ad046d04966aa844b069a1adc0a88e771c263a9c0818367031103b614e81410e72159a040c06d0222112c91187b10e761e5c04a808508f6121c2bb898b042207fc032899b134e049430c80b7051a13d44d44065822212fc0ed80810222148414e886d10d2488c3d98f750f621e4437987b903b60b9c0328a3680db259c0368961010a0ab40a7844b090e11ec005895d03b21ec43cb873b0046262c4a9829d01d9053e0368961010a088c005813988c6008c4c58ec9053a254a036c02309021aec04a89670aee17ec4e98201236e2574036895502ea136a036c2d500da13cc4af4111953a02540888139135a1ab44b181db029e2a6c1518469004605ac035865305aa0bd426984b90c1e2a3c0c78a3e82d72a6c7eb8a7b02d6040c2e08655147e42d4543416b82ea2b947eb81e3088a4a1415892bb073a32820a7c023022204e44d68963029e28fc4c5862100d601d416a803f00e235520a7c139135a1ab44b1814f007e059e2338c58829f04e44d6829d022215dc2408d4b0fc63b2440680a0822304e44d68a95010a00c425f8110827304e40aa81bf010a2a5209cc07b037e2a52088c46319ae008c14e898b147d03ae00c84cd018249ec18680b901174b3c011408580f6138c03c839500d602144b38a9d113a226453381dd004630c44d88463065214843d687b3053a1d147ba8a430c422e9c39b813122e2022c53a807100a22af45d9827b012600e408280c518162c92045c4e300f201ec3108ba70e6e04c41098967153a30c44d8846303ba226444e857701d60e8404581111ff243bc5498657065a0b046ff8a8a8223259c0ee84e300f201ec23d83d31516132c1968a9281d701ec2bb84e300f218845d387370262259c0ee8a7f01d62a2c1968a930222084481e812d02b904467fc88f708023272075c07908f64a5a042c06b0ca602144b1895702220b5427d895b018243ac0058f0b00450216035808514c60b54439408583ba01ac32984bf01d6021400d846a81d70b5461f408581820e8425f902d0f5a1d143d8879103ba01ac32984e300f20e5443c887d00460b8c7858131133e084c8b8846301160b04122804b005a040c08b8051084e168c18691d107aa132c01e8a5f010a364a03dc07b027103863ff87db0ffa1fa42e7406b80d6295403d8a51037e26745298955148a126c52380e1149233c4525868d155a2932070c06b14aa294c03d8a51037e26744aa8a450936291c52b91f30136112c23a8a4f03622932035ca5700d62924529816714a225540ee84c10103169c08b406b94ae008c0358c31133901ae0b383a114a225540ee887510e2291417384bf08c607641e587b10f661ee437987911eea019606080050126053c070806500d604fc0fe80810d8a03ac212414f836603640a740938286041408380e101ba09ec04941678d76417452b81bf133a255452281db14a629242d384c302ce28c414e916523b61d3c34187d310b1059e52b8a490046078c310818f174e03e403a8737148e0c3c04380190002030a0b0c1e3099a485c6e9413980622a7a097c20b199d01ee03d803114ce2a7412389b108c2148414f8537148501ee4b38031806225944ab807b00160a8c237928e80f700c4088807b12b604a601180c11e1504460ef895680f700c44b2802312c621843dc87570f5e1f4c2d384c105c6255c33a895500f6002c0f081111e16092c094804b017624c2018c1370b0600c44d78a65153614848e58d350a260b5452a80ef84a22fc47cc813303d900c609b8031135a091c5314031804604dc077899f0e321eb43a287b10f2211bc43c81dd0d560b8c1858a33097e488408b85690aca15842d3859d0036172c060813902063ffc21291d1025e291437e803104a2)) (q (ReplayFast.packedGroup 6 0xc4271827880cb1dbc378803912ae018c009805100620754038846701060d8c0378119064e2f6c52e401b80ca00e453180630062006c53386a90fa6132491c8a5e80cb00e452c803112ae0144905899f00e2019452e845b00de1bc437a877d0f1e1dcc01c8a5912ae018c009801b00a2299c43e84c3061e43dc1b18423076e029405480a706560fdc9358379181633d2032c2970061018e018803900d6019452e845108a6018a032c03900ca2964018806b00da267c234823914c901b601c806514b202f4018406b806200e40328a5907420144533806b08ea37e4617800080d700e40328a590062299c53184e314ba09e43f1809b14ca06c452f406580a200e40188a6312ae138c032806b14ca01b452e84590fde1bdc13c806f83aa01c487a406d8072298c0358a650062255c27180c104f23454519802320120b8c103816080d71f8c0184065806200e4232846700c729948f6899e80a3018c018803900a2299435d81030036019452c80d10aee12048f6876d133e008c2fd826504021a8c0a3821a80cb019401c8013061e00c453384c312ae006c0288a650206138c3fe88010ee21d2c3bf83b9014a0e040f1827914be408c038846700d6008c1b1928305c60c9c52e819517b5019601c80130062299c2618a630036040c35492390626297c169928480a300e45318a670d52014452c856908ca018c00d801301c2130c19d86810d063262031c10300623f540114051806201448f98051007200c45338a630896120c23a899f14ba06c404d8a5e80a300e40188a670c5a040c53180510896120c23a899f14ba18040d8839114bd014601c801b01a2040c0af899f08d23d2a018c063006202ac042403180a2018c03280850062008c0ba825915ca067c2fd8073045608440bc820b03ed0146031806500de018c042802300c6019401881eb0d5600e4036810312ae267c519805114b215dc0ec87b10f2e08448b5807b1ed249c203dc03914be446405b8a5d08f649fa036c06300ca00c40f580fb00f200e4531899f146608dc25f81d9022e1ec400d87970aaa297c03680b714b901be01880dd0109019601c8a6680c7298401cc02318620194031803900f626aa032c06500c600e40df89ae80cb01bc0df808108a2112c03181110016269c03291f30d1a06744c189a48103018c0df800b00ca48f481d89a680cb018c0058065004600e4289818f135212e41a582d5017d01be031811100de0204044863b037e002a044c063037e2682040c06308ca11444d0847914d501be031803900de112c23289a11ec6049a037c03900de06fc289406f80ca018c0118111037e002c4d0818f135212e404989a70c1a01bc22c406580c606fc4d8406380ca018c4b38039153e126c53a82a308d22ab481d8a8a80c7019401c806280cb00e403d8081011229e44b0811100ca33cc3a887e9004601e4060813108d22ab431c8a85147a024c85a8a8d22e2132c1e9408980720204088806519e61d4c3ed87510fd20a8c2d385d30d0a2d9a040c08103ae008c04480af0546126c2348aad191e182430780c31d92063c53684751505030e0118a3b147228d41719285145a11d408a80b501ea06aa057c11103ae04ec011803915220b8c9428a2d01823a1453e8211031e169c2af85130ba102260888081027600e435b8089015e144c520856702ce1d443a98a730f2e1f6c2f88a8908ea1a348f98a810ff629f2057c0390046024c54480af017f03bc03540af8e1e4a0a049c023216a3e8c035824505aa3ed428e4089897204440eb80230d6e0a8c6798469155a0c143a78c8f00d61f4c30792390b4e3f5c48f408183ae008c01c81110d6e259415184690102257c32883f909720bd44ae82d512aa3f5c85a895b12a6169c18587fd247102061719285020617040c7895280cb01ec54b406380f62a6201cc02300c6019404282df131602bc04981df022202247f187b10f2e05542718079079602041d080c1046e02fc24580c3007204e2061c99b016e269a05fc22104b205d432f819f00da00a480281ed039a0184108406d8c3e05d432f82df009606542fd81a70bee0b1c0f488310c8a3cea01cc06d00c6117c08886b700a2318c7708c590072041406280c710d221b436240af8126018c042815500da044435b895f135201442368c590206008c7cc8a3a8127018c271808502aa02bc040c06303be044403680891fc61ecc7ba808502aa1adc1e5808112b6220c443812301260142057c0790996441417082d10aaa13f413891208113018c25f8063010a055403681110d6e259c4d888f500a20a7408180231f32290a036c06500c601dc25f806500c602140aa89a107960a74011898b1469018e031806500da29bc3f18a6880db0444057806300da1adc05f8891111e030c4d5808900d6059c51e80dd9316008a044c1110a3a1d5437487510de6076c233808901260d62061c063025229e205fc0630d7602fc82e819c817f0444057806300da1adc0b38023018601ac28e87550dd202fa061c98b1fae28da05fc111015e01c435b802302ce076c031806d00ca2af406e827b018a029405f80890de61d4428e920500d60b4c4c5850b146d02fe0838105016203ac36c8883110e1afa057c06312c21f8c4ad406380da018c4b0811100ca25642d381bf0016130c0eb857505aa008c4aa81751316) (ReplayFast.packedGroup 6 0x9401a82111c6607e438387410066013c02c91d1013e3adc031814b005d013e1088e33003e08c463d8bc104563fd41a691d102b23a0c1578284806700d4003815b1c6607e438186c30e121b4c38086c1014a009c57a91d11d6e3c7c78190171fbe2f1c6489031029216f40658808800f0134019802d004e00d4719805903f2474404f87091d6e36e45f086df000e02c2019c033009e013401384470422007c1a68ff480bf3a0c1498f16809f112c0268033004e00d40f38e3315ea07e48e887010e121c0c75b8cd11b723c0c78f86c10da61b0c02a9017009e3f7a026c025155e013401a802d042207d43808163004e007c1ba85f322d642dc13b8e99249a01d2027cbc7192240c489480db01b21dac09f85bd00ce174a026c035005a08440fa87030d8607fc0128049004e006c5578091069a3d447958b3d0a563f7c7c49030804f008c012800f1d0a017c00f8095001e009c01a8d5b0e0e1d042978237005a3eac02783a11a2e23dc6d083a90c6a052c5f08bff0552013429f8dc0809f009c02f800f0576009c04a805f003e00b47d591d100360bb400781ff006a356c38486d30a5e0094081803f1fea16fc027810d0e521c9c374807b00ca01f403f8f1919c23c0203fc5cd0ed607ca03ec57d0cce2f92032cef3074e0a0476c405f801e00940118e85003e0254013823700be0e8468b8fc480bf019402f407b9b5a36dc80b80c9031a037a032c01f0066003c013834d00c9017e8e8802700190116069803e804f009400f807d004e0114011811d005a08441ba89090be609dc85b801f1d2e017c7a1402f811a0aa2013c07b00fa00940168211061a02e41ba855d03fe00d40118d5b0e061b0c38486d3003e006c17689090be6000401390290a7a17342e5804f07421c9c5f285010af615f41f381a70f4e07cc01786311d9101f6012801f00fa01ec02290290742008c08e8367005a08440ff830d006a356c38086c1003600047948be500aa14042bf91ff066501f601280fd00f600b410880351ab607fc18687050f9e1c043608025017200041b3881f0b5e2f942e685010afe15f41f3801b06a247c43188c911d7101ee06a802480e33fd401b40659fea216a02ec3671fe9009600f8515004500166a1800500fe34ca00fc01f0045008601f801321c6263a00fc01f0042034409e402184e20b8c02e801f05c614f40128d4b00ca3b240508de702be00b410881ff00e245ac0108b0b04ae03c411b80850426082c1008bbb0d4a025c0364071803e00b40328ff9236e0b8c29e80251a963b240508de702be08440ff828f010e13840dd80970d4a01b410982371b0a1662036c01b0016032411d8ef90e523f4c3da874d05f2279420e902c80cb09c4171801f02b600b4108853d0f7e015e11b812d00ad0176034801e804b0094277801e804b0b8c00f8069003e017413880251f3200b4108916b121200b42fd8b0b24d60e8468f81f50e12347c3c580050166097a012c01f005a017413885fb0c5a0844171802104ee094c10381f71a3e07d438387410f160aa2010c02d014645ac012802116161c3411b405d85c6007c016821102b608dc09684ef00af08dc183815d058e165410490af004a028a027c5bf009d007e011827100e600b432c87090da6003c21c801f00ae0194129820700ba07dc414807880cb01048b588f906e6049c6a581ad00da2f1c754405d80e607c421c800f04a60944103806f03ee20a403e823722e2386c71986590e121d7c47b89211b1236cc594914e80af007c01680571c9601e202bc073001e10e402e85fb03e238cc021916b04ce23e41b980a300ae00845dd405d84ae05d4078812f047d015e03b8073228a028c0bf807b01ca042c0388f9d1bdd010e1488088803f17b402e821900ba10e4007802d00ca007c05a805703c6010c12b817511c2333a021c1e30bda023c5f7804280af0174039802d00ca007c05281f10036020c80a8ed2803f01cc007916b005a38cc22581f10cb21c1c3a487010d8207fc00d8237034a3ee40ca8213013a03dc2588bef18e63fa40e9820d092212340b2804d003e0d342148057215e0ab416b809304763f8406480cd066244bc3f28d2481271ca47e987b50e9a13a40678bae80cb01cc0f88439001e094c128820700de065c0fb807d1fd208dc248917106e233940cd806480bb01cc02e8079046a421c0de405d80e617ec322863f03e210e4007802d011245ac049822b016a03044728099250a078c5d5809b04ae36bc02e8cce813717b4051808f020242e204cc073001e10e431f85fb011245ac0f88093016a073480a848a812701cc21c863f0bf602248b58237032a02740968fe9060e3cd43c492ea81130a3c0c181bb016a30f2042c09d044e1632041c97f019e038c06486b2810309c401140578cb235546f58ef300ae3bd4397897b180e1ccc74f407b9be64742039c26f004501c60368d4b1ac6051c698406f8522060a036cde51dc5007642d801c80d702d40f6406592420012031cf1b0c6a3c7a028c157002500e6639914d03d100c608e8022803700e44ab8a6314ce0144031801300362994261806b08d200c452c856900e20c3c1b284270f1e1dba018c03900362994028806b0062299c4ab81d50b8228cc0318013098618040f1818f01f2297c8e08098803700c42e3803914b2006c032806b8072))) (q (q (ReplayFast.packedGroup 6 0xc000800d024e0144008820703ee01ec41440118002049c0259009250a103402e400d8912102402e40098002001403b8137001200440068017091e00b40078013007a01848b5890f1ece14e401c40178022002400281370002049c009c08125410046001800d0096004494285f7176d00460048001001a00b4108804b000a000c09381e300f601ac037400d804a00140008009026e049c02d848e801300343208573041e15bc04a8003001203cc35d80050036078c00881990fc1004603d81e3000201dc01f8a2d13e213340c38bd3010a006411b83c7166e004c10982d50e45003604a80030012078c01e87e08013000c2448009009610245db800d046a000c2448001001e335401680410c5a0042006c0010012003c0ff804b000a00fc00d81370106015a004c0410c5a0004119802d001e01cc7fa802e800b0014001800102b6002404a8069000f0c7c9308bc90a1a13340034009805a084400180010912005a003cc4700fd001601680528007000409b80050006284400f4005826e008c001c001000a00b40328049008e000a002c02d000204dc0028095001200ac108802722d6001c11590ed00f602d403080a3040a012c07f824e800f009c00280010012025400d802b026e01e411b80190426000c04091bb22e2001c58e800d16060082003c07907a1000e04a8079046e084c10881ff000a000409b801b0012007401f84e70f16022c49f89ed000e12c40014027842201e43108ba70412016403a807f00c6089402f401d805200cc00e4009812a00140168001042200dc0048fab004e3ef4028808124d615549654027842245ac01b401d807e24fc3f989da800b00b40008079000a025403b8027007a0072013c027042245ac0008137012a325c24580790096015c11588e5043d009e09b800109163e8c0408137000202542458fa3192e2e9c804807900ea015a002c02d0422001404a821100f204dc0008067040e01d424582371f4645c402b8053063e012401e9210800b45ac00240238002124200bccd5000900260388210800300b400b80d1042202540118001004e1204030803d046e3d9c048800901121e22004c03d1ebe0d9c1f68081001234441e94027802e034410880950002013c01a8061046e009c1b9855d16c6089402c4027806a013c04091b7042240a40e2811b06e9005e068809500960844000804d002e015c0ad80bb0086405200bc00101a20254026804b0422005c1b98439008645aa00bc0d100020254026804b04223b5411b890900aa010c8b8831b002e1722003c4e71d92379c01380070cd601b2011cc0300030344000802280af015c01140438086008a037c06f004502460968022811f0584011408d81f2008a044c11300450216113802281070534011407f8262008a03ec18f004501ee126802280eb1cdc011406b888a008a033c67d00450196839802280c738b40114005800a3002030ce850045017e40c802280bb0014166405ba4f2008a02cc1a7004501567cc802280a70014821405184a6008a027c10f004501362fd80228077001470a4035822a008a014c0051c25009e0028e1e801700147264001803604dc04a821103fe0094000800b007a00a4742810f09e200d41b887dd24f62d8c009812300a208840eb8b9d167e0b5401340358422002c742803d1ece00a41b38035040e374c0f180d6806b0014486813480170014025806906e240541298ce5190d000609b809500160ddc109801b061a01a41ba8909064e00d40028e4300022c7c0e0865a806b47cc814400b80160dda019c0051aaa052c711400b800a02542788025042207fc00d8137008e030474280b5117a012c005812300de038c1368134805f0094008c0051a72391c6ee8e37002244e2013c01300a212144cb8b99028a1d32012c0051c2d007e0028e42803b00144864019800a34fa00bc0051649003600282370246345c18f8c66800f002c50b90e313cd00160078023000a007c0038e850095001e1188005805a0064002834d002e05a4384875f000e3f0461b800c800b08440138004802f009481480250092001400e82110aba0184011801f041a3fd42f9811b063200bc85b817b0066005c8f989e10069005e8db8017103100d60038d811a520eb46b9403399ba458c0f7402f836e0e34130401d8422007c02e4005800e001400e8bf302d223e4384875f005e3f0461b402f91f2001c6a58d631aba1ef46b2401d804a001418683750171001600280071f820072002c009000a2abc1a6802304e60e8418684f10036084c10881ff000e352c02d8d7b01d2000475890510b9a00ec2be876b06a1001600f804b0452347c0fa87090dbe0e840028007803201340078007005e0aec013c01f1fe9001e016802f004a008c108806100d600d4011804d1c6600bc01280070742009c00f827317823f1468b8214805f00b4012802304223a140268007253a01341b88007004a009c02680351c6607e4380804f00a600bc01986c1007e3cac16186cb197a3242029c025004e001c02680351c6607e4380804f005e00cc38186c30e121b4c3608dd71b7a014c1618c57178e324431990be809f1b0401a801f1e3e36e47818055202e44a40538429216e017a019c04d1c66009c012810304d231fc760402f809a009c016834d003e08447fa8af4800f00b4003815b004e) (ReplayFast.packedGroup 2 0x400181370012003400880051d92078c4e8808117de3e8c007855b015a05dc88c40058022003404a8009000a000c09b8001024e078c027807d011a3e7c04089d1026607dc04782b11b8a01140054011801a002400186bb010e080488181e3030e156c007400d801200340d6803a801b02540258009000a)) (q (ReplayFast.packedGroup 1 0xc0028007001202545578068801300b435d80870056019400a84a4800f0014001800102b602540038005012a0004018815b00d2003c09e8056800b) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26950 : (runProg 6 (evenMask 217) (s26950,get4 s26950 0) p26950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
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
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h26 h40 h42 h68 h78 h82 h84 h86 h88 h92 h104 h106 h122 h126
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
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
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26950 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z934,(R Z5028 u126 126),Z934,Z934⟩,⟨Z2125,Z6072,Z2125,Z2125⟩,⟨(R (R u122 (R Z3014 u106 106) 122) u126 126),Z7165,(R (R u122 (R Z3014 u106 106) 122) u126 126),(R (R u122 (R Z3014 u106 106) 122) u126 126)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4332 u87 87),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1351,(R Z5486 u87 87),Z1351,Z1351⟩,⟨Z2285,Z6410,Z2285,Z2285⟩,⟨(R u63 Z3237 63),(R (R Z7590 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z455,Z4560,Z455,Z455⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5581 u26 26) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2514 49),(R (R Z6638 u40 40) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3488,Z7738,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z660 79),(R Z4828 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1893,(R Z5783 u120 120),Z1893,Z1893⟩,⟨(R u49 Z2707 49),(R Z6876 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3996 u26 26) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1057 86),(R (R Z5421 u26 26) u87 87),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u42 Z2154 42),(R (R Z6142 u40 40) u104 104),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3051 127),(R (R (R Z7241 u40 40) u82 82) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4370 u26 26),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1404,(R Z5509 u26 26),Z1404,Z1404⟩,⟨Z2327,(R (R (R Z6468 u40 40) u92 92) u104 104),Z2327,Z2327⟩,⟨(R u127 Z3261 127),(R (R (R Z7636 u40 40) u92 92) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4692 u126 126),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1761,Z5613,Z1761,Z1761⟩,⟨(R u113 Z2537 113),(R (R Z6714 u68 68) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3536,(R (R Z7769 u40 40) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u78 Z720 78),(R Z4956 u87 87),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1924,(R Z5837 u126 126),Z1924,Z1924⟩,⟨Z2761,(R Z6974 u92 92),Z2761,Z2761⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4062 u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1154 u24 24),(R Z5441 u87 87),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2236,(R (R (R Z6205 u40 40) u82 82) u104 104),Z2236,Z2236⟩,⟨Z3105,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u86 (R u78 Z293 78) 86),(R Z4415 u26 26),(R u86 (R u78 Z293 78) 86),(R u86 (R u78 Z293 78) 86)⟩,⟨Z1473,(R (R Z5532 u26 26) u96 96),Z1473,Z1473⟩,⟨Z2362,(R (R Z6542 u40 40) u104 104),Z2362,Z2362⟩,⟨Z3318,(R Z7658 u92 92),Z3318,Z3318⟩⟩,⟨⟨Z577,(R Z4742 u72 72),Z577,Z577⟩,⟨Z1809,(R Z5708 u96 96),Z1809,Z1809⟩,⟨(R u49 Z2595 49),(R Z6783 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3585,(R (R Z7819 u40 40) u104 104),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z747 79),(R Z4975 u26 26),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1958,(R (R Z5962 u68 68) u82 82),Z1958,Z1958⟩,⟨(R u63 Z2820 63),Z7011,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4112 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1277,(R (R Z5460 u87 87) u96 96),Z1277,Z1277⟩,⟨(R u42 Z2254 42),(R (R Z6268 u40 40) u104 104),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u127 Z3166 127),(R (R Z7379 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4498,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z5555 u26 26),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6580,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3380,Z7694,Z3380,Z3380⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),(R (R Z4809 u72 72) u87 87),(R (R Z616 u68 68) u92 92),(R (R Z616 u68 68) u92 92)⟩,⟨Z1838,(R Z5748 u96 96),Z1838,Z1838⟩,⟨Z2652,(R Z6842 u68 68),Z2652,Z2652⟩,Z3641⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z5007 u96 96),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z2015,(R Z6014 u68 68),Z2015,Z2015⟩,⟨(R u49 Z2930 49),(R Z7048 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3882,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z952 84),Z5043,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2133 u106 106),Z6084,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3018,(R (R Z7215 u82 82) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z211 1),(R Z4340 u87 87),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1364,(R Z5497 u87 87),Z1364,Z1364⟩,⟨(R Z2289 u106 106),(R (R Z6422 u40 40) u104 104),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3248 127),Z7601,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4580 u120 120),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5585 u26 26) u120 120) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z6643 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3495,Z7744,Z3495,Z3495⟩⟩,⟨⟨(R u78 Z706 78),(R (R Z4850 u72 72) u96 96),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1899,(R (R Z5787 u120 120) u126 126),Z1899,Z1899⟩,⟨(R u113 Z2731 113),Z6896,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4006 u72 72) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z5427 u26 26) u87 87),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2189,Z6162,Z2189,Z2189⟩,⟨(R u127 Z3062 127),(R Z7249 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z260,(R (R Z4378 u26 26) u96 96),Z260,Z260⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5517 u26 26),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2343,(R Z6486 u92 92),Z2343,Z2343⟩,⟨(R u63 Z3266 63),(R Z7643 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4708 u126 126),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1770,Z5621,Z1770,Z1770⟩,⟨(R u49 Z2544 49),(R Z6726 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3542,(R (R Z7779 u40 40) u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z726 15),(R Z4961 u87 87),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1932,(R Z5859 u126 126),Z1932,Z1932⟩,⟨Z2770,(R (R Z6985 u40 40) u104 104),Z2770,Z2770⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4074,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1256 u26 26),(R Z5445 u87 87),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2241,(R Z6210 u82 82),Z2241,Z2241⟩,⟨Z3114,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3114,Z3114⟩⟩,⟨⟨(R u15 Z308 15),Z4432,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1494,(R (R Z5538 u26 26) u96 96),Z1494,Z1494⟩,⟨(R u78 Z2378 78),Z6548,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3325,(R (R (R Z7668 u40 40) u92 92) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z582,(R Z4747 u72 72),Z582,Z582⟩,⟨Z1815,(R Z5715 u96 96),Z1815,Z1815⟩,⟨(R u49 Z2609 49),(R (R Z6820 u68 68) u92 92),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3602,(R (R Z7824 u40 40) u104 104),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z751 79),Z4981,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1968,(R Z5980 u68 68),Z1968,Z1968⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z7017 u40 40) u104 104),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3799⟩⟩,⟨⟨⟨Z150,(R Z4317 u87 87),Z150,Z150⟩,⟨Z1286,(R Z5464 u87 87),Z1286,Z1286⟩,⟨(R u42 Z2258 42),Z6288,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3191,Z7444,Z3191,Z3191⟩⟩,⟨⟨(R u1 Z415 1),(R Z4518 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5562 u26 26),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2477,Z6596,Z2477,Z2477⟩,⟨Z3397,Z7702,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4813 u26 26) u72 72),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1847,(R (R Z5752 u96 96) u126 126),Z1847,Z1847⟩,⟨Z2664,(R (R (R Z6849 u40 40) u68 68) u104 104),Z2664,Z2664⟩,Z3647⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5012,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2025 u104 104),Z6030,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z7118,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3886,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92),Z5052,(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92)⟩,⟨(R u42 Z2138 42),Z6096,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u63 Z3030 63),(R Z7223 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4355 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1382,(R Z5501 u87 87),Z1382,Z1382⟩,⟨(R Z2294 u106 106),Z6442,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u127 Z3252 127),(R (R Z7612 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u78 Z496 78),Z4616,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u42 Z1726 42),(R Z5599 u96 96),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u113 Z2528 113),(R (R Z6648 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3501,(R (R Z7750 u40 40) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u78 Z710 78),(R Z4866 u72 72),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1906,Z5807,Z1906,Z1906⟩,⟨(R u113 Z2739 113),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4020 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z5431 u87 87),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2211,(R (R Z6186 u82 82) u92 92),Z2211,Z2211⟩,⟨Z3080,(R Z7253 u82 82),Z3080,Z3080⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4388 u26 26),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1453,(R (R Z5521 u26 26) u96 96),Z1453,Z1453⟩,⟨Z2348,(R (R Z6507 u40 40) u104 104),Z2348,Z2348⟩,⟨(R u63 Z3270 63),(R Z7647 u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4726 u120 120) u126 126),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1787,(R Z5650 u120 120),Z1787,Z1787⟩,⟨(R u49 Z2551 49),(R Z6738 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3557,(R (R Z7797 u40 40) u104 104),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4965 u87 87) u126 126),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1942,(R (R Z5872 u120 120) u126 126),Z1942,Z1942⟩,⟨(R Z2778 u22 22),(R (R Z6994 u40 40) u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4084,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1262,(R Z5450 u87 87),Z1262,Z1262⟩,⟨(R u42 Z2245 42),(R Z6226 u82 82),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u63 Z3127 63),(R (R (R Z7336 u40 40) u92 92) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4456,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1499,(R Z5542 u26 26),Z1499,Z1499⟩,⟨Z2401,Z6561,Z2401,Z2401⟩,⟨Z3353,(R Z7673 u92 92),Z3353,Z3353⟩⟩,⟨⟨Z588,(R (R (R Z4799 u26 26) u72 72) u87 87),Z588,Z588⟩,⟨Z1821,(R Z5720 u96 96),Z1821,Z1821⟩,⟨(R u113 Z2623 113),(R Z6829 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3616,(R (R Z7830 u40 40) u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z757 79),Z4987,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1973 u104 104),(R Z5996 u68 68),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7028,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3817⟩⟩,⟨⟨⟨Z159,(R Z4321 u87 87),Z159,Z159⟩,⟨(R u122 Z1324 122),(R (R Z5470 u87 87) u120 120),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨Z2262,Z6311,Z2262,Z2262⟩,⟨(R Z3199 u58 58),Z7458,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4532 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5573 u26 26),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2493,Z6608,Z2493,Z2493⟩,⟨Z3433,(R (R Z7714 u40 40) u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R (R Z4817 u26 26) u72 72),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5765 u120 120),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u84 Z2683 84),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3654⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5019,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2083,Z6042,Z2083,Z2083⟩,⟨(R u113 Z2953 113),Z7134,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3974 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1043,(R Z5056 u126 126),Z1043,Z1043⟩,⟨(R u42 Z2145 42),Z6132,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u63 Z3037 63),(R (R Z7232 u82 82) u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4365 u87 87) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1392 u92 92),(R (R Z5505 u87 87) u126 126),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2316,(R Z6460 u92 92),Z2316,Z2316⟩,⟨(R u127 Z3257 127),(R (R Z7616 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z512,Z4676,Z512,Z512⟩,⟨Z1750,(R (R Z5605 u96 96) u120 120),Z1750,Z1750⟩,⟨(R u113 Z2532 113),Z6668,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3519,Z7760,Z3519,Z3519⟩⟩,⟨⟨(R u78 Z715 78),(R (R Z4952 u26 26) u87 87),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1919,(R Z5814 u120 120),Z1919,Z1919⟩,⟨Z2750,(R (R Z6925 u40 40) u104 104),Z2750,Z2750⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4036 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1141,(R Z5437 u87 87),Z1141,Z1141⟩,⟨Z2217,(R Z6198 u82 82),Z2217,Z2217⟩,⟨(R Z3094 u58 58),(R (R (R Z7265 u40 40) u82 82) u104 104),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u86 Z283 86),(R Z4408 u26 26),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1465,(R Z5528 u26 26),Z1465,Z1465⟩,⟨(R u42 Z2354 42),Z6538,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3274 63),(R (R (R Z7653 u40 40) u92 92) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z562,(R Z4738 u72 72),Z562,Z562⟩,⟨Z1796,(R Z5669 u120 120),Z1796,Z1796⟩,⟨(R u122 (R u113 Z2572 113) 122),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3572,(R (R Z7801 u40 40) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z743 79),(R Z4969 u26 26),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1950 u40 40),(R (R Z5926 u40 40) u104 104),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2800 u120 120) u126 126),Z6999,(R (R Z2800 u120 120) u126 126),(R (R Z2800 u120 120) u126 126)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4088,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1268,(R (R Z5454 u87 87) u96 96),Z1268,Z1268⟩,⟨Z2250,Z6256,Z2250,Z2250⟩,⟨(R u127 Z3162 127),(R (R Z7363 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z354,(R Z4472 u96 96),Z354,Z354⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5549 u26 26),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6574 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3372,Z7688,Z3372,Z3372⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R (R Z4803 u72 72) u87 87),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨Z1828,(R (R Z5724 u96 96) u126 126),Z1828,Z1828⟩,⟨(R u113 Z2634 113),(R Z6836 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3620⟩,⟨⟨(R u15 Z765 15),Z4998,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1977,(R (R (R Z6003 u40 40) u68 68) u104 104),Z1977,Z1977⟩,⟨Z2912,(R (R Z7041 u82 82) u92 92),Z2912,Z2912⟩,Z3828⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4325 u87 87) u96 96),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1343,(R Z5477 u87 87),Z1343,Z1343⟩,⟨Z2275,(R (R Z6324 u40 40) u104 104),Z2275,Z2275⟩,⟨(R Z3203 u58 58),(R (R Z7472 u40 40) u104 104),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4542 u96 96) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1631 u24 24),(R Z5577 u26 26),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2504 u104 104),(R (R Z6632 u40 40) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3460,Z7730,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4823 u26 26) u72 72) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1871,(R Z5778 u126 126),Z1871,Z1871⟩,⟨(R Z2694 u120 120),(R (R (R Z6865 u40 40) u68 68) u104 104),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3665⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z5024,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u42 Z2089 42),Z6064,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u122 Z2995 122),(R (R Z7153 u40 40) u104 104),(R u122 Z2995 122),(R u122 Z2995 122)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z940 u20 20),Z5032,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2128,(R (R Z6074 u40 40) u104 104),Z2128,Z2128⟩,⟨(R u122 (R Z3015 u106 106) 122),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u122 (R Z3015 u106 106) 122),(R u122 (R Z3015 u106 106) 122)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4333 u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1355,(R Z5494 u87 87),Z1355,Z1355⟩,⟨Z2286,Z6411,Z2286,Z2286⟩,⟨(R u63 Z3238 63),Z7595,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z459,Z4568,Z459,Z459⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5582 u26 26),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2515 49),(R (R Z6639 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3489,Z7739,Z3489,Z3489⟩⟩,⟨⟨(R u78 Z702 78),(R Z4836 u72 72),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1894,Z5784,Z1894,Z1894⟩,⟨(R u49 Z2719 49),(R Z6881 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4000 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1058 86),(R (R Z5422 u26 26) u87 87),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u42 Z2158 42),(R (R Z6143 u40 40) u104 104),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u127 Z3056 127),(R Z7243 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z244,(R Z4374 u26 26),Z244,Z244⟩,⟨Z1413,(R (R Z5510 u26 26) u96 96),Z1413,Z1413⟩,⟨Z2329,(R Z6472 u92 92),Z2329,Z2329⟩,⟨(R u127 Z3263 127),(R Z7637 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4694,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1762 u106 106),(R Z5614 u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2538 113),(R Z6721 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3538,(R (R Z7776 u40 40) u104 104),Z3538,Z3538⟩⟩,⟨⟨(R u78 Z721 78),(R Z4957 u87 87),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1929,Z5853,Z1929,Z1929⟩,⟨Z2764,(R (R (R Z6975 u40 40) u92 92) u104 104),Z2764,Z2764⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4064 u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1155,(R (R Z5442 u87 87) u126 126),Z1155,Z1155⟩,⟨Z2237,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2237,Z2237⟩,⟨(R u122 Z3108 122),(R (R (R Z7273 u40 40) u82 82) u104 104),(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨Z300,(R (R Z4418 u26 26) u126 126),Z300,Z300⟩,⟨Z1480,(R (R Z5533 u26 26) u96 96),Z1480,Z1480⟩,⟨(R u42 Z2365 42),(R (R Z6543 u40 40) u104 104),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3320,(R (R (R Z7660 u40 40) u92 92) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z579,(R Z4743 u72 72),Z579,Z579⟩,⟨Z1812,(R Z5712 u96 96),Z1812,Z1812⟩,⟨(R u49 Z2596 49),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3586,(R (R Z7820 u40 40) u104 104),Z3586,Z3586⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4976 u26 26) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1959,(R Z5968 u68 68),Z1959,Z1959⟩,⟨(R u63 Z2826 63),Z7012,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3774⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4116,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1282,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1282,Z1282⟩,⟨(R u42 Z2255 42),Z6272,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R Z3175 u126 126),(R (R Z7381 u40 40) u104 104),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4500,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R (R Z5556 u26 26) u120 120),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2454,Z6584,Z2454,Z2454⟩,⟨Z3392,Z7695,Z3392,Z3392⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),(R (R (R Z4810 u72 72) u87 87) u120 120),(R (R Z617 u68 68) u92 92),(R (R Z617 u68 68) u92 92)⟩,⟨(R Z1840 u40 40),(R (R Z5749 u96 96) u126 126),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2653,(R Z6843 u68 68),Z2653,Z2653⟩,Z3642⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z5008 u96 96),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z2016,(R Z6018 u68 68),Z2016,Z2016⟩,⟨(R u49 Z2932 49),(R (R Z7100 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3883,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z953 84),Z5045,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R Z2134 u106 106),Z6088,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3019 63),(R Z7216 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4348 u87 87),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1366,(R (R Z5498 u87 87) u126 126),Z1366,Z1366⟩,⟨(R Z2290 u106 106),(R (R Z6423 u40 40) u104 104),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u127 Z3249 127),(R (R Z7605 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u78 Z486 78),Z4584,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5586 u26 26) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2525 113),(R (R Z6644 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3496,Z7746,Z3496,Z3496⟩⟩,⟨⟨(R u78 Z707 78),(R (R Z4855 u72 72) u96 96),(R u78 Z707 78),(R u78 Z707 78)⟩,⟨Z1900,(R Z5788 u126 126),Z1900,Z1900⟩,⟨(R u113 Z2732 113),(R (R Z6905 u82 82) u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4008 u72 72) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R (R Z5428 u26 26) u87 87) u120 120),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2191,(R Z6172 u82 82),Z2191,Z2191⟩,⟨(R u127 Z3063 127),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z4379 u26 26) u96 96),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5518 u26 26) u120 120),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2344,Z6498,Z2344,Z2344⟩,⟨(R u63 Z3267 63),(R Z7644 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4712 u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1774,Z5623,Z1774,Z1774⟩,⟨(R u49 Z2545 49),(R Z6728 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3543,(R (R Z7780 u40 40) u104 104),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z728 15),(R Z4962 u87 87),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1933,(R Z5862 u126 126),Z1933,Z1933⟩,⟨(R Z2775 u22 22),Z6987,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4077 u96 96),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R Z1257 u26 26),(R Z5446 u87 87),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2242,(R Z6212 u82 82),Z2242,Z2242⟩,⟨(R Z3122 u92 92),(R Z7278 u82 82),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u15 Z309 15),Z4440,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1495,(R (R (R Z5539 u26 26) u96 96) u120 120),Z1495,Z1495⟩,⟨(R u78 Z2383 78),Z6551,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3326,(R (R (R Z7669 u40 40) u92 92) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z585,(R (R Z4748 u72 72) u120 120),Z585,Z585⟩,⟨Z1817,(R (R Z5716 u96 96) u126 126),Z1817,Z1817⟩,⟨(R u49 Z2610 49),(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3613,(R (R Z7825 u40 40) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z752 79),Z4982,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1969,(R Z5990 u68 68),Z1969,Z1969⟩,⟨Z2860,(R (R Z7018 u40 40) u104 104),Z2860,Z2860⟩,Z3800⟩⟩,⟨⟨⟨Z152,(R Z4318 u87 87),Z152,Z152⟩,⟨Z1287,(R Z5467 u87 87),Z1287,Z1287⟩,⟨Z2259,Z6298,Z2259,Z2259⟩,⟨Z3192,(R (R Z7446 u40 40) u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u1 Z424 1),(R Z4519 u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5563 u26 26) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2478 u40 40),(R (R Z6602 u40 40) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3399,(R (R Z7705 u40 40) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4814 u26 26) u72 72),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1852,(R Z5758 u120 120),Z1852,Z1852⟩,⟨(R Z2670 u20 20),(R Z6850 u68 68),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3649⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5015,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2027 u104 104),(R Z6034 u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R (R Z7121 u40 40) u104 104),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3894 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R Z5053 u126 126),Z1023,Z1023⟩,⟨(R u42 Z2140 42),(R Z6102 u82 82),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u63 Z3031 63),(R (R Z7227 u82 82) u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4356 u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1388 u92 92),(R (R Z5502 u87 87) u126 126),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2295,(R Z6451 u92 92),Z2295,Z2295⟩,⟨(R u127 Z3253 127),(R (R Z7613 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u78 Z497 78),Z4628,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u42 Z1727 42),(R Z5600 u96 96),(R u42 Z1727 42),(R u42 Z1727 42)⟩,⟨(R u113 Z2529 113),Z6656,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3505,(R (R Z7751 u40 40) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u78 Z712 78),(R (R Z4867 u72 72) u126 126),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1912,Z5809,Z1912,Z1912⟩,⟨(R u113 Z2743 113),(R Z6912 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4028 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z5432 u87 87) u96 96),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2212,(R Z6190 u82 82),Z2212,Z2212⟩,⟨Z3089,(R Z7254 u82 82),Z3089,Z3089⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),(R Z4392 u26 26),(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨Z1455,(R Z5522 u26 26),Z1455,Z1455⟩,⟨(R u42 Z2349 42),Z6522,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3271 63),(R Z7648 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4728 u120 120) u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1788,(R Z5652 u126 126),Z1788,Z1788⟩,⟨(R u113 Z2568 113),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3559,(R (R Z7798 u40 40) u104 104),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z735 15),(R Z4966 u26 26),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1943,Z5883,Z1943,Z1943⟩,⟨(R Z2779 u22 22),Z6996,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4085,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1264,(R (R Z5451 u87 87) u120 120),Z1264,Z1264⟩,⟨(R u42 Z2246 42),(R Z6228 u82 82),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u63 Z3128 63),(R (R Z7346 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4460 u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1500,(R Z5545 u26 26),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6564,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3357,(R Z7674 u92 92),Z3357,Z3357⟩⟩,⟨⟨Z590,(R (R Z4800 u72 72) u87 87),Z590,Z590⟩,⟨Z1822,(R Z5721 u96 96),Z1822,Z1822⟩,⟨(R u113 Z2624 113),(R Z6830 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3617,Z7835,Z3617,Z3617⟩⟩,⟨⟨Z758,(R Z4988 u120 120),Z758,Z758⟩,⟨(R Z1974 u104 104),(R Z5998 u68 68),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7029,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3823⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4322 u87 87),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u122 Z1333 122),(R Z5471 u87 87),(R u122 Z1333 122),(R u122 Z1333 122)⟩,⟨Z2267,Z6314,Z2267,Z2267⟩,⟨(R Z3200 u58 58),(R (R Z7461 u40 40) u104 104),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4536 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1628 u24 24),(R (R Z5574 u26 26) u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2501 u104 104),Z6612,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3434,(R (R Z7715 u40 40) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R (R Z4820 u26 26) u72 72),(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨(R Z1868 u68 68),Z5775,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u84 Z2688 84),(R Z6858 u68 68),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3656⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5020 u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u42 Z2084 42),Z6050,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u113 Z2955 113),Z7135,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3976 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1045 u22 22),(R (R Z5418 u26 26) u87 87),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u42 Z2147 42),Z6134,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u127 Z3045 127),(R (R Z7233 u82 82) u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4366 u87 87) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1393,(R (R Z5506 u87 87) u120 120),Z1393,Z1393⟩,⟨Z2318,(R Z6462 u92 92),Z2318,Z2318⟩,⟨(R u127 Z3258 127),Z7623,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4680,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1751,(R (R Z5607 u96 96) u126 126),Z1751,Z1751⟩,⟨(R u113 Z2534 113),Z6690,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3521,Z7761,Z3521,Z3521⟩⟩,⟨⟨(R u78 Z716 78),(R Z4953 u87 87),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1920,(R (R Z5815 u120 120) u126 126),Z1920,Z1920⟩,⟨Z2753,(R (R Z6939 u40 40) u104 104),Z2753,Z2753⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4040 u72 72) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1150 u24 24),(R Z5438 u87 87),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2219,(R Z6200 u82 82),Z2219,Z2219⟩,⟨Z3096,(R Z7267 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u86 (R u78 Z290 78) 86),(R (R Z4410 u26 26) u120 120),(R u86 (R u78 Z290 78) 86),(R u86 (R u78 Z290 78) 86)⟩,⟨Z1466,(R (R Z5529 u26 26) u120 120),Z1466,Z1466⟩,⟨Z2356,Z6539,Z2356,Z2356⟩,⟨(R u127 Z3296 127),(R Z7654 u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z565,(R Z4739 u72 72),Z565,Z565⟩,⟨Z1797,(R Z5671 u126 126),Z1797,Z1797⟩,⟨(R u113 Z2573 113),(R (R Z6758 u68 68) u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3575,Z7810,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z744 79),(R Z4970 u26 26),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1955,(R (R Z5927 u40 40) u104 104),Z1955,Z1955⟩,⟨Z2806,(R (R Z7002 u40 40) u104 104),Z2806,Z2806⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4098,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1271,(R (R Z5455 u87 87) u96 96),Z1271,Z1271⟩,⟨Z2251,Z6264,Z2251,Z2251⟩,⟨(R u127 Z3163 127),Z7365,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z364,Z4474,Z364,Z364⟩,⟨(R (R (R Z1525 u14 14) u22 22) u26 26),(R (R Z5550 u26 26) u126 126),(R (R (R Z1525 u14 14) u22 22) u26 26),(R (R (R Z1525 u14 14) u22 22) u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6575 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3373,(R (R Z7690 u40 40) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R Z613 u68 68),(R (R Z4804 u72 72) u87 87),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨Z1832,(R Z5730 u96 96),Z1832,Z1832⟩,⟨(R u113 Z2635 113),(R Z6837 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3632⟩,⟨⟨(R u15 Z766 15),(R Z5002 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1989,(R (R (R Z6004 u40 40) u68 68) u104 104),Z1989,Z1989⟩,⟨(R u49 Z2926 49),(R Z7043 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3829⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4326 u87 87) u96 96),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1345,(R (R Z5478 u87 87) u120 120),Z1345,Z1345⟩,⟨Z2276,Z6338,Z2276,Z2276⟩,⟨(R u63 Z3232 63),(R Z7567 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4544 u96 96) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1659,(R (R Z5578 u26 26) u120 120),Z1659,Z1659⟩,⟨(R Z2505 u104 104),(R (R Z6634 u40 40) u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3464,(R (R Z7734 u40 40) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4824 u26 26) u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1873,Z5779,Z1873,Z1873⟩,⟨Z2700,(R (R (R Z6866 u40 40) u68 68) u104 104),Z2700,Z2700⟩,Z3670⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z5025,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2099,Z6066,Z2099,Z2099⟩,⟨(R u122 Z3006 122),(R (R Z7155 u40 40) u104 104),(R u122 Z3006 122),(R u122 Z3006 122)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z941 u20 20),Z5034,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2130 u106 106),(R (R Z6075 u40 40) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R u122 (R Z3016 u106 106) 122) u126 126),(R (R (R Z7195 u40 40) u82 82) u104 104),(R (R u122 (R Z3016 u106 106) 122) u126 126),(R (R u122 (R Z3016 u106 106) 122) u126 126)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4334 u87 87),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1356,(R Z5495 u87 87),Z1356,Z1356⟩,⟨Z2287,Z6414,Z2287,Z2287⟩,⟨(R u63 Z3241 63),Z7597,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u42 Z463 42),Z4572,(R u42 Z463 42),(R u42 Z463 42)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5583 u26 26) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2519 49),(R (R Z6640 u40 40) u104 104),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3491,(R (R Z7741 u40 40) u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u78 Z703 78),(R Z4839 u72 72),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1896,(R Z5785 u126 126),Z1896,Z1896⟩,⟨Z2724,(R Z6884 u82 82),Z2724,Z2724⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4002 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1059 86),(R (R Z5425 u26 26) u87 87),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R (R u42 Z2159 42) u58 58),(R (R Z6144 u40 40) u104 104),(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨(R u127 Z3057 127),(R Z7246 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z247,(R Z4375 u26 26),Z247,Z247⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5511 u26 26),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2338,(R Z6478 u92 92),Z2338,Z2338⟩,⟨Z3264,(R Z7638 u92 92),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z531 15),Z4696,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1763 u106 106),Z5615,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2540 113),(R Z6722 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3539,(R (R Z7777 u40 40) u104 104),Z3539,Z3539⟩⟩,⟨⟨(R u78 Z722 78),(R Z4958 u87 87),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1930,(R Z5856 u126 126),Z1930,Z1930⟩,⟨Z2765,(R Z6979 u92 92),Z2765,Z2765⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4065 u26 26),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1235,(R (R Z5443 u87 87) u96 96),Z1235,Z1235⟩,⟨Z2238,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2238,Z2238⟩,⟨(R u122 Z3109 122),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨(R u15 Z302 15),Z4422,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1490,(R (R Z5536 u26 26) u96 96),Z1490,Z1490⟩,⟨(R Z2372 u14 14),(R (R Z6544 u40 40) u104 104),(R Z2372 u14 14),(R Z2372 u14 14)⟩,⟨Z3321,(R Z7665 u92 92),Z3321,Z3321⟩⟩,⟨⟨Z580,(R Z4745 u72 72),Z580,Z580⟩,⟨Z1813,(R Z5713 u96 96),Z1813,Z1813⟩,⟨(R u49 Z2597 49),(R (R (R Z6811 u40 40) u68 68) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3589,(R (R Z7821 u40 40) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z749 79),(R Z4977 u26 26),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1960,(R Z5970 u68 68),Z1960,Z1960⟩,⟨(R u127 Z2846 127),Z7014,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3793⟩⟩,⟨⟨⟨Z146,(R Z4118 u126 126),Z146,Z146⟩,⟨Z1283,(R (R Z5462 u87 87) u96 96),Z1283,Z1283⟩,⟨(R u42 Z2256 42),Z6276,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3185,Z7390,Z3185,Z3185⟩⟩,⟨⟨Z406,(R Z4502 u120 120),Z406,Z406⟩,⟨Z1553,(R Z5557 u26 26),Z1553,Z1553⟩,⟨(R Z2475 u40 40),Z6588,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3394,(R (R Z7698 u40 40) u104 104),Z3394,Z3394⟩⟩,⟨⟨Z618,(R (R Z4811 u72 72) u87 87),Z618,Z618⟩,⟨(R Z1844 u40 40),(R (R Z5750 u96 96) u120 120),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2658,(R Z6845 u68 68),Z2658,Z2658⟩,Z3644⟩,⟨⟨(R u79 Z791 79),(R (R Z5009 u96 96) u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2019,(R Z6022 u68 68),Z2019,Z2019⟩,⟨(R Z2935 u58 58),(R Z7108 u92 92),(R Z2935 u58 58),(R Z2935 u58 58)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3884,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z969 u87 87),(R Z5046 u126 126),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2135,Z6090,Z2135,Z2135⟩,⟨(R u63 Z3024 63),(R Z7219 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4352 u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1367,(R Z5499 u87 87),Z1367,Z1367⟩,⟨(R Z2291 u106 106),Z6426,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u127 Z3250 127),Z7607,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z488,(R Z4588 u126 126),Z488,Z488⟩,⟨Z1712,(R Z5587 u96 96),Z1712,Z1712⟩,⟨(R u113 Z2526 113),(R (R Z6646 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3498,(R (R Z7748 u40 40) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u78 Z708 78),(R (R Z4857 u72 72) u96 96),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1901,Z5803,Z1901,Z1901⟩,⟨(R u113 Z2733 113),(R Z6907 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4012 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5429 u26 26) u87 87),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2203,(R Z6182 u82 82),Z2203,Z2203⟩,⟨Z3071,(R Z7251 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R Z270 u22 22),(R Z4383 u26 26),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1447,(R Z5519 u26 26),Z1447,Z1447⟩,⟨Z2345,(R (R Z6505 u40 40) u104 104),Z2345,Z2345⟩,⟨(R u63 Z3268 63),(R (R (R Z7645 u40 40) u92 92) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4716,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1783,Z5630,Z1783,Z1783⟩,⟨(R u49 Z2547 49),(R Z6729 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3553,Z7788,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4963 u87 87) u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1934,(R Z5865 u126 126),Z1934,Z1934⟩,⟨(R Z2776 u22 22),Z6992,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3758⟩⟩,⟨⟨⟨Z88,(R Z4078 u96 96),Z88,Z88⟩,⟨(R Z1259 u26 26),(R Z5448 u87 87),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u42 Z2243 42),(R Z6220 u82 82),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3124,(R Z7285 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z314 15),Z4448,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1496,(R (R Z5540 u26 26) u96 96),Z1496,Z1496⟩,⟨(R u78 Z2389 78),Z6552,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3328,(R (R (R Z7670 u40 40) u92 92) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z586,(R Z4749 u72 72),Z586,Z586⟩,⟨Z1818,(R Z5717 u96 96),Z1818,Z1818⟩,⟨(R u113 Z2621 113),(R (R Z6823 u68 68) u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3614,(R (R Z7827 u40 40) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z753 79),Z4983,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1970,(R Z5991 u68 68),Z1970,Z1970⟩,⟨Z2870,(R (R Z7019 u40 40) u104 104),Z2870,Z2870⟩,Z3809⟩⟩,⟨⟨⟨Z154,(R Z4319 u87 87),Z154,Z154⟩,⟨Z1320,(R Z5468 u87 87),Z1320,Z1320⟩,⟨Z2260,(R Z6302 u92 92),Z2260,Z2260⟩,⟨Z3197,Z7450,Z3197,Z3197⟩⟩,⟨⟨(R u1 Z426 1),(R Z4520 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5565 u26 26) u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2479 u40 40),(R (R Z6603 u40 40) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3417,(R (R Z7712 u40 40) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z633 15),(R (R (R Z4815 u26 26) u72 72) u96 96),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1858,Z5759,Z1858,Z1858⟩,⟨(R Z2671 u20 20),(R Z6851 u68 68),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3651⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5017,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2028 u104 104),(R Z6036 u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R (R Z7130 u40 40) u104 104),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3934,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1037,(R Z5054 u120 120),Z1037,Z1037⟩,⟨(R u42 Z2141 42),Z6108,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u63 Z3035 63),(R (R Z7228 u82 82) u92 92),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4358 u87 87) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1389 u92 92),(R (R Z5503 u87 87) u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2300,(R Z6454 u92 92),Z2300,Z2300⟩,⟨(R u127 Z3254 127),(R (R Z7614 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u78 Z502 78),Z4632,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u42 Z1730 42),(R Z5603 u96 96),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u113 Z2530 113),Z6660,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3506,(R (R Z7752 u40 40) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u78 Z713 78),(R Z4868 u72 72),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1913,(R Z5810 u126 126),Z1913,Z1913⟩,⟨(R u113 Z2744 113),(R Z6913 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4032 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5433 u87 87),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2214,(R Z6194 u82 82),Z2214,Z2214⟩,⟨Z3091,(R Z7255 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u86 (R u78 Z281 78) 86),(R Z4398 u26 26),(R u86 (R u78 Z281 78) 86),(R u86 (R u78 Z281 78) 86)⟩,⟨Z1456,(R Z5523 u26 26),Z1456,Z1456⟩,⟨Z2351,Z6534,Z2351,Z2351⟩,⟨(R u63 Z3272 63),(R Z7649 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4736 u72 72) u87 87),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1789,(R Z5658 u96 96),Z1789,Z1789⟩,⟨(R u122 (R u113 Z2569 113) 122),(R (R (R Z6752 u68 68) u82 82) u92 92),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3560,(R (R Z7799 u40 40) u104 104),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z741 15),(R Z4967 u26 26),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1944,(R Z5907 u92 92),Z1944,Z1944⟩,⟨(R u86 Z2789 86),Z6997,(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4086,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1265,(R Z5452 u87 87),Z1265,Z1265⟩,⟨Z2247,(R Z6248 u92 92),Z2247,Z2247⟩,⟨(R u63 Z3139 63),Z7348,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4466 u126 126),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1504,(R Z5547 u26 26),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6570,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3359,(R Z7678 u92 92),Z3359,Z3359⟩⟩,⟨⟨Z595,(R (R Z4801 u72 72) u87 87),Z595,Z595⟩,⟨Z1826,(R (R Z5722 u96 96) u120 120),Z1826,Z1826⟩,⟨(R u113 Z2632 113),(R (R (R Z6832 u40 40) u68 68) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3618,Z7846,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z763 15),(R Z4990 u126 126),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1975,(R Z6000 u68 68),Z1975,Z1975⟩,⟨(R (R Z2884 u24 24) u40 40),Z7032,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3826⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4323 u87 87),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1335 u82 82) u92 92),(R (R Z5472 u87 87) u126 126),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2273,Z6318,Z2273,Z2273⟩,⟨Z3201,(R (R Z7469 u40 40) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z441 65),(R Z4538 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1629,(R Z5575 u26 26),Z1629,Z1629⟩,⟨(R Z2502 u104 104),(R (R Z6630 u40 40) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3436,(R (R Z7716 u40 40) u104 104),Z3436,Z3436⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R (R Z4821 u26 26) u72 72),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5776 u120 120),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u84 Z2689 84),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3661⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z5021,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u42 Z2086 42),(R Z6054 u92 92),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u113 Z2956 113),(R (R Z7138 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3992 u72 72) u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1046 u22 22),(R (R Z5419 u26 26) u87 87),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u42 Z2149 42),Z6136,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u127 Z3049 127),(R (R Z7235 u82 82) u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4367 u87 87) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1400,(R (R (R Z5507 u87 87) u120 120) u126 126),Z1400,Z1400⟩,⟨Z2319,(R (R (R Z6466 u40 40) u92 92) u104 104),Z2319,Z2319⟩,⟨(R u127 Z3259 127),(R Z7633 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4684 u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1759 u106 106),Z5608,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2535 113),Z6702,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3522,Z7764,Z3522,Z3522⟩⟩,⟨⟨(R u78 Z718 78),(R Z4954 u87 87),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1922,(R Z5816 u126 126),Z1922,Z1922⟩,⟨Z2755,(R (R Z6964 u40 40) u104 104),Z2755,Z2755⟩,Z3730⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4046 u72 72) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1151 u24 24),(R Z5439 u87 87),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2223,(R Z6202 u82 82),Z2223,Z2223⟩,⟨(R u122 Z3099 122),(R Z7268 u82 82),(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4412 u26 26) u120 120),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1470,(R Z5530 u26 26),Z1470,Z1470⟩,⟨(R u42 Z2359 42),Z6540,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u126 126),(R Z7655 u92 92),(R (R (R Z3316 u96 96) u120 120) u126 126),(R (R (R Z3316 u96 96) u120 120) u126 126)⟩⟩,⟨⟨Z568,(R (R Z4740 u72 72) u96 96),Z568,Z568⟩,⟨Z1798,Z5675,Z1798,Z1798⟩,⟨(R u122 (R u113 Z2575 113) 122),(R (R Z6759 u68 68) u82 82),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3581,Z7813,Z3581,Z3581⟩⟩,⟨⟨(R u79 Z745 79),(R Z4973 u26 26),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1956,(R Z5954 u68 68),Z1956,Z1956⟩,⟨(R u63 Z2814 63),Z7007,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4100,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1273,(R (R Z5458 u87 87) u96 96),Z1273,Z1273⟩,⟨Z2252,(R (R Z6266 u40 40) u104 104),Z2252,Z2252⟩,⟨(R u127 Z3164 127),(R (R Z7370 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4476,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u86 Z1531 86),(R Z5551 u26 26),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6576 u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3375,Z7692,Z3375,Z3375⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4807 u72 72) u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1833,(R (R Z5746 u96 96) u126 126),Z1833,Z1833⟩,⟨(R u113 Z2636 113),(R Z6839 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3633⟩,⟨⟨(R u15 Z767 15),(R Z5003 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2001 u40 40),(R Z6006 u68 68),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2927 49),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3830⟩⟩,⟨⟨⟨Z194,(R (R Z4327 u87 87) u96 96),Z194,Z194⟩,⟨Z1349,(R Z5479 u87 87),Z1349,Z1349⟩,⟨Z2277,(R Z6403 u92 92),Z2277,Z2277⟩,⟨(R u63 Z3233 63),(R Z7568 u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4550 u96 96) u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5579 u26 26),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2509 49),(R (R Z6635 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3465,Z7735,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4825 u26 26) u72 72) u126 126),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1887,(R Z5780 u120 120),Z1887,Z1887⟩,⟨(R u49 Z2705 49),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3672⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z5026 u120 120),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2109,Z6068,Z2109,Z2109⟩,⟨(R (R u122 (R Z3012 u106 106) 122) u126 126),(R (R Z7156 u40 40) u104 104),(R (R u122 (R Z3012 u106 106) 122) u126 126),(R (R u122 (R Z3012 u106 106) 122) u126 126)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3881,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z951 84),(R Z5035 u126 126),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2131 u106 106),(R (R Z6076 u40 40) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R u122 (R Z3017 u106 106) 122) u126 126),(R Z7200 u82 82),(R (R u122 (R Z3017 u106 106) 122) u126 126),(R (R u122 (R Z3017 u106 106) 122) u126 126)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4335 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1361,(R (R Z5496 u87 87) u120 120),Z1361,Z1361⟩,⟨Z2288,Z6418,Z2288,Z2288⟩,⟨(R u63 Z3247 63),(R (R Z7598 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u42 Z474 42),Z4576,(R u42 Z474 42),(R u42 Z474 42)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5584 u26 26) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2522 49),(R (R Z6642 u40 40) u104 104),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3493,Z7743,Z3493,Z3493⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4849 u72 72) u96 96),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1897,(R Z5786 u120 120),Z1897,Z1897⟩,⟨(R u113 Z2727 113),(R (R Z6894 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4004 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1075 u87 87),(R (R Z5426 u26 26) u87 87),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R (R u42 Z2162 42) u58 58),Z6158,(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R u127 Z3061 127),(R Z7248 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z251,(R (R Z4377 u26 26) u96 96),Z251,Z251⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5512 u26 26),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2342,(R Z6482 u92 92),Z2342,Z2342⟩,⟨(R u63 Z3265 63),(R Z7641 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4700 u120 120),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1765,(R Z5616 u126 126),Z1765,Z1765⟩,⟨(R u49 Z2542 49),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3540,(R (R Z7778 u40 40) u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u78 Z723 78),(R Z4960 u87 87),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1931,Z5858,Z1931,Z1931⟩,⟨Z2767,(R Z6980 u92 92),Z2767,Z2767⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4067 u26 26),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1247,(R Z5444 u87 87),Z1247,Z1247⟩,⟨Z2240,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2240,Z2240⟩,⟨(R u122 Z3111 122),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u122 Z3111 122),(R u122 Z3111 122)⟩⟩,⟨⟨(R u15 Z305 15),Z4424,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1491,(R (R Z5537 u26 26) u96 96),Z1491,Z1491⟩,⟨Z2376,Z6547,Z2376,Z2376⟩,⟨Z3324,(R (R (R Z7667 u40 40) u92 92) u104 104),Z3324,Z3324⟩⟩,⟨⟨Z581,(R Z4746 u72 72),Z581,Z581⟩,⟨Z1814,(R (R Z5714 u96 96) u120 120),Z1814,Z1814⟩,⟨(R u49 Z2598 49),(R (R Z6819 u68 68) u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3591,(R (R Z7823 u40 40) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4978 u26 26) u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1967,(R Z5978 u68 68),Z1967,Z1967⟩,⟨(R u127 Z2849 127),(R (R Z7016 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3794⟩⟩,⟨⟨⟨Z148,(R (R Z4316 u26 26) u87 87),Z148,Z148⟩,⟨Z1285,(R (R (R Z5463 u87 87) u96 96) u126 126),Z1285,Z1285⟩,⟨(R u42 Z2257 42),Z6280,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3186,(R (R (R Z7427 u40 40) u92 92) u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u1 Z414 1),(R Z4517 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5558 u26 26) u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2476 u40 40),Z6590,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3395,Z7700,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4812 u72 72) u87 87) u126 126),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1846,(R (R (R Z5751 u96 96) u120 120) u126 126),Z1846,Z1846⟩,⟨Z2659,(R Z6846 u68 68),Z2659,Z2659⟩,Z3645⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5011 u96 96) u126 126),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2024 u104 104),(R Z6024 u68 68),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u122 (R u113 Z2940 113) 122),(R (R (R Z7111 u40 40) u92 92) u104 104),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3885,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5051 u120 120),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u42 Z2137 42),Z6092,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u63 Z3025 63),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z218,(R Z4353 u87 87),Z218,Z218⟩,⟨Z1381,(R (R Z5500 u87 87) u120 120),Z1381,Z1381⟩,⟨(R Z2292 u106 106),Z6438,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u127 Z3251 127),Z7609,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u78 Z491 78),Z4608,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u42 Z1723 42),(R Z5598 u96 96),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2527 113),(R (R Z6647 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3500,(R (R Z7749 u40 40) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u78 Z709 78),(R Z4859 u72 72),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1905,Z5805,Z1905,Z1905⟩,⟨(R u113 Z2738 113),(R Z6909 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3708⟩⟩,⟨⟨⟨Z35,(R Z4014 u72 72),Z35,Z35⟩,⟨(R u86 Z1112 86),(R (R (R Z5430 u26 26) u87 87) u126 126),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2204,(R Z6184 u82 82),Z2204,Z2204⟩,⟨Z3079,(R Z7252 u82 82),Z3079,Z3079⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R Z4384 u26 26),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1452,(R (R Z5520 u26 26) u126 126),Z1452,Z1452⟩,⟨Z2347,(R (R Z6506 u40 40) u104 104),Z2347,Z2347⟩,⟨(R u63 Z3269 63),(R Z7646 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4720 u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1786,Z5648,Z1786,Z1786⟩,⟨(R u49 Z2548 49),(R (R Z6731 u68 68) u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3555,Z7794,Z3555,Z3555⟩⟩,⟨⟨(R u15 Z732 15),(R Z4964 u87 87),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1941,(R Z5869 u120 120),Z1941,Z1941⟩,⟨(R Z2777 u22 22),Z6993,(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4079 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1260 u26 26),(R Z5449 u87 87),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u42 Z2244 42),(R Z6222 u82 82),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u63 Z3125 63),(R Z7290 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4452,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1497,(R (R (R Z5541 u26 26) u96 96) u126 126),Z1497,Z1497⟩,⟨(R (R Z2395 u106 106) u126 126),Z6558,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3352,(R (R (R Z7671 u40 40) u92 92) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z587,(R (R Z4750 u72 72) u126 126),Z587,Z587⟩,⟨Z1820,(R Z5719 u96 96),Z1820,Z1820⟩,⟨(R u113 Z2622 113),(R (R Z6824 u68 68) u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3615,(R (R Z7828 u40 40) u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z754 79),Z4986,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1972 u104 104),(R Z5994 u68 68),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2880 u40 40),(R (R Z7020 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3813⟩⟩,⟨⟨⟨Z156,(R Z4320 u87 87),Z156,Z156⟩,⟨(R u122 Z1321 122),(R Z5469 u87 87),(R u122 Z1321 122),(R u122 Z1321 122)⟩,⟨Z2261,Z6310,Z2261,Z2261⟩,⟨(R Z3198 u58 58),Z7451,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4524 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5572 u26 26),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2492,(R (R Z6604 u40 40) u104 104),Z2492,Z2492⟩,⟨Z3418,(R (R Z7713 u40 40) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4816 u26 26) u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5760 u126 126),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u84 Z2682 84),(R Z6854 u68 68),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3653⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5018 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2029,Z6040,Z2029,Z2029⟩,⟨(R u113 Z2952 113),Z7132,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3971 u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1038,(R (R Z5055 u120 120) u126 126),Z1038,Z1038⟩,⟨(R u42 Z2143 42),Z6130,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u63 Z3036 63),(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4360 u87 87) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1390 u92 92),(R Z5504 u87 87),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2313,(R Z6458 u92 92),Z2313,Z2313⟩,⟨(R u127 Z3256 127),(R (R Z7615 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4640 u120 120),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1735,(R Z5604 u96 96),Z1735,Z1735⟩,⟨(R u113 Z2531 113),Z6666,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3517,Z7757,Z3517,Z3517⟩⟩,⟨⟨(R u78 Z714 78),(R Z4874 u72 72),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1918,(R Z5813 u126 126),Z1918,Z1918⟩,⟨(R u113 Z2745 113),(R Z6915 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4034 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z5434 u87 87),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2215,(R Z6196 u82 82),Z2215,Z2215⟩,⟨(R Z3092 u58 58),(R (R (R Z7258 u40 40) u82 82) u104 104),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u78 Z282 78),(R Z4401 u26 26),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1464,(R Z5526 u26 26),Z1464,Z1464⟩,⟨(R u42 Z2353 42),Z6536,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u63 Z3273 63),(R Z7650 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4737 u26 26) u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1791,Z5663,Z1791,Z1791⟩,⟨(R u113 Z2570 113),(R (R Z6754 u68 68) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3561,(R (R Z7800 u40 40) u104 104),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4968 u26 26) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1945 u40 40),Z5915,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u86 Z2798 86),Z6998,(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4087,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1267,(R (R Z5453 u87 87) u126 126),Z1267,Z1267⟩,⟨Z2249,Z6251,Z2249,Z2249⟩,⟨(R u63 Z3140 63),(R (R Z7355 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4470 u96 96),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R (R Z1521 u14 14) u22 22) u26 26),(R (R Z5548 u26 26) u120 120),(R (R (R Z1521 u14 14) u22 22) u26 26),(R (R (R Z1521 u14 14) u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6572,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3370,(R Z7685 u92 92),Z3370,Z3370⟩⟩,⟨⟨Z604,(R (R (R Z4802 u72 72) u87 87) u96 96),Z604,Z604⟩,⟨Z1827,(R Z5723 u96 96),Z1827,Z1827⟩,⟨(R u113 Z2633 113),(R Z6834 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3619⟩,⟨⟨(R u15 Z764 15),Z4993,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1976 u104 104),(R (R (R Z6002 u40 40) u68 68) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7034,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3827⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4324 u87 87),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1341,(R Z5475 u87 87),Z1341,Z1341⟩,⟨Z2274,(R (R Z6322 u40 40) u104 104),Z2274,Z2274⟩,⟨(R Z3202 u58 58),(R (R Z7470 u40 40) u104 104),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4540 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1630 u24 24),(R (R Z5576 u26 26) u126 126),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2503,(R (R Z6631 u40 40) u104 104),Z2503,Z2503⟩,⟨Z3437,Z7725,Z3437,Z3437⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R (R Z4822 u26 26) u72 72),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R (R Z1870 u68 68) u104 104),Z5777,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u84 Z2693 84),(R (R (R Z6864 u40 40) u68 68) u104 104),(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3663⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z5023,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u42 Z2087 42),Z6062,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u113 Z2958 113),(R (R Z7145 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3994 u26 26) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1048 u22 22),(R (R (R Z5420 u26 26) u87 87) u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u42 Z2151 42),Z6138,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u127 Z3050 127),(R (R Z7236 u82 82) u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4368 u87 87) u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1401,(R (R Z5508 u87 87) u126 126),Z1401,Z1401⟩,⟨Z2326,(R (R (R Z6467 u40 40) u92 92) u104 104),Z2326,Z2326⟩,⟨(R u127 Z3260 127),(R Z7634 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4688,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1760 u106 106),Z5611,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2536 113),(R Z6713 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3524,Z7766,Z3524,Z3524⟩⟩,⟨⟨(R u78 Z719 78),(R (R Z4955 u87 87) u96 96),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1923,Z5828,Z1923,Z1923⟩,⟨Z2756,(R Z6972 u92 92),Z2756,Z2756⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4048 u72 72) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1153 u24 24),(R (R Z5440 u87 87) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2224,(R Z6204 u82 82),Z2224,Z2224⟩,⟨(R u122 Z3100 122),(R Z7270 u82 82),(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4413 u26 26),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1471,(R (R Z5531 u26 26) u126 126),Z1471,Z1471⟩,⟨(R u42 Z2360 42),(R (R Z6541 u40 40) u104 104),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3317,(R Z7657 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z573,(R Z4741 u72 72),Z573,Z573⟩,⟨Z1799,Z5678,Z1799,Z1799⟩,⟨Z2594,(R Z6773 u68 68),Z2594,Z2594⟩,⟨Z3582,(R (R Z7818 u40 40) u104 104),Z3582,Z3582⟩⟩,⟨⟨(R u79 Z746 79),(R Z4974 u26 26),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1957,(R Z5956 u68 68),Z1957,Z1957⟩,⟨(R u63 Z2815 63),(R (R Z7009 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4108,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1274,(R (R Z5459 u87 87) u96 96),Z1274,Z1274⟩,⟨(R u42 Z2253 42),(R (R Z6267 u40 40) u104 104),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u127 Z3165 127),(R (R Z7378 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4492,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u78 Z1532 78),(R Z5553 u26 26),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6578,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3378,Z7693,Z3378,Z3378⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),(R (R Z4808 u72 72) u87 87),(R (R Z615 u68 68) u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨Z1834,(R (R Z5747 u96 96) u120 120),Z1834,Z1834⟩,⟨Z2647,(R (R (R Z6841 u40 40) u68 68) u104 104),Z2647,Z2647⟩,Z3639⟩,⟨⟨(R u15 Z768 15),(R Z5004 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2002 u40 40),(R Z6008 u68 68),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2929 49),(R Z7047 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4328 u87 87) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1350,(R (R Z5480 u87 87) u126 126),Z1350,Z1350⟩,⟨Z2278,Z6407,Z2278,Z2278⟩,⟨(R u63 Z3234 63),(R (R Z7581 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4552 u96 96) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5580 u26 26) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2510 49),(R (R Z6636 u40 40) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3467,Z7736,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4827 u72 72) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1892,(R Z5782 u126 126),Z1892,Z1892⟩,⟨(R u49 Z2706 49),(R Z6875 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3677⟩,⟨⟨Z917,Z5027,Z917,Z917⟩,⟨Z2122,Z6070,Z2122,Z2122⟩,⟨(R (R u122 Z3013 122) u126 126),Z7161,(R (R u122 Z3013 122) u126 126),(R (R u122 Z3013 122) u126 126)⟩,Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26950 ok26950)
