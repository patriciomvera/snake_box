import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s21810 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1135023667417153620) (lf 90117) (lf 90117)) (node (lf 102266796662930) (lf 1135012667535654958) (lf 102266796662930) (lf 102266796662930)) (node (lf 1794139) (lf 91265370996744) (lf 1794139) (lf 1794139)) (lf 8255266875)) (node (node (lf 14026924173) (lf 9298140883638609985564) (lf 14026924173) (lf 14026924173)) (node (lf 139100905906333) (lf 9150593966940080570422) (lf 139100905906333) (lf 139100905906333)) (node (lf 15101313244) (lf 7453367388276404027404) (lf 15101313244) (lf 15101313244)) (lf 3293461)) (node (node (lf 14698127515) (lf 1116985074618302504) (lf 14698127515) (lf 14698127515)) (node (lf 7047159817) (lf 8855401042256591503444) (lf 7047159817) (lf 7047159817)) (node (lf 7315742763) (lf 846777896424374314) (lf 7315742763) (lf 7315742763)) (lf 3359067)) (node (node (lf 100616656707719) (lf 8265006130714777223212) (lf 100616656707719) (lf 100616656707719)) (node (lf 63228026200147) (lf 105014501244966) (lf 63228026200147) (lf 63228026200147)) (node (lf 16443662515) (lf 8560199085085080240196) (lf 16443662515) (lf 16443662515)) (lf 819747495654899752))) (node (node (node (lf 4630618117) (lf 756690502795198492) (lf 4630618117) (lf 4630618117)) (node (lf 93696104730989123407855638) (lf 1008923970718318638) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 108864268189704) (lf 68725987057755) (lf 68725987057755)) (lf 14020102025499227619420)) (node (node (lf 12013723795) (lf 9150359772062875484200) (lf 12013723795) (lf 12013723795)) (node (lf 106115624304824) (lf 7896134310629814681664) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315726437) (lf 8117477196528920117260) (lf 7315726437) (lf 7315726437)) (lf 3326251)) (node (node (lf 121506572230805) (lf 9298239969427482083368) (lf 121506572230805) (lf 121506572230805)) (node (lf 51132458688581) (lf 9298239996915272777818) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930605) (lf 9003056036550084984874) (lf 68727060930605) (lf 68727060930605)) (lf 3211625)) (node (node (lf 127555698237606) (lf 9298086849239174463532) (lf 127555698237606) (lf 127555698237606)) (node (lf 64327403610195) (lf 12819333208) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104933028083) (lf 8707908145663846449220) (lf 139104933028083) (lf 139104933028083)) (lf 107215269134382))) (node (node (node (lf 891803995751956615) (lf 9150359765465805717532) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 66524279119913) (lf 105558217064500) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718491165) (lf 936857579513495560) (lf 68725718491165) (lf 68725718491165)) (lf 1056887)) (node (node (lf 14295408773) (lf 927833887449972776) (lf 14295408773) (lf 14295408773)) (node (lf 116561454579844) (lf 8265123235300205346880) (lf 116561454579844) (lf 116561454579844)) (node (lf 7449927719) (lf 882786896731209748) (lf 7449927719) (lf 7449927719)) (lf 3391803)) (node (node (lf 1269911) (lf 864785690750517292) (lf 1269911) (lf 1269911)) (node (lf 1695823) (lf 860268902083624972) (lf 1695823) (lf 1695823)) (node (lf 1135039063399366828) (lf 8707908139066776682552) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3449251)) (node (node (lf 11611234445) (lf 9150666019036560490540) (lf 11611234445) (lf 11611234445)) (node (lf 102762089264516544363790356) (lf 1004417079401119814) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986667575) (lf 990902974870650954) (lf 7986667575) (lf 7986667575)) (lf 878307492936286266))) (node (node (node (lf 42333143932939) (lf 864776895462899740) (lf 42333143932939) (lf 42333143932939)) (node (lf 138001394393243) (lf 1117015860944044084) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135030266232471708) (lf 1099005860212703240) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 8658067553)) (node (node (lf 12349259924) (lf 7822257249148155150376) (lf 12349259924) (lf 12349259924)) (node (lf 4765294601) (lf 1080983764853276748) (lf 4765294601) (lf 4765294601)) (node (lf 66528037642281) (lf 936852087726800934) (lf 66528037642281) (lf 66528037642281)) (lf 3244363)) (node (node (lf 11611218053) (lf 8043600165833586163756) (lf 11611218053) (lf 11611218053)) (node (lf 62127843434573) (lf 860278798225293332) (lf 62127843434573) (lf 62127843434573)) (node (lf 111225898279995991999184976) (lf 990906279848018000) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3473791)) (node (node (lf 4362444841) (lf 927841584031383598) (lf 4362444841) (lf 4362444841)) (node (lf 65426915254355) (lf 134153237332056) (lf 65426915254355) (lf 65426915254355)) (lf 113643749955258445950812216) (lf 119859854393420)))) (node (node (node (node (lf 1204357) (lf 1117010368419266646) (lf 1204357) (lf 1204357)) (node (lf 1089973376620322962) (lf 131948912148526) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 104576584825608357357895706) (lf 891806189405683720) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16980599003)) (node (node (lf 1704078) (lf 774711497971826728) (lf 1704078) (lf 1704078)) (node (lf 1135011022429847708) (lf 8265069188806141919290) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1892581) (lf 8117450174931155845132) (lf 1892581) (lf 1892581)) (lf 3391773)) (node (node (lf 14698111115) (lf 9150512894450206359592) (lf 14698111115) (lf 14698111115)) (node (lf 43435877294091) (lf 9298140914424935563348) (lf 43435877294091) (lf 43435877294091)) (node (lf 15906726091) (lf 1062952877561839658) (lf 15906726091) (lf 15906726091)) (lf 3375457)) (node (node (lf 126455112851590) (lf 927836086473424940) (lf 126455112851590) (lf 126455112851590)) (node (lf 120410953392339) (lf 105015978311722) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315699) (lf 8560226106682844512324) (lf 16846315699) (lf 16846315699)) (lf 107213926858796))) (node (node (node (lf 13221601413) (lf 7822176177757792567324) (lf 13221601413) (lf 13221601413)) (node (lf 135802102669479) (lf 1080983764853276718) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605901) (lf 127555966140424) (lf 68725718605901) (lf 68725718605901)) (lf 139105067245789)) (node (node (lf 14161436819) (lf 837761893560336424) (lf 14161436819) (lf 14161436819)) (node (lf 565315) (lf 9298086860234290741312) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 8707800028486463782924) (lf 15906709733) (lf 15906709733)) (lf 3162419)) (node (node (lf 121508719730837) (lf 837764092583591980) (lf 121508719730837) (lf 121508719730837)) (node (lf 51132458688525) (lf 9298276029010826690656) (lf 51132458688525) (lf 51132458688525)) (node (lf 110016382146554406048989228) (lf 1062952878501363768) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3285391)) (node (node (lf 102815948431499) (lf 9150539918246993887276) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327135158341) (lf 129757338894444) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641205973) (lf 8117477228414757322822) (lf 136905641205973) (lf 136905641205973)) (lf 131954482479150))) (node (node (node (lf 5033271307) (lf 837755296490569756) (lf 5033271307) (lf 5033271307)) (node (lf 12953526441) (lf 1008911876090232884) (lf 12953526441) (lf 12953526441)) (node (lf 139103053766869) (lf 1098987168514752520) (lf 139103053766869) (lf 139103053766869)) (lf 2056439)) (node (node (lf 5838921751) (lf 1134999473396023336) (lf 5838921751) (lf 5838921751)) (node (lf 5839118407) (lf 9298167925027583557696) (lf 5839118407) (lf 5839118407)) (node (lf 16577798375) (lf 945837291514511380) (lf 16577798375) (lf 16577798375)) (lf 3350935)) (node (node (lf 1237135) (lf 963864884029063212) (lf 1237135) (lf 1237135)) (node (lf 114912858300559) (lf 1004396184787566604) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449731119) (lf 909834889485434948) (lf 7449731119) (lf 7449731119)) (lf 3219847)) (node (node (lf 15906349229) (lf 102258474123310) (lf 15906349229) (lf 15906349229)) (node (lf 121510330785941) (lf 111063492919370) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130743) (lf 9003074068540780544074) (lf 16712130743) (lf 16712130743)) (lf 107215269232704))) (node (node (node (lf 81000834017453136196747268) (lf 9150449837458353291292) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 9224227824150620029098) (lf 7600923349557583544374) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778319) (lf 7231871351402665394188) (lf 778319) (lf 778319)) (lf 8658034753)) (node (node (lf 1507478) (lf 864783492532666408) (lf 1507478) (lf 1507478)) (node (lf 7047159879) (lf 1117015860944044108) (lf 7047159879) (lf 7047159879)) (node (lf 136905372803303) (lf 9002893904764476096550) (lf 136905372803303) (lf 136905372803303)) (lf 3408207)) (node (node (lf 15302230184) (lf 9297978762848117375020) (lf 15302230184) (lf 15302230184)) (node (lf 6510223437) (lf 882810540257738772) (lf 6510223437) (lf 6510223437)) (node (lf 132507057856721) (lf 1099005865044639848) (lf 132507057856721) (lf 132507057856721)) (lf 878296495806578716)) (node (node (lf 1369155862459154472) (lf 102259682132014) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 999917328870719638) (lf 1099008064269221996) (lf 999917328870719638) (lf 999917328870719638)) (lf 136905775456441) (lf 138546787221539)))) (node (node (node (node (lf 1597575) (lf 1135026965952036954) (lf 1597575) (lf 1597575)) (node (lf 1387172460663054386) (lf 1008919572671741998) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 9224371956933029675210) (lf 882803388063301640) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 16846250203)) (node (node (lf 1812111379) (lf 7084324435803647606824) (lf 1812111379) (lf 1812111379)) (node (lf 516155) (lf 954868679756578880) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 7453376395475658784780) (lf 1925351) (lf 1925351)) (lf 3359007)) (node (node (lf 51129237020685) (lf 9298113868637915480104) (lf 51129237020685) (lf 51129237020685)) (node (lf 1053962173398212802) (lf 8265123247394833252438) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250187) (lf 7748515309948968140842) (lf 16846250187) (lf 16846250187)) (lf 3490145)) (node (node (lf 2751782921) (lf 1080958476085723180) (lf 2751782921) (lf 2751782921)) (node (lf 133605361377491) (lf 1044957720505810986) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727329415221) (lf 8560235113882099269700) (lf 68727329415221) (lf 68727329415221)) (lf 878307491996762156))) (node (node (node (lf 2617319431) (lf 774704900902060060) (lf 2617319431) (lf 2617319431)) (node (lf 9076653868811560468630) (lf 1117015860944044078) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057749) (lf 909834881834975240) (lf 68725987057749) (lf 68725987057749)) (lf 139104664527069)) (node (node (lf 46732801122309) (lf 954855485616799784) (lf 46732801122309) (lf 46732801122309)) (node (lf 1614019) (lf 8855392024062220468288) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 1044912086343942156) (lf 16443613413) (lf 16443613413)) (lf 3424565)) (node (node (lf 990895282651873420) (lf 954857684640055340) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 59928820162573) (lf 122604941836296) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091621) (lf 9002893914660080746552) (lf 139104396091621) (lf 139104396091621)) (lf 3482023)) (node (node (lf 1053944578930204810) (lf 9150548925446248644652) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 64327403610181) (lf 1004411581708681284) (lf 64327403610181) (lf 64327403610181)) (node (lf 1117027414004498644) (lf 1044943972181147718) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 123158389325876))) (node (node (node (lf 11476770955) (lf 1116978477548290076) (lf 11476770955) (lf 11476770955)) (node (lf 1116998273120780456) (lf 123151745384500) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 123709890928797) (lf 114355115524104) (lf 123709890928797) (lf 123709890928797)) (lf 2023663)) (node (node (lf 1499287) (lf 7600878305864728363048) (lf 1499287) (lf 1499287)) (node (lf 1035945575865442498) (lf 963883575726948428) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911015) (lf 1062930883168370708) (lf 16040911015) (lf 16040911015)) (lf 3522881)) (node (node (lf 1826959) (lf 1116987273641361452) (lf 1826959) (lf 1826959)) (node (lf 8781650092566125297862) (lf 105012756414476) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943823) (lf 1044942878306795588) (lf 16040943823) (lf 16040943823)) (lf 3441021)) (node (node (lf 3154468903) (lf 116553870114862) (lf 3154468903) (lf 3154468903)) (node (lf 134705007206549) (lf 115461539430482) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577781943) (lf 9003074072938827055186) (lf 16577781943) (lf 16577781943)) (lf 981891934036115520))) (node (node (node (lf 11610988677) (lf 1116978477548535836) (lf 11610988677) (lf 11610988677)) (node (lf 106115557187757) (lf 8265006136212335362102) (lf 106115557187757) (lf 106115557187757)) (node (lf 1827023) (lf 846777894411108364) (lf 1827023) (lf 1827023)) (lf 3162371)) (node (node (lf 1946378251) (lf 8265006128515753967656) (lf 1946378251) (lf 1946378251)) (node (lf 7047094341) (lf 9150539936938691559502) (lf 7047094341) (lf 7047094341)) (node (lf 1117024664621465828) (lf 936839987864404006) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3539279)) (node (node (lf 1368103) (lf 8855274919476792344620) (lf 1368103) (lf 1368103)) (node (lf 132506252353743) (lf 105013293285396) (lf 132506252353743) (lf 132506252353743)) (node (lf 132506990739664) (lf 891820484265033796) (lf 132506990739664) (lf 132506990739664)) (lf 963877533110681628)) (node (node (lf 32439284441139) (lf 105558217064494) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973401685) (lf 76971719622664) (lf 5973401685) (lf 5973401685)) (lf 136905708437688) (lf 1008919579315667022)))) (node (node (node (node (lf 873778601320824964) (lf 1117024662070427760) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 31339772796967) (lf 1008922871206674478) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 101160975794184) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 68727732084845)) (node (node (lf 10134659219) (lf 7895981175048344272936) (lf 10134659219) (lf 10134659219)) (node (lf 1564859) (lf 1080969471202000960) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 8707754992490189996044) (lf 1925315) (lf 1925315)) (lf 3309863)) (node (node (lf 10478164982626875817996) (lf 9298140890235679752232) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8634058124478159274122) (lf 9150593984532266614870) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722712141) (lf 891806190613872682) (lf 62129722712141) (lf 62129722712141)) (lf 3195235)) (node (node (lf 12416524455) (lf 7896134299634698403884) (lf 12416524455) (lf 12416524455)) (node (lf 8929206032956583854226) (lf 105015978426424) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727329300533) (lf 1044942872669519940) (lf 68727329300533) (lf 68727329300533)) (lf 1080958476085461027))) (node (node (node (lf 13355835527) (lf 774704902915325980) (lf 13355835527) (lf 13355835527)) (node (lf 66524279136309) (lf 1135043453861691438) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057693) (lf 1044942872669356040) (lf 68725987057693) (lf 68725987057693)) (lf 1139548161054703804)) (node (node (lf 10537312403) (lf 1134999473395974184) (lf 10537312403) (lf 10537312403)) (node (lf 1613893) (lf 8265105220901695832128) (lf 1613893) (lf 1613893)) (node (lf 2007269) (lf 8707908114877520871436) (lf 2007269) (lf 2007269)) (lf 3424567)) (node (node (lf 221207) (lf 1080958476085477420) (lf 221207) (lf 221207)) (node (lf 59929625468941) (lf 108864469516296) (lf 59929625468941) (lf 59929625468941)) (node (lf 9298240007368016167084) (lf 9002920936257845018680) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3252619)) (node (node (lf 7315234859) (lf 9298140892434703007788) (lf 7315234859) (lf 7315234859)) (node (lf 51132995510293) (lf 1044942878508122180) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147507) (lf 8117504252211544850506) (lf 8121147507) (lf 8121147507)) (lf 878307492667850806))) (node (node (node (lf 11476885643) (lf 7084369465202851627036) (lf 11476885643) (lf 11476885643)) (node (lf 11585104751532957843482) (lf 1117005965339246644) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1008927827197329564) (lf 127550328864776) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 1958079)) (node (node (lf 12282159239) (lf 9150404808059149271080) (lf 12282159239) (lf 12282159239)) (node (lf 8486466157489704943750) (lf 1008923970718318668) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 9002812839971183280166) (lf 1908841) (lf 1908841)) (lf 3260741)) (node (node (lf 6510092321) (lf 819749695282135084) (lf 6510092321) (lf 6510092321)) (node (lf 8781650092016033906830) (lf 1044957718492545036) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194665) (lf 108864268337222) (lf 7584194665) (lf 7584194665)) (lf 3359103)) (node (node (lf 7583686701) (lf 138546787024942) (lf 7583686701) (lf 7583686701)) (node (lf 1098995421161226388) (lf 122610311200856) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 66528306077753) (lf 9003074085033454960744) (lf 66528306077753) (lf 66528306077753)) (lf 1135014321366990912))) (node (node (node (lf 5301985295) (lf 9150512887853136592924) (lf 5301985295) (lf 5301985295)) (node (lf 139100906021021) (lf 1080963973643862070) (lf 139100906021021) (lf 139100906021021)) (node (lf 106389051217826615441096736) (lf 1044938477039058956) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3326211)) (node (node (lf 6107389979) (lf 927833887450169384) (lf 6107389979) (lf 6107389979)) (node (lf 7046995977) (lf 8265123242996786741326) (lf 7046995977) (lf 7046995977)) (node (lf 1117024664621465768) (lf 7674647268860702900266) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3490133)) (node (node (lf 56628003266567) (lf 7600923344060025405484) (lf 56628003266567) (lf 56628003266567)) (node (lf 131956429430990) (lf 1099000914557960212) (lf 131956429430990) (lf 131956429430990)) (node (lf 7718199347) (lf 7674755369545411149892) (lf 7718199347) (lf 7718199347)) (lf 774711497837576227)) (node (node (lf 102816619585683) (lf 981890277923356718) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510288981) (lf 81369766199304) (lf 6510288981) (lf 6510288981)) (lf 8389615731) (lf 981901280086278228))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 981902379597906006) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 133053390700723) (lf 113254932774958) (lf 133053390700723) (lf 133053390700723)) (node (lf 51133398278219) (lf 1062940778772611080) (lf 51133398278219) (lf 51133398278219)) (lf 8255135803)) (node (node (lf 1163404) (lf 9150593952646429409308) (lf 1163404) (lf 1163404)) (node (lf 864795044787617948) (lf 9150666024534118629430) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123709958095056) (lf 7674728317161321299980) (lf 123709958095056) (lf 123709958095056)) (lf 3326229)) (node (node (lf 12550627475) (lf 1134999473396219944) (lf 12550627475) (lf 12550627475)) (node (lf 1663051) (lf 9150548947436481200212) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 882808892466692138) (lf 7181262891) (lf 7181262891)) (lf 3391835)) (node (node (lf 127005875298439) (lf 8855301941074556616748) (lf 127005875298439) (lf 127005875298439)) (node (lf 50033483997203) (lf 1044940128051331110) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577880275) (lf 8707773037675025088580) (lf 16577880275) (lf 16577880275)) (lf 878307491728326696))) (node (node (node (lf 4630683653) (lf 6715371533333206204444) (lf 4630683653) (lf 4630683653)) (node (lf 93696104730989123407757334) (lf 1117010363385823278) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 111063291478024) (lf 53332555816989) (lf 53332555816989)) (lf 14020102025499227553884)) (node (node (lf 14161207443) (lf 9297933724652820332584) (lf 14161207443) (lf 14161207443)) (node (lf 12953567420) (lf 8043708263219759530048) (lf 12953567420) (lf 12953567420)) (node (lf 7852630117) (lf 8560199054298754662412) (lf 7852630117) (lf 7852630117)) (lf 3359023)) (node (node (lf 103914386186381) (lf 9298275998224501112872) (lf 103914386186381) (lf 103914386186381)) (node (lf 59928551710789) (lf 9298276025712291807322) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722466349) (lf 7674728338052042227762) (lf 62129722466349) (lf 62129722466349)) (lf 3178861)) (node (node (lf 32438747504683) (lf 7896161321232462676012) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933972369429) (lf 122610311987292) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104664576213) (lf 9003056050843736145988) (lf 139104664576213) (lf 139104664576213)) (lf 13086851118))) (node (node (node (lf 2751537159) (lf 9297933718055750565916) (lf 2751537159) (lf 2751537159)) (node (lf 12953526455) (lf 927847081589604404) (lf 12953526455) (lf 12953526455)) (node (lf 123709890978005) (lf 108857557303304) (lf 123709890978005) (lf 123709890978005)) (lf 1056863)) (node (node (lf 954848892909928580) (lf 963862685005807656) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125357547602052) (lf 9150566950839874437184) (lf 125357547602052) (lf 125357547602052)) (node (lf 7986798631) (lf 8117450179329202356244) (lf 7986798631) (lf 7986798631)) (lf 3440955)) (node (node (lf 1269903) (lf 94563100688428) (lf 1269903) (lf 1269903)) (node (lf 100949364644900102929465358) (lf 1004384090159480844) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 9003056044246666379320) (lf 1957999) (lf 1957999)) (lf 3506553)) (node (node (lf 103915460059277) (lf 9298239971626505338924) (lf 103915460059277) (lf 103915460059277)) (node (lf 102762974726248130400518164) (lf 108864469663814) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712130803) (lf 1062960569982320714) (lf 16712130803) (lf 16712130803)) (lf 954870335869190202))) (node (node (node (lf 42333143932933) (lf 7600923335263932383260) (lf 42333143932933) (lf 42333143932933)) (node (lf 138001260109995) (lf 1117024657037197364) (lf 138001260109995) (lf 138001260109995)) (node (lf 794719) (lf 1099008059235991560) (lf 794719) (lf 794719)) (lf 8658067521)) (node (node (lf 1228948) (lf 8264979106917989695528) (lf 1228948) (lf 1228948)) (node (lf 5973352519) (lf 1117012562409111628) (lf 5973352519) (lf 5973352519)) (node (lf 7584161833) (lf 7453367402570055188518) (lf 7584161833) (lf 7584161833)) (lf 3342667)) (node (node (lf 15369347241) (lf 8264961094718503436332) (lf 15369347241) (lf 15369347241)) (node (lf 6510223439) (lf 1004393986301149204) (lf 6510223439) (lf 6510223439)) (node (lf 132507192107241) (lf 1098992670905106512) (lf 132507192107241) (lf 132507192107241)) (lf 3506559)) (node (node (lf 7583670313) (lf 1008906378532012078) (lf 7583670313) (lf 7583670313)) (node (lf 103367511432038939215151126) (lf 1044957723861254236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 113643491687329514818043960) (lf 123158389325900)))) (node (node (node (node (lf 1597573) (lf 1135024766928781398) (lf 1597573) (lf 1597573)) (node (lf 64325255864371) (lf 136347495530542) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733439179) (lf 93464394285064) (lf 121510733439179) (lf 121510733439179)) (lf 16980598971)) (node (node (lf 1704076) (lf 774711498374479912) (lf 1704076) (lf 1704076)) (node (lf 1135012671898615964) (lf 8265105217603160948794) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1925349) (lf 8560172032700990390284) (lf 1925349) (lf 1925349)) (lf 3440925)) (node (node (lf 14698373275) (lf 9298086847040151207976) (lf 14698373275) (lf 14698373275)) (node (lf 99740291179273090748661770) (lf 9150593983432754987092) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726059) (lf 1098981674580869162) (lf 15906726059) (lf 15906726059)) (lf 3408225)) (node (node (lf 1035927981128999046) (lf 954857684640301100) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 133605092925651) (lf 122608164356138) (lf 133605092925651) (lf 133605092925651)) (node (lf 16309182643) (lf 8707800059272789360708) (lf 16309182643) (lf 16309182643)) (lf 878301994438541356))) (node (node (node (lf 1220741) (lf 8264898035527627112476) (lf 1220741) (lf 1220741)) (node (lf 135801968418983) (lf 1117012562409111598) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398229021) (lf 129754989428744) (lf 51133398229021) (lf 51133398229021)) (lf 139105067180253)) (node (node (lf 7748434236364146507923) (lf 864783491727212584) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 581699) (lf 7896161332227578953792) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 945832893468000268) (lf 16443580645) (lf 16443580645)) (lf 3309875)) (node (node (lf 121508719730829) (lf 864785690750468140) (lf 121508719730829) (lf 121508719730829)) (node (lf 59928551710733) (lf 9298276037806919712880) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016824868412175078228012) (lf 1098981675520393272) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3375473)) (node (node (lf 102266125508746) (lf 9298113870836938735660) (lf 102266125508746) (lf 102266125508746)) (node (lf 46734814781461) (lf 134153237921908) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664461525) (lf 8707773038774536716358) (lf 139104664461525) (lf 139104664461525)) (lf 107215269134388))) (node (node (node (lf 5033517067) (lf 864776894657445916) (lf 5033517067) (lf 5033517067)) (node (lf 136902151184553) (lf 1080969471201902644) (lf 136902151184553) (lf 136902151184553)) (node (lf 121510733455517) (lf 111056580591624) (lf 121510733455517) (lf 121510733455517)) (lf 2056431)) (node (node (lf 10256777044238822162438) (lf 6863008542915004121128) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 6912860231) (lf 9150666030031676768320) (lf 6912860231) (lf 6912860231)) (node (lf 15638257863) (lf 8117513229723985657876) (lf 15638257863) (lf 15638257863)) (lf 3408193)) (node (node (lf 1564823) (lf 981879282806980652) (lf 1564823) (lf 1564823)) (node (lf 131405666967751) (lf 860288693293219852) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194347) (lf 936856487249707076) (lf 16175194347) (lf 16175194347)) (lf 3375485)) (node (node (lf 15906218125) (lf 105557411659822) (lf 15906218125) (lf 15906218125)) (node (lf 117112149942421) (lf 1044957722653294666) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880279) (lf 1044949469739286608) (lf 16577880279) (lf 16577880279)) (lf 927848738507571264))) (node (node (node (lf 10537246859) (lf 9298023790048298139676) (lf 10537246859) (lf 10537246859)) (node (lf 9224227824150620029082) (lf 7822284278442500816950) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843423) (lf 6567806579146423091212) (lf 1843423) (lf 1843423)) (lf 8657969249)) (node (node (lf 1507476) (lf 7600923341861002149928) (lf 1507476) (lf 1507476)) (node (lf 5973270537) (lf 1135030259721961548) (lf 5973270537) (lf 5973270537)) (node (lf 136905372803301) (lf 891803991590617126) (lf 136905372803301) (lf 136905372803301)) (lf 3440975)) (node (node (lf 125355869667460) (lf 7084387488397454164012) (lf 125355869667460) (lf 125355869667460)) (node (lf 7583965261) (lf 1004411578487455764) (lf 7583965261) (lf 7583965261)) (node (lf 132507124990184) (lf 1099008064067895404) (lf 132507124990184) (lf 132507124990184)) (lf 878307490923020316)) (node (node (lf 1369155863667130408) (lf 1008908577555300398) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 1108007568553951382) (lf 103363488350216) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 136905641238713) (lf 138551552344140)))) (node (node (node (node (lf 1204363) (lf 1080987068958376032) (lf 1204363) (lf 1204363)) (node (lf 11363716797751741530132) (lf 1117005965339246638) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8191345281055680184474) (lf 891810587452260360) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 16846250171)) (node (node (lf 3422724115) (lf 774711499985092648) (lf 3422724115) (lf 3422724115)) (node (lf 516151) (lf 963875879145537600) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 7748524300655548481548) (lf 1990887) (lf 1990887)) (lf 3440927)) (node (node (lf 10477894764999764770828) (lf 8265105207707556298792) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 981897982089117834) (lf 8855419057754612645974) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846250155) (lf 882798991359115306) (lf 16846250155) (lf 16846250155)) (lf 3514795)) (node (node (lf 7046766631) (lf 1116987273641558060) (lf 7046766631) (lf 7046766631)) (node (lf 120410953375891) (lf 882810542271004722) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867093) (lf 8707809066472044118084) (lf 68727597867093) (lf 68727597867093)) (lf 963877534184423468))) (node (node (node (lf 2617434119) (lf 774704901304713244) (lf 2617434119) (lf 2617434119)) (node (lf 1515577) (lf 1135030259721961518) (lf 1515577) (lf 1515577)) (node (lf 53332555767837) (lf 936856480001851400) (lf 53332555767837) (lf 53332555767837)) (lf 139104664395965)) (node (node (lf 10182981046450943836164) (lf 1008898681950552104) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1630403) (lf 9150539929242110165056) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 1062926485121859596) (lf 15906676933) (lf 15906676933)) (lf 3506485)) (node (node (lf 270363) (lf 963864884029014060) (lf 270363) (lf 270363)) (node (lf 59929625468997) (lf 105014500835336) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057823917) (lf 7674737348549831868472) (lf 132507057823917) (lf 132507057823917)) (lf 3506545)) (node (node (lf 128655344099466) (lf 8265123224305089069100) (lf 128655344099466) (lf 128655344099466)) (node (lf 48933972254741) (lf 945863686705791044) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135041812513980628) (lf 1062958370959065158) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 136347495333923))) (node (node (node (lf 13624254603) (lf 1134992876326207516) (lf 13624254603) (lf 13624254603)) (node (lf 1531963) (lf 131948912148532) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 1044949469739221000) (lf 139103322218653) (lf 139103322218653)) (lf 2023647)) (node (node (lf 1761431) (lf 7822239234749645635624) (lf 1761431) (lf 1761431)) (node (lf 963883583311200390) (lf 963886874261880908) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577781959) (lf 7453286337776762372134) (lf 16577781959) (lf 16577781959)) (lf 3547567)) (node (node (lf 999903581216882830) (lf 1135001672419278892) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 8191291231262545068174) (lf 122604942458892) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911055) (lf 1062957276816310340) (lf 16040911055) (lf 16040911055)) (lf 3473789)) (node (node (lf 91277957943849737030778894) (lf 123151745187886) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134704470204565) (lf 1044957723190165586) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577650871) (lf 1044956066809086040) (lf 16577650871) (lf 16577650871)) (lf 1008913531800387648))) (node (node (node (lf 11611119757) (lf 1134992876326453276) (lf 11611119757) (lf 11611119757)) (node (lf 106115557187741) (lf 8855301946572114755638) (lf 106115557187741) (lf 106115557187741)) (node (lf 1843297) (lf 882808890453426188) (lf 1843297) (lf 1843297)) (lf 3219847)) (node (node (lf 3959660571) (lf 8855301938875533361192) (lf 3959660571) (lf 3959660571)) (node (lf 5436383241) (lf 8043744299713359953998) (lf 5436383241) (lf 5436383241)) (node (lf 9150666052579048063144) (lf 9002947947960004640806) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3227987)) (node (node (lf 30239724216359) (lf 9150422824656682041388) (lf 30239724216359) (lf 30239724216359)) (node (lf 15101206735) (lf 1004423673115541524) (lf 15101206735) (lf 15101206735)) (node (lf 1990771) (lf 8560181070686570725444) (lf 1990771) (lf 1990771)) (lf 981891931620196380)) (node (node (lf 32439150206995) (lf 927847081589604398) (lf 32439150206995) (lf 32439150206995)) (node (lf 6510288983) (lf 1044912086343319560) (lf 6510288983) (lf 6510288983)) (lf 136905708339384) (lf 1080977173353726030)))) (node (node (node (node (lf 872488965) (lf 1135043458626453624) (lf 872488965) (lf 872488965)) (node (lf 30239992635415) (lf 1080980466318344238) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 1044936275599491080) (lf 1810525) (lf 1810525)) (lf 68727329366109)) (node (node (lf 10403094675) (lf 8043555127638289121320) (lf 10403094675) (lf 10403094675)) (node (lf 1564855) (lf 1116998268757835840) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 7674755338759085572108) (lf 1990851) (lf 1990851)) (lf 3326247)) (node (node (lf 10478164980977407000588) (lf 9150593959243499175976) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 44535388921925) (lf 9150666042126304673878) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792478797) (lf 8560181056392919564330) (lf 68726792478797) (lf 68726792478797)) (lf 3228003)) (node (node (lf 15637749927) (lf 8265069181109560524844) (lf 15637749927) (lf 15637749927)) (node (lf 8929206034056095482002) (lf 105015709204536) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329169461) (lf 1062957271447437380) (lf 68727329169461) (lf 68727329169461)) (lf 1080958476085649452))) (node (node (node (lf 11208417415) (lf 7822194192156302082076) (lf 11208417415) (lf 11208417415)) (node (lf 66524816023607) (lf 864791188308672564) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718556749) (lf 1062957271447273480) (lf 68725718556749) (lf 68725718556749)) (lf 1139548161054572732)) (node (node (lf 14295408787) (lf 819747494782468136) (lf 14295408787) (lf 14295408787)) (node (lf 5704884293) (lf 8855401031261475225664) (lf 5704884293) (lf 5704884293)) (node (lf 1876165) (lf 9003074034455920082956) (lf 1876165) (lf 1876165)) (lf 3506487)) (node (node (lf 221199) (lf 1116987273641312300) (lf 221199) (lf 221199)) (node (lf 100344827939109294114947140) (lf 12818513928) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080994218402152620) (lf 7748569360841078079544) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3375481)) (node (node (lf 59926403964941) (lf 8855446056262632734764) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327672045589) (lf 1044957722250641476) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147479) (lf 8707800062571324244042) (lf 8121147479) (lf 8121147479)) (lf 107214598144054))) (node (node (node (lf 13624369291) (lf 819740899189112860) (lf 13624369291) (lf 13624369291)) (node (lf 103916399648939) (lf 1117009263874179124) (lf 103916399648939) (lf 103916399648939)) (node (lf 9298167940976811344028) (lf 129749620555784) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 1126035162746568894)) (node (node (lf 14429642887) (lf 9297978760649094119464) (lf 14429642887) (lf 14429642887)) (node (lf 5436399685) (lf 1080981565829988428) (lf 5436399685) (lf 5436399685)) (node (lf 8121032807) (lf 846777896155938854) (lf 8121032807) (lf 8121032807)) (lf 3293509)) (node (node (lf 319523) (lf 7600878308063751618604) (lf 319523) (lf 319523)) (node (lf 1712209) (lf 1062972117002059788) (lf 1712209) (lf 1712209)) (node (lf 8657969261) (lf 1062958376327938118) (lf 8657969261) (lf 8657969261)) (lf 3383707)) (node (node (lf 4362461225) (lf 837769590141796398) (lf 4362461225) (lf 4362461225)) (node (lf 1098999269653250196) (lf 127556167467096) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 66528305946681) (lf 113262784528460))) (node (node (node (lf 1171595) (lf 8265105201110486532124) (lf 1171595) (lf 1171595)) (node (lf 106115557073053) (lf 8265069186607118663734) (lf 106115557073053) (lf 106115557073053)) (node (lf 106390194929471084095537184) (lf 1062952875548573708) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3350935)) (node (node (lf 10537361555) (lf 954855485617045544) (lf 10537361555) (lf 10537361555)) (node (lf 7047159889) (lf 9150593980134220103758) (lf 7047159889) (lf 7047159889)) (node (lf 1117024664621449384) (lf 801734198066298922) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3359063)) (node (node (lf 56628540137479) (lf 7822284272944942678060) (lf 56628540137479) (lf 56628540137479)) (node (lf 1728595) (lf 860285396503117862) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 7748542345840383574084) (lf 16577896691) (lf 16577896691)) (lf 774711499381112872)) (node (node (lf 133603213631667) (lf 1008911876090232878) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526963769429) (lf 1062930883167813640) (lf 66526963769429) (lf 66526963769429)) (lf 8389615707) (lf 1008922877850550356))))) (node (node (node (node (node (lf 1106053) (lf 1008923977362178134) (lf 1106053) (lf 1106053)) (node (lf 133053122240658) (lf 117653516156974) (lf 133053122240658) (lf 133053122240658)) (node (lf 104575551798932480008470554) (lf 103365501861896) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 16980599027)) (node (node (lf 13959807116) (lf 9150666010240467468316) (lf 13959807116) (lf 13959807116)) (node (lf 1135012671898730668) (lf 9150449853951027707962) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 15101313232) (lf 7748515293456293724172) (lf 15101313232) (lf 15101313232)) (lf 3211543)) (node (node (lf 14698111123) (lf 7822347321140702724136) (lf 14698111123) (lf 14698111123)) (node (lf 50033081294923) (lf 8265123246295321624660) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040960235) (lf 936852087995236394) (lf 16040960235) (lf 16040960235)) (lf 3490139)) (node (node (lf 100066833784966) (lf 9150449846254446313516) (lf 100066833784966) (lf 100066833784966)) (node (lf 50033618214931) (lf 1044957720237375526) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880243) (lf 9002920942854914785348) (lf 16577880243) (lf 16577880243)) (lf 1008913530189774888))) (node (node (node (lf 10000375941) (lf 6862945485923151052828) (lf 10000375941) (lf 10000375941)) (node (lf 101717107957927) (lf 1135024762163740718) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398294605) (lf 114361826410504) (lf 51133398294605) (lf 51133398294605)) (lf 14020102025498824900700)) (node (node (lf 12013756563) (lf 92362466770984) (lf 12013756563) (lf 12013756563)) (node (lf 12953567416) (lf 8265069192104676802624) (lf 12953567416) (lf 12953567416)) (node (lf 7315693637) (lf 8707773006888699510796) (lf 7315693637) (lf 7315693637)) (lf 3178801)) (node (node (lf 103914386137229) (lf 94561490026540) (lf 103914386137229) (lf 103914386137229)) (node (lf 42336231399437) (lf 9150666047623862812768) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792233005) (lf 891810588660383794) (lf 68726792233005) (lf 68726792233005)) (lf 3244397)) (node (node (lf 90068884478223274941366282) (lf 8265096202707324796972) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132995625029) (lf 127556168155240) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028069) (lf 9003074065242245660740) (lf 139104933028069) (lf 139104933028069)) (lf 117660831105070))) (node (node (node (lf 2751537157) (lf 85765397004316) (lf 2751537157) (lf 2751537157)) (node (lf 12416639145) (lf 954868679756480564) (lf 12416639145) (lf 12416639145)) (node (lf 139103322218715) (lf 1044943972181000200) (lf 139103322218715) (lf 139103322218715)) (lf 1007735)) (node (node (lf 1237015) (lf 1008898681950601256) (lf 1237015) (lf 1237015)) (node (lf 1026937276495052932) (lf 9298140903429819285568) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6912794663) (lf 8707745989688981749780) (lf 6912794663) (lf 6912794663)) (lf 3506491)) (node (node (lf 1564827) (lf 927836086473228332) (lf 1564827) (lf 1564827)) (node (lf 100949364644900102929432590) (lf 1004393985764278284) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211023) (lf 9003074058645175894072) (lf 7584211023) (lf 7584211023)) (lf 3539321)) (node (node (lf 130304812884139) (lf 9298276000423524368428) (lf 130304812884139) (lf 130304812884139)) (node (lf 121510330785989) (lf 1044943978019749958) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130791) (lf 8707854105766852788298) (lf 16712130791) (lf 16712130791)) (lf 963877535123947578))) (node (node (node (lf 42334217805837) (lf 7896071240443822080028) (lf 42334217805837) (lf 42334217805837)) (node (lf 138001260109979) (lf 1135043453861691444) (lf 138001260109979) (lf 138001260109979)) (node (lf 778331) (lf 7231790286609372577804) (lf 778331) (lf 778331)) (lf 8658034801)) (node (node (lf 12349259924) (lf 9150422822457658785832) (lf 12349259924) (lf 12349259924)) (node (lf 7047094343) (lf 1135026961187029068) (lf 7047094343) (lf 7047094343)) (node (lf 8121032745) (lf 7674728331454972461094) (lf 8121032745) (lf 8121032745)) (lf 3391821)) (node (node (lf 15369314437) (lf 8855256905078282829868) (lf 15369314437) (lf 15369314437)) (node (lf 7583965263) (lf 1004400583371014164) (lf 7583965263) (lf 7583965263)) (node (lf 132507192107217) (lf 127555966140504) (lf 132507192107217) (lf 132507192107217)) (lf 3539327)) (node (node (lf 7583834157) (lf 1116992771199516718) (lf 7583834157) (lf 7583834157)) (node (lf 103367511432038939215052822) (lf 1062977070374420584) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 113643749955258445145505848) (lf 131954482479180)))) (node (node (node (node (lf 1138823) (lf 1008926176385433690) (lf 1138823) (lf 1138823)) (node (lf 64324987412501) (lf 138546787221550) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733439131) (lf 1044928579017981960) (lf 121510733439131) (lf 121510733439131)) (lf 16846315739)) (node (node (lf 1204243) (lf 6715389554328785485864) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 9150566947541339553850) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 8707745985290935238668) (lf 1990885) (lf 1990885)) (lf 3490077)) (node (node (lf 8043618171440365453450) (lf 8855392010868080934952) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 99740291233316286277107722) (lf 9150666041026793046100) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943819) (lf 7305793452179133595690) (lf 16040943819) (lf 16040943819)) (lf 3440993)) (node (node (lf 126456052375686) (lf 981879282807177260) (lf 126456052375686) (lf 126456052375686)) (node (lf 118211795902611) (lf 882810541734133802) (lf 118211795902611) (lf 118211795902611)) (node (lf 9224480056519836713138) (lf 945863679793578052) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 864785690750451747))) (node (node (node (lf 13221666949) (lf 9150341751067296202780) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651925142) (lf 1135026961187029038) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605853) (lf 134153036005384) (lf 68725718605853) (lf 68725718605853)) (lf 139105067180221)) (node (node (lf 1220629) (lf 92364077383720) (lf 1220629) (lf 1220629)) (node (lf 614467) (lf 8043735284817523802176) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 9002956940865608237068) (lf 15638241477) (lf 15638241477)) (lf 3375413)) (node (node (lf 846763051944411276) (lf 94563100639276) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 59928820162629) (lf 12818571352) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091627) (lf 882806687940509752) (lf 139104396091627) (lf 139104396091627)) (lf 3408241)) (node (node (lf 128655344107691) (lf 8265105209906579554348) (lf 128655344107691) (lf 128655344107691)) (node (lf 64327135158293) (lf 134155385405556) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982863588) (lf 936857580050448454) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 13086851124))) (node (node (node (lf 9597722763) (lf 85767007617052) (lf 9597722763) (lf 9597722763)) (node (lf 16711688377) (lf 1116998268757737524) (lf 16711688377) (lf 16711688377)) (node (lf 139103053766813) (lf 990902974870536200) (lf 139103053766813) (lf 139103053766813)) (lf 2056415)) (node (node (lf 1237139) (lf 7084369471799921393704) (lf 1237139) (lf 1237139)) (node (lf 5302181895) (lf 9298239982621621616704) (lf 5302181895) (lf 5302181895)) (node (lf 15638257831) (lf 8707809040083765051412) (lf 15638257831) (lf 15638257831)) (lf 3440961)) (node (node (lf 1826967) (lf 1008900880973856812) (lf 1826967) (lf 1826967)) (node (lf 114912858267791) (lf 122608164110348) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194343) (lf 945863686504464452) (lf 16175194343) (lf 16175194343)) (lf 3391869)) (node (node (lf 130304812884109) (lf 5100699694) (lf 130304812884109) (lf 130304812884109)) (node (lf 134704470319253) (lf 1062972121162809418) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880247) (lf 8707908152260916215888) (lf 16577880247) (lf 16577880247)) (lf 954870336271843392))) (node (node (node (lf 11610988683) (lf 963856087936237596) (lf 11610988683) (lf 11610988683)) (node (lf 9224227824150619963546) (lf 7896071254737473241142) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 846770197829599244) (lf 1827035) (lf 1827035)) (lf 8657969217)) (node (node (lf 1269787) (lf 7822284270745919422504) (lf 1269787) (lf 1269787)) (node (lf 7047012361) (lf 1117024657037197388) (lf 7047012361) (lf 7047012361)) (node (lf 132506789388457) (lf 8560181054193896308774) (lf 132506789388457) (lf 132506789388457)) (lf 3457359)) (node (node (lf 15302197380) (lf 7822257251347178405932) (lf 15302197380) (lf 15302197380)) (node (lf 62128917192781) (lf 1004413777510744084) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507124990160) (lf 7453376426261984362564) (lf 132507124990160) (lf 132507124990160)) (lf 107212853313564)) (node (node (lf 1369155863667114024) (lf 1116994970222805038) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 1108007568553853078) (lf 882782497342062600) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 136905708437736) (lf 954876383787122766)))) (node (node (node (node (lf 1597579) (lf 1117015865977405536) (lf 1597579) (lf 1597579)) (node (lf 1387172460663054356) (lf 1135020364117164078) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 9224371956933029675162) (lf 97862440861704) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16846119099)) (node (node (lf 5570207763) (lf 7600833269868454576168) (lf 5570207763) (lf 5570207763)) (node (lf 516143) (lf 981890277923455040) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 891789697939456012) (lf 1892547) (lf 1892547)) (lf 3162407)) (node (node (lf 85837127537679366701088780) (lf 9150548923247225389096) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1053955576127045770) (lf 9150566962934502342742) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15772246187) (lf 8560172049193664806954) (lf 15772246187) (lf 15772246187)) (lf 3539297)) (node (node (lf 7046897705) (lf 1135001672419475500) (lf 7046897705) (lf 7046897705)) (node (lf 8043744303020015894674) (lf 105015306551346) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727597867061) (lf 9002956971651933814852) (lf 68727597867061) (lf 68727597867061)) (lf 1008900880973791267))) (node (node (node (lf 4765048839) (lf 6715389547731715719196) (lf 4765048839) (lf 4765048839)) (node (lf 35737953558581) (lf 1117024657037197358) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725987057741) (lf 945863679390810120) (lf 68725987057741) (lf 68725987057741)) (lf 139104127525053)) (node (node (lf 10182981059645083369476) (lf 1080956277062221864) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1663171) (lf 9298113881832055013440) (lf 1663171) (lf 1663171)) (node (lf 1941733) (lf 1098955282677694476) (lf 1941733) (lf 1941733)) (lf 3522869)) (node (node (lf 270359) (lf 981879282806931500) (lf 270359) (lf 270359)) (node (lf 51132458639373) (lf 12819333128) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104396091565) (lf 891813887195267128) (lf 139104396091565) (lf 139104396091565)) (lf 3277173)) (node (node (lf 1417261) (lf 8855419034664868462636) (lf 1417261) (lf 1417261)) (node (lf 64327403610133) (lf 122608700555332) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135043461982748884) (lf 8707854103567829532742) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 136347495456820))) (node (node (node (lf 11476787339) (lf 864776894657495068) (lf 11476787339) (lf 11476787339)) (node (lf 11584834533905444192282) (lf 136347495530548) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 139103053717661) (lf 115454627168264) (lf 139103053717661) (lf 139103053717661)) (lf 2023615)) (node (node (lf 12282159251) (lf 8264961092519480180776) (lf 12282159251) (lf 12282159251)) (node (lf 1035941177349128326) (lf 981901273039798348) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781927) (lf 7674647266661679644710) (lf 16577781927) (lf 16577781927)) (lf 3178821)) (node (node (lf 4362346525) (lf 6863008545114027376684) (lf 4362346525) (lf 4362346525)) (node (lf 8781650092566125297806) (lf 1004423672578670604) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080995317913796814) (lf 1098986073835339844) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3506557)) (node (node (lf 3154485289) (lf 131948911951918) (lf 3154485289) (lf 3154485289)) (node (lf 1098999269653364932) (lf 1062972121699680338) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2039929) (lf 1062977062656868440) (lf 2039929) (lf 2039929)) (lf 1080971125838446656))) (node (node (node (lf 774704907278172292) (lf 7896134290838605381660) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 139101174472891) (lf 9150449851752004452406) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332555800657) (lf 891816089708183564) (lf 53332555800657) (lf 53332555800657)) (lf 3285391)) (node (node (lf 6107144219) (lf 9150449844055423057960) (lf 6107144219) (lf 6107144219)) (node (lf 7047159877) (lf 8265105228598277226574) (lf 7047159877) (lf 7047159877)) (node (lf 1080992019110461608) (lf 9003001991155533185062) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3277139)) (node (node (lf 30239724199943) (lf 9297996777246626889772) (lf 30239724199943) (lf 30239724199943)) (node (lf 16174948559) (lf 1044957719029415956) (lf 16174948559) (lf 16174948559)) (node (lf 7852679251) (lf 8707755023276515573828) (lf 7852679251) (lf 7852679251)) (lf 1008913529384468508)) (node (node (lf 92487031301390908245950482) (lf 954868679756480558) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 66526963769431) (lf 1062926485121237000) (lf 66526963769431) (lf 66526963769431)) (lf 136905574121656) (lf 1135020368882270286)))) (node (node (node (node (lf 4630585349) (lf 6346436651858344083484) (lf 4630585349) (lf 4630585349)) (node (lf 93694038668630720082395158) (lf 1117009263874179118) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332555817045) (lf 1098979471933243400) (lf 53332555817045) (lf 53332555817045)) (lf 114852675792889672658419804)) (node (node (lf 12013707411) (lf 8264916056523206393896) (lf 12013707411) (lf 12013707411)) (node (lf 1581121) (lf 1135012667535753280) (lf 1581121) (lf 1581121)) (node (lf 1089999768121016514) (lf 7748542315054057996300) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3162411)) (node (node (lf 10478164982626875768844) (lf 9298167911833444024360) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 59928820162635) (lf 9298276023513268551766) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129722662989) (lf 936842186887659562) (lf 62129722662989) (lf 62129722662989)) (lf 3309923)) (node (node (lf 128105521160359) (lf 8855364991469339918380) (lf 128105521160359) (lf 128105521160359)) (node (lf 1744981) (lf 122607895248952) (lf 1744981) (lf 1744981)) (node (lf 112434528969722038816768052) (lf 1098986069003272260) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 1080971124496269356))) (node (node (node (lf 13355901063) (lf 8264916049926136627228) (lf 13355901063) (lf 13355901063)) (node (lf 35737953542185) (lf 1116992771199516724) (lf 35737953542185) (lf 35737953542185)) (node (lf 51132995575837) (lf 1098986069003108360) (lf 51132995575837) (lf 51132995575837)) (lf 1139548160517701820)) (node (node (lf 10537312389) (lf 837761893560385576) (lf 10537312389) (lf 10537312389)) (node (lf 97926681115943859833552900) (lf 9150548936441364922432) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 882808890990297108) (lf 7047274567) (lf 7047274567)) (lf 3522871)) (node (node (lf 188431) (lf 1135001672419229740) (lf 188431) (lf 188431)) (node (lf 100344237589254090412032012) (lf 127556167467016) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135039063399415980) (lf 8560226100085774745656) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3408249)) (node (node (lf 7315234829) (lf 9150593961442522431532) (lf 7315234829) (lf 7315234829)) (node (lf 64327135043605) (lf 1062957277017636932) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147447) (lf 8707809069770579001418) (lf 8121147447) (lf 8121147447)) (lf 963877534855512118))) (node (node (node (lf 13624500363) (lf 8264961085922410414108) (lf 13624500363) (lf 13624500363)) (node (lf 103916399648923) (lf 1117010363385823284) (lf 103916399648923) (lf 103916399648923)) (node (lf 1135030266232520860) (lf 134148203937800) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8658067577)) (node (node (lf 14429905047) (lf 837761894768394280) (lf 14429905047) (lf 14429905047)) (node (lf 5973270597) (lf 1117010363385823308) (lf 5973270597) (lf 5973270597)) (node (lf 8121032805) (lf 882808892198256678) (lf 8121032805) (lf 8121032805)) (lf 3342661)) (node (node (lf 352291) (lf 7822239236948668891180) (lf 352291) (lf 352291)) (node (lf 5436465229) (lf 1098983321835044876) (lf 5436465229) (lf 5436465229)) (node (lf 7584194641) (lf 945866985039347786) (lf 7584194641) (lf 7584194641)) (lf 3408255)) (node (node (lf 7583686697) (lf 864791188308672558) (lf 7583686697) (lf 7583686697)) (node (lf 1761367) (lf 127558314950744) (lf 1761367) (lf 1761367)) (lf 66527500640313) (lf 116561319460940))) (node (node (node (lf 1171591) (lf 8855401011470265925660) (lf 1171591) (lf 1171591)) (node (lf 139101174472877) (lf 9150539923744552026166) (lf 139101174472877) (lf 139101174472877)) (node (lf 106390194929471084095471648) (lf 1098981672567603212) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3178765)) (node (node (lf 10537361547) (lf 1008898681950797864) (lf 10537361547) (lf 10537361547)) (node (lf 5973352457) (lf 9298276019115222040654) (lf 5973352457) (lf 5973352457)) (node (lf 1925227) (lf 8707664936990316838954) (lf 1925227) (lf 1925227)) (lf 3424599)) (node (node (lf 88859811084653856798556166) (lf 7896071249239915102252) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50033618231379) (lf 860288695038050342) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846332147) (lf 909834882774548548) (lf 16846332147) (lf 16846332147)) (lf 107213658374184)) (node (node (lf 133602945163411) (lf 1080969471201902638) (lf 133602945163411) (lf 133602945163411)) (node (lf 8120901717) (lf 103365233393672) (lf 8120901717) (lf 8120901717)) (lf 8389615675) (lf 1080980471888609364))))) (node (node (node (node (node (lf 1138821) (lf 1080981571400237142) (lf 1138821) (lf 1138821)) (node (lf 133053390676114) (lf 123151745384494) (lf 133053390676114) (lf 133053390676114)) (node (lf 104576584825608357357961242) (lf 882798990016725000) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16980599019)) (node (node (lf 13959807116) (lf 9298275991627431346204) (lf 13959807116) (lf 13959807116)) (node (lf 1135012671898730652) (lf 1080966172667117626) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 106994141370981130044981282) (lf 882782498684698636) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375389)) (node (node (lf 12550627467) (lf 8265069178910537269288) (lf 12550627467) (lf 12550627467)) (node (lf 58829174317131) (lf 9150566961834990714964) (lf 58829174317131) (lf 58829174317131)) (node (lf 16846266603) (lf 1044938479052324906) (lf 16846266603) (lf 16846266603)) (lf 3318163)) (node (node (lf 126456052383911) (lf 9298023798844391161900) (lf 126456052383911) (lf 126456052383911)) (node (lf 102158438020455122562727954) (lf 1098983323579875366) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315731) (lf 936856480538820676) (lf 16846315731) (lf 16846315731)) (lf 1080971124227833896))) (node (node (node (lf 1155205) (lf 756690504405811228) (lf 1155205) (lf 1155205)) (node (lf 135802102669491) (lf 1008926169741606958) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398294557) (lf 12617187336) (lf 51133398294557) (lf 51133398294557)) (lf 139105067245805)) (node (node (lf 14161240211) (lf 819747494782418984) (lf 14161240211) (lf 14161240211)) (node (lf 1597507) (lf 9150512907644345892928) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 9002920912068589207564) (lf 7852564549) (lf 7852564549)) (lf 3244337)) (node (node (lf 121506572181645) (lf 819749693805674540) (lf 121506572181645) (lf 121506572181645)) (node (lf 59929625469003) (lf 9298240000213807661152) (lf 59929625469003) (lf 59929625469003)) (node (lf 110016824881924623630630988) (lf 882808893406216248) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3309933)) (node (node (lf 90068884532266470469812234) (lf 8855392013067104190508) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327672045651) (lf 127558315638888) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028053) (lf 909835982286176326) (lf 139104933028053) (lf 139104933028053)) (lf 123158389325870))) (node (node (node (lf 2885787659) (lf 819740897712652316) (lf 2885787659) (lf 2885787659)) (node (lf 16711622839) (lf 963875879145439284) (lf 16711622839) (lf 16711622839)) (node (lf 123709890977949) (lf 1062958370958917640) (lf 123709890977949) (lf 123709890977949)) (lf 115457138689183988937637950)) (node (node (lf 3691175943) (lf 1116985074618105896) (lf 3691175943) (lf 3691175943)) (node (lf 1630279) (lf 9150593972437638709312) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 9002893894868871446548) (lf 16040927463) (lf 16040927463)) (lf 3522875)) (node (node (lf 1826971) (lf 954857684640104492) (lf 1826971) (lf 1826971)) (node (lf 131405666967755) (lf 860280996711710732) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584210991) (lf 891820490975920196) (lf 7584210991) (lf 7584210991)) (lf 3187075)) (node (node (lf 12684992653) (lf 100059182432302) (lf 12684992653) (lf 12684992653)) (node (lf 134705007206611) (lf 1044957722384859206) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130775) (lf 8707908148962381332554) (lf 16712130775) (lf 16712130775)) (lf 1008913531397734458))) (node (node (node (lf 9887797121270128132100) (lf 8265006121918684200988) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7010609527555859234970) (lf 864791189114060854) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778327) (lf 846767998806310924) (lf 778327) (lf 778327)) (lf 8658034785)) (node (node (lf 12349259924) (lf 9297996775047603634216) (lf 12349259924) (lf 12349259924)) (node (lf 5436399625) (lf 1080987063388209228) (lf 5436399625) (lf 5436399625)) (node (lf 108807751488355205487820840) (lf 882796792335859750) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3359055)) (node (node (lf 11544100996) (lf 9150404810258172526636) (lf 11544100996) (lf 11544100996)) (node (lf 62128917192783) (lf 105015978131476) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192074449) (lf 1062977068025610344) (lf 132507192074449) (lf 132507192074449)) (lf 107215269134371)) (node (node (lf 7583834153) (lf 1135007169977434158) (lf 7583834153) (lf 7583834153)) (node (lf 1108007568553951430) (lf 1099005867393450088) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 113643749955257345633878072) (lf 136352529055820)))) (node (node (node (node (lf 1204359) (lf 1080983770423492698) (lf 1204359) (lf 1204359)) (node (lf 64325255864341) (lf 954876376337989678) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139035) (lf 103366038798344) (lf 138003542139035) (lf 138003542139035)) (lf 16846315707)) (node (node (lf 1543675923) (lf 6862963506918730334248) (lf 1543675923) (lf 1543675923)) (node (lf 532543) (lf 927847081589702720) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 9002893890470824935436) (lf 1876163) (lf 1876163)) (lf 3522845)) (node (node (lf 1286173) (lf 9150539916047970631720) (lf 1286173) (lf 1286173)) (node (lf 129207314800843) (lf 9298239993616737894484) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 7453367404769078444074) (lf 16040943787) (lf 16040943787)) (lf 3473761)) (node (node (lf 1384489) (lf 1008900880974053420) (lf 1384489) (lf 1384489)) (node (lf 120410819158163) (lf 105014769680426) (lf 120410819158163) (lf 120410819158163)) (node (lf 2007157) (lf 8117513256112264724548) (lf 2007157) (lf 2007157)) (lf 864785690951942188))) (node (node (node (lf 1613957) (lf 9297915703657241051164) (lf 1613957) (lf 1613957)) (node (lf 9076653869361651826838) (lf 1080987063388209198) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555767885) (lf 891820483057057800) (lf 53332555767885) (lf 53332555767885)) (lf 139105067049149)) (node (node (lf 46732801187861) (lf 927833887449923624) (lf 46732801187861) (lf 46732801187861)) (node (lf 680003) (lf 8265096213702441074752) (lf 680003) (lf 680003)) (node (lf 1908965) (lf 990868890010189836) (lf 1908965) (lf 1908965)) (lf 3391797)) (node (node (lf 990878240020267148) (lf 927836086473179180) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535388872717) (lf 105012755791880) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873069) (lf 8560172056890246201400) (lf 132507057873069) (lf 132507057873069)) (lf 3457393)) (node (node (lf 128654404575370) (lf 8855401020266358947884) (lf 128654404575370) (lf 128654404575370)) (node (lf 51133264076869) (lf 891820491177246788) (lf 51133264076869) (lf 51133264076869)) (node (lf 1135043461982863572) (lf 8560226107782356140102) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 117660831105076))) (node (node (node (lf 10403029131) (lf 1008892084880785436) (lf 10403029131) (lf 10403029131)) (node (lf 16711622825) (lf 1135012667535654964) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218709) (lf 1062960569982205960) (lf 139103322218709) (lf 139103322218709)) (lf 2056383)) (node (node (lf 1237127) (lf 819747496258879528) (lf 1237127) (lf 1237127)) (node (lf 127008023044231) (lf 9298276011418640646208) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911047) (lf 9002956945263654748180) (lf 16040911047) (lf 16040911047)) (lf 3506497)) (node (node (lf 1564815) (lf 1080958476085526572) (lf 1564815) (lf 1564815)) (node (lf 131405532717199) (lf 882810539720867852) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194319) (lf 107764756709444) (lf 16175194319) (lf 16175194319)) (lf 3416479)) (node (node (lf 1062952877763674252) (lf 113254932578350) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121510330671253) (lf 1044957723055947856) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 1062964968028831826) (lf 16577781975) (lf 16577781975)) (lf 963877535526600768))) (node (node (node (lf 10537246853) (lf 981870486714155036) (lf 10537246853) (lf 10537246853)) (node (lf 9224227823600260169882) (lf 8043645207327418089526) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 7231889365801174908940) (lf 1827031) (lf 1827031)) (lf 8657838145)) (node (node (lf 1946378259) (lf 7896071247040891846696) (lf 1946378259) (lf 1946378259)) (node (lf 5973352517) (lf 1135039055815114828) (lf 5973352517) (lf 5973352517)) (node (lf 136905372803241) (lf 7674755353052736733222) (lf 136905372803241) (lf 136905372803241)) (lf 3490127)) (node (node (lf 15302230148) (lf 8264979109117012951084) (lf 15302230148) (lf 15302230148)) (node (lf 7584096337) (lf 1004418175557320724) (lf 7584096337) (lf 7584096337)) (node (lf 132507124957392) (lf 7674737355146901635140) (lf 132507124957392) (lf 132507124957392)) (lf 954870333855924252)) (node (node (lf 1466419) (lf 1135009369000722478) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 909804095508938760) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1121531563521933496) (lf 963883583041880142)))) (node (node (node (node (lf 1597587) (lf 1135030264486920288) (lf 1597587) (lf 1597587)) (node (lf 1499191) (lf 963886874261880878) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 1062947375842476040) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2072701)) (node (node (lf 5570453523) (lf 7822194198753371848744) (lf 5570453523) (lf 5570453523)) (node (lf 1581247) (lf 1008911876090331200) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 8560181039900245147660) (lf 1990891) (lf 1990891)) (lf 3227943)) (node (node (lf 10478164982626875818004) (lf 9298122875837170237480) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1053962173196812426) (lf 8855446079352376918102) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1941613) (lf 9002893906963499352106) (lf 1941613) (lf 1941613)) (lf 3162467)) (node (node (lf 7046766601) (lf 7822347323339725979692) (lf 7046766601) (lf 7046766601)) (node (lf 8929188018558074372242) (lf 1044957721042681906) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528305913909) (lf 990899676335767620) (lf 66528305913909) (lf 66528305913909)) (lf 1008913530458210348))) (node (node (node (lf 11208351879) (lf 7084324429206577840156) (lf 11208351879) (lf 11208351879)) (node (lf 31339772813353) (lf 1135039055815114798) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332555702301) (lf 107758045659144) (lf 53332555702301) (lf 53332555702301)) (lf 1139548161054703836)) (node (node (lf 83418980840616371454885892) (lf 1116985074618056744) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1728707) (lf 8043744292016778559552) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 8707854071681992327180) (lf 16443547845) (lf 16443547845)) (lf 3359031)) (node (node (lf 270351) (lf 1008900880973807660) (lf 270351) (lf 270351)) (node (lf 59928551661581) (lf 107764957872136) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135039063399416036) (lf 8560181064089500958776) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3309941)) (node (node (lf 3020251149) (lf 9150566939844758159404) (lf 3020251149) (lf 3020251149)) (node (lf 64327672045637) (lf 1004423676336767044) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023543) (lf 8707908146763358076998) (lf 2023543) (lf 2023543)) (lf 136352529055796))) (node (node (node (lf 13624270987) (lf 1116978477548339228) (lf 13624270987) (lf 13624270987)) (node (lf 11585104751532957909018) (lf 1008919572671742004) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1135030266232520916) (lf 120952453791752) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 1958111)) (node (node (lf 14429642899) (lf 8855256902879259574312) (lf 14429642899) (lf 14429642899)) (node (lf 1035945575395639430) (lf 1117009263874179148) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 8560090982201348735014) (lf 15503777959) (lf 15503777959)) (lf 3227973)) (node (node (lf 6509830173) (lf 7084369473998944649260) (lf 6509830173) (lf 6509830173)) (node (lf 8781650092566125265038) (lf 1044940126306500620) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1974385) (lf 909835988997062726) (lf 1974385) (lf 1974385)) (lf 3539325)) (node (node (lf 4362461229) (lf 136347495333934) (lf 4362461229) (lf 4362461229)) (node (lf 990909030104334484) (lf 120959097602136) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 66528306077785) (lf 1099008059235991640) (lf 66528306077785) (lf 66528306077785)) (lf 1116999922857476160))) (node (node (node (lf 1171471) (lf 8265069172313467502620) (lf 1171471) (lf 1171471)) (node (lf 139100906021037) (lf 9298023804341949300790) (lf 139100906021037) (lf 139100906021037)) (node (lf 106390194929471084095537232) (lf 945859285236727820) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3293443)) (node (node (lf 6107127827) (lf 9298023796645367906344) (lf 6107127827) (lf 6107127827)) (node (lf 5973254153) (lf 8855401038958056620110) (lf 5973254153) (lf 5973254153)) (node (lf 1117020816129425576) (lf 9003056034351061729318) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3424597)) (node (node (lf 56628540203047) (lf 864785691555921964) (lf 56628540203047) (lf 56628540203047)) (node (lf 16175079633) (lf 1062972117538930708) (lf 16175079633) (lf 16175079633)) (node (lf 7852679219) (lf 9002902928456405270596) (lf 7852679219) (lf 7852679219)) (lf 1135014318951071772)) (node (node (lf 92487031319405306755432466) (lf 963875879145439278) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8120901719) (lf 103364025286664) (lf 8120901719) (lf 8120901719)) (lf 2056315) (lf 963886881576763476)))) (node (node (node (node (lf 1409392645) (lf 756690502392545308) (lf 1409392645) (lf 1409392645)) (node (lf 93696104730989123407855654) (lf 1135023662652096558) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555817037) (lf 107764756545544) (lf 53332555817037) (lf 53332555817037)) (lf 14020102025499227619436)) (node (node (lf 14161191059) (lf 8855211866882985787432) (lf 14161191059) (lf 14161191059)) (node (lf 11806492703664705568800) (lf 7822347334334842257472) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876069) (lf 909804096448970764) (lf 1876069) (lf 1876069)) (lf 3244331)) (node (node (lf 86322065875085) (lf 9150666016837537234984) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535388921869) (lf 9298167939321234718810) (lf 44535388921869) (lf 44535388921869)) (node (lf 68727060930637) (lf 9002947950159027896362) (lf 68727060930637) (lf 68727060930637)) (lf 3342691)) (node (node (lf 15637881001) (lf 9150512896649229615148) (lf 15637881001) (lf 15637881001)) (node (lf 48933972369477) (lf 107764958855236) (lf 48933972369477) (lf 48933972369477)) (node (lf 112434676543674628493180980) (lf 8707854102468317904964) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 1116999921515298860))) (node (node (node (lf 13356032135) (lf 8855211860285916020764) (lf 13356032135) (lf 13356032135)) (node (lf 66524816023605) (lf 1116994970222805044) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718556701) (lf 909835981346619400) (lf 68725718556701) (lf 68725718556701)) (lf 1056891)) (node (node (lf 14295474325) (lf 92364077432872) (lf 14295474325) (lf 14295474325)) (node (lf 125358554259650) (lf 9298122889031309770816) (lf 125358554259650) (lf 125358554259650)) (node (lf 7047274535) (lf 7748515297854340235284) (lf 7047274535) (lf 7047274535)) (lf 3359035)) (node (node (lf 86441664369572614215221262) (lf 819749693805723692) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 100344827939109294114897932) (lf 127558314950664) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135037413930598572) (lf 1044936275599753272) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3424633)) (node (node (lf 12684992683) (lf 9298167914032467279916) (lf 12684992683) (lf 12684992683)) (node (lf 102762974726248130400632900) (lf 1098986074036666436) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986896951) (lf 9002956974950468698186) (lf 7986896951) (lf 7986896951)) (lf 1008913531129298998))) (node (node (node (lf 1155085) (lf 9150422815860589019164) (lf 1155085) (lf 1155085)) (node (lf 138001394393267) (lf 1117012562409111604) (lf 138001394393267) (lf 138001394393267)) (node (lf 1135028616763703452) (lf 1062977062656868360) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8658067569)) (node (node (lf 12416376981) (lf 7600896320263237877800) (lf 12416376981) (lf 12416376981)) (node (lf 7047012421) (lf 1008926169741606988) (lf 7047012421) (lf 7047012421)) (node (lf 8121098345) (lf 909830489962528806) (lf 8121098345) (lf 8121098345)) (lf 3162443)) (node (node (lf 417827) (lf 7896026213243641315372) (lf 417827) (lf 417827)) (node (lf 53331750412365) (lf 1099000914021089292) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584161873) (lf 1062960575351193674) (lf 7584161873) (lf 7584161873)) (lf 3441023)) (node (node (lf 7583834159) (lf 100060658843694) (lf 7583834159) (lf 7583834159)) (node (lf 48934106587207) (lf 129755190755416) (lf 48934106587207) (lf 48934106587207)) (lf 113643749955258445950943288) (lf 117660831105100))) (node (node (node (lf 1695887) (lf 9150548916650155622428) (lf 1695887) (lf 1695887)) (node (lf 139101174472861) (lf 8265105215404137693238) (lf 139101174472861) (lf 139101174472861)) (node (lf 106390194929471083827036192) (lf 7305793435686459179020) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3326221)) (node (node (lf 12550643867) (lf 1080956277062467624) (lf 12550643867) (lf 12550643867)) (node (lf 7047094281) (lf 8265105231896812109908) (lf 7047094281) (lf 7047094281)) (node (lf 7315742795) (lf 9002812842170206535722) (lf 7315742795) (lf 7315742795)) (lf 3490135)) (node (node (lf 88859811120682653817520134) (lf 8043645201829859950636) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 47834460741651) (lf 122608164323366) (lf 47834460741651) (lf 47834460741651)) (node (lf 16443662547) (lf 8117477227315245695044) (lf 16443662547) (lf 16443662547)) (lf 819747494782369827)) (node (node (lf 133603213598867) (lf 1116998268757737518) (lf 133603213598867) (lf 133603213598867)) (node (lf 8120967257) (lf 882796790993436680) (lf 8120967257) (lf 8120967257)) (lf 8255332411) (lf 1117009268907638868))))))
set_option maxRecDepth 524288 in
private def p21810 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c7e3ae86468e3b1d8c323471b8ebe191a38cc7590c8d121e38d84868e2f1c6424346938e2e121a348c71f090d1a1638e8486827f1a4c09f46798d2204fa065c6850195000e33c80028cef19dc00146718ce2000a749c02d079e0b1212ac29104a9095e148825684b30a4412c440788ca101a1f1c46707c50f9623383e4868b11a41a2430d855a0c321c3c2af070d11ee231847a88ef118c23b447988c611e21d7c3b3075d33060ac8cc09c0f11b47034e4f88de393a72ec2991cb9398615b8e609c8f140c7234e29856a38a2717c58b1c5d388e15a8e229c1b0aa47064e1b8522386a654c2b519510b0e15882c29c170ac47054dff853237fa6f8c44d1be11a6e25d869a86b311c41ac441188da1042160c2b105810b1615882c4857f0ac415f4319856a0c62189c2b506250c4615a831086a711c41a9435188e20d421abc47106ad08be14d822e84630a6c118426f853209ba134c29904d1099e14c826687370adc1cd4395856e0e5216bc2b305ad0fbe23783ee87db11bc1f643eb88de0faa116c29b0459342614c8d0885ab0acc16a42d185660b42169c2b305a50c5615a8314862f0ad418b4399856e0e621f3c46f07cd0fa623783e8883311b420c441588da1052209c46d0825105e2368416890711ac24142d985660b62664c2471991399e25a8e669d2312e47184dfb805237ea25bc02d096d3a3e1388a3e9d1b07544eb4e8b811200dc0c44e7f8032041c73f40c5818a03440698e8b14791206216843914be298423684809d1729742e082229d13038c743c14901053a1606980e28dff1c4c37f46b98e821ae20c2c185030e0014244816c8e6f0a8c12846818d021cda741c52d0a62127216cc03f09ae0b620b5c00b091e05aa6c6c49500220622664c29b0b9203441164cc188c619bc23d4cbf889e12021daccc107420ed41d88cbe998333241d683a91981332666483bd1b193a060aa80f3022d04260848e7f80f6054a73ec66707f610cc6ca8e7b82ae39e638a81170d1f1b4c3474e7781f2180c1be840688ff118c23f4e75899a13da739c54d0a961272738c70d0e7f1d0439f4d9588c6055c219847a994f0c8c19b8ca6998f331c6ce83a31b2939be15b82b107b139b629a86389cd739ac441842f10e139ae219843d15d139a670c84d50939399e01381cb02d53996235848084d70a641354e6382820382350c6c90d41398604f839889ab1354268865a83eb057c0fa4e5f87460eac61b4e5d8c1609aa1cbc2b7072d396e068822e9cb313340c3426d853209b272bc2990c1609b26d8c0ff026132de28a805d0361328632e85950c4131ee25c816e98db31b40dc8c7a834f057402381a6991332246cc82ed1ae11a760dd869c99130be41708db086670ccc6508c89064632da650c33319420c846464ca1864e0cce6528ca10666320272ac7210cf9394e32485f295c32b84577842115cd394632f86209c9f034c1f54e4d86520c946cf4e4b8042390a724c14101c5391e0ae804b034d39160e38e3a9c87129415e469d866e129428082a902ba011c01081a70d3a0af236dc7070db539060a080e89c7f12ec017816c8d031c1c3404e3d804e059a71dc02702dd02de15483350222383405b86dd0d071b243414e39815e045a71bc3fb08f50a8614b82a08e5b1d343a7872c84ff09fc1514e358cc60a7a719c2b308e211bc16c4aeb8bd2196a354c7470d51148e71985210a462baa719c98f0a3e26fa718c02b02d938be054839a84430a4c1104e2d895e05aa715c02702d538a6029831281f711bc06b801901f6054a351c75b0d450456231847d022a36ee38586898e9e1a226c5c0d301d118163038605093932a602983149937326c6c58c831af1326e64d8325064632a264dcdbb066e326a152c2970549389e304844d0c79389607a840899070cac1918c829c47014c18b4e218d9e1c4638987109c3f009404c80189c3b034412180e89c37180c07c82569c33152c32d4e1788d6114424042c3805a0b0a31dc5a70c7534fe2c580a9040902de10683bd012602da696cd2d095e34fa70ac60b0cb534b660c84bb05f234b2709c61b067214aa29ec6350a79384629586d78dae1c9639c87248d3b1a743a386d49c1f025405a4e0d894e008c1de82bc9c1700a41614e098a9e15b2703c609082938162578168890b11ac2424e01856a3802701c0df02a5380628a805d062937fe30982689bfb12742aa857d0cb5026604d809902a50d5623883548d3712bc25c8da28cf719ec34d46df8e8e1b7a25bc2b1096d1c863a3869c8deb034c0a946758cea1bd2339c6730e4137ee2568df49bf312ec0b74df7895e12ec25a8da09beb0ac416144b7896e0f4c16246958e8e1a5234fc7390d3d1506037812e81af035c06d80188a7b1504245853c81ab036406a80189be7033c066801885470a5c1514df18c12040420a4def8ada12a42b74d0984e60a8a2dac09d040916be2da848d0b5d2336466823f046a08f446c48cd919a29d411b88f4919b08e412088cc836f06f40db8d089bdb02746f5c581040937a606880e89abf0ad41588de71abe0cdc6a44de786560c946a940fd81fe03f46f04de585be0be417a8c429bc7124c0fd818c9bbf377c3e44de1813a006424d82069bbf1e8c0ef87e49bbb00dc01d815281cf03440734ccb804a030a1d7c39f075e332a6edc159053d) (ReplayFast.packedGroup 6 0x10c1518a4d0cde056452a8857086e0c2c38587350d121c24373837514b21edc0ed854900f23b3c4638343068a297c164846d14ba379c02f808100e201b40af80d7147e0a6476f4de780860a8c5268a551d6614d4304863d02c605842248df514b6379c15d8c729d670ddc5308a5510ae10dc0ac866f14ca3acc51f8ee582be17f419586229dc707e400c4ee18e220c2a74dcedb1d353b7e08581529dbb01cc04140fb80de03ea76dc04305453b6606983ec9daf010c6d88131147e03b40808a5f1d9e3aec76ac7030dd1395e07f8e569da739240964e27808610d420f8a6514be14d47134ed18b96196a767c3051d9b15241a14ecb8b0a196a74fc02b02dd3a66367871108fd3a3e1518a4c9c9710e4330830a8087010c74c835b1d1e04ac74f8a551c963a6274fc48314c13a6674c8a4d1d8e3a7c0218ec980e6022a74fc0431d32293474f8a6505023b1a37ac46f0de93a7e74c8a4d1d3e3b1e4a88ec583ae275a74fce9f06ee298474c8a4d0cde056452a843506161c5436886d30466010c3db807301063afc03d807d1d193b0e39a86ca9d831b242034eb19be60382746c0bd01720062740c6ef0e3939de37e83e49c870e2472740439c863ac45308a55008639dc1ad8a63090618d474640439c863ac45308a5500863a045318377090618d422784450ae215b452d8a5f09da152c2a782bb01160afc6548ec114b100a601482c09d033a044a88e9903ca2932758c04510ae055c74089511d3229343378a55086e0194185870b0e2a1a24368811d0da602b411980ea9d03390c0218eb10a6a3a045308377090615c42b68eb914aa113c22284ed0a96153c1628e8d14b6297c1888a5905763b061828d789d03390c758853514aa3a3442b8e4304ee09f45268a55086e19bc51f80f302aa0c2c38587150d121b4408c8e810da6017c05682331d7f3abc0414ebd888a399275dc603060a102275cc07101153a6e5268e9b14c53ac65318e4304fa3a72753c0790689390e0218e431d413a8e30a84189c873a8c5308a5506d23a8c7538a631d320a1c4eb8eb31d62390a75bc53309393ad6038806d00313ace1ad837514b23ac642b8a6514c210e40ab866106161c243738a550a9201e41a1834506060c141648a5f14ba18540858419082e0e242304eaf82920382756c3f31d570b242e080c907c93a9e42b8a651d4629847538a549d5303441164ea7887219840ab836d0a3e0c2c38587350c4617f451f82711d393a8e0218ea31d413a9600482049d473a7c02187b71d320a1c1bb8ea3039a022a081c60f02053a8e2b685710c96152c2a684ed093a022c038806d0386040c00c81ff80fa0222081c10303fe09ba74fce9f14c53a8674b828a9d3f3a6474eca4d1d37077c4eb47b58a3e197c22080f50bf60c1431187b508113a660218e9784920a9274ac6230d1f1a3c3ab4e8f86b6022a746c35b0ada153c1ae8a589cef0d6c1b08e429cb705240714e4b86b6392a726c1af04dd392e1af8e4394b238de03f80889c6b198421a85251c4b320c1854e19899a0622709c4530905331e25a816897ff040420b4a3d8a8a0d0a3dac6c90ea91ece05f812e8d5711bc1c48df08b7f114c73244819b7604620fbce210615061631f830a82bf03cc08c40f18a8a031616483448087231c02189d703b6075406240ef8ce21b52062ca4d04fa2542021c0c5008609ec4a88e8d118d010e02180c5949a0314463404380860a92062c1db13ad010e42b8a6500862934240815504662994331829f0d9e1c4407780c514c103be463848503ce0ddc531404390ae29942408857198e29845328ddb02ae19841218a3d0466231c0218e3f147a231c041808b13ae061403b807f06b605cc52c830b18022ffc2a4870905ba1b9c1a240c5861601161b48a548087055c0c88043008a031423d82fd0615031614987b50f661c3438586b90d12031407180ad022e04e407980ef01e207dc11186770b7e1aac0af4ddb838e38f2663ca65118e12141bb8a6314aa078c66389510bfa3a3a663c35b06ee0dcc5318a590cbe138c28f85450ac21cb43114cbf817e038a641c6230ecb1cd438546858db61a12350c6a10d211d8e0158761895e05b23afc7190e111d7633b868486af153c1ab4481883612023adc6bf04ad1d3e14d8e5a822b055c08a474d876a331a3a4c6671c6d1d1e2518e128e8311ac65f410988da042239cc4651ced1cc61958e4c8e270cdc72546078c0e3862383c28f1c691c161548e42816f008c05b447d88ca38920d2c31d190505760ae81a48617118c23e42238526088a0bfc15b02fd05f60ad817c843f0ab4185421d8526087a0fbc2930439074e14a81d282bf057c0fb46d3851e376a14fc28f053d0af615482bc880b1194202440988ca10221a1c46906851b4636986d08d8f1b4c36346bd8da61af235ac6d30d691be638986f88d1b1c4c34646ef8e261bba364c7130e09000e36480028cff1b2433f46778e0e19da397c7310e5d1bb639886ec8def1d0437b46b18e821ac237ec7410df91cd63a7874c8e071d3c38146e58e9e1b92360c74f0d811abe3a786ae8e331d6c38c46798eb619e2380c75b0e011bee3ad86fa8dcf1d6c37346bf8eb61afa35bc75b0d6d1ca639487348dc31ce437046a78e721a9a065c74901951a4e3a386928ce31d1c33846478ec2191a3acc7650c8d)) (q (ReplayFast.packedGroup 6 0x38a45e58875060a017c056846f17c6049c08a886c90eb017c056846f08e22b4420f8be3024e21d408ac0f502292bde0a8808295b70534235846f08da11c458b8af715b62c4c182841f17962f8c71483110a122d642458be5066e3c4e5dd8e9301c52b9e3018ae714c92bce235846f08da11c45888b1306ce2bca788c1590cde17ec21087071d861882781c09f07353b1e237846d1d8d3bbe09684589d8f027c1ca4cc7856e38ba5f4c1c9198d2ebe0e48bab896a3a7a284c46d08e21424188498d932a263c210898c974b19843124b9989fe12947884b89849a0a925b3c4bb05851d2623184310b261d245aece710bc12d5e122822e969700d40be4b478ad214dc24885070a0a2bac7814b4189960b5256ac37b08362b52597c60908212b56208840306522b5210fc04909fe087a0d3c5010376069a348c225031519ee33d869080cf01241958066843f0cac10f46a781a60fa202dc05b00ba09b227dc5d31d8d099e13c84fa835306a4083826683d305f40f486a70d2d15ce01280c3002601d21c3c299052e04a41c344a383861a02107c097041d0e1e3198286841f15e41c342018a1214fa05ac6d10e89023614c829b1dfe080c246808d16ba39145d5408d85320a6c1008203091a125c00981b30ae6023478284a30caa2cbc5a0820f1c8a2d3c05a8b46841f3c1414d82990406123424b8201002606cc5978b410ae602342518b890caa2e7c05ac1d1077a008c107829b052e271c05a89ca96832d047228b66965f0a6414d8203091a3bbc5978b4f1c8a2e7a597cb2f1c8a2d5a597cb2f16952d5e5cc819f166a0be45d24b2f833e2cbc17c8b5689472ebc25384a3169e3bcc5de4baf85320a6c5d784a51dea2d747798be89e230af436b85289e1f0a6414b828500e60a1a781c4a91e052ebe0f78bae9e0b0a6414d8a629c1f383c5e84b378a021d1a32ac6551e0a2cda786c12500e93c0e2b484f08d4338c407145038a061a847234efd831a00140b74bb9892214fa59bcf03166e19525d7c29905362efc77a8b92966f2cdc5dc8baf16792f1606182810b652ebe77e82e117892ce60238066966f2ebc59b8efd05be2ce25d7cefd05da0be45d74f0b8a2a01740d94f0389763c0a782c14b05363c1472c4f09833238c2783c40310dd3c160ce80e89e07052c780c2c301c53bfe14c829b1de93bf614d8efb89ae00fc0c64e238a12388a5c0c299053602a6054858b04111a0614c8b80816b08ec05a86810b393be609282829def053c0414ef58b02080a779c4b5039638ea730c04700d12e1e12780e89667093c2f9465596fa19540cf8b329707049c6654b8180a206aa5bec14b01d12d862bf8e608cab3bcc5b0865516f7052c0714655970e0a6c14b802b02da12bc5c18655008609442ec8b7c8cab19542f64b618536195414b8eef16f63bcc5c3820d04162d845be8e3104a212bc2f64b3397022ccc1808b829de7052c74880e29de312e40b64eef85320a6c1018201091a00240b6435786ea0d5a776c2910bfa1c62765c4ef0ad516262c48eca843b16f40f8823904393bae2fe86229dd30ddc2414ee786e6121276fc37709093b3603c8ecc9db719442b54ed78b4e17c252dc66114b53b2603d807d0031387e07985fd04ad36e62e882309a8b107c182835f1b7135062e080c90445092e12582a495cf1b0438f47658eca18922eec0511c3d148e2ee8523137517762918b270a4a2b9a2edc5dd1a82176c6ec45dd8bae17746a24b1d8b763b143a187110dfe11fc09a83e2962b0ffc1f98b1508422c72763c0dd07dd29362fd8a4c9d8b16ec2f04dc386661cc46bf83371b89029e05380a302a532ce6e18cb3064a366a440c435086e107c4404eb386b20de2290c5210a3e264a74ec29901fe054a74dc0ff04d91ede0d785510f6d28fe0648a3e9d2b142c0d74e8f86b638dc13f835b1d1e384c74a8e9b158e26f40eb8a309d370d7c5098aa703ae267a74aca0b1536075c4c94087835e015402880869caf09e472b4e8f86b63b226d8c0ff1cb913ee2298db089f313e424484fa9cef02ec06080189c4f0e241f54e25896216b26f3c15706da392a6b0c5fb0c451b163628116918f147c4634d4b8dda1c3a532c1f11c3529560648a5494c702741004a6181ba0fb252dc47b14b31d943104a5588ce0a442e081f104421af43ac4a4d8cc23892209c2b7056a104a51fc5c10441275e73b86ea8d8b1a3436248c781e617f474a81188ce71b2436240458ce61c5a021c04514c2010c1ad8484808b01140214857828602223dbc51506a9168e1bd83d88087010c76d8a4d1bce01cc763404380860a8c5268ec70086215c1518a4d14b21edc6f3807114aa3a3c531853513ae15c42b681db0c96152c2a688c71cda13b46fa849d0b46296c15d8d4a92a337cc07448578086215c4a882a31d8a293242bca5910ae1214530485790ae299452a8edb149a198c0218a590882358471384730616117438586891bce017c08c815f01da28fc30a81c104d93a3e76d8e9c9c4f010c0aa8e8e9bcf29640454a5f8232297634686ce94b3010c1518a4d1d8e275c74d837714c2010c1518a4d0cde056452a8de71c4e0c2c38486e70e1a1bdc039837514b2152403c8ed71d9e0d0c1a28a5f06060b1c1648101089629740968a5b015a0fe415d83c106f6106432483e69bcf275c74d837714c2) (q (ReplayFast.packedGroup 6 0x12f60f88212896f38f40cf8ef30ae109f613e82a2894f04bc2a0806b1be506c602881b08943192c31b448781e6199c0ab842308f61c34384870b0e7e1afc34485e71c36083408b446b9d7e01bc0358eb088af03d41e9c15702310f2e3338ec483eb15dc0fa43958e7e17821c2c09d01850dfe1d582ae864f125c246853e85b301440d741a78966382a00fcaf71de6069c57b812708d611b422c81a715ee0c9c1e7801f05b20dfc5e082f117610dfe1e881270c9a11ac237846d08e20b442448e450c72117216cc1a7079e0b6400f43278cae11ac238856b06f10b6617482df1769069e1ca801f0c9a0f2c0d386370c7a12e47228b3106022d4a0d3c2d907960e5400f8657034e05441c283d308ae07042b582a3064e2eb425c8f0917522e8c235846d16fe0dfc5c54457805631ec5d682a3064d0f4e0e381251d42376a1c2c01f0cae11ac2368b5516b6186c5af8b4d09722c4c0df8f09169215ac5a2837f83a215645148421145d0c9e1bf861b16b60c9c5d4437f96aa2e8c193c1c7024a0a2a0d3c2d907960e5400f86570ad6069c1bf832716aa071c5d1437f88da2c842ac8b5b038e0a8c3938ac4864f0c9c2ac8b5b038e2ea2193c46b08da0c9a0d3c6570ad6069c00f432787a62c9a0d3ce9f0916123425d837f064e069c5db432788d611b42388311064e0e14291855907a7107c5704385979a100c5ea432793722c840ec8a2c85b30f2c1ca801f0c9a11bc236847116860b645bb8b7309420f4c5bc86370c3638a45b682ad09fe0c9c3f487eb15ca100c5b78e2f16ca15dc243872507090f4e5b983cb16ee0e545a1801f0cae1934235846d08e238a45b6832715a2071c31e856b0ab22b821e5c39507963bcc5a14045808a139a1e5cbaf1de62d3213dc2a9076e09ec36b8712877707440f443a789760afa1cac05f15ed0e162ac852685b311bc23884bf097a2d8c16c8b6a86ff11bc2368f0286331604155c09d040d069e17a8bd8829b1cfc38d41159ce21792000c32309fe1bcc33a86e10db20c340008704816f0914074405d838e2b4200fcaf308d611b408a801f08ae116456d8ad2803f045405b8bd3034e2f9c00f851700ba2f2c326846d17c618dc1d384030c362c2208ac0b717a6069c5f3801f0a2e01745e581150c9a11ac329846d17ba17b456983cf17c618dc201861b16460fd458f40b7829a02dc07141a7829a12dc07140b389122ee200fc01f16b23bcc5f2401f97ca007c579814d01660f4c07140b3816612c402e8bcb17c60ca402f846f028e11b416284b700122dd4097839502223c1c5e940b395a618c4235846d07a2115a00fc05d179601245f28be7003e2f8c56981a71d8e2f4c155831917760ea401084a7055e1b540598bdc863312cc74942af864a0af2155cec717a604541bf838508d611b4582865317ba17b41fa8b06834f2b4c5f3805d1796012408a865308da0e741e783c917762f4c5ee85ed064a008425382bd0daa02cc1c28ae308d611b41fa8ade816711c4237811507be2f1c16c8b8502b601745e582ad0ce200c459f401f97ce01745e5804917ca0ca400f80b305562dd408880690cfe1b740d342ab975e2e9a00fc01f00422dd41558bba816706d45f3846f08da02cc15582af17a6027c1cd848d1d3d0abe20d837b07aa01745e58be717760edc15742ab80ba2f2c1948115016e2f4c20182aa855f193456a42ab88d6194c2368bdd0bda2b7c23683f515c502de1e58ec6816706d45ba80b3177612cc15540b38776044402e8bcb065202dc7068b970dba13f43418bd3012a02ca155c02f02dd069e02e8bcb06522f947068bbb09762e9c01781c902dd017602e81a717a509ee0dd8b36834f11bc236847106260c44009849707350176236847100ba38a45ac405d855e01745c881150cae051c329846d00be38445ba850917ca06ec1558be30a2a069c18c81310d3a09ec2b586db0c362f9c7488b330b5d1b6e36d837d158a2c84393c1df14591b6e55a8b0f03be287a34ecb1317ce186c1d389aa863301741578e1116ea14245f282ab17c614540d3802b0c9a051c2368471174e030c009809d063209bc24582871d2e05b20d3cb91174e02fc1ce81bb0a021a745f387470e461c9c39086db034e1c4c1298bbb050e3a5c71f469d817e0e7474883d317763a5c34e8253050d14567088b750a120aac326863d0c6e2c4c140851507a62bca28ace91097200ac329846d08e2030c0098319092e2ccc2d842ab9c222dd4235846d174e04a428a84590c2e0e741e782ab17751456235846d08b90176236847100ba145418c4e338b02081a708c0ad15a5331e39f85e4979f2ebc779812e95a312e471d44fd88de11b466342ab88da11c471483111c020c4c2848b5909fa12445c8800d17ca38cc0dd8bc7055612945688e110e252c4e0158c7a95b719347498129096e12cc31c4151829a03a208ac11515b60544579cbbb167e0bdc5ee415182a212cc705808295b7195c2b54ad3829a038a568c46d08e238a42848b59066e2f9208ac46b08e204545798379179d21d62f3886d9ce211da08ac14d08d611bc2368471022a2bd456c8305179638a4188850916b2122c5f28339066e3c4c5f1411595b611bc238811506ce0db45684115829a038c56d866b08de11b42388af71c522f2c43a8305022a10742118ad3017e21b208ac47108da) (ReplayFast.packedGroup 6 0x122412289570b2216f40d88555106e01fc0448373130229ce0ab855e949b12bc25c86510bda01620d8c12b094206c2525c2c907c928d651a81df03ce222251ac89103ba24aa2ebc05b095e12e425d86510ab228d42f789c11496253c2ed8a4d0ab2176c2eb8c1c94c316f42f04a4d85f234c42ebc5d71a59292e25784b90ca217bc4e084e5113d28d63cc8249146928de2cb8595134e059c4e14a3580b6156411984af0972122c24489830cf627042aa807f01120d6c1b989bb13ab05641ff819283d333a425f803103d20744092c2d91a2d016e02d81248bb708fc74b89828bb325040ef8924824b12bc62f8df7091612242aa812505e63732092c34b05c236da02dc5db00b612e425786510bde17644e0405b8b22176c24484b900b609242ed84890972122c348812511af0d6c71b8554824b260c4e0866900be08cc022848f0916122432586570aaa01fc0928637083604ac41f8155053e1b3c388868d061604644dd80f5088a26d23dbccc11c421b4a0c9c66f1d321b4a0b3c44f0c6d016e4a78a2f113e059c0c98197000a318c601805b17f5176e46b8651095e12e42f782a50f6d17662ed8d2d0bb2375a3afc6030ebd235e3cc824911ad247e4a389ab0b2a26a246bc6910f6f1edc0ef84df13091ede26f893a824b0a1414581250256129c74e426d891a122c32c864b050a0a2c07f84fd00d606bc136826e8f37029c1cd47999c7a1642348c4b9095e19ee32885ec8b23122c2448555020f01fc041405b841a1a4460b4045808a041c02d455f87fe045423f41078972041a290c4fd0aa9146e4c381df1279140e2de85e4869f1c342de8cc684d316f44b4422582161062083c64b0c7212bc112816504d206e468381bd020e31e2134c64b0c720a8c2578d690ca209a44e1894f0b2a17b44e04269895e06c40ef893d1ad2194428f89430b2a17b429041078916041a112c4af044a06f471e8c78844b0a8c1128269113e0d1e0ed893884d3079c451851f112508964c181b1930e147c4bb405b808a016a083c10703610656387872f0ac1016e2578d66808b12e402d8045044a192c31c84d90ca217bc0dc81bd0ab20a840ca8165068e09a40eb8a35146e06944ea4269891e122c5658a4b04d208e463e8d0b14e601440d88ea90a4e3b8a1a3c1b9037a122c63882d91a0109a65668acb0b2a292a0cac4d90ca217bc0dc855905420d1c0ca88f3123e08ec2ec88d71a160344134822e868f06e42ac8d0104d2336c0c98502844b12e42ac82a11306136432586510c7217bc4e189c10ab2253c0d2c595047e34aa02dc4b900b6011426c86510bde0a846b58d290bb2069456581d7146906960f281d913fd016e02282a109b2194425c85ef1ad634a42ec89c100b326140ef893a808b016452680450976059402d81bd020e298202dc1b9037a122c02d8a6103620be4602405b9a0606c463940458ab21e643cd8991031e122c24f864b097612e40cc8639129e270c28d80450cf6069402d855f062a08941a787b6834b127c2ac89910f361e6432586391386146c022867b068e0692022cd5519ba16442ca84bf008919ee19182f918450696245849f044a06c465b81a519360cb46a442258a3615643cc879b0cf60cb41128c1f1a0612fc01883ba8cf730946708d631a0a00c425f859103a219ec0be4adf9062077c41b4adb8286020a490cda51b920c9465d41078916192c0834347891612241a38554820f0b64083426d81420812083c26d1d36041c03a455f8c960d1c02d831480b3192c25d84b90c7201642af8a4d1242065c56d899103c20a8c54c4adb865a307a490c503113d016652685590c9612e431c8059037a140c0c9819717fa09a471e8c6c8a0723fc292892080b3156425d848b1322227c0c9819700b233746708323066e337c56a8c6680b328bc25c80590a06253c6168bf7041a303a56ac3471951293625d8a4c844b0bc466e4059891a122c325826900b209b411280a50409298663982f917d529366a982f9185509a6245848904d128be015816684d3062400681ae80b3192c134826b00b206ba281c48d09120894348800f04110ab6156850286ff0fd458e402380460dfa370c65d0dc128b61918b98945310845264515814a1452273c15709cd115e2118456855f00841574a1f853238521b2c0791d9d03e607c8eba81e30d94078415d83760572293c0d90a4d26e60688b568fd3055c725471385521c4a369c66f0da5007e056801e8e930f345b0435780fe0d5a236c46d1be11d1e142828b01fe09ba205c4bb1c890576023850102b90c5e20583168e4f00ac094c12901851c6e04c80c28e0b174c53046f3898e132432d46e187f61d2233ac44b0ce91b6e2de82208daf12bc0d0469d8616352c1a2467587121052329c66b0a3e1d946f3441582021052326c495091e13c2173c03d05a50b6e16d82f305ce35c216dcc4305b630da318c4cf05a9036e32c865108de036c1f685418072054a293c181045d148e03e815285cb18c4172854105da149a172c6310a4630cc1728c388c6319342a086310a4d19362918c2e8c63150417f8d6e8a4f149c6c4454185e615020bec4bf02f9150617c82e11b5d149e17f82e71ae5148e2918c5305be3102291c2f105b6311228ac147028a14262c4820689fb11c403f8152894f050425344e7884611ea1e5c3f50795)))) (q (q (ReplayFast.packedGroup 6 0x263451a84a702120c5241cc8391146139441d48398cce16544218439086a20e24d5c92d1276249449e84350cce1654421c3ff196d20ee33389691772210a1a7c64b0a862e1433a889a84d311cc15182a5048608cc5c480451d2e153c63e826904fe09d45e5883b132a0d3c021899f12e62e5c420434f8cce0fec23b870d0e7e26ac1a7859709ca222a4d5c5e70bc216f4272888c932b10bc21988389077225c4ae89a9107613942de866714e509a62398489030e12342d78bcb1356265413489c51142010c4b3859b02e62d4c67a8d0908c12d4e4b38043040625cc0f88cd884d3199c1fd84770e1a1cfc1348953111613945a942698e1a1cfc2cb85e1195209a24cac42f086226524d5c9ab131626a44a3891f0cc20ffc63d8cb7995211da1a7c66707f6165c23b834f127d32a6386870b0e7e1cd42f08645194131f62318543126224ec493892507f6165c33382930b7a17843a1873b0e221c646ca88311a1209fc49485fd127931ee21a842f1355115e0ab845687a70f4c23c4b97815e03cc1b183f902ae10cc5cb445788f21c2c032868908ad015602a81ae98e325fc633cd4b06c931860ed87b7113923de6308c6703ae075447b4c679402078445c4c61927a228c0ed8986989333c40e88d1c988b31140ea891d06c6242a622c9bf06c62682616c90303aa2652612c99b131e25bc4d98c2381f2307676a8364983725141b2894a942b28541b18a32981f01e44ebc0c913ad0e562de8394980717ec07a862117ff1a3c08b49d193a228742cd804297fb233c1ae88d093a316542c989d097cb2ff40ea8be497fb27ec0f088b2844b089455e4bfb93e2078445644b189d615c425885ec97ef0d7457d48f986c623e25f3c2330b1e17ba112c6251dd6166c5428ab3071208924fbc67513ed2f960eb88f093af0b242e089d697c72f8c0f081d513fd2f8e45b81d711e92f7602285671673153c2448bcd09762c3a526c65d0b2a293410886af0e7a2ce42f34bd985b206bc02a808297ab22844c281db12752f4e49b81db13012f3616882d5000a00e406d81230105263630b898d085210d44d94b27964e22725e5cbb713360d744c74bb786d22eda5e3c94306ba25125aecb5d08ed2f062ca8593128d2ed65da81db17632ec44964bb5976a224a5ddc92503b6222a5dcc1570b7a157a5dbc36313112ed644e835f11292ec6497835f126d10ee25d84b91b490cfe21d82bb067d059e2d58166975b11345ff4ba9834607c467f4b2183462c8212dc25b03592e9e4f181f113d52e8e292844102361a3c3124b998cce14942ca84350c492e5e73c847897230dec1f74b8b883610f425085ab1349037606e8230970b228c447888d113a22642fe866114a92dfe68f81d119e52de633385950ec9011625a80448ecb10e43b287e895cf0a4c57348d79cf60c2a0f1c8d703c6076445243d39b760f4a5bbc94d0b2a26fa0a6c5fb0299275e4eb834496eb001416a415f82ae057a5b7c43716dd2dce3378b6f83ee1b4a5b6c66b08fd2dae335847694d72a7c1648aaa8903055c21b848108fd28ee51d8a7114ce29ac5368597085e21b4762413d827a0d1259cc2f905da35da587cc89161d0d1e59c88b5068d2d961ff8b6386c61a425a1cb430bd92d861748d7496bf123c7584b5b9302077c49b4b599b5a0b846c34b5787320faa5aac0dd045d2d4e1fe85930bcd2d2e2628b4a969b05543834b498b4a12825a1c5a912f52ce645a8b38960f2cfc5a18b06968b0b746234b43988e0b7461d4b3f967e35d41758d9a967f0b8417b8db2946b1e6420b4347946a0d1c4c1411b823604cc08e4b39946a227a59bc5950fd239c42ef4b31815e39f2593c43511252c8e16383ec964307c467e426d8d721b6a02dc4390fd236ec08e40458b2209b4152826d008a016c01386d70916122432c8555024613f406780d10319016e45a805a963f2a640eb8a0893fb16f4479c6670abd22d645a81e503b2078c45548b593fa23cc0eb88b4963b00fc0c441678c96059a587cc591bca30da526cc4918c20b7c61e47998216040414446b58d6a1d62136c7991d2e011425c879902ca123424584890c96155403f82450106293416c812304da09bc584c63702560a0a345c6b10d1527f60f081d513f92c1e62d8dd505f2366a582c37901112bde32e85950bc12bce2d285ec946f2b344b382351309235e44581dd12491a460ac81928247013c09180748baf0b2476c897c8abb25dc0ef892c836306c444a455b9caa2ce2290c73b0e8a1adc3688223026a0a7a0d8c2c91131016e02d82a504921e6202dc1b10bae016c25784b90976192c3288983129e156c2f789c1047e19a46a18d2f0b2a14844e189bb0c6e0564369899108361b3c1968ee08ab706c42eb848b09121a444e08799048a25942de88d7130627043348233091612242aa807f01120dcc57089ba8a43192c51b41b18ab60a942ad805b0aba175c25784b90976011457985d90b22122c24486590ca22bdc11f8acd03620344754828304ba148257bc48b091234bc69e8c1b0aaa0d2c1708d3695e712bc25c86510bde0162571c6d1053d2b3611c823f12ad156e3cc82490ab5293632c8657040a080c12e80a102a5156e022805b0bae1e642ad855d0972293456681df0466122c244855500fe0914044892706e616f449b8ae182b2157a566c2330916) (ReplayFast.packedGroup 6 0x9ba134c167008a3a5c134861f9dbe2312134c045010e059c15282431d2e153c2a182690eb634243ca82330b2a0ab42de87650a4a3b7c32e890711c60d742fe86f90c3d1d6e02281671d2e1d6c3cacedf12391d6e043804502ce09a474b82a5048608cc2a78543055a16f43b2875b1dbe20aa3adc5950eb60d7476f89068ecb3b7c47e475b8cba3b7c47e85250882189448386f98ea21d5439f86ef0bc2177c1748ea6855b3b7c46a42699d2e3b7c4594167810e0a941218b89008a153c3288167008609a40ea89e51472284c330836314161494156843510a234244f685fd03e23bac71a81338e9604cc3ad42ad86c6198421c87e90e1a1c2c37e87351d5a288c0698d610eca28ac71389d084d3011474b8b89010e059c15280430486153c246848b121222dc49188d900f20d8c134882d1a1206b410188e5034607c44808cf90a4a159459042698cc20d8c2a186510872055c34e82c705923b6448a416788c6021c1528243046601142a785430cce059c0ea8269139e271c4ec83ff09ca0d8c2de85030abe1cec0ab8eed108a34244e44269810e059c0ea866708e60a941218233008a153c1348d09055a28544f389ef07fe13942de850303e2157c39d81350d671adc36d42ad84d234240b3808703aa199c1528243046616541ff84e50bce1cf4357873504222e644ef81f113d109a6043816703aa199c23982a5048608cc022854f04d228544f3883b10a509a6043816703aa199c1528243046601142a78595055a16f41ff84e50bc21cf439a8b99140609a442642ad93c2277c156884684d30d8c59b41678cce118c15282430466011474b854f0a861acc0b388c1119222ec1ff807906c616f413488211a1222f477688bf0e12121e21a847684d30d8c33385430ca210e40ab869d058e0b2476c88c282cf021c0228e97054a08cc12186b30a9e1234245854302ce34240d6820304d2236c47383ff034607c467d42698cce165413485bd104e199c23184870e761e52134c5950cce2ff441488ce82cf059c0228e97054a08cc12186b30cce11cc043854f0a86194437c85bd04d23114481890b105e0ffc03c8157086e115c34e89190592390c48b42698cce1654134882797321d4439f879587fe1782134c5950cce23e441383ff087232a43f44167808a3a5c15282330486021c3598b890a9e123424585af04d2059c68481ad04061e5446d8ba911cd1e5633387951752237446f835d105310d442147958cce2ff446988cf07fe10bc65b4167808a3a5c15282330486021c2a781668d67199c231854f0a8622bc45288a711720ffc1b185bd0b2a17843a1873b0e223bb43f486b28df3236c4678823055a2342359c81f1a1222a2243cc2d1dda23720b3c2690cce059c2de848707f617843a1873d0e221cd46ca8827173220ba243c90511f6244441482ad86be14945bc42698b2e1654488416791b6234c46788230b2a01940578ba2810f01145c48269090e01142a78269055a14c413f82a304ea059c2448e97054a090c0c3823309161be404386b282cf192c0b385ab126e20f44c78bcb0c6e2e2c2248c248d6725344928945127e3ba41bb8173088a250c5e3831112960c146774087808a0a941198243054609a4156827f04ea1be4246820309123a5c0c3854f0f2a1acc4368597010e18cc774486d932e25744c5896d02e60d740f8837719a91ace4968931124e20c435989288f2b24dc4b1896f134a13940b981f10b2e33642558cd68df33a5c44e888b111a20744478741112e224c359c59707fa02bc15d843d097a0f0c37c86b2855b09a40228b89055a121e76f89bc855b21b42a180450a9e3a5c1528233048609a4243814d093e3b7c14a89bf13361e544b18b7717961974272846900f216f40b985df0e861cec37786a31dda1c647668ea703a617e416582ac90db011474b826910733b7c44e414d911224dc4978927124a24f423482930b7a19742ca84e51cca177c221814c890f3a5c5c482690b5e20e4243894d12a6222c5e08086890f011474b8b89054a090c244818704d220e42d784871dbe21b2043c04509123a5c1528243030e153c24584e5010e05cc67b85670909021e4ac895b06ee0d740438b7e90db22744b1898f134a13940b982bb19d212b467b4839911224b4498893d13a2139415d869a890f165c48f414d829a24d2134c04509123a5c1528243030e0a8c1198b890a9e1234245864b04d220e4298827f04ea16ac101863708361124188848712762284021899312ce267c4b989b702e607c41828cd2890f11cc5e58667090e222c49f8833107713945dc44878cce11cc5e5848707fe11dc38687090e7e1b9c380883b09ca140c4ac895512b603e44b0483b912a224c1b2889a890f22244188929126a0ffc2728486907309a423982a3054a090c1198b89008a153c24485430ca22f2c4d58839138a010c4c98967133e198441d88411a1225cc2fe8a551362034c5e683ec907701e421a86610a8619443f481570e121a7437382c906ca26c472189b6907301142a7847317960a9412182331d2e199c41c894312a6222c49f83ff09ca10d44368502907301145c482a504660a8c2a78473179626ac13484891d2e090c0c3848f091a122c41c8d09017e080c41d88a312d225d4272817303e2335c2b38cd49077199c2398bcb0b2a210c32c864b0836)) (q (ReplayFast.packedGroup 6 0x88c11982390dae12e40b28637083611dc38486e71bd2299c534818d1d9a0d940068037060629bc5af8083175a11242b942238cce192c111825904d211dc38486e705560a242d5863708921154156886308ae2a8a156c5430ca23a9c1b282c705923b6455b42ab8cce11dc38486e70e1a1cfc37b85430ca2165c0be83cb0b7a29b453480d305763a9c1df82c717210a26333822304d211dc38486e70916196432585430ca22a7c7668ea706ca12e418182c714d62ab431c863701a60fbc5d68109081a34fc726828284d3106c25c84a084b3199c32585430ca22a3c53384b90c6e106c23b870d0e121bf43738ead1d4e09a454941d383ae150c32888eb11d2074c23b87090dce3a9c16382c91db223ba0e9c41b085e12842d588ec82cf0ffc06580b103ae01142a78033091e123424586590cae150c328825909da12d42b88289046608e436b817102ca074c53b80d11d52149c0b341d383ae199c2ca82ab08ee074c38580790e6a2e6454742ab886210e421a8861152202fc23542898cce192c1108a9d051211dc38486e71552150c3288ea7058e0b2476c8abe8513192c20d8437085e107c4358ab5158a04043d98ad5082d0886333859503d6106c2188439084210d454a8861152219d420a82211525096606580b103ae199c2ea8033008a153c2a1865111ee23ac2ca807903da074c0f5817104661d3c46641ed886a23a2058c0450a9e11cc5e58289008a0964298854f0196199c01985570a8625e40f6878d0f1e1a941ff8977053a25ec2cb842f057611dc38687090dee1b9c1df83c31d9a3a9c04a80b106120b34338429d8c9616ac31b841b089231c423b425981960964144c23f13a909a60698b2284b301142a782950cce118c0198557093e150c4bc81ed0f1a1e3c4c386a507fe25dc21a84770e121b9c7668ea7060e0b2c34985f90b721c620e9c4770e121c2c351873503a606e45d2422186f60dfa0f5c5950cce32da0bec6670b2e10bc5ae415f886a07dc38340cb806601142a785570a86032c0be818502be14c41ff8691115627cc0f586a50d2a27c40f9822113ba088e1228d2c8443199c2de85e10e861cec38886ef0d6e11fc09b8135068a2d2c11141f38c96163c2cb863713ea106c22a84491096115c4fc418586c60da4501417d891e123432c86570ca208cc11f8239115627740688ea90a4e05940b3c0e10556027473f415f8ca2153c1ff8691115627cc50084ed0b2a057c4ee82451d52149c0f78631097612e4526415f87fe199c231864b0a860a4c2de85e10e861cec38886ff0e321fa423b8ead0bf6212c21889f513ee27e2065c033008a153c495823f08e62ec44ea40c781a632fa043c15916dd00ce022848d09163a5c5c482a50546090c04381670a6209d40d682030066057c06580c703aa0a220afc53102be07544e98377095e15c20afce970c3d032e01982a502ce011429880870466153c32580cb03aa057c272817d03e6163c2cb81850c6e283c2278a1083e707c42de821103e61ab409c86b2830b05f42988edf030907ce10886ad0d5e1afc39e82570c7e177a0c2c64b0b1e165c31b8a19083611245038a2714ca19cc07c417d854609d476f89ea82bf090c76f89e281970a942468243054609d4101848b035a09fc29884891d2e061c11980cb02be05f447188df0e823ba41bb88e111ba18cc2cb835d16fd057e1218e970559032e74b88b31152229c40f8741116222b42cb80af00ca10f425e868b023500ce152848d04860a8c0b382750406011424581ad04fe14c40438b891d2e153c0198043018e07544f28a1310a227b41b1815701e607c45058065086e057c34386890d7e1c2c0c28256818f010c45b88d902fa2392019c4630546059c13a827f010e0a9412180451d2e153c2a18667018e0a540ea8033118222ec41088bd00f2055c07981a307fe0d8c23f87090d461afc33c81d304360952019c087018e075433382a5091a090c151816704ea080c022848b035a09fc2988e970a9e127c2a183ff006605f446f80451d2e0a94121808702ce0a8c13a80c706c6150c24f854f04fe199c0ea83ff006616f4119882502ae157c26c8b3880670a542318823119623443c0877f02ae068c079807906c611fc38486a30d7e1b9c33c81d304b2095475380330c0217fc0f982cb0592032c38b417d834607c459081bd1c7a31aa063c6670546059c13a827f054a090c11980450a9e031c0be89cf138e21142de815709ca0d8c2af417d810e01142a782a50466090c0b3827f054609d406386670a620ffc272817d0b7a140c3a1873b0e221adc110855f08f60d6c20d857109561282110c13502ae1b6c0f8884882fb278442389db06c603cc4ef80650901031e3338e97053a155c45788a9114a229c40f81f10b7a055c0f586a50d2a0ffc1b1855f08fe1c3435c821d0442031c0be4167810e011474b8b8902ce09a414481d51dbe246a144cedf146109a60b38087008a09a40ea82891dbe274a144c04502ce021c13481d505123b7c5194289808a153c152824302ce09a404381d50466150c1448d091dbe165432e8ba713d628444f18211052217f423485bd0d690a2624580450a9e059c134808703aa0a8c14484e51dbe165432e82a3054a090c119864b0a8628444f18469052616f42ef873b0e7a1c6435785fb0422289c0f7879917b2) (q (ReplayFast.packedGroup 6 0x2622250c92703ba223224fc5050a71121e0ef892e8903224c0ee892c88f724cc0ee889888af10e42ca8ca908f5113640e81dd106110ee45181dd12791056381871e881b24cc0ef897c880b131c27943ef9d92054a1e0ce1f01e61b121dfc4c709e10e3644e81dd126d0dfe3358593086209a402286450ab21872184c93103be25ea183c5050a750ab649d81dd11410aae49881dd112d0a761ad828982b219bc11d83f5018f11fc063870c84d319742c985e0847b33341cf8cc4844b002c00a807484470aec6cc42218192292a063c73f018e163c76241f78f1212720f9c0d3170d07b615b82b307cd07a615b858b0939075e3cf849c83ab1e5c24e41858476140a063c5c10192192c32886fd0d72031a0c0c0d1048e03a20b2c23f1115049609089bd07e626c2090c3ff07ee26b2065c0cb07ee0fc44d440cb93460ff44d840c787c628fc1bd81ef0b1902c61c58e4e808b179c32085e2806718cc2d7400d808a00341ad8223030200341ad804504460482006c4af018e02c401980450a9e12243258651001a075c06584b503e615c41bb8a3113a6281c0ea8a3309720594250863901b63b6451083f717b9003606380b1008a153c2ab848f0912194409084b503e615c41bb899b131e25344de823f0976059409289a5001a0b444d683f705923224621400d81a6393c76c8cbf071a0b54764800d0441049625c84bb031e122c24482bb0b2e1a6c6988c3d05da06646bb81e905aa00e40414121808a02c40198edf02372f4c44e40db8ca20b4416a8e4f1d0a003c06d83c90242030a063c4af0972031c0c28045096a15c41bb80b10066153c54b8a4903e62b1c0ea8ac913f62a943258637083612ec0928aaf0892115456082ad10ce0c1407a86e900ca1a24381811b080a02b42d141258976122c15d8597087606f40dc8125191d075629285950972318c6ec82f9087506160638181808a02c401980cb9dbe2f92063c045016200cc76f8980816301142a780c7030a031c1ad8045044601142a78033018e04dc1ad80b10ca212c45f140c7816200cc02280cb018e063c5f184eb097219ea063c0cb0162011432c80c70cde05640eb81d509da12d40f980431416060451c81ed06161c5436886d3046608d46f489e483db106c21784a10b5628720c0c04302b219bc2478525086a28a41858a2b0e161c5439a86d10c4a1c1c4e88233046a1b5c4f2818101a203840848e7683ab011406580c703ae02c40198651116e2fec27581d515e623da0eac1590cde1944292843506161c2c38a87350da218945f38706818f032c0588033008a153c0ea81ed09da12d40f98a9b00862a9c0638acf097200cc058804501962a6c0fb854f154e122432586510c7218dc11e886902ae08941f98bcd1db22af2112c22508f108f65538a9b0916115413c844d156606b4542831115860aec0d183050976343a112c5430ca21c3438486f70dce3a9c1b282c705922b0c55e8449089a034c1f78ab310d20dec15d82aa83ef106c21784a10b562aca063c661086a07dc12c87e907e60fe44348abd018e2aca0fbc5250c96150c384870b0dce1cd47668ea706ca0c0c1648225158507b602280330162032c47a88e909d619ec2c785a911da0fe40f685a511ed07b633081ed0a4a18943aa871104b107564ff88ab09d607ca065c0b10066011432881d50196063c0ed8bd509d624b449281f715e624f20fbc1590cde10d40fb823d0e0d032e0ea81590cde02c401980450a9e123c2a1865104d2032c27684b503e6010c4cf899300f20a244e2829d0d3a0b1c1648ed913610aae05783c0853b106c21784a10b5626a2144c07902b219bc32c85430ca210d4185869d0e121c5416382c90dce1b444d883650e0e034c1f789b7046628dc07083930212149c015801883e719440f940cb808a02c4134854f03aa056433784730066150c328889517aa01e4065869d08362c9c4518531169109a6328893b111213ac0f9c24f097217ba0eac0b1006601142a785430ca224ac4bc898509d625dc0f98ea70dce1c240ea825915e6261a12cc661090d075632883f91685074e3288b32816301142a780b103a606165db81d70309074e0588033008a153c09b81d5008a153c01981d3016104de1b18978816304dc058825903ae2754119823b1bd2271a12cc0b10cce00cc022854f0a8619444e584b5148629041ff8269149e096420d842f094216ac522426987fe199c2a18651086a096623b87090dce3a9c16382c91db2291a110c075010507ce16385d683c310d44bb41378162199c01980450a9e150c328894102b224944a283ff08fe1c243738ea7058e0b2476c894881970b1c76c81b0816300cc022854f0162032c09b81e103ab07541b189f2826f11cc5d8836303b625e2065c0450a9e00cc05882410cce192c2a180cb03c207544f983ff09ca27c41108a010a6207cc2f387430e221bbc23f8477026e055c20f8343109627e40b3c3031759032e058824113aa02c4022854f006613941ff82410cce24ac4bc80cb130e14c44bb829d12f6165c217887481970ffc333864b0a8616542f387430e221bbc3f484771d4e20dc2188421059225ec4bf867512f902c601980450a9e032c05881d702ce074e1ad81d3044713b425a857083a70d8c475416787fe011405881670a62032c0eb854f0cce00cc244864b03a6) (ReplayFast.packedGroup 6 0x260c4d383fd0f3a253c2ed859701fa20fc4c882bf057636742d785b11c26124c24b83731bf9039610e82ab01f226f44d483f9001a152c2a681d717aa046c42089850f3e010c0728a3706fa095474786908237194402189850cde05642198d950e161edc3448233146e164c75481fb12e503e6155821d06fe0ff410e82ab06fe15342a7854b001a192c2a1865101f224dc3cb899b03aa25344c0811b052a11a42cb8669047e04cc41e80e512c616f42f087430e761d1437f86ef0d6e1c643688137131e0c241b28ecd02ce26ca09bc5bd129a260411f86690b5e26fc14f85fb026a08844d986db135a07bc1c8858c826708fc07ec6690b2e02bc0aa829f071a1b3207cc21d05560dfc2a6854b001a084c07c8941124a1e240fb815903b6222c072893f0b7a03f411d86e112a503f649f800d0a9615340fb89250cce153c4a18309085e11dc144870912921b9c1368c1a81cb196432b865101a2091411680e50a4e07f405e80fd07dd03e6109821d05560dfc2a6854f0a9600343288137046608fc5668ea912561e444bc81ef03d212740fd896b026611b44bf8977083a03e41af8c1c826725ac2cb8987086217f4650813314b504de09b821d05560dfc2cb82130cce153c006819302b20df41208255061211fc38687090e7e1b9c2f083cb0b7a07cc4af826d04d109562a78b631341090600681e1848a07820c9c5970a9e25e40c989570b7a25dc1af817c832715342a58791093a153c32880d1048a08b40f4858103f609542368311069e34e209bc21d0556084c120837f0a9e04dc0ac8bb5032504de12086670a9a153c2a5800d12561e444bc849d026e0e2c4bb842f02fa11dc2dd870912fa1b9c136836512fd0e2e12088f7086207aa109c21d05560dfc006838b0426250441984330f6e08cc0f042138a9a152c3288213046608fc5668ea90a4e1e4441b89b9093a378c59880f312d5084e2cb866704260e5441a88370b7a17843a18711132a33021cac5970cce10cc1ca8d948427165c2a6854b0ca2034412289b9045a149c0f782130ed212742c08de3050634aa109c5970cce02bc6ca870d0d62084a1c5c38b177625021c5c24107160f141f1439586f61c341ca895687c720c40ed8836878b165c33380af1b2a1c341c6c6b104290e2e40e8891111210cc6304241848208fc448437f934a0ffc2a7894712f6265c11f8b6312f50aae0068e9702d1087602c8939138226ec4d3821d130627044d383fb129e08fc155899086fb10c43db437b847e1eda10ec3fb0cce0a9474b82330486227c4b2894f02e616f42cb85e10e861cec38886b71b2a087441f8d0912e10dbe24984970aa90d9e23480f90c0610521a7c97912ee0c144bf433f822e1a3c65043098a9e2f2a155c9a7085e1eda136c39108d909a6493895b12b225841af836484ab0a14695413f84da04fa111c149011107ce3c58e7283c70e2c1f5414d8cba115a02cc6510aae05341a3805901e3093c2f88b1301d501660a680f10aae0034328805909be0efc0f187411cca146c24f855d0a3e317c6ea82f707ee368420683c51c9d078e0068557029a0efc02c84df06120ff42ae82bf044503c60a68557068e0034078824f03c33a7c07540f1829a176407881e3017e03ac0a68b5b00b203c40f180bf03e60dbc11981e10a36115405f8cbf0d221e4425341e18b2a07820f9c3f51d0a10320f0c66b04aa1d0c388847f16d605640f041e3829a17640a68b5b15be055c1b7805903e62db4386866b03c637a40a68acd067d07ce0a683ff16b5078e0a68557068e091425885bd04662b7c5ad81570cd62db4386873f09be1792078c14d16b60c240f18269029a155c1a381f3081a0fc41b780f115be060425885c101920d3c1f186fb0e120aaa1a7c37b06fa11b427940f187e219ac0a6800d1b2a1c2437380f11c76020a078c07700fe03c42434269829a2d6c13485d8867f1cfc0a684b10b7a155c1a386590c96195c2f284d9034213540c682ad819e03a2134c14d061201641fd866b0b2e0d9c156874304d2053402c82551bd10ab638882ab8b462daa134c4b1159a298212ac557068e08cc12285e10b7a12c20f1c14d06122d6c2ab83470a36078c0f9840d06de2d6c21883f116d61c2c37287090dce155c19f8487160a01dc07841e3829a17640a683090a3601640f183fb08620d9c5b5870d0e161cfc39a837f1bd22b320f1c3fb0862155c1a38233048a12c42de82690e861c441b38b6a829b3a5c155825508e60a9412682330a860ab424082430e8219941b584a11cca121421d81e30b7a106c1b985950a3e14e40a686f90c49095674b825505560a9412682ad071a02fc1a783f51d0a11ea1a7c2a5049a0ab412184a10b7a09540f1827f087616541c6836f08c6199468482ab0466150c0f585e108421cec1a78eed0b15095674b82a5049a0a8c11982ad071a113412184a103c6101421d827506de0ffc0ab866508fe199438687090d721cfc35f850309c2222444780f303e208740e88254880b165421c865309010aae74b82a5049a155c00682ad080a0aac24082bf07fa137c111445782ae115a243c48712f116ae26c85ec8b5312642aa433f80fe020c2ae805f0a3e0cfa2d1c42f0ab9164e0798e388b1707744944539912a077449744f3926a077c4bf44b1924e077c4ab436786b60d9c1b6808900fe))))) (q (q (q (ReplayFast.packedGroup 6 0x31c081807100da0754202826d03862c645408a31102a2bec13480790592038c155834507e21bac58586b9017639dc6a08ec902e201020e1c1d500da01cc02f838b04663b7c32c86570cd2070c144826901c602b41b3807d02a603b41fb81f286cf0fdc14483fd1cee2bfa0e1c1d500e6017c1c582331dbe153c05b86590cae150c1be826901c602b40e1807d02a603b40f9811310ee213c607885c83e7044c43d41c38a8602dc2a78edf03aa0df413480e30a96196432b82130386026475a41c380da01c4325854300ee050c04081f31892070c0d981f704d509b608181d500e6017c063838b04663b7c05b86590cae19bc1b38691042a09a407180ad04da01f40a980ed02260fcc43f426d8a9e01b4039866f02b239dc36986cd0d9e1bf4388830b1cd629f45788ead160509a606680cf1d6908561f988088207031c1c582331dbe152c2a6854f016e3a5c32585430ca2020c56d8077029201f403d803901c63b64015816303ee0a740df8103042a09a458c881505560fc473b8b0a84d301ec03e828f04da0a24746826885130fdc402426980f60d3c03e864b0a863b2473b809f08320fdc134426d8cd207dc03d834f00fa01dc147864b0a8619441448e8d1d9239dc24e809f083216342c7826d04d32b6457f887b087a09a210ac0830292038c1c5864b15b601ec056854f069e19442a680391db2031c11981590cde0dec34886d300861b3436786b10e220854185858f0836105c31b8b14871702dc0748149019e0224109856703410dee041814901d20d9e11989d4853b073c13581b283ef02741bd40c79dbe153c05b8e970a860d9c0ea80c7158e2af41f9829c818f0d9c0ea8edf0a9e02dc74b8543018e07da0eac0730ca23a14727809f1996058c0ea40c786ce01b40388edf0a9e02dc74b8543081a37cc07180e9080a01b4063807d03320102063c2330a9615342a78e9702c6031a1b3cedf0a9615342a780b71d2e150c328808300ee052403e807b0072038c0748ed90466058c0638367158e0c261f98abc818f150c06381f786120fdc55c40c78a86103424e8e7703ee3a3406341f787ea0872063c6670a8628ec2de81f7018e0e2a206c7cf0f721f2c3d083f7026d1016267822d05a10fbe267822d00722c121f2c4a9077d0f8e42881df11090f2e32c864b0cae1bcc1df848b0aa90f163318b28872b03d40798a8c872302bc661438d97ee2ba2081c1430c96040c137837b86f63b22089c15502362974089438b9096218c09b885886ff055452f811a853b0a74563426d9d8a1d0c37f86ef0b76119c09e826c86fb1e9c3df87f1181e2012184c9fb15722a9403c830886f7126c1024369892a16a21b3cabd154e275c53a42138cb2192c32b821286bf09bc143435d8b3624821a7c50d06290cfe5928ac703be28c2184caa513ae29c215fcb1703be2ae2155cafb1632275c540429d93fe2af4553813714e909b61368a5685130a243df87f113ae2012144c6910f721e843e581370f9d09b65528af9151229ec3348ae684d32ae456c8b1115ea29fc54586690b7a0d9a026c04f009a054a01cc03905a904f62dd82c9027a0f9212acb3f09be317a120c50f035d08b603f834b0111031e3338157018d036e3288ed901b63992110c3f11565087655e83fd1555036e26780da842713540c641fd9db20ffc1f98b1a80b7055c02d41f7948e2a4c555817d87f605f2099c00d026507ce50889e313ae2882099ce3b026507a608f807483c30524074414d87fe05320ebc2b705620f52081c017020639ca0e9c87906ba21c20dbc1b706d20d8c54741b7954a0d7454b41938fa61f241af87ca82e70be45f8416788a63ba2090c4630ebe139a07ec5fb085a03d419f40f19d1608c2062c1b718d9016602c80c501f213bc0e940e588aa18ea062c0590ca22e24078834681630d8c16481d708fd016602c800d0a86194407280c5127627043cf854f1ce6267c05889b101fa2f540f089671dbe26f41f9813681fb03140728651001a01644e0879f1ce602c44d8854f133e153449d8543054a3a5c11982431142259c0c381730b8203246a086bb0dfe1bbc27b82d10592292c75382fb19d9031607280590a860aac06287411cca12142218edf06b624e41a38983138626d44c882950cd211942fd80b706e625944ce85bd1d020d92062c2ab01ca003432881670a96153407c812103aa02dc06284d90ace02240a4807d00f603f407187971ced03f60ea86510a961534090854f0a86199c07e8159032616ec0f48bcb0abd07a611f823b127d064e0ac86671332257c1b185bd0476157a062c54d0a9e0b442a181e1018a24dc4b1899b135a01e40c9835b13ad03162a6854f05a2150c33381e901fa05640c9835b08fe1c2437386910476256c4938079018903f64bc836301f907a62a7897d1332257c1b1823b0d21075e6a58ea683ab194405881ed1ce5064e0458e0b05c9059e15580e500b20034328893913760d1c4c183ff03c225940b389af01a6389c65f89b5107e253c211837a82cf0ffc3ce8543026e26742a9855100fe127414e8088826f01e41b189d682673a7c74440b781a202da090c3ff024202c40ea40f9801a05a2072c0f901ca016476f89c081f3039476f80f881b72dd406d411b82aa0a7a07ec92b12f225f4607895681f3039402c800d0cb2195c32882ab068e) (ReplayFast.packedGroup 6 0x1a4c0bc815c8afb15f42578bda8afb0be459d457b8926123427b446f88de3b4218bc3db062e0f622bcc2a9004615e434244b7896e022a147c65f051d10363e48018863b0c7447489f103ba2a6218ec31d081a23fa1f5c1ed07d6054c04f8ec88a570e7c1d88cac8a2b1264247853687670fc41fe8adc875b17243a743ab9ce615aa054c0a907562d3c0e38b9e8757017c77b40a981521a0477b40a987662ef414c829b171a0eac0dc8929124e02a44928a6303e22e4a054cb9f0536249c14c892916d202a45c981f1124902a6327829905360a5c0548eff17662efc1428283075a18dc22a893087672e7c0e48b9f0532051414b8baf050a0a0c77984a0875719540e88b8c847b08f46688d9b0756373a11ec23d07660e8c6c9426581a20a6c32d823104ca145225dc549181d08e6280852a805f12ec0178df484230094786413f86da04fa09cc23903e217f42ca81390d5a084209cc6b70d7e04e2098c0730261158e26582d0862b015c18a42218c423b0c110455f82161854135455d849a0a822aac6090831154e0858ea2858b1834308849c805b00b416245518b8e393a2a2c02f1bf114e670284af1d3e067c075413f8cd60c2a048c15916e5023e048808f012604fa26bc52f1d6d00fe01f84d68a4f13ac274849c801b00346f7451b9bba0632288cd0d1a2a0bb460344d789ae0b52287c491091613da286cc1518260b7460844f38b0e160c32d44e7896637d2272c57d0af6196a271c4b90b651386305826e89a32e745cd8152898f17142e1849c89633a0c2e185a10bdd129e123874e825b04b4250c635025d127e1ba8e3687db171c1f643998922125c1cc800f05a9032616880c9090f134c32d44818de613c223fc5fd1d0210ea23dc3f10ffd11d62dd83f714950a4606680d1052111b648784df1219119601682c08623144418844578c9615aa226c6490bd9102627584e90c0904ee18285450cbe147c21485fb0ac21ccc36486ef081204ec1a1443d90ce2b242168ac0845b199c11641e38b96078a1f2c56307c910ee2a48ea6886718245d6441d8ba62d5220ac4d716390df62868ad4869709e46d8433189522d1a197c34b0c610cb62b1837c863b079c0ef88ac8637326c18d832d06620c74640431f9b2e32bc1928dc086370c6c18f832f1b050c6e646831b19490ed63a683b507660e7c667440d83b62822202c1db03ce286a1f7c56701150f8e2b2808a87a72ae41fb8ac6879f13440c341958cd6065418543cb9d0e03a21dfc4e509c62c321cac8b111da077c486420f89a20622000c001041d0e3e1d48a2c871b0fdc1fe87f68717055c1e9437d898e12a427a437b86f60df43ea81dd0f410df60f381db0f510dee3c3877d03be1e0a1b4c22310ae022427e803886a7113c241434f89ca138c576433f867e366c6d283a11b250cfe19f839f0762374219fcdd70752373a12ac15704a90ce6246820686672ffc3114215820a0852148c205093637ca12bc2910b7a08e40f887590d7a1b1c09cc6db0272095a16dc4490c6d02d61998dc30e620ce419a8d82808b02d402242bf816a2bda155c1f10e3e1b0470f417f806a05fa147c51f1dd508b6334822c838707540e1428981ea0dfa0afc1590cde057a043c66f010d06962d681a483fb03440fe426d8cd22b82134c66706c629ca12ac0f307a508b632e8ac8844319a414f4215842a106210ec07f06a5085620b838f08c1084e03e804083fb00ec10941f3967e316a0eac1d505ea0c0460f41d59aa20bdc61441c39aca353c17c8c2681b70b6c5ac8c5081b331446c382f91b95033e73283788193133c16840c780fa036402040778266031c0e58133018e033c28280b71d2e192c328808315b6164403b814900fa01ec03f83bf01c603a4318836f06d202b42da82331db205840e48e8d1cee09ac1628b0f03aa040c732828f023a14dc20d83e3088a055406440cf8aca072c04540c7818e19440678ed9045a036c1f740cf818e3a5c3288405038601fc0448373019e07560ea833f03fa0fcc51181df157907561ff83f7057e28820e9c1b7042a20520dbc3ff0511033e0e1807f080a04cc0db806d00e2031c32c8657019e02640e9864d1be60064074819d0081074e5b38b0e819f01b403880e3019e19346f940cf81c6033c0668eb505622c3a0e1c405026606dc038807300be031c74b86590cae0f2c0e180cf00fa038c074808902a602b4119837901da1c6c732874108860f3c58781d303aa0f8c08986630cda2caa0eacb0f0cd20fdc0ea81df04aa281428f8a2483ab044c43e41d383a60fdc5538acb153621a456187b5159d074e55b8a9310ca2a8455f87b51575070e06383cb026606dc1b484050cb2195c75a8163019a382c071809901020b920dbc6510106052407180c700fe0da4099807d01d2067c0b08ec9013e393c2c8836f00f639dc2d88e8d046602b405b807715b6022c74b8631058a2c3c081811d07c60554147864b069e0de420c8e6508be106c31c827701930e5408b86870d121b2c14f86430cda19e458d80c9150504761fe83f7142e077c5804103843a0fdc11040c79d2e04cc2a7854d1dbe0e2c11980c706b602240458571029201f403d803900be01cc0ea8dfb01c606dc056810305b60d9c1c6410382b219bc16d847507fe074c08d8a5d0239031e1c582331dbe153c05b81330a86)) (q (ReplayFast.packedGroup 6 0x82c0ca876b08560b2c15c85170c7e0cec2b082bb05be1f342278da8832b059c08087d907021f443e487a1091e1264229826706aa1f0429d8c2305020652105c1010fb20e043e887c9055e082c2128e170f99059e08087d90f42017c157816700e60a3c3ea42af82021f641c087d10f921dac215820b82021f641c087d10f920acc15a820b04b708741a987cb055e1f32105c1010fb20e043e887c90f420d6c1b987cb06ca0c1437486e5067a0aec1c1844f0f99065615882b506520cd46a44193856a0adc2aa413f873a106c15a82b70b1e18a431983c3083202b47774101827e1dac0c98101032a0d74105844b0f9a166c3d5420b84160acc1b087cb06ae096a1b0c7d103261e841b687c884730d94206410184721f4c09f876b08361084080419384720acc15a835b043a064a12dc01700220054005825b0fa9065611c87d30cc206543e48a5906c10db6633836086bb082c28b8355041604fc3b580730f9214943c8435187c2101a105c3510faa08e41ae835b03260acc15a820a86c308e43e982a904b10d763e482390fa610d433081950552320c23b43518f92185c2ab851506a204fc3b5849b091e0ac415a87ab1d0e32fc3e685b306b90d463d0813f0ed601cc147c1d90f2108e609f876b051a1f443e4823908a21f3414783490f960abe18282ae851f04fc3b5823908a21f2430b87d50a2a147c3e686170936123c15882b70b660cfa11cc7c90c2e120c77487d50a2a147c09f876b051a1f4421482b51b8a0c141b987ca832b0ad415b85fd047104fe30b813f0a2a3b7c30b813f0a2a0acc1ab8194827f0acc1478195027e0d5c3ea41958fa6055c33087c908821e8415a82b70f96064c18587090e161b9c344873506ca3b343e885531dca1f0209fc28f0fa6055c33087c90882043c30b87a105620acc15a82b70a8e147c1b6813f032a1c2c39a8eeb0f82154c22e8db505be367a147c7c9051e3b7c3ea434985660ad42a7837106a10a3e15982b5051e1f2c1b9821c851f1e8428f85470cbe110415882b5056e1ed41b087d10aa61f0414787550ea61bbc397843b0ac20b7c1748d9a86270c4c1a48776855f1f243e582b105660ad415b82ae87070ac415982b51afe36a41708c4c8703111418a42cb8ece0a9c15882b3056a0adc1aa844f088a1f343e882bb060a35b46c18d7b19020b3416585190a3a0e041c1806300c21d721c3c7cd0b261eaa1aac2b1056a02d43e44115822a11da1a4c8170846204218ac2b5056e2cba189c313085a10e440643138eea10843b9430d861a10fc21c87fa861b1dbc2188774857328f476a847c855f0aec6b682c90d4e1f3a13dc2b304f5040608087d085530adc1ff83f30fae15443e7428d888e04020ebc5a703ad09ee2db85bb1db21f3a12dc51f081908e63e085fb0aa61f420f6c5c703d9087e15982b70d4d085615b83f907fa0fc440a85511009082e2a783508203040420942038912124c27483aa81cf091c073416582ca22820fac62b0cb507161ba857083771414283865a835b172476b417b8dce10ea0bcc5a10b4a12720bbc52b19560ea465a4175836a05ba001c55b0005057620289f503ba2ac209dc21508b904460e28e9481ef01fc18a40ef80fe153c1ba835481bb0d8409d409580b215aa049c5d301b9015e02b8349062501262e484a6808f07545874001800200bc05440018092011c02f800117be2e84046c299028a0a5c0e4828309420a12024c00117be2ebc5d0404780022f7c7798b5080030a6414d804717c2000477a8b94800300040238be109720252000cb5100420cdc0008b8f094a02340878ba10376195414c8297050e185c11c80490e4502360dd86551cc201a633e80498e42000e0e8815c80032e8414c8f0b17920c8c0238be1094a0aa432a815b0536128c5a88021009200045b88093000603dc3198bd702220ee4426885b055e05d40774003808e2f8414c8f0b179219540ad84a316a200045b884ff094a000c2bc8bd10afe051409783c7004718cc271400385323c2c0008b710126128c5a88bc90646011c5f08655098a2f0c046863301ee043c001817b02f205da001c2991e162f240248021064613fc25282a90caa056c00186710dba1b8c33e82bd00460c3410f8069073a2f442008341036a0e640d641778536277a07bc299052e0a1a046cb7116a219540a2829b025e2f5c088884d02ee216a000cbc9008e2f843278145070e105c5eb874917a2100c1d28000808f011c1de8b71076e2f5c1d48bd1013e0e740464047894a0aa414c829b008e2e3c7858bc909fe0c8c13d8b5100421c4c02486d50dba1b6436f86830e520c3407b8b7103ea08345ca8ba1040606fc24b825a83eb13fc32a81f5172a2e0470741f58d52056c2bb80930d2619c40bd81f481ef19540ad8b2d051a00ac7828b950aee1a4c25f84c309822f6c59d80310006025c07b820b0b3a167c32e86190c363b0438e420b895e052c0a78145041605b40cf84d084f7128c5d0404796f609ec0238bd084f70a6414b827b16a22e840e38ef884f7027c13d8bd7079202363938ba0808f02345ca8577012e15f40238713012a2d42023c501094a0aa432a815b0daa1c84349809516a2011c0ae8179004219c204ace451741023628084a505720aa432a815b1e0a2e040468b7117a200840238713012a15d436a86710e42) (q (ReplayFast.packedGroup 6 0xad415b817e831b0cdc191818c83bf0acc0ef8267064a0b7464c426785620acc15b8d9307be35d212dc2b105660bd45b0425385620acc15b8c9305ba321210dc5b3076907ce3b984510411063615982b5056e32441ef8c9c80cb16fc40587df05620adc403851503e5006e76f87df0fee123c24c82bb1dce1fbc0c680650f26006c6af821b0a6e0c141c0880280371fdc15882b7047a006c1da423d900e1fdc24d8017091e0ac400582b7178a18cc40585150a3e08f20c6c2b1056e06346398c8500ce0e8c63242398ee2200c3ef880b05620ad476f88070a2a1ed418d83730fdd08be11a87bc841b198c15a82b703e208d43e28b4d0aa61b3c36588030d1a1cd42fd8117041a188210ec38d1011086e15882b5056e35741cf8d4884330fcc3fd421787e21dba0d1c1a3032a082e1f887dc84130fc43fc41f38a3e00d419f41df85660ad415b81de834711440d141df9b7a0f7c6d541a38eda06560a48167064a05d20c9c5ad1cdd063615882b70a5632141d08c8e82631eec11a8130831708543fb417f9af60f7c6b6417585620acc15b8d4d07be351a0b5c7a5056a03bc0ef880682cf0acc15b8c7507be31da0adc66f02ae03d446b830b015a1c2c73787350b1e04a20a4c2b3056a0adc6ab83df1ab9051e1f987de827f0a8c00a411782aa03d408b413188363c4409487510eae1ae43688a3f169a20142288770825317ec331862081cb0f442f84097828e196a033c3d10035008601082bd0dba19fc0334069817e0f5a008ccb3002235f41958c8680972e2400a401d863e00746be8329190d00d624d848f1c2e16ca00dc017001604a2008c3230021000e15882b3161e00d41588003186e0ad46be848f0016066c6738d4f02de39140da81c9037e321c6cd8d13003601a40334035891e002c0b6401d86420cd464f4011866e327a001c2b300220b846ac82b30562036c587801d0ad207cc00882e1091e002c159816d0006066c675401d85660ac4587848f092a13d40cf80eb00220b8415982b1161e123c24a84f51ab2066c6758baf03e6000e15982b51b4e0074247800b02de06d472281bf192a346419280028023123c008802117e239146134011856a312c15b8c5505660ac458780db091e1254008818f09ea05ac2ab8569036a07cc0988a2d1d22397c5fc401185660ac4587801103363632008c2b518960acc621801105622c3c06d848f0016300407286970e4a00d42ab856903e6129427f832302ea14a201ac2b31886300407286970d3e1a6401a815b056a312c15b8c5505622c3c24782a7092a002c27a864d033e05bc09f850d012e19dc613804b037e302a09fc48f001605bc0da82b51896126c00b8205040e1724129822f1c8e052460581c1010504c615a82b718aa312c1c78c5c8023126c10b8017040a0acc1588b0f091e002c0b68011033e0acc09882e11a4a34d410c8cea82630ac4159850d183208646004011802212540cd818a8243151c3d141018c9217c2072c4c502fd005600b8011002a002c20681670fa603943b58157031a0d6c15487a1002e0ac4005843708f21c24373813f0fa20d943e587ab024204043e6845901860aec1c84121856601fc15a835906ae01dc1bd4101826204043ec81210f8209dc15981670fa60aa4072876b02ae06341ad843708f21c2437387a1027e1f441b287cb00fe0ad41ac83570faa19ac32585430ca21c3c39785a70c72145c2d5856082430acc0b387d3055203943b58157031a0d6c21b84790e121b9c3d0813f0fa20d943e5807f056a0d643d583570faa19ac2a186bf052a126c00b82530242081c13d8a650fae33243dc413f82ce1f4c15480e50ed6055c0c6835b086e11e4385868902021f6415a82b70aa60c5422483870f8104c6072876b02021f643d0801509320ac400582b5056e06bc3c881310fa2154c18a84490f821f343e4807503460aec0328c6e82631e8409887cb02ce1f4c072876b02ae06341ad82a9002e004400a800b084611e438486e7047104c63d082b306ae07643ea40e58f420acc09887cb06ae1f5414787a1052a0acc09887cb06ae1f542a381670fa619ac15a81010fb210cc3e8818d0f92107c1ad82a908ee1c24231847100fe0d6409f87c10c061c6413d87d70c960a0407281010fb204c43e5847100fe0acc15a8359027e1f0421987d102ce1f4c0c687c9083e0d6c15483570faa19ac23b87090e02194415b87cd0e720f9c3e7413f802a002c1a582911d3904c615a81010fb210cc3e8818d06b6059c3e982a90f42005424c8341032a1f043058e5704f203fc09887c906f206bc22a819306ca01cc73687cd0dd61bdc09f41958f420ad408087d908661f440c6835b02ce1f4c00b8011002a002c206841f184504c600a84991cae09e407f8131035d064e08087d908aa1f3415d87c8831b059c3e981010fb20ac415982b5043a1f2c1b187c9031a1dac21987d1060a35146bc845505761f320c6c7c902ce1f4c15982b5043a1f2c1b187a100f21524154846302021f6414a849b002e00441588495056e055c21b84790e121b9c1a2836505921f443e78553062a11240c984fb04121f34076818d0f720aec33c8ce50436348a0b3c1010fb20e043e887c905660ad412d816702021f641c087d10f921e8415982b506b60ddc1b987d50f96151c03c830506ca1ba437386e50e56) (ReplayFast.packedGroup 6 0x5611f86d28017152405840038006087c00a82b1056e006c03380651cca1dd400583d507ae00d42c780ad102e005c189880d00421a343aa81290095008608b804a802f019c00a80651cca0084409800b006a205c00d87750f620adc15883d7015a0f542c7849b002e0ad42a984110f8e081c66487bf03e2387c36186b1097a08cc11b8e5309de1e12010c067002a0194732800b006a205c3d8827b00361dd401184670936005c15a82b70416197c010855308221f1c10385f719921efc2e082aa8043019c00a80651cca002c01a88170cbe082c00d8775056e0ac41ea858f04f6008c2338313101a03d42fd8e510eaa1d2c36483510e31002e005801b002e019c00a8e650ff6008403488168043019c00a8e650ff6006c3ba801700160c544068427004101a6186802080cf0fcc0114035802a075a011c01b002a0ac415a82b70ee2008c3fb83d507ae163c05687af006a20140ab80650b4e202c21c86611806200c2a987c506320f0466481f10f7901960e98035802a3992011c01507f2399440240218186005415882b7075e330c1d18d8e8037006c00a8e6503160fc400a8e650432006e00a82b1056e01a200ac21f0046074c00d80650f622e2400a8021025602bc3df823501f900860118065043e0084159803506ae1fc4164801b044a071c033817480cb087c1f98020806b087c01083f30046087c0e9881300ca008c10f81d3042a1fec40980dd0046087c0e9824f0f6200843f1836b006a092c05b81210029037612781490ca2039407540658f0a2e240f3403585660adc69983df1a75008e76f821f00420acc01180350c9a0194227851507ee206440d851f04ce096c16e8db680cb0fdc23d40358046087c01082b1056600d422784430a2a3b9c06e80651022203c164851f167e311a06ec51505620acc13c8267167e2d12032c2b3056a0c140bf82c901cd00d6011821f0042006c02f841b05660ad401a8217171200540aa80650ffa094c33682c901ba0824182817f01cf0bdc61f40dd856a0adc2a983810f86231c4004065843e0fc40104035843e00841f880230b7e145410f8021051a043c0f987fd1002147c12d80dd04a5008e00d849b091e0ac415b80230fca00d409384510b7e086c3ee4035843e008400d805f08361db41f88b8903021f7400a87bb088619b43f087ad01ea08d41bf40238fce087c1fb80218046008400a8b8903a5008e01180210f4a005400d841b090a1f7c112835b1dbe09f415188070a2a202c138865f0a3e151c3e2825b1dd61cb42b04023803604ac09f80218036017c20d87af006a201433780650202202411f80e70ee2008c1bf80211015039e24d848f024e11540c94065806a20143d7801b0836039c09880650f7904c612381ad0315039e40287af0836126c00b82b5056e202c0b587ef00ca1ef466482070aa6200c057877108b60d8c0ad40af824e039a032c16b0fde08d41b18090806b1ebc00d841b05620adc03280af0262049c2288035076a1fda098c80b0fbe1ebc24d801705620acc3b88edf100e14540c0851f040a1ef459f820d182d02be3ef87af0036005c15882b70b7e113c3b8822517061fdc76f80af076a08f415d8cbc80cb006c02f841b101219a411f80650b7e0e043b8828910050196404801b00be106c40580230ee2114410e40238b2a08fc33482b5056e05541bf822101da03d42fb84191005006e00d8473043e06dc247800b02da126c00b8023016e0812011c21f0046006c09880650aba332400a83f3045e1eba098c023026203f6247800b02da093c15882b301fa349a098c21f004620240ca87e682031fdc1fd88088047006c00b848f001605b408087270046087c3fb83f505021ffa080c48f001605bc0df81c902da006c239849b002e0ac415a82b700ca07b41278b8902620f642fa80bf033613bc72083ad040a040413782871dae19440a4831b028d052615982b506f201fc1ac4131891e002c0b6824f07a203aa032c01b08e6087c0e9402181ea1124401401b8036008403287e2824308d43df40fd85ba019e17b8c2080cb019400d8021043e20142478499031a14fc0e4819480cb006c010821f100a077c3f140218042110c2278451043e08e2010c443089e114420d848f001600840b6816f03923a5c0c680150fd61f843b687ad02aa17ec14780eb015a019c07e87e70bea13bc6ef4021834606540b38065002a055422787eb08861f842fd814902ea0f7420d848f001605b40b787ad036a0a3c0d280210b1e0f4407381210261008620d844f0fd6110c3f085fb02aa198c07a839d05620adc1ec80ad18060ccc2cc8020834b1eb43f5849b091e06943f3428f8cc608cc12787e70b2a0882032c48f00160a84124816c80370a3c00d8065052206543ee429180ca006c24784990fba063431a81c90a7d01961f8801a8047126c00b82b1056e1c9c01183b48037087c3fb806500361dc2032c2b105660ad4146806510061f7c1a482bb0fde0c146b682eb1861079e0f38014851f08543fd4281849e03aa0efc1df031909ee14a87a68417151c3d3412183de0fdc233820b08861f9c3f087eb199212142fd87bb06b60a4c2e08edf1dce1f943ed81210cbe0b2432386ed08761e8a129cee70fd9077e31a8194831b0ac415981df031a05fc195825307be31fa13cc7f50a3e1fca0bfc2b10566)))) (q (q (ReplayFast.packedGroup 6 0x4462578e4481ff07cc10140fb82ce17b203ac04d00e9023611b8e24804706d4091808d0a8a03ec0918adb004602341498e87044215c4197856a811b008c0468005036a3bcc56d83e31dee020c03d8111096a0a9c135816902de14fc0dd80090a0e03fc1378e97050903fe113821881f3165445f408d804606d404680ff01f215aa07fc08d004600140da80ff07c6045a07fc08d1bb60012046c023036a03fc011812315b606d400283e3175e12d4046816f000e00240888e9705160a0c0cd852d018a0872091c1b500463bcc07fc1330ad5008e01182a5004603fc56d82971d0e13f40918249004504be0d084b51df9048e07f8023052e06d42a28169091212d40f880fa81ff008c1528023048603fa00fc01f05ad03fe01181b51c7a00140138123052e3914244822f0492068202ec291009a0432011c02f01fe008c02e80fb025e0a6c56d8e87011600140ec808304420d3415981aa825f008c02e80fb1d0e03fc14d8adb011600140da8285010608841a6832f05aa00fc2e882b10405017645a802301fe00140da84b500ba05bc0038e95045503fe017802315b6022c00281b501fe04bc07d81d90106053c1a6803905660632097c4b5175e05bc096800705063a540f384e081ff008c56d8e87011600140da805d01f60a141458299010608841a6807b03e20b4c24484910926134c0b781af00120814137861506f2385c5ab40fb960e06f40dc405d95b614f45d7812f0515008e0178005004e06d409181b5000a03ec02e80271de60ad40b7848b05b2008c24482a101fd0ad614c864f16110a86040801f0dea0b5a07fc0271de606d40b7848b05b2008c24482a081f7009c00281b51e1e0a14145816f1de6102c07f806b0912122c16c802306d2007c04080fb05ad0ace3178609062202d2115c29b15b618b425a8baf060e04b4101828309c2089e115822703410ac6324825f04610a9e31a826a83ef00ac0fb41e7896a079c15342af8c5e080a148c08102a50a3e09e80e283730a3c0dc8b0e851f31fc64582ed17d909ae0a18bce848304fc07141d388de173c09041b985ea074a011c02303722c1a0f2c02b01c5029e05383968357063416a419b85060a2c10c84e0818b17442e68120800b06d400281e5055e12bc7168e2b000e00ac0628241035e06ac289850f0532082c0754005836a151414881e5018a0abc257819b033e05bc74f8005000e00240d784910a260ac414782e105660b5c20e8e6304d50abe0f28291036a1514157828e852306d471d848b05b212bc779854505210ace6ad81bd18e90ac66a981bd18e50aa60a78088854302240a78368852719642b5429185420a4c14882f90551008e28882b100463022158c2df05c23032157c291037a31e417c8c7285230a446b342ab82ce17ba0b9ccb102e6321a154c1b91a0d06ee0dd81f50a7d09ae0d581af04d6125c10242a79d4a05ba150cc2b03723012149cd030372354a147cc2b037a2faa0f2c1b51de62eac744419383263b2a034c53100d2189c14741d9963e07940ec89f085230be46a9428f841a048211dca37127e250411d8042851b18b410f42899db20492140c6510ad909ee24881b284f325341b189448433086410242678e9e012426484f684a7012412984f7099208fa131c263039d07ce0c281f280cf0a64033820284cb096c2b88dfb0115096e0d3808a84a70a6c06881528077080c00f832e806f00ec01b8152823f089408f8152807b0f445c1401f803e00f20c6c01f031901a600f80688377007c0dd41f5803e07d2125c01f07d508fe00f8264847b007c2844239803e1202026c01f009908de00f84e48193007c064422f803e146a112c01f0e35088600f8522843f007c379421d803e287a10dc01f0661086600f8588842f007c74e4137803e04da053c01f014d085600f86068257007c095420d803e1352105c01f15d5082600f8e028133007c04c4203803e196a0a9c01f02a507ce00f84f30f3507c600f803d05a907a644081e882a30fcc581401f82a2007c56941ed899a13d200fc1a5003d07a60f48873084221ba0f4c42308722b920f3c497091a14ea0adc4ef0be617d40758b130b8a170c328815b1d95077e20a8704834b12bc0d241d787120fa20e9c2dd192d06de09380e2807b00f42a041ad80d601bc09341a5833e38c20d1c4cd0996010400c4195809e07a20c9c6510bdd021605c8084831b133c2434179847e0afc3834003800605e20c5c0030405061600182c482ff000c1d540fb800603ea0bac003081105ae00184b082cf000c263415b8006135a0a4c00312a1051e001846a828b000c764413f80063a3209ec0031ced04de00185dc8263000c75a412b800639a2094c0030c09035600180d4824f000c6f940d78006035a00cc00300310486001849c822f38145f4856a821f0cac19b8ce28203192c2b74097828a025a046cef3011903f630482da806b0fcc01a40f582ae235a073c3f70279002e1f9800a81cb19a40c240dd81a60fb206dc4e10505021600180bd1d1a3b2403580848163000c045808900fa3ad2057c1b9077501a62b284e480cb1194071404b81b6019402582ef05ba3102033c0030c1e184c2934065809630bc1718c3280970bac17e82f71add00d62a4813680470be468d40218c1609dc736401b8b7a08ec2f040179242329c6c2832b191d) (ReplayFast.packedGroup 6 0x13641528069130a255c4bc85bd04d220dc74f814680d3001400a803700b20d6c1bb82190d21018e07287430dfe3aac6c589ac80b30054044808b00f601f4757813d010a15ca006c037002a0a940b480051122228402c8005002a0a940b4889100c200dc24f88951072228426c815906c623cc00685bd1cea099c4464061806e005400280610342127c1008377005e086401f8b0e80c300dc00a82a502d2001444888a1040201661ad837713aa227201bc01502d2001476f803709de227402c83751b1622640d8856307e634d202cc00502d200dc2778edf113a005424f8895002e0d8c06e81b11a6500de00a815b006d0116059812e806f3b7c00a82a502d20014448889d0cde05641008375112a222400588990b8e17ca001c4ef006e000c02281a080070a4c00140378ade00dc2b840039db6062c0c98215000501160b886550a6214b403482aa806f15340b5401783fe2d0200ac005002a005c0ce8095000a08cc00b8249096e0d6c1ba8377048a093c00a8171007e067401b86550aca14c4296825f008a24dc4cd8963097601644d64045800a12dc1bb8565002a05c432a823306b60dd401f8017033a093c1248245006e14b4298825f008a25e44ab892b0a9201e44eb897d00b3079c5874045800a12dc1bb8565002a05c432a823306b60dd401f8017033a093c1248245006e14b4298825f0d2100de055894d137a26044b189bf045a16f42ca85210bbe2bdc18081250516087200bc01502e2195400b82a304860f3c0c38e59045615ac316820c806b05d4105401b803605c432a8857006d006e0b886551d163864080820c802b08cc0b48005002a006c5c48e970546090c13f88890ef21dec44588a104ea223440e8295111e16f4079803506b60dd41bb88951126227423480790a9210dc33383ff02ae09a412a869d01ea095c26d84dd00c2018c166808f0bfe18043ae4035800a3a5c1518b89052e01640a7401b802a08cc0b48005096e0d6c1ba837702120114122801b12ae24ac4c2894112f226044bb85bd07fe00d40be897d12f6034c00080e3197e02ec060826b028a1bd200dc37706ea0d6c0028087126e258c4a689bd1336263c3348549025a20f408d86cd0d9e1bf439f86ef01ce10ec1b289ad058e26cc06981350036165c0eb89a4826b075c101412d800a0ddc49b83751336152403c898f137a0d6c092812d09b203943a186ef06860d9418184331365049609280d30269021e1ad89d506ee0dd41ad800512ce24ec4cf8993006a021c4d8884101a62d8c09accbf040504b6002812d012901161198891112a011444e41098466091c127888d1112224444a8893113a19bc0ac80790a9200d40438899103a0374163869d083e10bc44d86ab112d03be24f808900fa2d041324017802e127c1198169000a224444a8839008b2d944504017893e08cc0b480051dbe091c127889d111a2224448866f02b2225401a836311320374163843b15c61bc200ac169000a005474b88a3000a3a5c0b482a311162e244508243111a04e44478273103a08cc0a68838802b08cc00280ef002a0d6c1ba8377008a0914055893712c626fc4a689bd1302266c4c781390b7a19742ca854912de0a6400b84d90bbe1d0c3a286ff0dde1b44073843b06ca046c4d682c7136620f406982130212090200bc00506ee0d6c1ba80ab129a26fc4de8963027225bc49b899b0a9211a42ca89810cba16f414a898f0a8a04d425d8af702f226b43a1873b02aa034c3778719107a085c76683650bee07cc0408303136619d42d78016826b04940ea8203035e3a12055c0ab12ae26144a0898712ee16f41ff82591ce22bda055c0ab13aa2712055c9d502be264a022c37702d20014451889104de227200ac0ef046600141008045048a127c044808b10ae088c03d807d1dbe1364113822d002a24dc4b189bf129a26044cd82950b7a165423485490bbe1d0c39d87450dfe1adc38c86d10bf60a7c08d89b3026a20f423a86db010a08f44d681ef072602aa00ac22d07fe00544ab898712f2140c1b187430e2209644bb401582b209e400a8969134216f41b1826c84f324fc13c89fc844f089c1478202808b03bc10084d9046605a4002888b114622444508839002b16541ff8045002903be1198169000a3b7c127889d11462244137820109d600140b4889d114609bc44980ef1796057a137c169000a0d6c0af889284cb0994025412d9de62eac56d812c84d7050403a8ada83e70c9c05984b51de62eac090816f1da6142c283800903e5063e06880e282d305a40c78e0482d300140c78169096a025212fc1250512074e32481d2831300dc0c4414f8ade053c2b6423d80d601bc00c422f84be08f2115c3cf030e02cc2b54201800a01642b740ef81de0804704420384060fe41fe89bc844f26144cf8b631379087661482e9184108666c5812481b7036c145420393520ffc4d241df85ce10546dc82d08127077c04941f3840a1d1a0f3c0d309663c020ecc0030c71059e01282248293059c0a441bd897217b20ddc093007e1c120dcc0fd00b906d6001867a835f02fc145419b801208f2011cef704160f2a002c005004606d470241958446038a0c6ce751b71059e01280ea829f12a428784f7051a14fa091c4ab046e16b2002c023033e00141e54111895e3a7a002c0050222008a08bc0250329)) (q (ReplayFast.packedGroup 6 0x1c4039800900c2073400a827700823b6c22b856b04620df4107800f00ba038c08f804381fa11241e684108083000c00a827700460734006829b01a20114148808100e201cc0048061001612ac00dc0e3013606e408f40158006008c0e6800d05360344022829101da0d6c70e807300be0024030808f1db63aa41198287021602cc00d8093002a244c415891b123a23c42dd8040802b117403b80150879006e0218a4900362312047c0030046003414d80d1008a0a441ba8e1d00e6002403080e31c82024c04d81df050e04c413080c70452023a022c00d01a2000c00480610162003c022852f0a66031411884151c32096c172408f8ace025a042c00900c2003414080f0802b006c00a4023811e000c041807b00fa02140e48022811f2b6c006829b1d0e021400480611db6115c11881890912124c0954085801201840068e8700cf12bc005c18d09ed00260068095010a019c03085c9001207ec0de817e8013172404780090015023e2e48e330bd9019e047800d012a1724030829b0ace019c0cd8760812b000c04a802f013202760e381c281330034068808f0006018404c81f9010607940a2409981a20a6c04e807101320a4204ec0d1010601f403d80e30056378204cc0a5067205b204ac08f010a0184006829b0006159c2bd84af09ee39d410f825301021d840048207045e098a047c00d01a2023c00140918536159411f8290811f02c404e80e2810b000c00680610a660344350407798ae065c6e94043808629444ea8a4080c302dc006405b837e0d7a02cc0a502a501260368148807707a4048400d8076000c036800d029100ee743800d01d100563488014806300c425f80ae803700ec00d8b4d02aa110452f404182aa05e201dc1db1465006e42781db10550036006819f001a006c12780588037000c0e5801b010601ec03e80239d0e038c09e8065038500766b28c2705da356200dc00d049e016c02c401980320f4c089822d0789006644183f710f50036001800d04fa00640428003038e000c006827d04a200640ba83ef004500660018041001b000c006804900da01c43b181b6802b076c503400d801a02ac00c85710546005200cc00d0156000c03884e70385003600682a300c215c400ac01b04a1003600a8edf001a016c76d857108ae0a4c2b5854b003a2b6c74380830076038c03d807d01ee38fc76c802b00322c3c09d8367016a2ba200ec01b0ae1005e00080a905ee2cd2006c003003a14d40068017033e016603b856a802f13bc00b4035881e117200ec095001a000c00e807300da01c401a812701c6127c0228081033e06640e081631db6115c149811f027a084c06480810132078c71382cf024216d46ff805c808b03bc2b840358006072c00ec035001a000c00e819f02c2058c77b8adb1d0e3b6c0e28df50106038c125807b00fa04f4047401d801a00d404a8233000614bc299808b1dee3a1c1f1835b06ea005404180e308e601ec03e813d08c20b0c07b82a3000605840a2809f008a016400e404583a6393a00ec01d0d220112059c05f06b60a4434880ed021607a41c5886b10d207ac42a4095812a02ae0e38002812b00340cf808b06ea3a1c56d8ef7006a0034001805b1db6020c071807b00fa04f4232808f02c2092a047c2d300b22c3a02dc1c9000500d6127800d8006003413e803500b6021612881750bd639b201acddb0069016e001853504fa15ac22b82510a9615340ec40358006003477b808b04fa094402d85670069016e0068003008314d413e8251002f062c2b5854b0369003600687370082003426c82330006127c042805f00e601b40388dfb024e396400b835b0ace02041288f0f024609c414880ed01c602b41128099027a043410982c70ac6389c1c485b707aa106c02d866707fe045202dc46300b62144443887910be0a542a4866108fd016e0ab811900b61a1c57e817b1471005e0208085093e37ec00b804a810b0124020406380c62fbc1918bf480c70cdc1928c4e8083127c006800300c60214039806d00e2049c047813d0176094403e8297054609c40a981cd021a115c76d856b1c4e03241e78040811f000c042808780da01c40db408580c601a60418e8700f601f41474063805e005400180630ae20a4c034807980da01c40408225036d01a603182931db6127c006808315b63a1c03e80e300d238c424482d5161d01a602c802b0495018e006800300c2073439b4061800614cc74386a080b30fe41ff8150801b000c00684eb009201c40b640499d0e1d8c071400d80360032022ca6713e22a4c25d8a8e8037006c2b5867b1d223bc407180271d0d006e001852f0aca14cc73380fb1dee020c743823700f601f4071813d0b65005600180731dba3a1c03d807d0481003600180b1093e15c4080856f001e096c32c81ab05c9002e0de816c8007002c05b800b001a005415280050036000c11d401b800a0054152800d003608ea01bc2bb0151006e00a800b09de06840228ecb032607f458980e0801705a4002883902d2001400a82a511220034337803702ca001400a82a502d222440ac804900360dd444a803f01ba22640058888806f05a40028015054a2244006888d046a222a006c015054a001401b806109b2003424f805906ee086405b8069137a26044cd806312c501a60028061001a005401b849f09da) (q (ReplayFast.packedGroup 6 0xa5c0048073006d00060068b7d00060024039800d0016001c05c8b83049e0004732800504050036001800900e601ac037800d035a045c1108094801b065400480810006001c006800b8012002c001400d835a0082004c0031d1202e405e80848007002400684ad0006001c044802d1cb500360048003011201f403f8b4100950026004800d000e15cc0018194801b000c04540098006001c75c82c10079000e0048003029603a40d28b7a8013000c77b80070052023a001c00303c203ac00381670795000e00383a70006004c71e800300263a1c51780e28007001c03c8003002a004c0038e891c623a443b1802b002e0e14244848b0186050c03d807f031200e404f8019037e03dc0078243049a09f4138800900ba0044006801a801f001c0018b0f063a00340074019839e0a740d98649089a01dc39b4013800e004c0148007002602040b380b7010e059c72482490a7238ec013848d036e019c02880db0385004e00380131d0e0192009c09306e6004c12780070a722b6c0418e5b00563a7c0a28489013e07c435380050085004e009809306e6093c05b80070006020c00a81cf15b601ec72d8e010056058c0fb8145013e007c732845f003a006200fc55f04f6017a00cce5d04f60162009c019049202dc56d80831cb607dc74f801301b5006605b80831cb607dc00180150126093c124819f033239940418e5b02c2021404f81bf15b6001c00c845f050e185402d4019800e00cc041807d06e63af4317805703561a9c58781030006006400f811d15ad007e00f8045160e0c0403040198766003619f808d00320cfc00683a11b2234440128c34803f018c018401b877e11b2009c48b00a9001e00380bf00d2002e037806b036d001e00380030016060427c802f002602740344013800e034414d80690026030403a4013831e001a005c0b7000f01a4003800b00da052403881b7005e06940e1400d99d2368c61e80251a2d002e0058b7d01d6362c72080410036001c0178111008d002e034800b0446022415480e3009a0242005c0690a7200bc00580d3001a3a12005c069004e05bc246848915a214e4017800b01be003608b800c801701a4017800301c639245bd81b7019a007c029800b02660282003c00700d2012400380131d2e0102009c01305060a64145800700d200bc15681e11c8204dc06d8d3f006a37b41ea858502660aba00dc03f1df60682009c00701d5003604782910079001e03481c700d200346ed806900a2013c0098007005e092406d82831bd634fc01d83d8801b01a41088069004e06da004c0230012003404b801a801b00345764097812e077450689df027227a204bcaef14f204e45434009801222b469081d119ed017604b805d00c301841958d80812f37dc0308cb88127000c04b403b853209740a28208806330ec618832b17d900960c8855900610086012811e802f00ac1124015802a005c049824f002a005c25484f10996012a00bc03d002b02b400a81cd1dee086c25481cd1dee18b411c821f049e13d200ac0ad002a005c10d4015815a12a4052827d004200ec04c806d00e20204127812701c60c74109813d002a047a04cc0ad004217a477b824f065a02aa01dc24f0075008605680af00420dcc00b84a907ca13c426480a880430204254807100da13c426583e506f202847118099002e12a427884c909260f9404d81f502a6082470380a301ae008405340af87ca12a427884c91dee02ae0fa80aa815b07240e140ab9dee3a1c56d84fd019d02a60fa80ce814b06740f640a181023aca04dc4a90c4e08e204cc141020a068a04bc08b020e0de204ac13f036d007600e85b080ef06a403b4085828a020a01ec03d010a025417a8301186502560428d8905ee314a049c03b0095024603e813c811f02a400082f705ea2cf2046c177073e0ec41928dbe807712a401d408585fa0bbc17d8c3880ef035411840678b6a081406680e280c30c9419b8dc680bf061420c405d99460c8c6454059825218e2022c173008a2fcc17a8bec808b0bdc1808c8a8087032c5874035806a0812020c2a5006d00fe265801e807b036401e8c5905e230da01ec2ff05e6366201dc4cb09e900de0018346806b028402c4023869e23fc26f890080430c5c1ec8497061e0e6a00ec36f046d006e4e681dd14a500660878c68802b00dc007c15d072900360ee8a0a80170f6c1ec84430735000e76f80028013240407c8902800700340048cc9001a0a6c001802300e601c4068800f0a6a002c2b884570ad6038c0408291023e0df404d804300ba008413b803480170034068800900c2002c001800f0a6a0034068802300e201cc14d84890956008400a808100360a4200ac003001e14d400680d10109003e030800f1cce008a007c00f001a38740688003004601cc02f8009053600542b881c51db6038c074835b052206ec11880ad046603b401f8019003a00bc023401d850e042c01d83ff0611003e00680d100460a6c00180450522003c00e853501c6026c00a84571cda00d601e863c803b008c006829b01a20114148808106ea000c03880730012038c0dd809b0262047c00e852f0a6615940d380c5011a025c0488035030603fc1ea401d801e003406880450012005476d823106ea00fc00e4015801a0344004806100cd003e011800d0536034402280810006) (ReplayFast.packedGroup 0 0x8003001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21810 : (runProg 6 (evenMask 217) (s21810,get4 s21810 0) p21810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h30 h36 h68 h72 h76 h82 h87 h88 h90 h102 h108 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u18 := (R u82 Z864 82)
  have u100 := (R u36 Z1818 36)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s21810 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4672,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5463 u87 87),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2295,(R (R Z6774 u68 68) u108 108),Z2295,Z2295⟩,(R u63 Z3139 63)⟩,⟨⟨(R u72 Z383 72),Z5186,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1546,Z5648,Z1546,Z1546⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z6993,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,Z3418⟩,⟨⟨(R u79 Z648 79),(R Z5283 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u36 Z1838 36),Z5840,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u49 Z2707 49),(R Z7423 u30 30),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3733⟩,⟨⟨Z951,Z5369,Z951,Z951⟩,⟨Z2089,(R Z6274 u108 108),Z2089,Z2089⟩,⟨(R u113 Z2947 113),Z7745,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4203⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5059 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1364,(R Z5495 u87 87),Z1364,Z1364⟩,⟨Z2351,(R (R Z6830 u30 30) u68 68),Z2351,Z2351⟩,(R Z3200 u30 30)⟩,⟨⟨(R u65 Z446 65),Z5206,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5726,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2542 49),Z7012,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3525⟩,⟨⟨Z704,Z5311,Z704,Z704⟩,⟨Z1929,Z5867,Z1929,Z1929⟩,⟨Z2768,Z7487,Z2768,Z2768⟩,Z3794⟩,⟨⟨(R (R Z1021 u68 68) u88 88),Z5396,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2139,(R (R Z6514 u30 30) u108 108),Z2139,Z2139⟩,⟨Z2992,Z7766,Z2992,Z2992⟩,(R Z4328 u87 87)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z5086,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1409,(R (R Z5533 u90 90) u102 102),Z1409,Z1409⟩,⟨Z2368,(R Z6849 u68 68),Z2368,Z2368⟩,(R u63 Z3233 63)⟩,⟨⟨(R u76 Z500 76),(R Z5227 u90 90),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5743,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2607 49),(R Z7132 u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3591⟩,⟨⟨(R u79 Z747 79),(R Z5329 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1977,Z6030,Z1977,Z1977⟩,⟨(R Z2805 u102 102),Z7685,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3861⟩,⟨⟨(R u82 Z1108 82),Z5415,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2158,Z6576,Z2158,Z2158⟩,⟨(R u63 Z3037 63),(R Z7808 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4472⟩⟩,⟨⟨⟨Z256,(R Z5139 u102 102),Z256,Z256⟩,⟨Z1483,(R Z5582 u90 90),Z1483,Z1483⟩,⟨(R Z2400 u102 102),(R Z6882 u68 68),(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u63 Z3267 63)⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u80 80),Z5251,(R (R u76 (R Z612 u68 68) 76) u80 80),(R (R u76 (R Z612 u68 68) 76) u80 80)⟩,⟨(R u36 Z1822 36),(R Z5808 u102 102),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2665,(R Z7346 u30 30),Z2665,Z2665⟩,Z3665⟩,⟨⟨(R u82 Z902 82),Z5347,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z2033,Z6106,Z2033,Z2033⟩,⟨Z2880,(R Z7714 u30 30),Z2880,Z2880⟩,Z3884⟩,⟨⟨(R u24 Z1193 24),(R Z5435 u87 87),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2192,(R Z6686 u108 108),Z2192,Z2192⟩,Z3094,(R Z4604 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4688,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1287 u81 81),(R (R Z5478 u87 87) u102 102),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2319,(R Z6784 u68 68),Z2319,Z2319⟩,(R u127 Z3153 127)⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),(R Z5193 u87 87),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88)⟩,⟨(R Z1551 u90 90),Z5683,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2525 113),Z6997,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3452⟩,⟨⟨(R u79 Z659 79),Z5290,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1875,Z5846,Z1875,Z1875⟩,⟨(R u113 Z2732 113),(R Z7442 u30 30),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3758⟩,⟨⟨(R (R Z966 u81 81) u87 87),(R Z5382 u102 102),(R (R Z966 u81 81) u87 87),(R (R Z966 u81 81) u87 87)⟩,⟨Z2110,(R Z6306 u30 30),Z2110,Z2110⟩,⟨(R u113 Z2956 113),Z7751,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5066,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1376,(R Z5500 u87 87),Z1376,Z1376⟩,⟨Z2356,(R (R Z6836 u30 30) u68 68),Z2356,Z2356⟩,Z3209⟩,⟨⟨(R u65 Z452 65),(R Z5210 u87 87),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5731,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2568 113),Z7020,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3553⟩,⟨⟨Z716,(R Z5315 u87 87),Z716,Z716⟩,⟨Z1933,Z5871,Z1933,Z1933⟩,⟨Z2776,(R Z7641 u30 30),Z2776,Z2776⟩,Z3823⟩,⟨⟨Z1057,Z5401,Z1057,Z1057⟩,⟨Z2144,(R Z6528 u30 30),Z2144,Z2144⟩,⟨Z3005,Z7772,Z3005,Z3005⟩,(R Z4360 u87 87)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5090 u87 87),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u76 Z1437 76),(R Z5538 u90 90),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2380,(R Z6855 u68 68),Z2380,Z2380⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z531 15),(R Z5234 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u36 Z1770 36),Z5749,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2622 113),(R Z7158 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3613⟩,⟨⟨(R u79 Z751 79),(R Z5334 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2007,Z6044,Z2007,Z2007⟩,⟨(R u63 Z2826 63),(R Z7689 u30 30),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3868⟩,⟨⟨(R u82 Z1120 82),(R (R Z5419 u87 87) u90 90),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2169,(R Z6610 u108 108),Z2169,Z2169⟩,⟨(R u127 Z3051 127),Z7817,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4520 u102 102)⟩⟩,⟨⟨⟨Z272,Z5146,Z272,Z272⟩,⟨Z1495,Z5600,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6922,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3271 63)⟩,⟨⟨(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108),(R Z5259 u102 102),(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108)⟩,⟨(R u36 Z1826 36),(R Z5812 u102 102),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2678,Z7361,Z2678,Z2678⟩,Z3682⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u90 90),Z5351,(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨(R u36 Z2041 36),Z6130,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2897,(R Z7731 u30 30),Z2897,Z2897⟩,Z4128⟩,⟨⟨(R u24 (R Z1205 u8 8) 24),(R (R Z5445 u87 87) u102 102),(R u24 (R Z1205 u8 8) 24),(R u24 (R Z1205 u8 8) 24)⟩,⟨(R Z2237 u108 108),Z6710,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3106,(R Z4617 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4708,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1310 u18 18) u30 30),(R Z5484 u87 87),(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,⟨Z2342,(R Z6808 u68 68),Z2342,Z2342⟩,(R u127 Z3164 127)⟩,⟨⟨(R u1 Z411 1),Z5197,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5718 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),Z7001,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3460⟩,⟨⟨Z689,Z5297,Z689,Z689⟩,⟨(R Z1918 u102 102),Z5853,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2743 113),Z7447,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3762⟩,⟨⟨(R u24 Z976 24),(R Z5387 u102 102),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2121,Z6340,Z2121,Z2121⟩,⟨Z2972,Z7756,Z2972,Z2972⟩,Z4272⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5073 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1393,(R Z5504 u87 87),Z1393,Z1393⟩,⟨Z2360,(R Z6840 u68 68),Z2360,Z2360⟩,Z3220⟩,⟨⟨Z479,(R Z5215 u87 87),Z479,Z479⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5735,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2572 113),(R Z7028 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3566⟩,⟨⟨(R Z721 u80 80),(R Z5320 u87 87),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1940,(R Z5956 u68 68),Z1940,Z1940⟩,⟨Z2790,Z7651,Z2790,Z2790⟩,Z3830⟩,⟨⟨(R Z1074 u81 81),Z5406,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2150,Z6536,Z2150,Z2150⟩,⟨(R Z3015 u90 90),(R Z7788 u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩,(R Z4408 u90 90)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5100 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1442 u90 90),(R (R Z5555 u90 90) u102 102),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2387,(R (R Z6864 u68 68) u108 108),Z2387,Z2387⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5239,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1812 u100 100),(R Z5790 u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2633 113),(R Z7165 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3619⟩,⟨⟨(R u79 Z755 79),(R Z5338 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2024,(R Z6082 u108 108),Z2024,Z2024⟩,⟨(R u127 Z2846 127),(R Z7694 u30 30),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3876⟩,⟨⟨(R u24 Z1130 24),(R (R Z5424 u87 87) u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2181,(R Z6654 u108 108),Z2181,Z2181⟩,⟨(R u127 Z3062 127),Z7842,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4536⟩⟩,⟨⟨⟨(R u72 Z285 72),(R Z5163 u102 102),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1528,Z5604,Z1528,Z1528⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6971 u30 30),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3317⟩,⟨⟨(R u15 Z620 15),Z5264,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u36 Z1830 36),Z5821,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2694 u100 100),(R Z7378 u108 108),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3688⟩,⟨⟨Z917,Z5360,Z917,Z917⟩,⟨Z2064,(R Z6150 u108 108),Z2064,Z2064⟩,⟨(R (R Z2911 u88 88) u128 128),(R Z7736 u108 108),(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩,Z4168⟩,⟨⟨Z1236,(R (R Z5455 u87 87) u102 102),Z1236,Z1236⟩,⟨(R u36 Z2244 36),(R (R Z6726 u68 68) u108 108),(R u36 Z2244 36),(R u36 Z2244 36)⟩,(R (R Z3120 u108 108) u128 128),Z4636⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4724,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1343,(R Z5490 u87 87),Z1343,Z1343⟩,⟨Z2347,(R (R Z6824 u68 68) u108 108),Z2347,Z2347⟩,Z3182⟩,⟨⟨(R u65 Z434 65),Z5202,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5722 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),Z7007,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3505⟩,⟨⟨(R Z695 u30 30),Z5306,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1923,Z5858,Z1923,Z1923⟩,⟨Z2756,(R Z7456 u108 108),Z2756,Z2756⟩,Z3767⟩,⟨⟨(R u82 Z998 82),Z5391,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2134,(R Z6450 u30 30),Z2134,Z2134⟩,⟨Z2983,(R Z7760 u108 108),Z2983,Z2983⟩,Z4301⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5079 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1398,(R Z5508 u87 87),Z1398,Z1398⟩,⟨Z2364,(R Z6845 u68 68),Z2364,Z2364⟩,(R Z3225 u128 128)⟩,⟨⟨(R u76 Z486 76),(R Z5221 u87 87),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1712,Z5739,Z1712,Z1712⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7034,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3575⟩,⟨⟨(R u15 Z731 15),(R Z5324 u87 87),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1944,(R Z5994 u68 68),Z1944,Z1944⟩,⟨Z2801,Z7666,Z2801,Z2801⟩,Z3854⟩,⟨⟨(R u24 Z1080 24),Z5411,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2154,Z6558,Z2154,Z2154⟩,⟨(R u63 Z3019 63),Z7799,(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4428⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5116,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1471 u30 30),(R Z5564 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2396 u102 102),(R (R Z6875 u68 68) u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z555 79),Z5245,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1817,(R Z5803 u102 102),Z1817,Z1817⟩,⟨Z2647,Z7331,Z2647,Z2647⟩,Z3637⟩,⟨⟨(R u15 Z768 15),(R Z5343 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2029,Z6092,Z2029,Z2029⟩,⟨(R u24 Z2872 24),(R (R Z7700 u30 30) u108 108),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3880⟩,⟨⟨(R u24 Z1186 24),(R (R Z5430 u87 87) u90 90),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R Z2186 u108 108),(R Z6676 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3086,Z7852,Z3086,Z3086⟩,Z4552⟩⟩,⟨⟨⟨(R u15 Z320 15),Z5170,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1536,(R Z5622 u102 102),Z1536,Z1536⟩,⟨Z2476,(R Z6989 u30 30),Z2476,Z2476⟩,Z3327⟩,⟨⟨(R u15 Z634 15),(R Z5277 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u36 Z1834 36),Z5828,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2698 u100 100),Z7416,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3713⟩,⟨⟨Z936,Z5365,Z936,Z936⟩,⟨(R (R Z2077 u100 100) u102 102),Z6168,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u49 Z2932 49),Z7741,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4189⟩,⟨⟨Z1273,(R Z5459 u87 87),Z1273,Z1273⟩,⟨(R u36 Z2253 36),(R (R Z6743 u68 68) u108 108),(R u36 Z2253 36),(R u36 Z2253 36)⟩,(R u63 Z3125 63),Z4656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4676,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5473 u87 87) u102 102),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2300,(R Z6777 u68 68),Z2300,Z2300⟩,(R u63 Z3140 63)⟩,⟨⟨(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88),Z5188,(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88)⟩,⟨(R Z1547 u90 90),Z5650,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6994,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3420⟩,⟨⟨(R u79 Z656 79),(R Z5284 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1871,Z5841,Z1871,Z1871⟩,⟨(R u49 Z2719 49),(R Z7434 u30 30),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3735⟩,⟨⟨Z963,Z5370,Z963,Z963⟩,⟨Z2090,Z6282,Z2090,Z2090⟩,⟨(R u113 Z2952 113),Z7746,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4212⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5060,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1366,(R Z5497 u87 87),Z1366,Z1366⟩,⟨Z2352,(R (R Z6831 u30 30) u68 68),Z2352,Z2352⟩,(R Z3201 u30 30)⟩,⟨⟨(R u65 Z447 65),Z5207,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5727,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2546 49),Z7013,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3536⟩,⟨⟨Z705,Z5312,Z705,Z705⟩,⟨Z1930,Z5868,Z1930,Z1930⟩,⟨Z2769,Z7590,Z2769,Z2769⟩,Z3810⟩,⟨⟨Z1025,Z5397,Z1025,Z1025⟩,⟨Z2140,(R Z6520 u30 30),Z2140,Z2140⟩,⟨Z2997,Z7767,Z2997,Z2997⟩,(R (R Z4336 u87 87) u102 102)⟩⟩,⟨⟨⟨(R u36 Z151 36),Z5087,(R u36 Z151 36),(R u36 Z151 36)⟩,⟨(R u76 Z1426 76),(R Z5534 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2375,(R (R Z6851 u68 68) u108 108),Z2375,Z2375⟩,(R u63 Z3235 63)⟩,⟨⟨(R Z510 u90 90),(R Z5229 u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5745,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2609 49),Z7133,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3593⟩,⟨⟨(R u79 Z748 79),(R (R Z5331 u90 90) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2001,Z6032,Z2001,Z2001⟩,⟨Z2806,Z7686,Z2806,Z2806⟩,Z3863⟩,⟨⟨Z1110,Z5416,Z1110,Z1110⟩,⟨Z2162,(R Z6582 u108 108),Z2162,Z2162⟩,⟨(R u127 Z3045 127),(R Z7810 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4488⟩⟩,⟨⟨⟨Z265,Z5140,Z265,Z265⟩,⟨Z1491,(R Z5584 u90 90),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6883 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3268 63)⟩,⟨⟨(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),Z5254,(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108)⟩,⟨(R u36 Z1823 36),(R Z5809 u102 102),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u36 Z2666 36),Z7354,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3670⟩,⟨⟨(R u82 Z903 82),Z5348,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u36 Z2035 36),Z6108,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2886,(R Z7717 u30 30),Z2886,Z2886⟩,Z3885⟩,⟨⟨(R u24 Z1195 24),(R Z5439 u87 87),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2212,Z6692,Z2212,Z2212⟩,Z3095,(R Z4608 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4692,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1292,(R (R Z5479 u87 87) u102 102),Z1292,Z1292⟩,⟨Z2326,(R (R Z6788 u68 68) u108 108),Z2326,Z2326⟩,(R u127 Z3154 127)⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88),(R Z5194 u90 90),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88)⟩,⟨(R Z1552 u90 90),Z5694,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2526 113),Z6998,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3454⟩,⟨⟨(R u79 Z660 79),Z5291,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1894,Z5848,Z1894,Z1894⟩,⟨(R u113 Z2733 113),(R Z7443 u30 30),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3759⟩,⟨⟨(R Z967 u81 81),(R Z5383 u102 102),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2112,(R Z6308 u30 30),Z2112,Z2112⟩,⟨(R u113 Z2958 113),Z7752,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4264⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z5069,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1382,(R Z5501 u87 87),Z1382,Z1382⟩,⟨Z2357,(R (R Z6837 u30 30) u68 68),Z2357,Z2357⟩,Z3211⟩,⟨⟨Z455,(R Z5211 u87 87),Z455,Z455⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5732,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2569 113),(R Z7022 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3560⟩,⟨⟨Z717,(R Z5316 u87 87),Z717,Z717⟩,⟨Z1934,Z5872,Z1934,Z1934⟩,⟨Z2778,(R Z7642 u30 30),Z2778,Z2778⟩,Z3826⟩,⟨⟨(R (R Z1070 u81 81) u87 87),Z5402,(R (R Z1070 u81 81) u87 87),(R (R Z1070 u81 81) u87 87)⟩,⟨Z2145,(R Z6530 u30 30),Z2145,Z2145⟩,⟨Z3008,Z7774,Z3008,Z3008⟩,(R Z4380 u90 90)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5091 u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1438,(R Z5539 u90 90),Z1438,Z1438⟩,⟨Z2381,(R (R Z6858 u68 68) u108 108),Z2381,Z2381⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z536 u12 12),Z5235,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u36 Z1771 36),Z5750,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2623 113),Z7159,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3615⟩,⟨⟨(R u79 Z752 79),(R Z5335 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2009,Z6054,Z2009,Z2009⟩,⟨(R u127 Z2834 127),(R Z7690 u30 30),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3873⟩,⟨⟨(R u82 Z1121 82),(R (R Z5420 u87 87) u90 90),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2171,Z6620,Z2171,Z2171⟩,⟨(R u127 Z3056 127),(R Z7824 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4524⟩⟩,⟨⟨⟨(R u72 Z275 72),Z5147,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1496,Z5601,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6933,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3272 63)⟩,⟨⟨(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108),Z5260,(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108)⟩,⟨(R u36 Z1827 36),(R Z5813 u102 102),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2684,(R Z7365 u108 108),Z2684,Z2684⟩,Z3683⟩,⟨⟨(R u82 (R Z913 u81 81) 82),Z5352,(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R u36 Z2042 36),Z6136,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R Z2907 u88 88) u128 128),(R Z7732 u30 30),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩,Z4148⟩,⟨⟨(R u24 (R Z1207 u8 8) 24),(R Z5450 u87 87),(R u24 (R Z1207 u8 8) 24),(R u24 (R Z1207 u8 8) 24)⟩,⟨(R Z2238 u108 108),(R (R Z6720 u30 30) u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3112,(R Z4620 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4712,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1311 u30 30),(R Z5486 u87 87),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2343,(R Z6809 u68 68),Z2343,Z2343⟩,(R u127 Z3165 127)⟩,⟨⟨(R u1 Z414 1),(R Z5199 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5719 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),Z7003,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3463⟩,⟨⟨(R Z692 u30 30),Z5299,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1919 u102 102),Z5854,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2744 113),(R Z7448 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3763⟩,⟨⟨(R u24 Z977 24),(R Z5388 u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2122,Z6410,Z2122,Z2122⟩,⟨Z2977,Z7757,Z2977,Z2977⟩,Z4292⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5074 u90 90),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1394,(R Z5505 u87 87),Z1394,Z1394⟩,⟨Z2361,(R Z6841 u68 68),Z2361,Z2361⟩,Z3222⟩,⟨⟨(R Z481 u12 12),(R Z5218 u87 87),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5736,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2573 113),(R Z7029 u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3569⟩,⟨⟨(R u15 Z726 15),(R Z5321 u87 87),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1941,(R Z5966 u68 68),Z1941,Z1941⟩,⟨Z2792,Z7653,Z2792,Z2792⟩,Z3831⟩,⟨⟨(R (R Z1075 u81 81) u87 87),Z5408,(R (R Z1075 u81 81) u87 87),(R (R Z1075 u81 81) u87 87)⟩,⟨Z2151,Z6546,Z2151,Z2151⟩,⟨(R Z3016 u90 90),(R Z7789 u108 108),(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R Z4413 u90 90)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5101 u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1447,(R (R Z5556 u90 90) u102 102),Z1447,Z1447⟩,⟨Z2390,(R Z6866 u68 68),Z2390,Z2390⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5240,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1813 u100 100),(R Z5796 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2634 113),Z7324,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3620⟩,⟨⟨(R (R u79 Z757 79) u80 80),(R Z5339 u90 90),(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨Z2025,(R Z6084 u108 108),Z2025,Z2025⟩,⟨(R u127 Z2849 127),(R Z7695 u30 30),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3877⟩,⟨⟨Z1155,(R (R Z5427 u87 87) u90 90),Z1155,Z1155⟩,⟨Z2182,Z6664,Z2182,Z2182⟩,⟨(R u127 Z3063 127),(R Z7843 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4540⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z5164 u102 102),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1529,Z5605,Z1529,Z1529⟩,⟨Z2454,(R Z6982 u30 30),Z2454,Z2454⟩,Z3320⟩,⟨⟨(R u15 Z621 15),Z5265,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u36 Z1831 36),Z5823,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2695,Z7382,Z2695,Z2695⟩,Z3701⟩,⟨⟨Z922,Z5361,Z922,Z922⟩,⟨(R u72 Z2065 72),Z6156,(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨Z2912,Z7738,Z2912,Z2912⟩,Z4172⟩,⟨⟨Z1241,(R Z5456 u87 87),Z1241,Z1241⟩,⟨(R u36 Z2247 36),(R Z6728 u68 68),(R u36 Z2247 36),(R u36 Z2247 36)⟩,(R (R Z3122 u108 108) u128 128),Z4640⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4732,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1355,(R Z5491 u87 87),Z1355,Z1355⟩,⟨Z2348,(R Z6826 u68 68),Z2348,Z2348⟩,Z3194⟩,⟨⟨(R u65 Z437 65),Z5203,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5723 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),Z7009,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3506⟩,⟨⟨(R Z696 u30 30),Z5308,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1925,Z5860,Z1925,Z1925⟩,⟨Z2761,Z7458,Z2761,Z2761⟩,Z3769⟩,⟨⟨(R u82 Z1000 82),Z5393,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2135,(R Z6474 u108 108),Z2135,Z2135⟩,⟨Z2984,(R Z7761 u108 108),Z2984,Z2984⟩,Z4303⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5081,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1401,(R Z5510 u90 90),Z1401,Z1401⟩,⟨Z2365,(R Z6846 u68 68),Z2365,Z2365⟩,(R Z3226 u128 128)⟩,⟨⟨(R u76 Z489 76),(R Z5222 u90 90),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u36 Z1723 36),Z5740,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z7036,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3578⟩,⟨⟨(R u15 Z732 15),(R Z5325 u87 87),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1945,(R (R Z6010 u68 68) u108 108),Z1945,Z1945⟩,⟨(R Z2802 u102 102),Z7667,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3858⟩,⟨⟨Z1086,Z5412,Z1086,Z1086⟩,⟨Z2155,Z6560,Z2155,Z2155⟩,⟨(R u63 Z3024 63),Z7801,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4436 u102 102)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5118 u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1478,(R Z5570 u90 90),Z1478,Z1478⟩,⟨Z2397,(R (R Z6876 u68 68) u108 108),Z2397,Z2397⟩,(R (R u127 Z3263 127) u128 128)⟩,⟨⟨(R u79 Z556 79),Z5246,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u36 Z1819 36),(R Z5804 u102 102),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u36 Z2655 36),(R Z7332 u30 30),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3639⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5344,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2030,Z6096,Z2030,Z2030⟩,⟨(R u24 Z2874 24),(R Z7703 u30 30),(R u24 Z2874 24),(R u24 Z2874 24)⟩,Z3881⟩,⟨⟨(R u24 Z1187 24),(R Z5431 u87 87),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R Z2188 u108 108),(R Z6678 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3087,(R Z4592 u102 102)⟩⟩,⟨⟨⟨(R u79 (R u72 Z328 72) 79),Z5179,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1540,Z5628,Z1540,Z1540⟩,⟨Z2477,(R Z6990 u30 30),Z2477,Z2477⟩,Z3328⟩,⟨⟨(R u79 Z645 79),(R Z5278 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u36 Z1835 36),Z5833,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R Z2699 u100 100),(R Z7418 u108 108),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3716⟩,⟨⟨Z937,Z5366,Z937,Z937⟩,⟨Z2083,Z6242,Z2083,Z2083⟩,⟨(R u113 Z2940 113),Z7742,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4191⟩,⟨⟨Z1274,(R Z5460 u87 87),Z1274,Z1274⟩,⟨Z2254,(R Z6746 u68 68),Z2254,Z2254⟩,(R u63 Z3127 63),Z4660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4680,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5475 u87 87) u102 102),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2317,(R (R Z6782 u30 30) u68 68),Z2317,Z2317⟩,(R u127 Z3151 127)⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z5190,(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨(R Z1548 u90 90),Z5661,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),Z6995,(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩,Z3424⟩,⟨⟨(R u79 Z657 79),Z5285,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1873,Z5843,Z1873,Z1873⟩,⟨(R u113 Z2727 113),(R Z7437 u30 30),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3739⟩,⟨⟨(R (R Z964 u81 81) u87 87),Z5371,(R (R Z964 u81 81) u87 87),(R (R Z964 u81 81) u87 87)⟩,⟨Z2096,Z6284,Z2096,Z2096⟩,⟨(R u113 Z2953 113),Z7747,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4240⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5061,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1369,(R Z5498 u87 87),Z1369,Z1369⟩,⟨Z2353,(R (R Z6832 u30 30) u68 68),Z2353,Z2353⟩,(R Z3203 u30 30)⟩,⟨⟨(R u65 Z449 65),(R (R Z5208 u87 87) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5728,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2547 49),Z7014,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3545⟩,⟨⟨Z714,(R (R Z5313 u87 87) u90 90),Z714,Z714⟩,⟨Z1931,Z5869,Z1931,Z1931⟩,⟨Z2773,(R Z7600 u108 108),Z2773,Z2773⟩,Z3813⟩,⟨⟨Z1046,Z5399,Z1046,Z1046⟩,⟨Z2141,(R Z6522 u30 30),Z2141,Z2141⟩,⟨Z3002,Z7768,Z3002,Z3002⟩,(R Z4348 u87 87)⟩⟩,⟨⟨⟨(R u36 Z157 36),(R (R Z5088 u87 87) u90 90),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R u76 Z1428 76),(R Z5535 u90 90),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2377,(R Z6853 u68 68),Z2377,Z2377⟩,(R u63 Z3237 63)⟩,⟨⟨Z512,(R Z5231 u90 90),Z512,Z512⟩,⟨(R Z1763 u102 102),Z5746,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2610 49),Z7135,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3595⟩,⟨⟨(R u79 Z749 79),(R Z5332 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2002,Z6040,Z2002,Z2002⟩,⟨(R u63 Z2814 63),Z7687,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3864⟩,⟨⟨Z1111,Z5417,Z1111,Z1111⟩,⟨Z2167,Z6590,Z2167,Z2167⟩,⟨(R u127 Z3049 127),Z7813,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4492⟩⟩,⟨⟨⟨Z267,Z5142,Z267,Z267⟩,⟨Z1492,(R Z5586 u90 90),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6891,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3269 63)⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z5256,(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨(R u36 Z1824 36),(R Z5810 u102 102),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2667 36),Z7355,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3672⟩,⟨⟨(R u82 Z906 82),Z5349,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u36 Z2036 36),Z6120,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2888,(R (R Z7724 u30 30) u108 108),Z2888,Z2888⟩,Z3886⟩,⟨⟨(R u24 Z1197 24),(R Z5441 u87 87),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2214,Z6704,Z2214,Z2214⟩,Z3096,(R Z4612 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4696,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1298,(R (R Z5480 u87 87) u102 102),Z1298,Z1298⟩,⟨Z2328,(R Z6790 u68 68),Z2328,Z2328⟩,(R u127 Z3162 127)⟩,⟨⟨Z406,Z5195,Z406,Z406⟩,⟨Z1553,Z5700,Z1553,Z1553⟩,⟨(R u113 Z2527 113),Z6999,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3456⟩,⟨⟨Z669,Z5295,Z669,Z669⟩,⟨Z1896,Z5850,Z1896,Z1896⟩,⟨(R u113 Z2738 113),Z7444,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3760⟩,⟨⟨(R (R Z969 u81 81) u87 87),(R Z5385 u102 102),(R (R Z969 u81 81) u87 87),(R (R Z969 u81 81) u87 87)⟩,⟨Z2113,Z6310,Z2113,Z2113⟩,⟨Z2961,(R Z7754 u108 108),Z2961,Z2961⟩,Z4269⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5071,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1390,(R Z5502 u87 87),Z1390,Z1390⟩,⟨Z2358,(R (R Z6838 u30 30) u68 68),Z2358,Z2358⟩,Z3212⟩,⟨⟨Z459,(R (R Z5213 u87 87) u102 102),Z459,Z459⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5733,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2570 113),Z7026,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3563⟩,⟨⟨(R Z718 u80 80),(R (R Z5318 u87 87) u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1936,(R Z5935 u108 108),Z1936,Z1936⟩,⟨Z2781,(R Z7647 u108 108),Z2781,Z2781⟩,Z3827⟩,⟨⟨(R (R Z1071 u81 81) u87 87),Z5404,(R (R Z1071 u81 81) u87 87),(R (R Z1071 u81 81) u87 87)⟩,⟨Z2146,(R Z6532 u30 30),Z2146,Z2146⟩,⟨(R Z3013 u90 90),(R Z7777 u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R (R Z4388 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5093 u87 87) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u76 Z1439 76),(R Z5540 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2384,(R Z6859 u68 68),Z2384,Z2384⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5236,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u36 Z1772 36),Z5751,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2624 113),Z7161,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3616⟩,⟨⟨(R u79 Z753 79),(R Z5336 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2010,(R Z6060 u30 30),Z2010,Z2010⟩,⟨(R u127 Z2837 127),(R Z7691 u30 30),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3874⟩,⟨⟨Z1122,(R (R (R Z5422 u87 87) u90 90) u102 102),Z1122,Z1122⟩,⟨Z2172,Z6624,Z2172,Z2172⟩,⟨(R u127 Z3057 127),Z7830,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4528⟩⟩,⟨⟨⟨(R u72 Z276 72),(R Z5159 u102 102),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1497,Z5602,Z1497,Z1497⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6935 u30 30),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3273 63)⟩,⟨⟨Z618,Z5261,Z618,Z618⟩,⟨(R u36 Z1828 36),(R Z5814 u102 102),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2686,Z7367,Z2686,Z2686⟩,Z3684⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z5356,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2044,Z6140,Z2044,Z2044⟩,⟨(R (R Z2909 u88 88) u128 128),Z7733,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩,(R Z4156 u102 102)⟩,⟨⟨(R u24 (R Z1208 u8 8) 24),(R Z5452 u87 87),(R u24 (R Z1208 u8 8) 24),(R u24 (R Z1208 u8 8) 24)⟩,⟨(R Z2240 u108 108),(R Z6721 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R Z3118 u108 108) u128 128),Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4716,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1314 u18 18) u30 30),(R Z5487 u87 87),(R (R Z1314 u18 18) u30 30),(R (R Z1314 u18 18) u30 30)⟩,⟨Z2344,(R (R Z6813 u68 68) u108 108),Z2344,Z2344⟩,(R u127 Z3166 127)⟩,⟨⟨(R u1 Z415 1),Z5200,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5720 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),(R Z7004 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3498⟩,⟨⟨Z693,Z5301,Z693,Z693⟩,⟨(R Z1920 u102 102),Z5855,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2745 113),Z7450,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3764⟩,⟨⟨(R u24 Z988 24),(R Z5389 u102 102),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2131,(R Z6430 u108 108),Z2131,Z2131⟩,⟨Z2978,Z7758,Z2978,Z2978⟩,Z4297⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5075,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1395,(R Z5506 u87 87),Z1395,Z1395⟩,⟨Z2362,(R Z6842 u68 68),Z2362,Z2362⟩,Z3223⟩,⟨⟨(R Z483 u12 12),(R Z5219 u87 87),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5737,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z7030 u108 108),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3570⟩,⟨⟨(R u15 Z727 15),(R Z5322 u87 87),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1942,(R (R Z5986 u30 30) u68 68),Z1942,Z1942⟩,⟨Z2794,(R Z7655 u108 108),Z2794,Z2794⟩,Z3847⟩,⟨⟨Z1076,Z5409,Z1076,Z1076⟩,⟨Z2152,(R Z6552 u108 108),Z2152,Z2152⟩,⟨(R Z3017 u90 90),Z7792,(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R Z4415 u90 90)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5104 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1468 u30 30),(R (R Z5557 u90 90) u102 102),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2393,(R (R Z6869 u68 68) u108 108),Z2393,Z2393⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z550 79),Z5243,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1814 u100 100),(R Z5797 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2635 113),Z7325,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3632⟩,⟨⟨(R u15 Z761 15),Z5340,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2027,Z6088,Z2027,Z2027⟩,⟨(R Z2855 u87 87),(R Z7696 u30 30),(R Z2855 u87 87),(R Z2855 u87 87)⟩,Z3878⟩,⟨⟨(R u24 Z1183 24),(R (R Z5428 u87 87) u90 90),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R Z2183 u108 108),Z6668,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3071,(R Z7846 u108 108),Z3071,Z3071⟩,Z4544⟩⟩,⟨⟨⟨(R Z298 u102 102),Z5166,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1530,Z5606,Z1530,Z1530⟩,⟨Z2465,(R Z6983 u30 30),Z2465,Z2465⟩,Z3324⟩,⟨⟨(R u15 Z622 15),Z5266,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u36 Z1832 36),Z5824,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2696 u100 100),Z7394,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3703⟩,⟨⟨Z934,Z5362,Z934,Z934⟩,⟨(R u72 Z2066 72),Z6160,(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨(R u49 Z2920 49),Z7739,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4176⟩,⟨⟨Z1259,(R Z5457 u87 87),Z1259,Z1259⟩,⟨Z2248,(R Z6729 u68 68),Z2248,Z2248⟩,(R (R Z3123 u108 108) u128 128),Z4648⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5057,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1362,(R Z5492 u87 87),Z1362,Z1362⟩,⟨Z2349,(R Z6828 u68 68),Z2349,Z2349⟩,Z3198⟩,⟨⟨(R u65 Z440 65),Z5204,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1606,(R Z5724 u102 102),Z1606,Z1606⟩,⟨(R u113 (R Z2540 u81 81) 113),Z7010,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3517⟩,⟨⟨(R Z697 u30 30),Z5309,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1927,Z5862,Z1927,Z1927⟩,⟨Z2765,(R Z7469 u108 108),Z2765,Z2765⟩,Z3773⟩,⟨⟨Z1005,Z5394,Z1005,Z1005⟩,⟨Z2136,(R Z6476 u108 108),Z2136,Z2136⟩,⟨Z2989,(R Z7762 u108 108),Z2989,Z2989⟩,Z4304⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5084,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1405,(R Z5519 u90 90),Z1405,Z1405⟩,⟨Z2366,(R Z6847 u68 68),Z2366,Z2366⟩,(R Z3227 u128 128)⟩,⟨⟨(R u76 Z496 76),(R Z5223 u90 90),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1737,Z5741,Z1737,Z1737⟩,⟨(R u49 Z2597 49),(R Z7118 u30 30),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3579⟩,⟨⟨(R u15 Z735 15),(R Z5326 u87 87),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1946,(R Z6018 u68 68),Z1946,Z1946⟩,⟨(R Z2803 u102 102),Z7670,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3859⟩,⟨⟨(R u24 Z1092 24),Z5413,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2156,Z6562,Z2156,Z2156⟩,⟨(R u63 Z3025 63),Z7806,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4448⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5123,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1479,(R Z5575 u90 90),Z1479,Z1479⟩,⟨(R Z2398 u102 102),(R (R Z6877 u68 68) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z557 79),(R Z5249 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u36 Z1820 36),(R Z5805 u102 102),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u36 Z2661 36),(R Z7343 u30 30),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3641⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5345,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z2031 36),Z6098,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u24 Z2875 24),(R Z7706 u30 30),(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3882⟩,⟨⟨(R u24 Z1189 24),(R Z5432 u87 87),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2189,(R Z6680 u108 108),Z2189,Z2189⟩,Z3091,(R Z4596 u102 102)⟩⟩,⟨⟨⟨(R u79 (R u72 Z331 72) 79),Z5180,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1541,Z5636,Z1541,Z1541⟩,⟨Z2478,(R Z6991 u30 30),Z2478,Z2478⟩,Z3372⟩,⟨⟨(R u79 Z646 79),(R Z5281 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u36 Z1836 36),Z5837,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2700,Z7421,Z2700,Z2700⟩,Z3719⟩,⟨⟨Z940,Z5367,Z940,Z940⟩,⟨Z2084,Z6246,Z2084,Z2084⟩,⟨(R u113 Z2943 113),(R Z7743 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4196 u87 87)⟩,⟨⟨Z1277,(R Z5461 u87 87),Z1277,Z1277⟩,⟨(R u36 Z2256 36),(R (R Z6768 u30 30) u68 68),(R u36 Z2256 36),(R u36 Z2256 36)⟩,(R u63 Z3128 63),Z4664⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4684,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5477 u87 87) u102 102),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2318,(R Z6783 u68 68),Z2318,Z2318⟩,(R u127 Z3152 127)⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z5192,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R Z1549 u90 90),(R Z5677 u102 102),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2524 49),(R Z6996 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3451⟩,⟨⟨(R u79 Z658 79),Z5288,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1874,Z5845,Z1874,Z1874⟩,⟨(R u113 Z2731 113),(R Z7441 u30 30),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3756⟩,⟨⟨(R (R Z965 u81 81) u87 87),Z5372,(R (R Z965 u81 81) u87 87),(R (R Z965 u81 81) u87 87)⟩,⟨Z2108,Z6290,Z2108,Z2108⟩,⟨(R u113 Z2955 113),(R Z7749 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4244⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z5064 u102 102),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1371,(R Z5499 u87 87),Z1371,Z1371⟩,⟨Z2355,(R (R (R Z6834 u30 30) u68 68) u108 108),Z2355,Z2355⟩,Z3208⟩,⟨⟨(R u65 Z450 65),(R Z5209 u87 87),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1659,Z5730,Z1659,Z1659⟩,⟨(R u49 Z2549 49),Z7015,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3547⟩,⟨⟨Z715,(R Z5314 u87 87),Z715,Z715⟩,⟨Z1932,Z5870,Z1932,Z1932⟩,⟨Z2774,(R Z7633 u30 30),Z2774,Z2774⟩,Z3816⟩,⟨⟨Z1048,Z5400,Z1048,Z1048⟩,⟨Z2142,(R Z6524 u30 30),Z2142,Z2142⟩,⟨Z3003,(R Z7771 u108 108),Z3003,Z3003⟩,(R Z4356 u87 87)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5089 u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u76 Z1430 76),(R Z5536 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2378,(R Z6854 u68 68),Z2378,Z2378⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z529 15),(R Z5233 u90 90),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1765,Z5748,Z1765,Z1765⟩,⟨(R u113 Z2621 113),Z7136,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3596⟩,⟨⟨(R u79 Z750 79),(R Z5333 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2006,Z6042,Z2006,Z2006⟩,⟨(R u63 Z2815 63),(R Z7688 u30 30),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3866⟩,⟨⟨(R u82 Z1119 82),(R (R Z5418 u87 87) u90 90),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2168,Z6592,Z2168,Z2168⟩,⟨(R u127 Z3050 127),Z7815,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4500⟩⟩,⟨⟨⟨(R Z270 u8 8),Z5144,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1494,(R Z5599 u102 102),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6921 u30 30),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3270 63)⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z5257,(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R u36 Z1825 36),(R Z5811 u102 102),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2669,(R Z7357 u108 108),Z2669,Z2669⟩,Z3680⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u90 90),Z5350,(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨Z2038,(R Z6126 u30 30),Z2038,Z2038⟩,⟨Z2891,(R Z7730 u30 30),Z2891,Z2891⟩,Z3930⟩,⟨⟨(R u24 Z1200 24),(R Z5442 u87 87),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R Z2236 u108 108),Z6708,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3097,(R Z4616 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4700,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1304,(R Z5481 u87 87),Z1304,Z1304⟩,⟨Z2331,(R (R Z6807 u30 30) u68 68),Z2331,Z2331⟩,(R u127 Z3163 127)⟩,⟨⟨(R u1 Z408 1),Z5196,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5717 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2528 113),Z7000,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3458⟩,⟨⟨Z671,Z5296,Z671,Z671⟩,⟨Z1911,Z5851,Z1911,Z1911⟩,⟨(R u113 Z2739 113),Z7445,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3761⟩,⟨⟨Z970,(R Z5386 u102 102),Z970,Z970⟩,⟨Z2116,(R Z6330 u108 108),Z2116,Z2116⟩,⟨Z2965,Z7755,Z2965,Z2965⟩,Z4271⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5072,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1392,(R Z5503 u87 87),Z1392,Z1392⟩,⟨Z2359,(R Z6839 u68 68),Z2359,Z2359⟩,Z3213⟩,⟨⟨Z478,(R Z5214 u87 87),Z478,Z478⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5734,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z7027 u108 108),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3564⟩,⟨⟨(R Z719 u80 80),(R Z5319 u87 87),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1937,(R Z5954 u68 68),Z1937,Z1937⟩,⟨Z2783,Z7649,Z2783,Z2783⟩,Z3829⟩,⟨⟨(R (R Z1072 u81 81) u87 87),Z5405,(R (R Z1072 u81 81) u87 87),(R (R Z1072 u81 81) u87 87)⟩,⟨Z2147,Z6534,Z2147,Z2147⟩,⟨(R Z3014 u90 90),Z7779,(R Z3014 u90 90),(R Z3014 u90 90)⟩,(R Z4400 u90 90)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5098 u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u76 Z1440 76),(R Z5541 u90 90),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2386,(R Z6861 u68 68),Z2386,Z2386⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5238 u102 102),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1811,Z5752,Z1811,Z1811⟩,⟨(R u113 Z2632 113),Z7162,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3618⟩,⟨⟨(R u79 Z754 79),(R Z5337 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2019,Z6062,Z2019,Z2019⟩,⟨(R u127 Z2840 127),(R (R Z7692 u30 30) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3875⟩,⟨⟨(R Z1126 u88 88),(R (R Z5423 u87 87) u90 90),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2180,Z6644,Z2180,Z2180⟩,⟨(R u127 Z3061 127),(R Z7835 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4532⟩⟩,⟨⟨⟨(R u72 Z284 72),(R Z5160 u102 102),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1499,Z5603,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6936,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z619 15),Z5262,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u36 Z1829 36),(R Z5815 u102 102),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2691,Z7370,Z2691,Z2691⟩,Z3686⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u90 90),Z5359,(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R u36 Z2047 36),Z6148,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R Z2910 u88 88) u128 128),Z7734,(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩,Z4164⟩,⟨⟨Z1235,(R Z5453 u87 87),Z1235,Z1235⟩,⟨Z2241,(R Z6723 u68 68),Z2241,Z2241⟩,(R Z3119 u128 128),Z4628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4720,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1341,(R Z5488 u87 87),Z1341,Z1341⟩,⟨Z2345,(R Z6816 u68 68),Z2345,Z2345⟩,Z3177⟩,⟨⟨(R u1 Z426 1),Z5201,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5721 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2534 113),Z7006,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3501⟩,⟨⟨(R Z694 u30 30),Z5302,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1922 u102 102),Z5857,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2753,Z7452,Z2753,Z2753⟩,Z3765⟩,⟨⟨(R u24 Z989 24),Z5390,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2133,Z6440,Z2133,Z2133⟩,⟨Z2981,(R Z7759 u108 108),Z2981,Z2981⟩,Z4300⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5077,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1396,(R Z5507 u87 87),Z1396,Z1396⟩,⟨Z2363,(R (R Z6843 u68 68) u108 108),Z2363,Z2363⟩,(R Z3224 u128 128)⟩,⟨⟨Z484,(R Z5220 u87 87),Z484,Z484⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5738,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2575 113),Z7032,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3572⟩,⟨⟨(R u15 Z728 15),(R Z5323 u87 87),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1943,(R Z5990 u68 68),Z1943,Z1943⟩,⟨(R Z2800 u102 102),Z7657,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3848⟩,⟨⟨(R u24 Z1079 24),Z5410,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2153,Z6556,Z2153,Z2153⟩,⟨Z3018,Z7794,Z3018,Z3018⟩,(R Z4416 u90 90)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5113 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1470 u30 30),(R Z5562 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2395 u102 102),(R (R Z6874 u68 68) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z551 79),Z5244,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1815 u100 100),(R Z5800 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2636 113),Z7329,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3635⟩,⟨⟨(R u15 Z762 15),Z5341,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2028,Z6090,Z2028,Z2028⟩,⟨Z2859,(R Z7697 u30 30),Z2859,Z2859⟩,Z3879⟩,⟨⟨(R u24 Z1184 24),(R (R Z5429 u87 87) u90 90),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R Z2184 u108 108),(R Z6674 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3085,(R Z7848 u108 108),Z3085,Z3085⟩,Z4548⟩⟩,⟨⟨⟨Z300,Z5168,Z300,Z300⟩,⟨Z1535,Z5607,Z1535,Z1535⟩,⟨Z2475,(R Z6986 u30 30),Z2475,Z2475⟩,Z3325⟩,⟨⟨(R u15 Z631 15),Z5267,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u36 Z1833 36),Z5825,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2697 u100 100),Z7396,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3710⟩,⟨⟨Z935,(R Z5364 u102 102),Z935,Z935⟩,⟨(R u72 Z2076 72),Z6164,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u49 Z2921 49),Z7740,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4188⟩,⟨⟨Z1260,(R Z5458 u87 87),Z1260,Z1260⟩,⟨(R u36 Z2250 36),(R (R Z6737 u30 30) u68 68),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3124,Z4652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5058 u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1363,(R Z5493 u87 87),Z1363,Z1363⟩,⟨Z2350,(R (R Z6829 u30 30) u68 68),Z2350,Z2350⟩,(R Z3199 u30 30)⟩,⟨⟨(R u65 Z441 65),Z5205,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1629 u30 30),Z5725,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2541,(R Z7011 u108 108),Z2541,Z2541⟩,Z3521⟩,⟨⟨Z702,Z5310,Z702,Z702⟩,⟨Z1928,Z5865,Z1928,Z1928⟩,⟨Z2767,Z7473,Z2767,Z2767⟩,Z3774⟩,⟨⟨(R u82 Z1011 82),Z5395,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2138,(R Z6494 u30 30),Z2138,Z2138⟩,⟨Z2990,Z7764,Z2990,Z2990⟩,Z4308⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5085,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1407,(R Z5530 u90 90),Z1407,Z1407⟩,⟨Z2367,(R Z6848 u68 68),Z2367,Z2367⟩,(R u63 Z3232 63)⟩,⟨⟨(R u76 Z498 76),(R (R Z5226 u90 90) u102 102),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5742,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2598 49),Z7131,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3589⟩,⟨⟨(R u15 Z741 15),(R Z5327 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1950,(R Z6020 u68 68),Z1950,Z1950⟩,⟨(R Z2804 u102 102),(R Z7679 u108 108),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3860⟩,⟨⟨(R u82 Z1107 82),Z5414,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2157,Z6566,Z2157,Z2157⟩,⟨(R u63 Z3031 63),Z7807,(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z4456⟩⟩,⟨⟨⟨Z247,Z5136,Z247,Z247⟩,⟨Z1480,(R Z5579 u90 90),Z1480,Z1480⟩,⟨(R Z2399 u102 102),(R Z6881 u68 68),(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u76 Z594 76),Z5250,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u36 Z1821 36),(R Z5807 u102 102),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u36 Z2664 36),(R Z7345 u30 30),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3661⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5346,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2032,Z6100,Z2032,Z2032⟩,⟨(R u24 Z2878 24),(R Z7710 u30 30),(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3883⟩,⟨⟨(R u24 Z1191 24),(R (R Z5434 u87 87) u102 102),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2191,(R Z6682 u108 108),Z2191,Z2191⟩,Z3093,(R Z4600 u102 102)⟩⟩,⟨⟨⟨(R u79 (R u72 Z335 72) 79),Z5181,(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1542,Z5639,Z1542,Z1542⟩,⟨Z2479,Z6992,Z2479,Z2479⟩,Z3380⟩,⟨⟨(R u79 Z647 79),(R Z5282 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u36 Z1837 36),Z5839,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2706 49),Z7422,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3722⟩,⟨⟨Z941,Z5368,Z941,Z941⟩,⟨Z2087,(R Z6252 u30 30),Z2087,Z2087⟩,⟨(R u113 Z2946 113),Z7744,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4201⟩,⟨⟨Z1280,(R Z5462 u87 87),Z1280,Z1280⟩,⟨(R u36 Z2259 36),(R Z6769 u68 68),(R u36 Z2259 36),(R u36 Z2259 36)⟩,(R u63 Z3137 63),Z4668⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21810 ok21810)
