import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s24424 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138551552344104) (lf 57349) (lf 57349)) (node (lf 1035927981061849222) (lf 113255335444520) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 64327672045637) (lf 1004403883919212594) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664527069) (lf 91264834125860) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 9597722763) (lf 113255335444515) (lf 9597722763) (lf 9597722763)) (node (lf 62125695688745) (lf 11677630510) (lf 62125695688745) (lf 62125695688745)) (node (lf 1876163) (lf 1099000918718709842) (lf 1876163) (lf 1876163)) (node (lf 3473689) (lf 8560172046994641551398) (lf 3473689) (lf 3473689))) (node (node (lf 12013707411) (lf 1134986279256424464) (lf 12013707411) (lf 12013707411)) (node (lf 31339772715033) (lf 105012487913480) (lf 31339772715033) (lf 31339772715033)) (node (lf 15906726091) (lf 990866690986868744) (lf 15906726091) (lf 15906726091)) (node (lf 3342667) (lf 1098993765584617520) (lf 3342667) (lf 3342667))) (node (node (lf 10537361557) (lf 10469310492) (lf 10537361557) (lf 10537361557)) (node (lf 12027736546106338197510) (lf 12818186276) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577880275) (lf 1098959680723779604) (lf 16577880275) (lf 16577880275)) (lf 837759150552727568))) (node (node (node (lf 1335443) (lf 10939531308) (lf 1335443) (lf 1335443)) (node (lf 57728185999397) (lf 11677319212) (lf 57728185999397) (lf 57728185999397)) (node (lf 121510733439179) (lf 1004410481391730744) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056415) (lf 5369102372) (lf 2056415) (lf 2056415))) (node (node (lf 9887652997285959254020) (lf 131954482479190) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1466419) (lf 12885590080) (lf 1466419) (lf 1466419)) (node (lf 7047258181) (lf 8707493781512778776584) (lf 7047258181) (lf 7047258181)) (node (lf 3326245) (lf 1062942977795948586) (lf 3326245) (lf 3326245))) (node (node (lf 5704458261) (lf 927820693847523344) (lf 5704458261) (lf 5704458261)) (node (lf 16845856923) (lf 860285394758287372) (lf 16845856923) (lf 16845856923)) (node (lf 139104396091621) (lf 76971182948364) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408225) (lf 990893079265935416) (lf 3408225) (lf 3408225))) (node (node (lf 516119) (lf 10469687324) (lf 516119) (lf 516119)) (node (lf 58829979639883) (lf 120959097602084) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023655) (lf 945837291111579668) (lf 2023655) (lf 2023655)) (lf 13086556184))) (node (node (node (lf 13221568645) (lf 107214598307894) (lf 13221568645) (lf 13221568645)) (node (lf 8633913991695749628042) (lf 12885426220) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 68725987057693) (lf 1044957722250641476) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050865) (lf 990899676335603748) (lf 17249050865) (lf 17249050865))) (node (node (lf 9731956875) (lf 1080943082922508304) (lf 9731956875) (lf 9731956875)) (node (lf 3825623061) (lf 14630518874) (lf 3825623061) (lf 3825623061)) (node (lf 7986815079) (lf 882780298319003656) (lf 7986815079) (lf 7986815079)) (node (lf 3391797) (lf 882806686598234160) (lf 3391797) (lf 3391797))) (node (node (lf 12282159239) (lf 2953117720) (lf 12282159239) (lf 12282159239)) (node (lf 1581247) (lf 860278798225293332) (lf 1581247) (lf 1581247)) (node (lf 16040943791) (lf 828739301008605196) (lf 16040943791) (lf 16040943791)) (lf 3309933)) (node (node (lf 1318945) (lf 5771722792) (lf 1318945) (lf 1318945)) (node (lf 100949364644900102929465358) (lf 1062972118746890278) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153056760913526968) (lf 8560117993903508357140) (lf 1153056760913526968) (lf 1153056760913526968)) (lf 89620667007004))) (node (node (node (lf 13355901063) (lf 981890282822516800) (lf 13355901063) (lf 13355901063)) (node (lf 91277957943850287122137102) (lf 1080977167783411756) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1827023) (lf 1004423676739420234) (lf 1827023) (lf 1827023)) (node (lf 3211529) (lf 1099008059235991588) (lf 3211529) (lf 3211529))) (node (node (lf 82209907429036952849072140) (lf 79170608889872) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 101717107957927) (lf 127558314950719) (lf 101717107957927) (lf 101717107957927)) (node (lf 13282160193960349040680) (lf 909801896485978120) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3547567) (lf 108857020432432) (lf 3547567) (lf 3547567))) (node (node (lf 12550643867) (lf 11677319192) (lf 12550643867) (lf 12550643867)) (node (lf 680003) (lf 105013293219860) (lf 680003) (lf 680003)) (node (lf 1153054011731837160) (lf 1062926485121794060) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3359103)) (node (node (lf 319523) (lf 102260219002920) (lf 319523) (lf 319523)) (node (lf 63228026216531) (lf 105015306240048) (lf 63228026216531) (lf 63228026216531)) (node (lf 2072701) (lf 1062930883168305172) (lf 2072701) (lf 2072701)) (lf 107214597963816)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107214597963820) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 1135020364117164072) (lf 22542605918217) (lf 22542605918217)) (node (lf 65426781003847) (lf 909832140035276850) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445872513900345131228) (lf 93461709930532) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11476787339) (lf 113260637192270) (lf 11476787339) (lf 11476787339)) (node (lf 35737416605737) (lf 981880382318870574) (lf 35737416605737) (lf 35737416605737)) (node (lf 1892547) (lf 1062977068226936936) (lf 1892547) (lf 1892547)) (node (lf 3473693) (lf 1044926379995037734) (lf 3473693) (lf 3473693))) (node (node (lf 12013756563) (lf 8855220860888101011472) (lf 12013756563) (lf 12013756563)) (node (lf 35737953443865) (lf 1044957718224109576) (lf 35737953443865) (lf 35737953443865)) (node (lf 16846250187) (lf 8707908112678497615880) (lf 16846250187) (lf 16846250187)) (node (lf 3244369) (lf 1062977062656868400) (lf 3244369) (lf 3244369))) (node (node (lf 10805813389) (lf 783712100156801052) (lf 10805813389) (lf 10805813389)) (node (lf 1035941177349128326) (lf 105015708942372) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16309182643) (lf 8707610881700160389140) (lf 16309182643) (lf 16309182643)) (lf 927831143100301328))) (node (node (node (lf 872488965) (lf 138549404860460) (lf 872488965) (lf 872488965)) (node (lf 57727649128457) (lf 1080959575597105196) (lf 57727649128457) (lf 57727649128457)) (node (lf 9224371956933029675162) (lf 1004423675531460664) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023615) (lf 129749620228132) (lf 2023615) (lf 2023615))) (node (node (lf 702640716170477700) (lf 1135026963804553306) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7718002739) (lf 13825114190) (lf 7718002739) (lf 7718002739)) (node (lf 7315693605) (lf 6789068426640514777096) (lf 7315693605) (lf 7315693605)) (node (lf 3326247) (lf 8707691958588081111082) (lf 3326247) (lf 3326247))) (node (node (lf 85771907383428) (lf 79170609250320) (lf 85771907383428) (lf 85771907383428)) (node (lf 16980123835) (lf 1004410478438940684) (lf 16980123835) (lf 16980123835)) (node (lf 138554573168874) (lf 1098955282677268492) (lf 138554573168874) (lf 138554573168874)) (node (lf 3514795) (lf 9002956965054864048184) (lf 3514795) (lf 3514795))) (node (node (lf 1319055) (lf 138548935098396) (lf 1319055) (lf 1319055)) (node (lf 12175328519691862294538) (lf 129755190755364) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2023669) (lf 1098959680723877908) (lf 2023669) (lf 2023669)) (lf 107214597963800))) (node (node (node (lf 1105927) (lf 864793393975787578) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 105559559241772) (lf 24741897609229) (lf 24741897609229)) (node (lf 139103053766813) (lf 1099000917779185732) (lf 139103053766813) (lf 139103053766813)) (node (lf 17248952513) (lf 111056043720740) (lf 17248952513) (lf 17248952513))) (node (node (lf 11745222795) (lf 85771570872336) (lf 11745222795) (lf 11745222795)) (node (lf 7852154901) (lf 16912449632) (lf 7852154901) (lf 7852154901)) (node (lf 7986798663) (lf 1062924286098178056) (lf 7986798663) (lf 7986798663)) (node (lf 3506487) (lf 945857082320945200) (lf 3506487) (lf 3506487))) (node (node (lf 10330320810210796666888) (lf 327704) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1581121) (lf 105013292957716) (lf 1581121) (lf 1581121)) (node (lf 8855513644349823500462) (lf 1044912086343614476) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3457393)) (node (node (lf 6509830173) (lf 138546786959400) (lf 6509830173) (lf 6509830173)) (node (lf 1071978770998050958) (lf 122606955397162) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8255266907) (lf 7453367392674450538516) (lf 8255266907) (lf 8255266907)) (lf 10940022812))) (node (node (node (lf 9739988966106397196292) (lf 13826023502) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 131403384938639) (lf 131948912214060) (lf 131403384938639) (lf 131403384938639)) (node (lf 12987084341976450695200) (lf 1099000918181838922) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178765) (lf 828753594659766310) (lf 3178765) (lf 3178765))) (node (node (lf 720655664502898824) (lf 1134986279256391696) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135802102669479) (lf 105012487553032) (lf 135802102669479) (lf 135802102669479)) (node (lf 16175145191) (lf 1044909887320358920) (lf 16175145191) (lf 16175145191)) (node (lf 3260741) (lf 1098987168514752560) (lf 3260741) (lf 3260741))) (node (node (lf 14698111115) (lf 105559559241752) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 990896931314827284) (lf 1728707) (lf 1728707)) (node (lf 140753663525096) (lf 9003074034455920082956) (lf 140753663525096) (lf 140753663525096)) (lf 3539327)) (node (node (lf 1400995) (lf 105558753935400) (lf 1400995) (lf 1400995)) (node (lf 102158438020455122562727954) (lf 107764957872176) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 14020102025499227619420) (lf 9002956945263654748180) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 1335336)))) (node (node (node (node (lf 1335429) (lf 1335340) (lf 1335429) (lf 1335429)) (node (lf 57727649128487) (lf 6443155496) (lf 57727649128487) (lf 57727649128487)) (node (lf 1794139) (lf 990896933328093234) (lf 1794139) (lf 1794139)) (node (lf 115457138689183988937637950) (lf 1044928579017981988) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 13624500363) (lf 1135020368882270286) (lf 13624500363) (lf 13624500363)) (node (lf 62126769446957) (lf 12214501430) (lf 62126769446957) (lf 62126769446957)) (node (lf 1925283) (lf 1099008064269221996) (lf 1925283) (lf 1925283)) (node (lf 3408159) (lf 801734195516145706) (lf 3408159) (lf 3408159))) (node (node (lf 1220629) (lf 113259361976336) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909034) (lf 860268902083624972) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 68726792478765) (lf 666609713886167052) (lf 68726792478765) (lf 68726792478765)) (node (lf 3359063) (lf 9002902918560800620594) (lf 3359063) (lf 3359063))) (node (node (lf 14832345229) (lf 85767544471580) (lf 14832345229) (lf 14832345229)) (node (lf 1908935) (lf 108864469516324) (lf 1908935) (lf 1908935)) (node (lf 8389566565) (lf 8707628896098669903892) (lf 8389566565) (lf 8389566565)) (lf 981891930814890000))) (node (node (node (lf 1409392645) (lf 981891932828155950) (lf 1409392645) (lf 1409392645)) (node (lf 25841543503883) (lf 100061195714604) (lf 25841543503883) (lf 25841543503883)) (node (lf 53332555817045) (lf 1099000916973879352) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445859000902036996286) (lf 97861903990820) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85771370446980) (lf 138551552344160) (lf 85771370446980) (lf 85771370446980)) (node (lf 133603213631667) (lf 131955220676686) (lf 133603213631667) (lf 133603213631667)) (node (lf 15906709733) (lf 8559955857719852957704) (lf 15906709733) (lf 15906709733)) (node (lf 3391789) (lf 9003074050948594499626) (lf 3391789) (lf 3391789))) (node (node (lf 10470203524) (lf 1080943082923016208) (lf 10470203524) (lf 10470203524)) (node (lf 16913006778) (lf 1004418175020449804) (lf 16913006778) (lf 16913006778)) (node (lf 7584211023) (lf 765688905688498188) (lf 7584211023) (lf 7584211023)) (node (lf 3309923) (lf 9002956971651933814852) (lf 3309923) (lf 3309923))) (node (node (lf 1269903) (lf 1080949679992766492) (lf 1269903) (lf 1269903)) (node (lf 1053955576127045770) (lf 860285396503117862) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2105589) (lf 8560090972305744085012) (lf 2105589) (lf 2105589)) (lf 13086916632))) (node (node (node (lf 4764917767) (lf 102265520832570) (lf 4764917767) (lf 4764917767)) (node (lf 59926672416805) (lf 688172) (lf 59926672416805) (lf 59926672416805)) (node (lf 138553297944732) (lf 1004418178912763974) (lf 138553297944732) (lf 138553297944732)) (node (lf 3219847) (lf 129749620490276) (lf 3219847) (lf 3219847))) (node (node (lf 13892968591) (lf 79167790317584) (lf 13892968591) (lf 13892968591)) (node (lf 7852040213) (lf 1135020364117213262) (lf 7852040213) (lf 7852040213)) (node (lf 16040911047) (lf 6789149491433807593480) (lf 16040911047) (lf 16040911047)) (node (lf 3506491) (lf 1098979471933243440) (lf 3506491) (lf 3506491))) (node (node (lf 10330428900450345582600) (lf 105557411594264) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11806492703664705503264) (lf 860288693830090772) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 62129722499121) (lf 8707664920497642422284) (lf 62129722499121) (lf 62129722499121)) (lf 3277173)) (node (node (lf 4362346513) (lf 981880382318559272) (lf 4362346513) (lf 4362346513)) (node (lf 53331750412305) (lf 1004410480452206634) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980599003) (lf 9002893894868871446548) (lf 16980599003) (lf 16980599003)) (lf 981874339434151964))) (node (node (node (lf 9731907719) (lf 786467) (lf 9731907719) (lf 9731907719)) (node (lf 1071961176664227982) (lf 131948912312364) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 876647) (lf 127556167467088) (lf 876647) (lf 876647)) (node (lf 3375377) (lf 990883183661023270) (lf 3375377) (lf 3375377))) (node (node (lf 87970662170760) (lf 864770297587662864) (lf 87970662170760) (lf 87970662170760)) (node (lf 9076653869361651925142) (lf 105012487651336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1974505) (lf 801715505831755784) (lf 1974505) (lf 1974505)) (node (lf 3211591) (lf 1062960569982206000) (lf 3211591) (lf 3211591))) (node (node (lf 51129237069837) (lf 786456) (lf 51129237069837) (lf 51129237069837)) (node (lf 11953940565910645915652) (lf 1062954525352886292) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986896947) (lf 882786895388770324) (lf 7986896947) (lf 7986896947)) (lf 734172510832263184)) (node (node (lf 1368103) (lf 1135012667535654952) (lf 1368103) (lf 1368103)) (node (lf 1089990970752647314) (lf 122609640030256) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599029) (lf 9003056024455457079316) (lf 16980599029) (lf 16980599029)) (lf 13086916648)))) (node (node (node (node (lf 1597575) (lf 13086916652) (lf 1597575) (lf 1597575)) (node (lf 31339370061861) (lf 1135039055815114792) (lf 31339370061861) (lf 31339370061861)) (node (lf 67626072694859) (lf 1062954527366152242) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105567) (lf 101158828245028) (lf 2105567) (lf 2105567))) (node (node (lf 24740957921293) (lf 13087014996) (lf 24740957921293) (lf 24740957921293)) (node (lf 62125695639569) (lf 1080963973643943990) (lf 62125695639569) (lf 62125695639569)) (node (lf 8929278100447367282850) (lf 6272523563778688778248) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178789) (lf 909820588183650346) (lf 3178789) (lf 3178789))) (node (node (lf 1946361877) (lf 9664462864) (lf 1946361877) (lf 1946361877)) (node (lf 12550824091) (lf 1004393985764278284) (lf 12550824091) (lf 12550824091)) (node (lf 110016824881924623630630956) (lf 765688905285795852) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3178845) (lf 9003074055346641010738) (lf 3178845) (lf 3178845))) (node (node (lf 270351) (lf 100066027552796) (lf 270351) (lf 270351)) (node (lf 15637979273) (lf 12818448420) (lf 15637979273) (lf 15637979273)) (node (lf 16980549861) (lf 882786895388868628) (lf 16980549861) (lf 16980549861)) (lf 1080971122617221136))) (node (node (node (lf 4630683653) (lf 837769597188259894) (lf 4630683653) (lf 4630683653)) (node (lf 837765199679471754) (lf 1135007169977434156) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51133398294557) (lf 945863686705791044) (lf 51133398294557) (lf 51133398294557)) (node (lf 8657969249) (lf 990893079265738788) (lf 8657969249) (lf 8657969249))) (node (node (lf 5301739535) (lf 864770297587499024) (lf 5301739535) (lf 5301739535)) (node (lf 1089971177395601554) (lf 16107044948) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16443547845) (lf 765686706262540296) (lf 16443547845) (lf 16443547845)) (node (lf 3506479) (lf 990889780730806320) (lf 3506479) (lf 3506479))) (node (node (lf 5838675991) (lf 85764859985944) (lf 5838675991) (lf 5838675991)) (node (lf 532543) (lf 1098983321835044876) (lf 532543) (lf 532543)) (node (lf 16175194343) (lf 8560054939110678544396) (lf 16175194343) (lf 16175194343)) (node (lf 3228009) (lf 1098993765584617552) (lf 3228009) (lf 3228009))) (node (node (lf 1826967) (lf 105557411594280) (lf 1826967) (lf 1826967)) (node (lf 44535523139655) (lf 1004413778718703654) (lf 44535523139655) (lf 44535523139655)) (node (lf 2007225) (lf 7453313349478921994260) (lf 2007225) (lf 2007225)) (lf 13087014936))) (node (node (node (lf 11208302727) (lf 1080966176089964602) (lf 11208302727) (lf 11208302727)) (node (lf 11068532859376786243596) (lf 16107044908) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 778331) (lf 1062972120894373958) (lf 778331) (lf 778331)) (node (lf 3318163) (lf 1062970465587003428) (lf 3318163) (lf 3318163))) (node (node (lf 44531361882121) (lf 864770297587630096) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772796967) (lf 138546787385428) (lf 31339772796967) (lf 31339772796967)) (node (lf 15503777959) (lf 765686706665242632) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 990899676335603760) (lf 3440961) (lf 3440961))) (node (node (lf 6107127819) (lf 5771722776) (lf 6107127819) (lf 6107127819)) (node (lf 1597507) (lf 891817739512496148) (lf 1597507) (lf 1597507)) (node (lf 111225898279995991730552880) (lf 8560181039900245147660) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3187075)) (node (node (lf 12953329821) (lf 12214255656) (lf 12953329821) (lf 12953329821)) (node (lf 1513271053890756624) (lf 1044957720505810986) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16846250203) (lf 9002920916466635718676) (lf 16846250203) (lf 16846250203)) (lf 10939105320))) (node (node (node (lf 2885787659) (lf 16107462768) (lf 2885787659) (lf 2885787659)) (node (lf 26941189365777) (lf 105564793733166) (lf 26941189365777) (lf 26941189365777)) (node (lf 106994141370981130044981282) (lf 1004423677276291154) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326229) (lf 8707664934791293583398) (lf 3326229) (lf 3326229))) (node (node (lf 5570256915) (lf 79170608922640) (lf 5570256915) (lf 5570256915)) (node (lf 3825655849) (lf 882810539452432392) (lf 3825655849) (lf 3825655849)) (node (lf 7449960491) (lf 8560117987306438590472) (lf 7449960491) (lf 7449960491)) (node (lf 3195211) (lf 127550328799280) (lf 3195211) (lf 3195211))) (node (node (lf 10478164982626875818004) (lf 6443139096) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1630279) (lf 105014500835364) (lf 1630279) (lf 1630279)) (node (lf 16577896691) (lf 945837291111481364) (lf 16577896691) (lf 16577896691)) (lf 107212047745040)) (node (node (lf 127005875364007) (lf 14630469672) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132995624981) (lf 129757338239024) (lf 51132995624981) (lf 51132995624981)) (node (lf 141304224719085) (lf 801731996492808228) (lf 141304224719085) (lf 141304224719085)) (lf 13087014952))))) (node (node (node (node (node (lf 90119) (lf 95668450738220) (lf 90119) (lf 90119)) (node (lf 8486322024707295297670) (lf 981897974504865832) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132995510293) (lf 882810542271004722) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549869) (lf 1044926379994693668) (lf 16980549869) (lf 16980549869))) (node (node (lf 10403029131) (lf 113262784577614) (lf 10403029131) (lf 10403029131)) (node (lf 35737416622097) (lf 11677728814) (lf 35737416622097) (lf 35737416622097)) (node (lf 1876131) (lf 1044957723861254236) (lf 1876131) (lf 1876131)) (node (lf 3490073) (lf 9002893904764476096550) (lf 3490073) (lf 3490073))) (node (node (lf 14161191059) (lf 7084333429808762830864) (lf 14161191059) (lf 14161191059)) (node (lf 4362543145) (lf 1004418174752014344) (lf 4362543145) (lf 4362543145)) (node (lf 15906726059) (lf 1044909887320621064) (lf 15906726059) (lf 15906726059)) (node (lf 3457359) (lf 1044956066809086000) (lf 3457359) (lf 3457359))) (node (node (lf 10537361549) (lf 85767544438812) (lf 10537361549) (lf 10537361549)) (node (lf 12027736550504384708614) (lf 14965669924) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577880243) (lf 747678905225494548) (lf 16577880243) (lf 16577880243)) (lf 864780748316999696))) (node (node (node (lf 1597587) (lf 13087014956) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 95663149137964) (lf 57727112224777) (lf 57727112224777)) (node (lf 138003407790235) (lf 1004411580903374904) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056383) (lf 115454224236580) (lf 2056383) (lf 2056383))) (node (node (lf 9887652997286160605188) (lf 138551552344150) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 3959873587) (lf 12885688384) (lf 3959873587) (lf 3959873587)) (node (lf 7047258149) (lf 666607514057605128) (lf 7047258149) (lf 7047258149)) (node (lf 3162407) (lf 1098971775351783466) (lf 3162407) (lf 3162407))) (node (node (lf 1946329093) (lf 8043708236831480463376) (lf 1946329093) (lf 1946329093)) (node (lf 138001260109979) (lf 1004400582834143244) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135039063399416036) (lf 990868890009763852) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3440993) (lf 1044936275599687736) (lf 3440993) (lf 3440993))) (node (node (lf 86441664369572614215221262) (lf 119857237147676) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033081278475) (lf 122610311200804) (lf 50033081278475) (lf 50033081278475)) (node (lf 2023607) (lf 990873288056373268) (lf 2023607) (lf 2023607)) (lf 10939105304))) (node (node (node (lf 10000375941) (lf 1080963977066709046) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 927847081589604396) (lf 26941055131685) (lf 26941055131685)) (node (lf 68725718556701) (lf 1062957277017636932) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050817) (lf 1044942872669356068) (lf 17249050817) (lf 17249050817))) (node (node (lf 9731956871) (lf 702640709391581200) (lf 9731956871) (lf 9731956871)) (node (lf 7852204083) (lf 131956025983066) (lf 7852204083) (lf 7852204083)) (node (lf 7047274567) (lf 74772159692808) (lf 7047274567) (lf 7047274567)) (node (lf 3506485) (lf 891813885987192880) (lf 3506485) (lf 3506485))) (node (node (lf 100065692762246) (lf 95660598951960) (lf 100065692762246) (lf 100065692762246)) (node (lf 1564859) (lf 1004393986301149204) (lf 1564859) (lf 1564859)) (node (lf 16040911055) (lf 882782497342357516) (lf 16040911055) (lf 16040911055)) (lf 3342701)) (node (node (lf 2214830105) (lf 119852807585832) (lf 2214830105) (lf 2214830105)) (node (lf 100949364644900102929432590) (lf 1098983323579875366) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2056315) (lf 8707691946493453205524) (lf 2056315) (lf 2056315)) (lf 107212853051420))) (node (node (node (lf 13356032135) (lf 105564055797824) (lf 13356032135) (lf 13356032135)) (node (lf 96218744414351) (lf 5772050476) (lf 96218744414351) (lf 96218744414351)) (node (lf 70925010313297) (lf 1044957722653294666) (lf 70925010313297) (lf 70925010313297)) (node (lf 3227913) (lf 765703199339659302) (lf 3227913) (lf 3227913))) (node (node (lf 82209907429036952849072136) (lf 981863889644093456) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 101717107957911) (lf 860264503768612872) (lf 101717107957911) (lf 101717107957911)) (node (lf 1621353597059760168) (lf 74772159791112) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3178821) (lf 990900775847247920) (lf 3178821) (lf 3178821))) (node (node (lf 14698127515) (lf 12214255640) (lf 14698127515) (lf 14698127515)) (node (lf 1614019) (lf 122605479264276) (lf 1614019) (lf 1614019)) (node (lf 132507124990184) (lf 9002956940865608237068) (lf 132507124990184) (lf 132507124990184)) (lf 3383707)) (node (node (lf 352291) (lf 102261024309288) (lf 352291) (lf 352291)) (node (lf 50033618214931) (lf 122607492284464) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727732084829) (lf 1098959680724140052) (lf 68727732084829) (lf 68727732084829)) (lf 102265520603176)))) (node (node (node (node (lf 1106053) (lf 102265520603180) (lf 1106053) (lf 1106053)) (node (lf 57727112241189) (lf 6443139112) (lf 57727112241189) (lf 57727112241189)) (node (lf 47834326425623) (lf 1004413779524010034) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056891) (lf 828755793682972708) (lf 1056891) (lf 1056891))) (node (node (lf 13624270987) (lf 113262784675918) (lf 13624270987) (lf 13624270987)) (node (lf 26941055115281) (lf 1135002771931168814) (lf 26941055115281) (lf 26941055115281)) (node (lf 1892515) (lf 1062977070374420584) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 9002956955159259398182) (lf 3490077) (lf 3490077))) (node (node (lf 14161240211) (lf 105562780467216) (lf 14161240211) (lf 14161240211)) (node (lf 12953526455) (lf 1062954524547579912) (lf 12953526455) (lf 12953526455)) (node (lf 16846250155) (lf 9003056017858387312648) (lf 16846250155) (lf 16846250155)) (node (lf 3293521) (lf 1099005860212703280) (lf 3293521) (lf 3293521))) (node (node (lf 10537312397) (lf 819740897712635932) (lf 10537312397) (lf 10537312397)) (node (lf 1630405) (lf 122607894986788) (lf 1630405) (lf 1630405)) (node (lf 9224480056519836713138) (lf 9002758786880050085908) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 107212048072720))) (node (node (node (lf 1409359877) (lf 138551552344108) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999369) (lf 1135002771930857516) (lf 57728185999369) (lf 57728185999369)) (node (lf 9224371956933029609626) (lf 1044957721445335096) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958111) (lf 134148203610148) (lf 1958111) (lf 1958111))) (node (node (lf 702640716170477700) (lf 131952334995552) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 63225610002451) (lf 13825130574) (lf 63225610002451) (lf 63225610002451)) (node (lf 7852564549) (lf 7231790284410349322248) (lf 7852564549) (lf 7852564549)) (node (lf 3162411) (lf 8560181056392919564330) (lf 3162411) (lf 3162411))) (node (node (lf 10470203538) (lf 981863889644453904) (lf 10470203538) (lf 10470203538)) (node (lf 16980074653) (lf 891817738975625228) (lf 16980074653) (lf 16980074653)) (node (lf 138554371817700) (lf 747674507178983436) (lf 138554371817700) (lf 138554371817700)) (node (lf 3539297) (lf 8707908139066776682552) (lf 3539297) (lf 3539297))) (node (node (lf 1564833) (lf 85767679016988) (lf 1564833) (lf 1564833)) (node (lf 120410416439435) (lf 129757338239012) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577896633) (lf 7231925398996240449556) (lf 16577896633) (lf 16577896633)) (lf 1335320))) (node (node (node (lf 2617319431) (lf 12483584058) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964965) (lf 1080969471201902636) (lf 59926403964965) (lf 59926403964965)) (node (lf 16913244378) (lf 1004413780866187334) (lf 16913244378) (lf 16913244378)) (node (lf 3162371) (lf 1044946171204288548) (lf 3162371) (lf 3162371))) (node (node (lf 13892706443) (lf 702640712344371216) (lf 13892706443) (lf 13892706443)) (node (lf 3825508373) (lf 138554572243056) (lf 3825508373) (lf 3825508373)) (node (lf 6912794663) (lf 1098953083654012936) (lf 6912794663) (lf 6912794663)) (node (lf 3359035) (lf 990893079265738800) (lf 3359035) (lf 3359035))) (node (node (lf 10330428900450345598996) (lf 131948911853592) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11806208975238511067168) (lf 122605479002132) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1974385) (lf 1062926485121531916) (lf 1974385) (lf 1974385)) (lf 3482023)) (node (node (lf 2214797329) (lf 864786790262095912) (lf 2214797329) (lf 2214797329)) (node (lf 1071978770998018190) (lf 860285396771553322) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8255135803) (lf 882786896194338836) (lf 8255135803) (lf 8255135803)) (lf 13087506460))) (node (node (node (lf 9740061023700435124228) (lf 688163) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 855780147877691534) (lf 6443155500) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 106390194929471084095471648) (lf 115461539381328) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3244301) (lf 891803990382477350) (lf 3244301) (lf 3244301))) (node (node (lf 720655664502898824) (lf 783705503087034384) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 100617327796375) (lf 122604673597448) (lf 100617327796375) (lf 100617327796375)) (node (lf 16175145189) (lf 1062924286098276360) (lf 16175145189) (lf 16175145189)) (node (lf 3293509) (lf 111056043720752) (lf 3293509) (lf 3293509))) (node (node (lf 14698373275) (lf 13825064984) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 1004423673115541524) (lf 1613893) (lf 1613893)) (node (lf 1990771) (lf 765693303332306964) (lf 1990771) (lf 1990771)) (lf 89619861889040)) (node (node (lf 1466531) (lf 981890277923356712) (lf 1466531) (lf 1466531)) (node (lf 133055538421954) (lf 122608834625584) (lf 133055538421954) (lf 133055538421954)) (node (lf 14020102025499227553884) (lf 8560280123490093989908) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 1597480)))) (node (node (node (node (lf 1597573) (lf 1597484) (lf 1597573) (lf 1597573)) (node (lf 31338833174537) (lf 1080983764853276712) (lf 31338833174537) (lf 31338833174537)) (node (lf 51133398278219) (lf 1004423675128807474) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105595) (lf 1062942977795899428) (lf 2105595) (lf 2105595))) (node (node (lf 1155085) (lf 13086933076) (lf 1155085) (lf 1155085)) (node (lf 62125695672337) (lf 12214599734) (lf 62125695672337) (lf 62125695672337)) (node (lf 1990851) (lf 1099008066416705644) (lf 1990851) (lf 1990851)) (node (lf 3440927) (lf 828755793683021866) (lf 3440927) (lf 3440927))) (node (node (lf 1677893651) (lf 9664364560) (lf 1677893651) (lf 1677893651)) (node (lf 11585104751532957909018) (lf 1004384090159480844) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68727060930605) (lf 8559955859918876213260) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424599) (lf 1098976173398556722) (lf 3424599) (lf 3424599))) (node (node (lf 8117288054694580748428) (lf 1080949679992438812) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630345) (lf 122608834625572) (lf 1630345) (lf 1630345)) (node (lf 8389566549) (lf 9002776801278559600660) (lf 8389566549) (lf 8389566549)) (lf 89619862126608))) (node (node (node (lf 2483134469) (lf 107214061436974) (lf 2483134469) (lf 2483134469)) (node (lf 58827026554891) (lf 100061329932332) (lf 58827026554891) (lf 58827026554891)) (node (lf 68725987057755) (lf 891820491177246788) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067569) (lf 990889780730806308) (lf 8658067569) (lf 8658067569))) (node (node (lf 85771571798148) (lf 702640708586242064) (lf 85771571798148) (lf 85771571798148)) (node (lf 133602945163411) (lf 704596) (lf 133602945163411) (lf 133602945163411)) (node (lf 16443580645) (lf 8707529810309797806088) (lf 16443580645) (lf 16443580645)) (node (lf 3359023) (lf 828760191729549360) (lf 3359023) (lf 3359023))) (node (node (lf 1237015) (lf 8855419019271705673744) (lf 1237015) (lf 1237015)) (node (lf 138551351525532) (lf 1004423672578670604) (lf 138551351525532) (lf 138551351525532)) (node (lf 7584210991) (lf 6789167508031340363788) (lf 7584210991) (lf 7584210991)) (node (lf 3342691) (lf 8560280149878373056580) (lf 3342691) (lf 3342691))) (node (node (lf 1564827) (lf 95660598984744) (lf 1564827) (lf 1564827)) (node (lf 1053962173196812426) (lf 1004400584578973734) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 17248985273) (lf 8707664924895688933396) (lf 17248985273) (lf 17248985273)) (lf 10939449368))) (node (node (node (lf 4765048839) (lf 981886984287633466) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416781) (lf 704556) (lf 59926672416781) (lf 59926672416781)) (node (lf 16913244316) (lf 1004423676470984774) (lf 16913244316) (lf 16913244316)) (node (lf 3227907) (lf 134148203872292) (lf 3227907) (lf 3227907))) (node (node (lf 1187857) (lf 783705503087001616) (lf 1187857) (lf 1187857)) (node (lf 1387139474911428628) (lf 6443155540) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 16040911015) (lf 8560036922513145774088) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 909834881834975280) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 360472) (lf 1269787) (lf 1269787)) (node (lf 96718788228421268019740704) (lf 1004403881905946644) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 62129454063665) (lf 8707691942095406694412) (lf 62129454063665) (lf 62129454063665)) (lf 3309941)) (node (node (lf 6509830161) (lf 1080959575597105192) (lf 6509830161) (lf 6509830161)) (node (lf 62127843434513) (lf 105014769614890) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980598971) (lf 7748524305053594992660) (lf 16980598971) (lf 16980598971)) (lf 89620667432988))) (node (node (node (lf 9731907717) (lf 1335392) (lf 9731907717) (lf 9731907717)) (node (lf 8781505959233624260750) (lf 138546787385388) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 942183) (lf 127558314950736) (lf 942183) (lf 942183)) (node (lf 3408145) (lf 1044926379994775590) (lf 3408145) (lf 3408145))) (node (node (lf 87970662154376) (lf 9664036880) (lf 87970662154376) (lf 87970662154376)) (node (lf 9076653869361651826838) (lf 122604673695752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925227) (lf 8707664918298619166728) (lf 1925227) (lf 1925227)) (node (lf 3227975) (lf 1098989367538040880) (lf 3227975) (lf 3227975))) (node (node (lf 51129505521677) (lf 16107044888) (lf 51129505521677) (lf 51129505521677)) (node (lf 11953940565910645915652) (lf 1062972117538930708) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255332435) (lf 891794094777729044) (lf 8255332435) (lf 8255332435)) (lf 89619861667856)) (node (node (lf 30239724216359) (lf 13825065000) (lf 30239724216359) (lf 30239724216359)) (node (lf 1089990970752647314) (lf 122610311200816) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139105067180253) (lf 9003074038853966594068) (lf 139105067180253) (lf 139105067180253)) (lf 13086933032)))) (node (node (node (node (lf 1204363) (lf 10939449388) (lf 1204363) (lf 1204363)) (node (lf 26940786647049) (lf 819750793317302316) (lf 26940786647049) (lf 26940786647049)) (node (lf 50033349713947) (lf 1062972119552196658) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105535) (lf 107756703318052) (lf 2105535) (lf 2105535))) (node (node (lf 80999653353768227677749252) (lf 131954482479188) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62126769446929) (lf 12483035194) (lf 62126769446929) (lf 62126769446929)) (node (lf 1876069) (lf 630578717843881992) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 93463857463338) (lf 3195173) (lf 3195173))) (node (node (lf 46731190542357) (lf 131951059927056) (lf 46731190542357) (lf 46731190542357)) (node (lf 16845856947) (lf 1004396184787566604) (lf 16845856947) (lf 16845856947)) (node (lf 13429734148749317144620) (lf 76969035464716) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3277149) (lf 7748515317645549535288) (lf 3277149) (lf 3277149))) (node (node (lf 221207) (lf 105563585773596) (lf 221207) (lf 221207)) (node (lf 1908873) (lf 14965932068) (lf 1908873) (lf 1908873)) (node (lf 138554908754148) (lf 891794094777827348) (lf 138554908754148) (lf 138554908754148)) (lf 1134996725959720976))) (node (node (node (lf 4630814725) (lf 107214598209590) (lf 4630814725) (lf 4630814725)) (node (lf 1053944579064422562) (lf 864793387331960876) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 68725718605853) (lf 1004418178778546244) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657969217) (lf 1044936275599491108) (lf 8657969217) (lf 8657969217))) (node (node (lf 5301723147) (lf 9663873040) (lf 5301723147) (lf 5301723147)) (node (lf 1089973376418857106) (lf 16912449620) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1099008067021611204) (lf 74770012209160) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3522863) (lf 1044932977064558640) (lf 3522863) (lf 3522863))) (node (node (lf 5838659603) (lf 864776894657298456) (lf 5838659603) (lf 5838659603)) (node (lf 516155) (lf 1099000914021089292) (lf 516155) (lf 516155)) (node (lf 16175194319) (lf 8707628891700623392780) (lf 16175194319) (lf 16175194319)) (node (lf 3309929) (lf 1098999263142838352) (lf 3309929) (lf 3309929))) (node (node (lf 1564815) (lf 360488) (lf 1564815) (lf 1564815)) (node (lf 61028331806795) (lf 1004418176765280294) (lf 61028331806795) (lf 61028331806795)) (node (lf 2105577) (lf 828743700665794580) (lf 2105577) (lf 2105577)) (lf 131952334995480))) (node (node (node (lf 11208351879) (lf 12886237248) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 16912449580) (lf 1433647) (lf 1433647)) (node (lf 778327) (lf 1099000917913403462) (lf 778327) (lf 778327)) (node (lf 3326211) (lf 1098999263142838308) (lf 3326211) (lf 3326211))) (node (node (lf 44533509398541) (lf 9664004112) (lf 44533509398541) (lf 44533509398541)) (node (lf 93694038668630720082395158) (lf 1135039055815114836) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1908841) (lf 8707628889501600137224) (lf 1908841) (lf 1908841)) (node (lf 3473729) (lf 1044942872669356080) (lf 3473729) (lf 3473729))) (node (node (lf 6107389979) (lf 6442811416) (lf 6107389979) (lf 6107389979)) (node (lf 565315) (lf 1004411578487455764) (lf 565315) (lf 565315)) (node (lf 132507192107241) (lf 8560199054298754662412) (lf 132507192107241) (lf 132507192107241)) (lf 3219847)) (node (node (lf 12953329809) (lf 100061329932328) (lf 12953329809) (lf 12953329809)) (node (lf 1728595) (lf 1062972119015325738) (lf 1728595) (lf 1728595)) (node (lf 16846250171) (lf 945837291111841812) (lf 16846250171) (lf 16846250171)) (lf 13086588968))) (node (node (node (lf 5033271307) (lf 16107724912) (lf 5033271307) (lf 5033271307)) (node (lf 62125695688749) (lf 864786791604420654) (lf 62125695688749) (lf 62125695688749)) (node (lf 1892581) (lf 1044957723190165586) (lf 1892581) (lf 1892581)) (node (lf 3375385) (lf 9002812839971183280166) (lf 3375385) (lf 3375385))) (node (node (lf 5570453523) (lf 981863889644126224) (lf 5570453523) (lf 5570453523)) (node (lf 3825655833) (lf 891817738707189768) (lf 3825655833) (lf 3825655833)) (node (lf 7181262891) (lf 9002839845076273135624) (lf 7181262891) (lf 7181262891)) (node (lf 3244363) (lf 129749620490288) (lf 3244363) (lf 3244363))) (node (node (lf 10478164982626875817996) (lf 138546787287064) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 56630687948871) (lf 122606686879780) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846332147) (lf 990873288056274964) (lf 16846332147) (lf 16846332147)) (lf 878297594512916496)) (node (node (lf 819750800901554310) (lf 786472) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 64327135158341) (lf 134153237332016) (lf 64327135158341) (lf 64327135158341)) (node (lf 17249050869) (lf 828753594659684388) (lf 17249050869) (lf 17249050869)) (lf 131952334995496))))) (node (node (node (node (node (lf 155655) (lf 107214061027372) (lf 155655) (lf 155655)) (node (lf 26940786663461) (lf 113256140750888) (lf 26940786663461) (lf 26940786663461)) (node (lf 64327672045589) (lf 1004410480989077554) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980549853) (lf 1062940778772611108) (lf 16980549853) (lf 16980549853))) (node (node (lf 11476770955) (lf 113262784593998) (lf 11476770955) (lf 11476770955)) (node (lf 62126769446959) (lf 131953073193006) (lf 62126769446959) (lf 62126769446959)) (node (lf 1925351) (lf 1062972122370768988) (lf 1925351) (lf 1925351)) (node (lf 3375389) (lf 891803991053746214) (lf 3375389) (lf 3375389))) (node (node (lf 12013723795) (lf 95667175669776) (lf 12013723795) (lf 12013723795)) (node (lf 4362543129) (lf 1004423672310235144) (lf 4362543129) (lf 4362543129)) (node (lf 16040943819) (lf 9002956938666584981512) (lf 16040943819) (lf 16040943819)) (node (lf 3490127) (lf 1062970465587003440) (lf 3490127) (lf 3490127))) (node (node (lf 88521223348365) (lf 1080949679992406044) (lf 88521223348365) (lf 88521223348365)) (node (lf 15503843527) (lf 105015306240036) (lf 15503843527) (lf 15503843527)) (node (lf 16846315731) (lf 7231871355800711905300) (lf 16846315731) (lf 16846315731)) (lf 10939924496))) (node (node (node (lf 7158066364012550996100) (lf 131952334995500) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339370061833) (lf 95663283355692) (lf 31339370061833) (lf 31339370061833)) (node (lf 9224371956933029675210) (lf 122607895183416) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023663) (lf 120952453464100) (lf 2023663) (lf 2023663))) (node (node (lf 86321394720907) (lf 119857706958938) (lf 86321394720907) (lf 86321394720907)) (node (lf 3691405331) (lf 131954281152576) (lf 3691405331) (lf 3691405331)) (node (lf 7852630117) (lf 666607514862911496) (lf 7852630117) (lf 7852630117)) (node (lf 3211559) (lf 801734197529428010) (lf 3211559) (lf 3211559))) (node (node (lf 5704491029) (lf 927820694518611984) (lf 5704491029) (lf 5704491029)) (node (lf 9224227823600260169882) (lf 1004403881369075724) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135039063399416036) (lf 1044912086343516172) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3473761) (lf 1062950674377605176) (lf 3473761) (lf 3473761))) (node (node (lf 1319067) (lf 10469769244) (lf 1319067) (lf 1319067)) (node (lf 12175256455500754599946) (lf 127556167467044) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577880247) (lf 1044916484390125588) (lf 16577880247) (lf 16577880247)) (lf 13086588952))) (node (node (node (lf 13221601413) (lf 1080971125167358006) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 105558753935404) (lf 26941055131661) (lf 26941055131661)) (node (lf 12839366271999406669852) (lf 1062972120760156228) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2105585) (lf 1098986069003108388) (lf 2105585) (lf 2105585))) (node (node (lf 11745239183) (lf 702640709660016656) (lf 11745239183) (lf 11745239183)) (node (lf 3422855189) (lf 138553095848026) (lf 3422855189) (lf 3422855189)) (node (lf 7047274535) (lf 990866690986508296) (lf 7047274535) (lf 7047274535)) (node (lf 3359031) (lf 909828284765110320) (lf 3359031) (lf 3359031))) (node (node (lf 31337759285257) (lf 100059182333976) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564855) (lf 860280997248581652) (lf 1564855) (lf 1564855)) (node (lf 16040911023) (lf 76971183046668) (lf 16040911023) (lf 16040911023)) (lf 3285391)) (node (node (lf 2214830097) (lf 6442811432) (lf 2214830097) (lf 2214830097)) (node (lf 1071978770998051014) (lf 1099000915765919782) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8389615707) (lf 9002839851673342902292) (lf 8389615707) (lf 8389615707)) (lf 878301993364799516))) (node (node (node (lf 1122313) (lf 1135012670153392192) (lf 1122313) (lf 1122313)) (node (lf 131403384971431) (lf 119852807913516) (lf 131403384971431) (lf 131403384971431)) (node (lf 12987084341976450695248) (lf 1062972121162809418) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3293449) (lf 8707628905994274553894) (lf 3293449) (lf 3293449))) (node (node (lf 79724190736521) (lf 79171279978512) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802102669491) (lf 1004379691844468744) (lf 135802102669491) (lf 135802102669491)) (node (lf 1621357445551800360) (lf 945830694041813000) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3195205) (lf 1044943972181000240) (lf 3195205) (lf 3195205))) (node (node (lf 12550627475) (lf 12482723864) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 945860935041040404) (lf 1630403) (lf 1630403)) (node (lf 140753663541484) (lf 8707908114877520871436) (lf 140753663541484) (lf 140753663541484)) (lf 3441023)) (node (node (lf 417827) (lf 1080966172666970152) (lf 417827) (lf 417827)) (node (lf 102158438020456222141603906) (lf 105015708942384) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 70926889558109) (lf 8117513229723985657876) (lf 70926889558109) (lf 70926889558109)) (lf 107214866432040)))) (node (node (node (node (lf 1138821) (lf 105564055535660) (lf 1138821) (lf 1138821)) (node (lf 31339370061863) (lf 131948912214056) (lf 31339370061863) (lf 31339370061863)) (node (lf 12618104422856248672278) (lf 105015306485810) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1056887) (lf 882798990016725028) (lf 1056887) (lf 1056887))) (node (node (lf 11476885643) (lf 1080977171206242382) (lf 11476885643) (lf 11476885643)) (node (lf 62125695672361) (lf 102266795671606) (lf 62125695672361) (lf 62125695672361)) (node (lf 1990891) (lf 1099005865245966440) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 8707908129171172032550) (lf 3522845) (lf 3522845))) (node (node (lf 14161436819) (lf 864770299735310352) (lf 14161436819) (lf 14161436819)) (node (lf 12886417590) (lf 1062972116733624328) (lf 12886417590) (lf 12886417590)) (node (lf 15772246187) (lf 666609713080860684) (lf 15772246187) (lf 15772246187)) (node (lf 3162451) (lf 1099008059235991600) (lf 3162451) (lf 3162451))) (node (node (lf 121506572181645) (lf 10469343260) (lf 121506572181645) (lf 121506572181645)) (node (lf 15637995717) (lf 107764957872164) (lf 15637995717) (lf 15637995717)) (node (lf 2007157) (lf 765693303735009300) (lf 2007157) (lf 2007157)) (lf 107212048089104))) (node (node (node (lf 2483101701) (lf 11678277678) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 864791188308672556) (lf 1400875) (lf 1400875)) (node (lf 9224371956382669815962) (lf 1062972119954849848) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958079) (lf 882803388063301668) (lf 1958079) (lf 1958079))) (node (node (lf 79174300680324) (lf 131954482479200) (lf 79174300680324) (lf 79174300680324)) (node (lf 63225878437907) (lf 119860592590926) (lf 63225878437907) (lf 63225878437907)) (node (lf 7852564517) (lf 7748299118475156291592) (lf 7852564517) (lf 7852564517)) (node (lf 3326251) (lf 8560199070791429079082) (lf 3326251) (lf 3326251))) (node (node (lf 10000416900) (lf 79171280338960) (lf 10000416900) (lf 10000416900)) (node (lf 16980123805) (lf 1004411577950584844) (lf 16980123805) (lf 16980123805)) (node (lf 138554573168868) (lf 8560036924712169029644) (lf 138554573168868) (lf 138554573168868)) (node (lf 3162467) (lf 945863679390908484) (lf 3162467) (lf 3162467))) (node (node (lf 1826977) (lf 981870486714220572) (lf 1826977) (lf 1826977)) (node (lf 1053962173398212802) (lf 134153237332004) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2023657) (lf 7305712375291212873748) (lf 2023657) (lf 2023657)) (lf 1597464))) (node (node (node (lf 4764803079) (lf 927843788759089210) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964941) (lf 1135012667535654956) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832844956) (lf 108864469598278) (lf 14832844956) (lf 14832844956)) (node (lf 3187075) (lf 120952453726244) (lf 3187075) (lf 3187075))) (node (node (lf 11745222791) (lf 8043483056850111528976) (lf 11745222791) (lf 11745222791)) (node (lf 7852204069) (lf 113255469711438) (lf 7852204069) (lf 7852204069)) (node (lf 16040927463) (lf 747672308155727880) (lf 16040927463) (lf 16040927463)) (node (lf 3391803) (lf 1044936275599491120) (lf 3391803) (lf 3391803))) (node (node (lf 10330428896601853558792) (lf 95660598984728) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11806492703664705568816) (lf 860285395295158292) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 62129722695761) (lf 1098955282677366796) (lf 62129722695761) (lf 62129722695761)) (lf 3506545)) (node (node (lf 4362346521) (lf 11677319208) (lf 4362346521) (lf 4362346521)) (node (lf 8781650092016033906830) (lf 1004403883382341674) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980599027) (lf 7748515297854340235284) (lf 16980599027) (lf 16980599027)) (lf 927831143905607708))) (node (node (node (lf 9740061028098481635332) (lf 1597524) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1071961176664260774) (lf 131948912230444) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12987084341976450596896) (lf 122609640030288) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3293453) (lf 909818389160394790) (lf 3293453) (lf 3293453))) (node (node (lf 79724123619464) (lf 819734300642869264) (lf 79724123619464) (lf 79724123619464)) (node (lf 135801968320663) (lf 1004396184519131144) (lf 135801968320663) (lf 135801968320663)) (node (lf 16175145189) (lf 1098953083654111240) (lf 16175145189) (lf 16175145189)) (node (lf 3342661) (lf 990902974870536240) (lf 3342661) (lf 3342661))) (node (node (lf 8043618171440365453450) (lf 688152) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1459221260487139394) (lf 1044940126843371540) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7852679251) (lf 81367081975828) (lf 7852679251) (lf 7852679251)) (lf 10939293740)) (node (node (lf 3020234789) (lf 105559559241768) (lf 3020234789) (lf 3020234789)) (node (lf 119860928987282) (lf 122609103093808) (lf 119860928987282) (lf 119860928987282)) (node (lf 14020102025498824900700) (lf 9003001981259928535060) (lf 14020102025498824900700) (lf 14020102025498824900700)) (lf 113262784528424)))) (node (node (node (node (lf 1138823) (lf 113260637044780) (lf 1138823) (lf 1138823)) (node (lf 57728185999399) (lf 131948912312360) (lf 57728185999399) (lf 57728185999399)) (node (lf 67626206978131) (lf 1044940128856637490) (lf 67626206978131) (lf 67626206978131)) (node (lf 2105591) (lf 1098971775351734308) (lf 2105591) (lf 2105591))) (node (node (lf 24740152582155) (lf 119859854393428) (lf 24740152582155) (lf 24740152582155)) (node (lf 35737416572945) (lf 927841584434233398) (lf 35737416572945) (lf 35737416572945)) (node (lf 1990819) (lf 5460866824533992112136) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 882798990016774186) (lf 3490079) (lf 3490079))) (node (node (lf 46730922074131) (lf 9664380944) (lf 46730922074131) (lf 46730922074131)) (node (lf 11585104751532957843482) (lf 105012755988492) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 68726792429613) (lf 8707529812508821061644) (lf 68726792429613) (lf 68726792429613)) (node (lf 3391835) (lf 8707908135768241799218) (lf 3391835) (lf 3391835))) (node (node (lf 270363) (lf 95667980976156) (lf 270363) (lf 270363)) (node (lf 1908933) (lf 111063492804644) (lf 1908933) (lf 1908933)) (node (lf 13724936101522781798484) (lf 801722100888240148) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 107212048171024))) (node (node (node (lf 4630618117) (lf 1080971124630487086) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 100062001020972) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53332555816989) (lf 1004413780731969604) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067553) (lf 1044932977064558628) (lf 8658067553) (lf 8658067553))) (node (node (lf 1171471) (lf 79167521751056) (lf 1171471) (lf 1171471)) (node (lf 837769598262853778) (lf 14630469716) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16443613413) (lf 9002677715489687502856) (lf 16443613413) (lf 16443613413)) (node (lf 3408175) (lf 882803388063301680) (lf 3408175) (lf 3408175))) (node (node (lf 1677910023) (lf 1080943082923098128) (lf 1677910023) (lf 1677910023)) (node (lf 16912957596) (lf 1044957718492545036) (lf 16912957596) (lf 16912957596)) (node (lf 7449731119) (lf 7231889365801174908940) (lf 7449731119) (lf 7449731119)) (node (lf 3178857) (lf 9003002007648207601732) (lf 3178857) (lf 3178857))) (node (node (lf 1826971) (lf 100059182366760) (lf 1826971) (lf 1826971)) (node (lf 8634058124478159274122) (lf 860288695038050342) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007273) (lf 7231952420594004721684) (lf 2007273) (lf 2007273)) (lf 13086933016))) (node (node (node (lf 9597689991) (lf 102265520914490) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 14630469676) (lf 59926403915789) (lf 59926403915789)) (node (lf 1826911) (lf 1044957722384859206) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 990907372917112868) (lf 3285391) (lf 3285391))) (node (node (lf 18143082815497) (lf 819734300642836496) (lf 18143082815497) (lf 18143082815497)) (node (lf 1387172460663029780) (lf 138546787303508) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 16577781959) (lf 8707610875103090622472) (lf 16577781959) (lf 16577781959)) (node (lf 3375425) (lf 107757508788272) (lf 3375425) (lf 3375425))) (node (node (lf 3959660571) (lf 113254932512792) (lf 3959660571) (lf 3959660571)) (node (lf 12953526433) (lf 882810540257738772) (lf 12953526433) (lf 12953526433)) (node (lf 111225898279995991999184976) (lf 8117450174931155845132) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3252619)) (node (node (lf 6510092321) (lf 1135002771930857512) (lf 6510092321) (lf 6510092321)) (node (lf 62128917192721) (lf 1004418177033715754) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846315739) (lf 9002902902068126203924) (lf 16846315739) (lf 16846315739)) (lf 107212853477404))) (node (node (node (lf 79174032212100) (lf 786499) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941189365801) (lf 1135039055815114796) (lf 26941189365801) (lf 26941189365801)) (node (lf 942187) (lf 129757338239056) (lf 942187) (lf 942187)) (node (lf 3457297) (lf 1062940778772693030) (lf 3457297) (lf 3457297))) (node (node (lf 1204243) (lf 927820693310373904) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 860285394489851912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315742795) (lf 9002812823478508863496) (lf 7315742795) (lf 7315742795)) (node (lf 3293511) (lf 115454224498736) (lf 3293511) (lf 3293511))) (node (node (lf 51129237020685) (lf 16912449560) (lf 51129237020685) (lf 51129237020685)) (node (lf 15369543813) (lf 1098983322371915796) (lf 15369543813) (lf 15369543813)) (node (lf 8255332403) (lf 909808493555646484) (lf 8255332403) (lf 8255332403)) (lf 107212047712272)) (node (node (lf 88859811084653856798556166) (lf 688168) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132995625029) (lf 127556167467056) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980599021) (lf 765703198936973348) (lf 16980599021) (lf 16980599021)) (lf 119859854393384)))) (node (node (node (node (lf 1335435) (lf 119857706909740) (lf 1335435) (lf 1335435)) (node (lf 57727649128485) (lf 837765192095219756) (lf 57727649128485) (lf 57727649128485)) (node (lf 104576584825608357357961242) (lf 1098983324385181746) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056439) (lf 108856349163556) (lf 2056439) (lf 2056439))) (node (node (lf 9887580933094851559428) (lf 119859854393430) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 91880723694654925561987088) (lf 981886979388637242) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 7315726437) (lf 7231754255613330292744) (lf 7315726437) (lf 7315726437)) (node (lf 3227941) (lf 990885382684278826) (lf 3227941) (lf 3227941))) (node (node (lf 1677893637) (lf 138548129792016) (lf 1677893637) (lf 1677893637)) (node (lf 12550758555) (lf 105012756086796) (lf 12550758555) (lf 12550758555)) (node (lf 13429788191944845590572) (lf 828739301008506892) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3318163) (lf 9002893914660080746552) (lf 3318163) (lf 3318163))) (node (node (lf 221199) (lf 113260167282716) (lf 221199) (lf 221199)) (node (lf 127556637982856) (lf 115461539381284) (lf 127556637982856) (lf 127556637982856)) (node (lf 7986667575) (lf 909808493555744788) (lf 7986667575) (lf 7986667575)) (lf 1135014318145765392))) (node (node (node (lf 9463472261) (lf 107214598225974) (lf 9463472261) (lf 9463472261)) (node (lf 1053937981793255562) (lf 102260219002924) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 68725987057749) (lf 1004423676336767044) (lf 68725987057749) (lf 68725987057749)) (node (lf 8657838145) (lf 1062950674377408548) (lf 8657838145) (lf 8657838145))) (node (node (lf 5301723143) (lf 79170474541072) (lf 5301723143) (lf 5301723143)) (node (lf 8929061901273685835922) (lf 786518) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1892455) (lf 801715503818375176) (lf 1892455) (lf 1892455)) (node (lf 3309873) (lf 1062947375842476080) (lf 3309873) (lf 3309873))) (node (node (lf 5838921751) (lf 10469212184) (lf 5838921751) (lf 5838921751)) (node (lf 516151) (lf 105013292859412) (lf 516151) (lf 516151)) (node (lf 16175194287) (lf 9002776796880513089548) (lf 16175194287) (lf 16175194287)) (node (lf 3342697) (lf 9003002015344788996178) (lf 3342697) (lf 3342697))) (node (node (lf 1826959) (lf 113254932512808) (lf 1826959) (lf 1826959)) (node (lf 61028331806791) (lf 1004423674323501094) (lf 61028331806791) (lf 61028331806791)) (node (lf 2105529) (lf 7748461254658811691028) (lf 2105529) (lf 2105529)) (lf 131954482479128))) (node (node (node (lf 13355835527) (lf 13087801408) (lf 13355835527) (lf 13355835527)) (node (lf 26941189349415) (lf 113255335444524) (lf 26941189349415) (lf 26941189349415)) (node (lf 778319) (lf 122609103142986) (lf 778319) (lf 778319)) (node (lf 3350935) (lf 1062977062656868388) (lf 3350935) (lf 3350935))) (node (node (lf 44533509398537) (lf 927820693310341136) (lf 44533509398537) (lf 44533509398537)) (node (lf 93696104730989123407855638) (lf 122608700391487) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62129454227497) (lf 801715503818473480) (lf 62129454227497) (lf 62129454227497)) (node (lf 3506497) (lf 1062957271447273520) (lf 3506497) (lf 3506497))) (node (node (lf 10537361555) (lf 131948911886360) (lf 10537361555) (lf 10537361555)) (node (lf 581699) (lf 909832138022010900) (lf 581699) (lf 581699)) (node (lf 141303419347177) (lf 990868890010124300) (lf 141303419347177) (lf 141303419347177)) (lf 3391869)) (node (node (lf 105563922071696) (lf 1080963973643681832) (lf 105563922071696) (lf 105563922071696)) (node (lf 50033618231379) (lf 1098983323848310826) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846119099) (lf 990873288056635412) (lf 16846119099) (lf 16846119099)) (lf 107214061027368))) (node (node (node (lf 5033287691) (lf 16912769148) (lf 5033287691) (lf 5033287691)) (node (lf 35737416622121) (lf 8855301942174068244526) (lf 35737416622121) (lf 35737416622121)) (node (lf 1925349) (lf 1062972121699680338) (lf 1925349) (lf 1925349)) (node (lf 3408153) (lf 8560118003799113007142) (lf 3408153) (lf 3408153))) (node (node (lf 10134659219) (lf 79171280011280) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558569) (lf 909832137216704520) (lf 35737953558569) (lf 35737953558569)) (node (lf 16040960235) (lf 7748515291257270468616) (lf 16040960235) (lf 16040960235)) (node (lf 3260747) (lf 134148203872304) (lf 3260747) (lf 3260747))) (node (node (lf 10478164980977407000588) (lf 85764860084252) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 47834057990151) (lf 105014769303588) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443662547) (lf 1044916484390027284) (lf 16443662547) (lf 16443662547)) (lf 819744752043212816)) (node (node (lf 1035927981531652258) (lf 16107044904) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 46734814781461) (lf 134155384815664) (lf 46734814781461) (lf 46734814781461)) (node (lf 141304224653533) (lf 882796790993436708) (lf 141304224653533) (lf 141304224653533)) (lf 131948912074792))))) (node (node (node (node (node (lf 155659) (lf 100066497314860) (lf 155659) (lf 155659)) (node (lf 31338833174565) (lf 1080977167783411752) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327135043605) (lf 1004411580500721714) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980484317) (lf 1098969576328445988) (lf 16980484317) (lf 16980484317))) (node (node (lf 13624254603) (lf 981897981551394894) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688721) (lf 138550143057966) (lf 62125695688721) (lf 62125695688721)) (node (lf 1990887) (lf 1099000919389798492) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 8560199068592405823526) (lf 3391773) (lf 3391773))) (node (node (lf 14161207443) (lf 783705505637187600) (lf 14161207443) (lf 14161207443)) (node (lf 3825541145) (lf 1044940126038065160) (lf 3825541145) (lf 3825541145)) (node (lf 16040943787) (lf 8560280116893024223240) (lf 16040943787) (lf 16040943787)) (node (lf 3211601) (lf 1098999263142838320) (lf 3211601) (lf 3211601))) (node (node (lf 10805813397) (lf 1134992876326158364) (lf 10805813397) (lf 10805813397)) (node (lf 13893165191) (lf 122607492284452) (lf 13893165191) (lf 13893165191)) (node (lf 16846315699) (lf 7748380189865518874644) (lf 16846315699) (lf 16846315699)) (lf 13087408144))) (node (node (node (lf 1089541) (lf 131954482479148) (lf 1089541) (lf 1089541)) (node (lf 57728186064937) (lf 95663954444332) (lf 57728186064937) (lf 57728186064937)) (node (lf 8191345281055680184474) (lf 1004418177973239864) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023647) (lf 127550328537124) (lf 2023647) (lf 2023647))) (node (node (lf 86321394720901) (lf 119859854442586) (lf 86321394720901) (lf 86321394720901)) (node (lf 7717969971) (lf 138551351017536) (lf 7717969971) (lf 7717969971)) (node (lf 7315693637) (lf 6567707497755597504520) (lf 7315693637) (lf 7315693637)) (node (lf 3309863) (lf 8707664936990316838954) (lf 3309863) (lf 3309863))) (node (node (lf 83418980732527781374738436) (lf 8855364976076177129488) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953542813) (lf 882810539720867852) (lf 12953542813) (lf 12953542813)) (node (lf 131957302051044) (lf 1062926485121433612) (lf 131957302051044) (lf 131957302051044)) (node (lf 3490145) (lf 1098979471933440056) (lf 3490145) (lf 3490145))) (node (node (lf 1319063) (lf 131951865233436) (lf 1319063) (lf 1319063)) (node (lf 12175328513094792527882) (lf 127558314950692) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577781943) (lf 1062930883168043028) (lf 16577781943) (lf 16577781943)) (lf 107214061027352))) (node (node (node (lf 13221666949) (lf 1135014320695902262) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416811) (lf 105558888153132) (lf 59926672416811) (lf 59926672416811)) (node (lf 12839492374438441811996) (lf 1098986074036666436) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2105537) (lf 1098987168514752548) (lf 2105537) (lf 2105537))) (node (node (lf 13892722831) (lf 7084252365015470014480) (lf 13892722831) (lf 13892722831)) (node (lf 7852154917) (lf 16107044960) (lf 7852154917) (lf 7852154917)) (node (lf 7449927751) (lf 1044909887320260616) (lf 7449927751) (lf 7449927751)) (node (lf 3424567) (lf 101160438923312) (lf 3424567) (lf 3424567))) (node (node (lf 84626873552489231146975240) (lf 105557411561496) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564847) (lf 1004396185324437524) (lf 1564847) (lf 1564847)) (node (lf 16040714415) (lf 990868890009862156) (lf 16040714415) (lf 16040714415)) (lf 3408241)) (node (node (lf 4362346525) (lf 131948911886376) (lf 4362346525) (lf 4362346525)) (node (lf 999912930287337614) (lf 105014769352746) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8389615675) (lf 7305793440084505690132) (lf 8389615675) (lf 8389615675)) (lf 837759151358033948))) (node (node (node (lf 22541666230281) (lf 13825761358) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403384971407) (lf 6443139116) (lf 131403384971407) (lf 131403384971407)) (node (lf 12986944728738600452128) (lf 1098989372571549770) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326217) (lf 801731996492890150) (lf 3326217) (lf 3326217))) (node (node (lf 88520417976457) (lf 1080943082922639376) (lf 88520417976457) (lf 88520417976457)) (node (lf 101717107859607) (lf 1004384089891045384) (lf 101717107859607) (lf 101717107859607)) (node (lf 1621357445551783976) (lf 990866690986606600) (lf 1621357445551783976) (lf 1621357445551783976)) (node (lf 3227973) (lf 1062958370958917680) (lf 3227973) (lf 3227973))) (node (node (lf 14698111123) (lf 12885426200) (lf 14698111123) (lf 14698111123)) (node (lf 1663171) (lf 1004418175557320724) (lf 1663171) (lf 1663171)) (node (lf 140753663541480) (lf 9003056020057410568204) (lf 140753663541480) (lf 140753663541480)) (lf 3506559)) (node (node (lf 1368227) (lf 12885426216) (lf 1368227) (lf 1368227)) (node (lf 102158438002440724053245970) (lf 122607894986800) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329366109) (lf 8560235087493820203028) (lf 68727329366109) (lf 68727329366109)) (lf 105564055535656)))) (node (node (node (node (lf 1204357) (lf 107215269134380) (lf 1204357) (lf 1204357)) (node (lf 26940786663433) (lf 138546787287080) (lf 26940786663433) (lf 26940786663433)) (node (lf 12618104422856248573974) (lf 1004418177570586674) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1007727) (lf 93463857414180) (lf 1007727) (lf 1007727))) (node (node (lf 13624369291) (lf 1080977173353726030) (lf 13624369291) (lf 13624369291)) (node (lf 35737416605713) (lf 105565330604086) (lf 35737416605713) (lf 35737416605713)) (node (lf 1925315) (lf 1099005867393450088) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 9003056034351061729318) (lf 3359007) (lf 3359007))) (node (node (lf 7748434236364146507923) (lf 8855301925681393827856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 1099000913752653832) (lf 1531963) (lf 1531963)) (node (lf 1941613) (lf 6272559594774731063308) (lf 1941613) (lf 1941613)) (node (lf 3277139) (lf 9002893911361545863218) (lf 3277139) (lf 3277139))) (node (node (lf 14832345237) (lf 927827290380140572) (lf 14832345237) (lf 14832345237)) (node (lf 13356277897) (lf 122608700391460) (lf 13356277897) (lf 13356277897)) (node (lf 8389566579) (lf 6789167512429386874900) (lf 8389566579) (lf 8389566579)) (lf 981874338628845584))) (node (node (node (lf 4630585349) (lf 107214061338670) (lf 4630585349) (lf 4630585349)) (node (lf 32438747504683) (lf 12214255660) (lf 32438747504683) (lf 32438747504683)) (node (lf 1810525) (lf 1098983324787834936) (lf 1810525) (lf 1810525)) (node (lf 1827007) (lf 891810587452260388) (lf 1827007) (lf 1827007))) (node (node (lf 85771571798154) (lf 138549404860512) (lf 85771571798154) (lf 85771571798154)) (node (lf 102816619585683) (lf 13825212494) (lf 102816619585683) (lf 102816619585683)) (node (lf 6778560549) (lf 8117233999950018412552) (lf 6778560549) (lf 6778560549)) (node (lf 3375405) (lf 1062942977796210730) (lf 3375405) (lf 3375405))) (node (node (lf 85771907383428) (lf 1080943082922999824) (lf 85771907383428) (lf 85771907383428)) (node (lf 12886425756) (lf 1004413776973873164) (lf 12886425756) (lf 12886425756)) (node (lf 1957999) (lf 8707610877302113878028) (lf 1957999) (lf 1957999)) (node (lf 3195235) (lf 8117513256112264724548) (lf 3195235) (lf 3195235))) (node (node (lf 1269911) (lf 85768350105628) (lf 1269911) (lf 1269911)) (node (lf 981897982089117834) (lf 134155384815652) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023609) (lf 801722102901522452) (lf 2023609) (lf 2023609)) (lf 113262784528408))) (node (node (node (lf 4764852231) (lf 107214866645050) (lf 4764852231) (lf 4764852231)) (node (lf 26941055082509) (lf 13825065004) (lf 26941055082509) (lf 26941055082509)) (node (lf 138553297944732) (lf 945864786217418822) (lf 138553297944732) (lf 138553297944732)) (node (lf 3195139) (lf 127550328799268) (lf 3195139) (lf 3195139))) (node (node (lf 13892706439) (lf 8855139796094808195088) (lf 13892706439) (lf 13892706439)) (node (lf 7852204053) (lf 113256140800078) (lf 7852204053) (lf 7852204053)) (node (lf 15638257831) (lf 6567788562548890320904) (lf 15638257831) (lf 15638257831)) (node (lf 3440955) (lf 1062950674377408560) (lf 3440955) (lf 3440955))) (node (node (lf 10330428900450345598984) (lf 100059182366744) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11806492703664705568800) (lf 1004400583371014164) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 62129722695729) (lf 8560090967907697573900) (lf 62129722695729) (lf 62129722695729)) (lf 3539313)) (node (node (lf 6509830169) (lf 95663149137960) (lf 6509830169) (lf 6509830169)) (node (lf 62128917192783) (lf 882810541734133802) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980599019) (lf 8117450179329202356244) (lf 16980599019) (lf 16980599019)) (lf 927848736091652124))) (node (node (node (lf 9740061028098951421956) (lf 1597526) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1071961176664260750) (lf 138546787303468) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 843877) (lf 122610311200848) (lf 843877) (lf 843877)) (node (lf 3326221) (lf 91264834207782) (lf 3326221) (lf 3326221))) (node (node (lf 87970662170764) (lf 837748699420786704) (lf 87970662170764) (lf 87970662170764)) (node (lf 9076653869361651925158) (lf 74771018940424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1908965) (lf 6789203534629336137736) (lf 1908965) (lf 1908965)) (node (lf 3162439) (lf 1044946171204288560) (lf 3162439) (lf 3162439))) (node (node (lf 1286173) (lf 14630469656) (lf 1286173) (lf 1286173)) (node (lf 1459221259480481796) (lf 1044957719029415956) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7852679219) (lf 828743699055018004) (lf 7852679219) (lf 7852679219)) (lf 107212047581200)) (node (node (lf 88255274378863047984037892) (lf 1080969471201902632) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 133055068520594) (lf 12818448432) (lf 133055068520594) (lf 133055068520594)) (node (lf 139105067245805) (lf 8707908119275567382548) (lf 139105067245805) (lf 139105067245805)) (lf 10939433000)))) (node (node (node (node (lf 1204359) (lf 113262784528428) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 138546787385384) (lf 57727112241161) (lf 57727112241161)) (node (lf 51133398278171) (lf 1044957721042681906) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105583) (lf 97859890708516) (lf 2105583) (lf 2105583))) (node (node (lf 24740152582149) (lf 6443139107) (lf 24740152582149) (lf 24740152582149)) (node (lf 62126769446953) (lf 100062001266742) (lf 62126769446953) (lf 62126769446953)) (node (lf 1597603) (lf 630578717038575624) (lf 1597603) (lf 1597603)) (node (lf 3522847) (lf 891806189405732906) (lf 3522847) (lf 3522847))) (node (node (lf 1946329107) (lf 119856431841296) (lf 1946329107) (lf 1946329107)) (node (lf 12550824107) (lf 122604942032908) (lf 12550824107) (lf 12550824107)) (node (lf 13429788193594314408036) (lf 747674506507878412) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3539291) (lf 9003056040948131495986) (lf 3539291) (lf 3539291))) (node (node (lf 270359) (lf 783712102706954268) (lf 270359) (lf 270359)) (node (lf 1613961) (lf 122609103093796) (lf 1613961) (lf 1613961)) (node (lf 16980549875) (lf 828743699055116308) (lf 16980549875) (lf 16980549875)) (lf 1080953530431176720))) (node (node (node (lf 2483200005) (lf 1135014320159031342) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532266470469812234) (lf 1080963973643681836) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 68725718605909) (lf 107764957970500) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067521) (lf 101160438923300) (lf 8658067521) (lf 8658067521))) (node (node (lf 3154255887) (lf 79167790186512) (lf 3154255887) (lf 3154255887)) (node (lf 1089973376620322978) (lf 786516) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 15906676933) (lf 747672307484622856) (lf 15906676933) (lf 15906676933)) (node (lf 3440943) (lf 97861903990832) (lf 3440943) (lf 3440943))) (node (node (lf 3691192343) (lf 9298239956233342550032) (lf 3691192343) (lf 3691192343)) (node (lf 16913006748) (lf 1062972117002059788) (lf 16913006748) (lf 16913006748)) (node (lf 16175194347) (lf 765688907835981836) (lf 16175194347) (lf 16175194347)) (node (lf 3211625) (lf 990907372917112912) (lf 3211625) (lf 3211625))) (node (node (lf 1237135) (lf 102258474057768) (lf 1237135) (lf 1237135)) (node (lf 1695823) (lf 1004403883113906214) (lf 1695823) (lf 1695823)) (node (lf 16443580601) (lf 7305739396888977145876) (lf 16443580601) (lf 16443580601)) (lf 119859854393368))) (node (node (node (lf 10134560903) (lf 107214866743354) (lf 10134560903) (lf 10134560903)) (node (lf 11068262641749675245580) (lf 786476) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 794719) (lf 1062958376529264710) (lf 794719) (lf 794719)) (node (lf 3293443) (lf 1044956066809085988) (lf 3293443) (lf 3293443))) (node (node (lf 26939175837705) (lf 837748699420753936) (lf 26939175837705) (lf 26939175837705)) (node (lf 1499191) (lf 119853210615892) (lf 1499191) (lf 1499191)) (node (lf 16577781927) (lf 9002758780282980319240) (lf 16577781927) (lf 16577781927)) (node (lf 3408193) (lf 945863679390810160) (lf 3408193) (lf 3408193))) (node (node (lf 6107144219) (lf 5637505048) (lf 6107144219) (lf 6107144219)) (node (lf 1153027620231119008) (lf 1004410478975811604) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 111225898279995991998988336) (lf 9002893890470824935436) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3449251)) (node (node (lf 10805813393) (lf 864791188308672552) (lf 10805813393) (lf 10805813393)) (node (lf 1513271052884099088) (lf 1004423674591936554) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16846315707) (lf 7748542319452104507412) (lf 16846315707) (lf 16846315707)) (lf 1134996726765027356))) (node (node (node (lf 1138699) (lf 1597536) (lf 1138699) (lf 1138699)) (node (lf 35737416622125) (lf 100067235512366) (lf 35737416622125) (lf 35737416622125)) (node (lf 876579) (lf 134155384815696) (lf 876579) (lf 876579)) (node (lf 3490065) (lf 1098969576328527910) (lf 3490065) (lf 3490065))) (node (node (lf 5570207763) (lf 79170474704912) (lf 5570207763) (lf 5570207763)) (node (lf 1515577) (lf 1004400582565707784) (lf 1515577) (lf 1515577)) (node (lf 7315742763) (lf 828737103596027912) (lf 7315742763) (lf 7315742763)) (node (lf 3162443) (lf 120952453726256) (lf 3162443) (lf 3162443))) (node (node (lf 10477894764999764770828) (lf 119852807913496) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 125357547602052) (lf 1099000914557960212) (lf 125357547602052) (lf 125357547602052)) (node (lf 7718199347) (lf 81369229459476) (lf 7718199347) (lf 7718199347)) (lf 89619861700624)) (node (node (lf 88859811120682653817520134) (lf 704552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 64327672045651) (lf 129755190755376) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980599005) (lf 91262686642212) (lf 16980599005) (lf 16980599005)) (lf 10939531304)))) (node (node (node (node (lf 1597579) (lf 119859854393388) (lf 1597579) (lf 1597579)) (node (lf 31338833158153) (lf 864786790262095916) (lf 31338833158153) (lf 31338833158153)) (node (lf 104576584825608357357895706) (lf 1099000916571226162) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056431) (lf 111055640854564) (lf 2056431) (lf 2056431))) (node (node (lf 9887652990688889487364) (lf 13087014998) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 91882494649641645491159056) (lf 113262583201856) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 7852597349) (lf 8117197971152999383048) (lf 7852597349) (lf 7852597349)) (node (lf 3309861) (lf 1044928579018031146) (lf 3309861) (lf 3309861))) (node (node (lf 46730922074117) (lf 927820693713305616) (lf 46730922074117) (lf 46730922074117)) (node (lf 16845856939) (lf 122604942131212) (lf 16845856939) (lf 16845856939)) (node (lf 139104396091627) (lf 882782497342259212) (lf 139104396091627) (lf 139104396091627)) (node (lf 3375457) (lf 945857082321141816) (lf 3375457) (lf 3375457))) (node (node (lf 188431) (lf 10469670940) (lf 188431) (lf 188431)) (node (lf 1663051) (lf 122609640030244) (lf 1663051) (lf 1663051)) (node (lf 2023667) (lf 81369229557780) (lf 2023667) (lf 2023667)) (lf 107212852920344))) (node (node (node (lf 10000343173) (lf 100066497658934) (lf 10000343173) (lf 10000343173)) (node (lf 1053944578863022218) (lf 1080966172666970156) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53332555767837) (lf 1044942878508122180) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105597) (lf 945863679390810148) (lf 2105597) (lf 2105597))) (node (node (lf 5301985295) (lf 79171279847440) (lf 5301985295) (lf 5301985295)) (node (lf 3825623077) (lf 16107044950) (lf 3825623077) (lf 3825623077)) (node (lf 7449944167) (lf 828737101985251336) (lf 7449944167) (lf 7449944167)) (node (lf 3326257) (lf 1098976173398310960) (lf 3326257) (lf 3326257))) (node (node (lf 12282159251) (lf 1080949679992307736) (lf 12282159251) (lf 12282159251)) (node (lf 516143) (lf 122605478903828) (lf 516143) (lf 516143)) (node (lf 16040943823) (lf 801717702841729036) (lf 16040943823) (lf 16040943823)) (node (lf 3244397) (lf 9003056058540317540434) (lf 3244397) (lf 3244397))) (node (node (lf 8191210140627507527822) (lf 5637505064) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 44535523106831) (lf 1044957720237375526) (lf 44535523106831) (lf 44535523106831)) (node (lf 1908921) (lf 8117396136133673811988) (lf 1908921) (lf 1908921)) (lf 107212853018652))) (node (node (node (lf 11208417415) (lf 927847087293972544) (lf 11208417415) (lf 11208417415)) (node (lf 91277957943850287122169870) (lf 113256140750892) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1827035) (lf 1004418179181199434) (lf 1827035) (lf 1827035)) (node (lf 3178761) (lf 1099005860212703268) (lf 3178761) (lf 3178761))) (node (node (lf 82209907356971112272592904) (lf 79170474672144) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 93696104730989123407757334) (lf 122609103093823) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1621357445551800420) (lf 828737101985349640) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3522881) (lf 1098986069003108400) (lf 3522881) (lf 3522881))) (node (node (lf 10537361547) (lf 138546786959384) (lf 10537361547) (lf 10537361547)) (node (lf 614467) (lf 1004413777510744084) (lf 614467) (lf 614467)) (node (lf 1153054011731837160) (lf 1044912086343876620) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3416479)) (node (node (lf 303139) (lf 864793387331960872) (lf 303139) (lf 303139)) (node (lf 63228026200147) (lf 1099000916034355242) (lf 63228026200147) (lf 63228026200147)) (node (lf 9298289549712696230074) (lf 1044916484390387732) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 100066497314856))) (node (node (node (lf 5033517067) (lf 16913031292) (lf 5033517067) (lf 5033517067)) (node (lf 26941189333009) (lf 9298023799943902789678) (lf 26941189333009) (lf 26941189333009)) (node (lf 1990885) (lf 1098993770618060882) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 7748515307749944885286) (lf 3424537) (lf 3424537))) (node (node (lf 10403094675) (lf 1080943082922672144) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558553) (lf 1004413776705437704) (lf 35737953558553) (lf 35737953558553)) (node (lf 16846266603) (lf 9002893888271801679880) (lf 16846266603) (lf 16846266603)) (node (lf 3293515) (lf 990907372917112880) (lf 3293515) (lf 3293515))) (node (node (lf 10478164982626875768844) (lf 783712100156768284) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 56630687883271) (lf 122606955348004) (lf 56630687883271) (lf 56630687883271)) (node (lf 16443662515) (lf 1062930883167944724) (lf 16443662515) (lf 16443662515)) (lf 878301992559493136)) (node (node (lf 1035923583015338118) (lf 16912449576) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 64327135158293) (lf 860288695843356722) (lf 64327135158293) (lf 64327135158293)) (node (lf 17249050861) (lf 909818389160312868) (lf 17249050861) (lf 17249050861)) (lf 131954482479144))))))
set_option maxRecDepth 524288 in
private def p24424 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd841f4446988ae11a2232c45708c9119e22b8466a0270d8c8094e7f83aa39fa098c45f02613fde0f38ff69e8b0d8c7a24fff86d23ffa7e0c4d91f813f360e98fcc9f4b18f47d2502583b63f427dfc3671f7d0fce2c483f29f5f0d9c7d74f7b83d63dea189c33b06253ece1b38fb29efb01147be4f73868e3dca7afc4491ebd09b61a3826c84e70d1c13943cd88c20f3211cc1e9047108f60f4823c847707a411d442588be1092806c36306ed0ed61b383b4875f0d9c1d743ad86ce0eb27aac1eb1ea90f1e23083c6878b11841e243cb88c20f2a177c34505dd0bce1a282f285eb0d1417a43eb86d20faa192c343064908060f3820083fb079c0fe420383ce080a11fc1e9047d3d3e0448f4e856b07ac15a42b983d60ae21f6c36907d907ee0f381fa85e30d1417842bd83d60af215bc1eb056d0aee0f582ba848307a4120438986ca0e221d8c36707610ece1b383b287e30da41f8442d88be10b2214c45f0851109e22f84268857117c2154ff586ca40327f2c3691fe91ab60f48fe4892f125c356456983ce15a2811c0470dfd408629e8566a03f03c402d81fea03b052c80dc7230cff1d5c33f426f83f60804269826ea03309ac06680c500e91a4634881a2a02f10f4720501580720dc2363c7570d8d362e29e85608ea71bac3a94d859b0a362a809c4b706ed404628f85210931403e3188269037d403603184d90711402e06680c900490dc61ad8370a013122400c81fe9cff115c31e84689b0f0a2c146890e87df0da41f74d859b0a361c2038e7e9b0b0ffc1fd8d84a00310fc7204f2f868e03147b94e5587fe3cba346c1c90e5605e4370868c9c830754800441d82b6172c1ee841c9c7f395471f8d7107f23902236c45708d9401e29c853709313cf622b81c9087e11a279ac059007e01d2745cded1e6a0ff479e4e838c2a187430443ef8b120fba6c5cd8b1d160ff4741500596ee32041fe8c48a0073b7c6d483fd1e010fbe08683ee9f4319047d08ff30931400622b863d08d23eac7ab46ad89120064100423589ee01e423c82350e661b4c3564fff82060fc27fec013003201d27fdcff31fed3fe600b80749fef01641004ff588be0faa7f9c4d709a618c27f8c36902060fba72ace551af20fd46bd4e5588060ff472a4fa18c823e827f7c36907dd3fb6261804d09c601b47f5c73b0ccb1c743324ee99dd23bcc1dc8efc9fd3079c26781fc9fcf02dc1304fe58a1a024411f4271868e09c27f1c4a109c53f862a28541093108de0f18079046d1aae12686aa9fbf12841b84fdd8c6617a27edc3430af615fc1924fd9806a0dce25383728d57129c27b835b03c601e401a82370d560dca375c71d0dd519e636986789faf121424385de9eb313647ac4fd5824a05e27e9c533067e0a1c05b825e8e8f1d743af87469fa3031407743518c6a0ce40ea83509f9f18dc1a74fcd88ae18e41ea846a9f970d6c253836e9f9301e47c740f386ca11841c440ed81e606a40764fc7818e03aa1f9c10d07e50b7619e82dc8cc319843724fa586723e927e2c02f06dd3f0e1b2805d01a20e22752c1e303ca3a927e0c2e11eb13efe04383ae9f7b0f541e789108d671d8c3594fbb835606ec0754fb98e421a1e3af86868b9f173c2e684989f6f263421a8a549f6b076c06280f081673884737820919c502be057800d016507fe0f381fe9f67021c1d84f5983ce3d621abc3410c8e0c2c1ab4fb186820d5a1e4c46101a20f227d7c08707653eb625885010a4d3eae36e87278e521c9a7d4c33d05fa3e927d3c1db01e13e960ea83529f47010c07e80248627172c0ad83129f4314dc3184f9f88be0d0c2ee86309f3b03140ed80e8951f0c241808a8e9f373d1c035869b0cc31d6c3304f998a7a15927cbc73f0d393e5638887630cf53e4e1118f469f23179c28e4f8f8052036404f4f8d8c9a1b8a7c5c21d04863d1a7c4c05700aa002c7c08f87863a06fa7c2c51d1f071b9c39fc7550e7d3e060c480e701511aae7c086aa8def1bdc7c0c7590dc53dfe37b87590d3107be01a81e3049212bc0f74f7d892611fc1bb4f7b8b0e177415d4f79883e068c38a875f0d213dde29d85649eeb06a40d382710c4a0bca7b9c53d04e104c62e88428825704c4007812a9ee33dc4128824f19413dc664b8253199116ee04280a88b5b16b42dd86309edb0d9c7b64569899e0b9c02f82008ac7158c30b85689edf13d428e4f6d8a1a02441d840ff88e2138207ec0ff01fa06fa1e4c54707913dae1a3826e9ed311842a383cc9e9707ac7a546a988c20f2232ec65d0d511bd638e86f48ddf1d6437b464d8c9a1bba37fc3630dfd3d9e3ac86aa8e1f1bc437c46558caa1c3a39bc4c30701194632887368de3194437846a58eb61a9237fc4b906ed09ae1a3826a8cb3196437f46a38eb21a8a7b2c4c509c53d8e081812e8ceb1c94296c74b0ce914a6296847d0a513d860a0813f00493d7e2e8816308513d7605b828301c53d6e2b284b10acd3d6603182009eaf0ce41a84f5582020ae27a9cd3b1a6209547504d3b84a2093c1218d3a9ea3346c714824d1c113d3e0f38263047139867308e2b04a634a27a6c25504a23532795c5530aa23caa7a5c1010afe0ae27a4c49f0b293d1e0ef81ee9e8b01141bb4f43808604ba64acf43192a00a40168d0c992b3d0c651803319293d0e0158031006e325a7a0c1d5069d) (q (ReplayFast.packedGroup 6 0x2f0a5a0c343068a0adc85c857f16822f0c1688b78a2030d141a390ff80b207ea820c63b03a20a6c82050fd807641de1b690771e8d43ee0f481e704d9160e2c385828bd7171c2f54f279b763c9c1688e36a11302fc84445e98866171431a81c90bd242021e0c1d301720f0423650f982d6177421450f78182030c012509183a60f4484850f58b3a04f416f50f3864e41e2367c6c70d9d34267848d0904363972878c21f1c4d43be114907aa1db43b48778e3b04363b32877c22904463862876ccdf19f2087465f4fa3810a07a47d150eba1d609541298e26a1d735241288d24a1d343a46a082511a3943a612a82531c31439e6a9824f1c79359672e8f09049e359282bc5c520ad28ce0e7814e821704dc09c8a32820f042c08381be9cb3094c72c507b839e41ea872c00b002a02c27eec5c5086e3f72871c34302c206fa870c54701a20f2a3a9c7530b29437e1248b80a16b04f485a505f845e417a86ec18701f9436e18a90d91ead40f611785cb02b640f418a90d98d9a1b5a86bc08521a54356852836ea1a7140c11e50d1847a022404280eea19f075481e4f5d8516026468d46c98b963d7233ac0b9038a0f44840867501c10b7609e859d03461b2416e507583a641d407150cd807a02a27d4c45702723ea423650cb809607da7e9c5471fa5432613581b705e9431e285823ea18b07b471450c382f2066c0a350c18232070c0bc50bf8d061b2285ec2c719d90f061e087038e061c9285dc2a306253f9e21e81cf1fcd42e608082b49fcf11a42f4cfe70bd1415e31a9056a16f0da41b384269fa703441384f5d845e3f4c7ae8314a16b167416e50b387921ab481450b1802e04a2857c593024a37b2817d02f02ed3fee0b381be9ebb1b3435a468f8cfe1a3a307c51305260f5431a8fcd1ff61c943078f5ca15b06c421550ab81ae05fa841d083075140a60689028a153027c853c66f0dd9429627190a38ca21b92850c0452025427e01f80570049427601f909b80ae01d284ccfe708d1425e0d880f0a12b19fc849c6d906a5422e0e4811b21163cf281bc1d5206d1c5638a8720a12302e4070415f80ca0e720aec15d02be0092847c137029d4236236908ba03605423a1c51d0cde1d0a844c5350781160e2c18630a10f14d412f50858ca21a6a841c6590d29054e0a9865aa103110431a846aa0ff140c11d4d37849e34da83ec6490acd1cc61178314881f1cc4389840ea09302d40ce9048a0f711b480d814e9ff718e47fd8fcca0f309ac1388541047d41de35086eca0eb19d423650738d6619c2838c34f205a053a837c0bf078541b62ee842ca07707241ea829301323f3481d8725033a14b4070506b8b3a41a609e840ea0cf348469b82431a89419602180aaa0833d5c82080e0a0c7031c078506184aa34da82fc15b0b960c5282ec17b0d12038282dc05903fd41661258e62a0af3fec2355055899e07fa829c139029d41460b1842aa09f06c4075504d9f2e147281dc1c92075412e0b585dd0855412618a822d1ed5411e81e90458dba1c9c23650438c763d5a820c6770db940fe0628f6aa07b18f47ab503b9f9a3ee40bd5039818a40aa81bc63d1eae3eac23550358a5a038a819c15502f540c604380b08e9f174421546df8dbe1d3a817c6870cf940b634186dc8e9b1c9c3a6502b8a7a3daa814c5471ed5098629a82608d1314b434450278caa1ba2807c4691ff717ac7f3c7510e413f7e33a80e29f9f085c7134fc98dba1c9c73f4fc58e5e1c7a7d4c65b0e3d3e860ec8fb080af015402b81be8caf195c34a4f918a760f2a7c5c01500e93e2605c80e29f0318d422084689eeb0fec6cc4f5d8e92155a7a0c53d04d9361e086858905751da60f38fa08ecf0d1c807423583c608d23b2c0151f1109be0f3826e8ec7079c7fd44a5894a3e423b0c2891b0d107622c841c8ebf00bc7ef437786ce0dda3aec33f1fcd1d6e19c8fce86e70d6c1b9475986b63f123abc24d1f911d560d58f748e6f0d7439b474b8c7a3ea2394c03d1f011c762518f8a86a70ce41a9425f867e097a382c1d11eb911ae22b846a87070d741c142df867a0b7a0fbc1e103ed07d60f081f484c30cfc13043a786be0e9a16dc33d05b50c4619d83108dc30ce47a0434f86720d3a1a6c33906990d2e19c834a86df0d6c1b7436d86b60db21f3c36107cd0e061ae838087cb0d841f2441f88b2107a1e0c45d07811a4e37086928dbf1b8436f46bb8dc21aea0d1c72903451a2e394868a8da71ca438246778e5219da341c7290d05002636980088d7f1b4c35f46a18da61a82337c6d30cdd199e36986668caf1c7432b470b8e3a1c2a336c71d0cd91d263a587488e071d2c38147138eae1c4a3a8c75f0eb91c563af87148d9b1d7c36646c18ebe1b02358c75f0d611cbe3b1872e8cb71d8c32d47118ec61c42365c7630d951b163b186c48e8b1d143a8471b8e8a1c6a384c7550e111bee3aa86fa8cd71d5433547078eb61c1a396c7590e59192e3ac864a8e1b1d6438646118ed21842399c7670c211cc63b286108e5f1d8430844798e5e11e2396c72d08f11a5e39984788d2b1cc423c41a38d2a068a349c69703451a3e34981a28cb71a3c0d140098cb6002232bc6570011194e32980088c9f193c004464b8c96002218ac33b0629103622d840c881f116c20743c388ba0f0a1d2c35f07490ea61af83a887d3) (ReplayFast.packedGroup 6 0xb145884333968a2d445a68403080e30441998c1c96a32d141628b5116d20b1c1998b7496a310045ba85b9057e2d425a2d11716ca2f2c1628b4496cb2d945b68b4d05a230725b6cb65058e0b145ba4b65895e00ec1a1834116ca2d341b886ed0d422db412583310c062dc25b2cb65058a0d0c1a08bc318312df601e80b0967b03ec59e4b6d895e00ec1548f47057e082c5a885b716d92d9612582c5095e00ec15483710dda1a847a382cb04162ffc2db8c1486670d0c1a081910c0a0cca59ec57707d12ce625a859a962b14042954a9d850e07d23a0ca89170a2e3454e8b89162a0d0c1a08331065e062c0c88b3d0e822ea43018b648e8300e459c86230c36143c253860906e21bac3a04b6585922eb23a0c74106860d0488b833116fa17843018ba9094e13dc28e824717012ce65b28b9d06860d0459c8ba103220ccc3028bad080e2cf40818f4296cb0fec2dc8bac9673100c59e804303163d8a54ecb15153a2cf457dc3430682444257cc65d0dd92a761608b8495132be458a911b06860d141a38341056a42e415b801b091a15fc1208b7d06622e745c68b3d07fa188c1a1862f0c360d1c1a0832f03223d7c5d0860922422e542098a9d151208bc5324af985422be425784ad15f52be65ee8c67224a2be45b28c7f16712d968928c6717ba2be41688b1095f32be45b282d118fe32325b2c2d10b7e2d92648c015015930be00d80aa96cb0d0c1a282cb185d146e1b88f830a352be61a18345056e446c5b28c7f16ea0fec5a4848d15f22d1401d82a9040a090c83b4c2fa21e30ba63fc343068a443a633c343068a42e257cc343068e2be25eec343068a42e4892911b06860d145ee8b6518ce0fec8878b7498cf00ec1a18345068e0ad415b801b091a09045a283710dda1a8438e8b4897bb449401d82a9098a446c1a18345068e0b4415a82b701ea006c2b5848d0afe090459c8bdd18fe0ff4633871d17f5319e1ad82a903c21a64386872d07d213dc27d841119224484633512585420d0c1a290b915f6448e1688b54a07b09547a344a589ee12927ddc41307513e5e261804d09c201ac1e983809edf3e5c28d4c4f809a313a752c4c3191315342704c71814210ec7b74c6b80d63fac2704c578aa61382627c3b90701313613b903c987f09e41478a7c986f130c27049278ace03bc2a980db124d1c3e38783a6968315f47f742a996820d141a38fe9055130ce0c580b0981b19841b84bef805e0dc4330806a97a7140c1204bb184562e9637286511fc51a5e242852a85531a5c1548ba5094612845c64ba5987e12bc5d242a98d2e0aa45a04b9993660a0c4dc4b91890a148a5b0c54b09c12cae2808fb285532cac1544b598afa3fc2595c34306822f0c5d84b0b8016005c0964af586860d045e142a9855216345d842ad858e300a154c2a915ea0ab2583c04d028a01b257ac345068e2bec5808b85183207ec583848500760d0c1a3801500b2090457a8bcb04462e62583c345068e07f2580c343068a0d1c57ec2b7056a121c00b820295f70d0c1a28c47221e300a156c343068a32348878c1485530aa461f9101055a2c1a57cc08504810ab65d2803b19122fd410d825116c10aae03c809e85530aac15682a922022be2154c2a922022c2a154c2a900762bec32686e306dd2a367a38a8d0d3d2bee8918345068e07ec0fe9101009200542428afb15fa0ec41db8736855300ec1ad8b0103ca13d41548a8d0d292c068918345068e12f4261820300b22bea546c6eb06dd0aa61a1834505520a9c54642ad8556440457442aba2460d0c1a283471602088c0fd81fd171a2e445d48049002a121425e802f04822df41558b9507620edc39b864d0dc61d62155c4f706b607941a1834500fe0dbc371872d0c960ab41558a8c9603448c1a18341160230cc5c88c5700760dbc37686a11e8e0b1412a8b5922222caa5ccc24b16c32e647a34b0196c22c045c64b998d3e1bac3ac4b61898601340168b0118862d8434c869f0d36193433286510e6e01ac27083d3186d2d861a183411e8e0b145aa832f04aa062c5934b018eb2130c8524ae38a9e138234bcb41068a0d1c34b847b03f91a5e1ca8697072e2c1c580862d0c3640340228fbb15c62bc42b3855301b6246a5aec4fb074d2456007900c8d2f2d04891862d03760d141a383cb0d2e4034005800d040612141d846979682448c0dd862d07960e5448a80650c460d0c0d98345068e4034005800d001e009c023804504063eec2428487097a090415e8fef224a10b45ae807b06be31340268bef16c23a946388c6b17322f4c60680f70012128c27d85770d2d31366268c4f01b2244c1ee8916981303742a9891a922b01945a08343068a0d1c806800b001e011c02282031f76121c15e891522492fbe06c83b91221245648a80d701b22fba5aecb5d172a0b14604512596222c841628b14a2470d141a384d900c6080a890c5011f5d447e03d869f0cda028288ec07f09f60ea228cc54f0a311a0e341814aa2370d0c1a29119821a162415e511786860d1c884511586860d1c83f51138a9e146a888c18b065d443e2bf82b6a21b01e4050510b8cd61a720c6c18d1e8544260428238a20f130c7f15105820604b2881c4b9008301048064bc38c060cc25dac57d1ffd2ec630d83450c520d045bcc30d0b812d065a08bb116f20afc1638bb50b72))) (q (ReplayFast.packedGroup 6 0x2adc219860315750ed68978c5f18c230d41fa83b514a10e0637d866b070115ce8978093037a06b40da845f16d62d7c0c98b67082615cc4d683f516ae440c5738b6301d60364466457396be2dac8978b670826188460a845f09f310fc56044c7843a2d2a24dc413167911ce32884de88c7095459f441b806a0dc437186ed0dce1bbc33783818e7e0e0220cc4bd01e6314a1f3c57f077b040415d43b584aa2e5a1c0c07b09ea3eec1d4838104aa2e7a1c0c07b18e10dfe25a837b8c062ffa0f7c24d221a429c1b9415988be11847df411f88be1184556404f839e1a4c02741158cc601aa03ec0d90772248448f40098012310408a807d20462dba07dc605089501f60048c41022a25bc8818b090b7205146154009822a44bc63d845f001244cc1fa8b6f19061814895400981f601f400440fb822a126c2538c8b0c0644c42cd40518c06166a004c115225e31ec1b886ed0d4216e4615800901ea03dc07d8b6f182e15fc15d812d008600fc59a8b09174e45840f78aaa801300248af404f877a118c308400986e21b8c1bd83b518aa04548978c7b08be002402784170836320c63191431f09013e1bd81150b7230ac02783b918e5013e4b781cf0e1a193408a912f18f60d84570845518c6453c5ec81e30176013c1f384730ad615dc1c18c17023e15cc0288f78823f10cc21a8ad513560cac15d81012271013e1b083e1023d00261b886e306f60ed462a896f022a1b9c39f86ef0c9a1bb48978c7b06c2117c2308acd110204e42048c73009e192c1c0807708e2131c00483af18c500260ac896f039e04548978c7b06c22b8422a841908260024641869322ae184464586390c6a145a027c115225e31ec2308acd08120f844b781391102073c1b08ae108aa013c1bf872d09e6194c34981a30e561c5c27c841309ea320c2348c8b0c6a180456844f98b922b8422a8c63083e453c2318bd909f21cca329c45f08c2106c89a447780a6132c1c043b5822a25bc2dc8c2b0372189c2308ff507262efc1798b0918e6084c0a2804b17de2dbc1e88f4b22ba2a521bdc11512de16e4615912f18f60d840dc862708be118456b8ad3159e225c1f183e1023e31547fa82f305f62a5a08fc45f08c20df41bd864b0e5a01dc1d184f3076a318a08ac4771882047c8b28c83022a323c31586210c32118463990a1191618242af85e715b22b441e78ada823f11dc620839708ee31048a2811f08ee310463983b9071631521bbc45f07da3f9400b848701e5047e5848b35037a06b42308c7301d60364488411586c6323c4b7845f228e2dbc08f83ff022a31ec1f98fe507da455460b847f1efa003c1c58397191607941bb8b3518e631545848c6306ba013403d83b90ca61bec5ba5147991e06f40d6912d18f60fdc641916507160e5c59a8c7301d6315458480d912420ee48a2d14118c5248622f846112420f744914477991e451c8a2807d80762e9a004c07d009e0e9c23b8008a28b323c8a2856d22be12ac1b886e90e8a16548a585e122a2320a8a5c4130bce452c6315145991e117c63d836907e6305c8969144a2d70bdc2e051698272073c31a9167a03a11a25c2c57f02022e128a3c40707f6451c5b7516588be0644226516388fe24528b0c21f174d1a5e23d8696a2bf117c55a515d85b2305a8adc0d90772248a8acc093035a06d422f811102ea064c20983f91359455e3009150a2ab117c20383ff188231ec809800f07d9454e3108c14894b093425243f188be11841d783ad003612341f8515188be112a8a7c45f08c2024428683b4a29b15fc15d514ba252322a228c60508a145262f08450a28f44b463d514585922dba8a1c5e108952aae18b8bd892df2aac22f896f12da0f7463d8fe507de44b42be8c1716de0b24647514188be11841d783ad001a11f480640bd879e25ca05dc0bb017a192a89fc317066144f622f911aa277011c0965139a2722dba7c2c45f08c23efc1d68f6d075e44a459a84f3090a2f6400a8c8b01e6093462a835d094e3e147ec5087817e421a89cc2cb174d44de22f818f08992aae555862b0c32159a89ac3ad18c52aae55e8abf08c231cc1e78aaaa267101c1fe8c8f225e31ea331c66b0cc51d3631c83d51f9a1d342ac434d8c760d32898c48d0a552c7e58f8b34a25b117c896512f8afa3f92896c10307d9446e1b483f2963f446c58b821d163d44ae0c7844ea23744ac250836f0dca194488d4a9d89c22a740354b2d965a3fd458c512b80762c5a894c45f08c2449e28083aca24b117c303844aa23712842309107165a3fd47b28b188bdb18d42f6451b89ea129c28d50a3a1461382888c1071fdd413e0d2904ea0ef014c0fa4fbb80f63eea65ec24919b5329e65382c70592328a653cca705a232f2813c503183932761dc891e991b0b841384c67862e1ab2627c31705c20ad260ac3db085e305260ec317047d30662e88424982b1094608c41315692ffe281852a97bb140c2934bcb8a020ec25e1c23d175b12140ff4ba98a1a0eca5d0d0851e8d2e761148e2a814703640514b958896058c2294b8982c610b25c2c31705752dd603d84f5074d2dc6261804d07012db62618c4e96d30b841004b65898a432a5a8c4c309c51a96352864e969b0b8415c4b45806600b464e4b21803602c2588d02706e10cce3a08a890666300c1628b5486671d0454483331642) (q (ReplayFast.packedGroup 6 0xcc00484a303be117c23083f1075e0eb45f88015090a03cc5f584c306c2117c2308a55149e294c1f1837d07c2195a20bc6ed0cde0aaa20ac005229e10245e4440f84aa09245ed440ba2520012204c005225200241f4869b0ca2087425180050812013c5718b7288130024204912d07d21a7439f869f0dd6093c01984a308be11848a083ad09e6444c6428c7d188a0fd41b8440980120fa434e873f0d3e19b412780330946117c23083af089a112c1d6807702de1784279809b01b6146463a43e98066128c127821d1e8d0f7e1dc847686f72fb404981bd035a117c62e80ef01b60dea003c45f0dda1b9c33783de800b001c89b800487cb11cc37243df8e7e028428e816f22910efe01f8ff902590dee497893307ba24c21bbc4a31f250b762518f4685a731647fa8bc083cb063c22f845082e7140c11f413b898a130c08fcb7b1fea2e4a07dc36107f61d7a07cc1d50c7a3f241a9400796be001c5b183b916c6024c004862b037a18640d68461124e2d2a06ac45f01f5001e5ad800707162d5a003c00516be001c2308b5b1fea2d0c0f0835f0012013c250803506de1bac8928b7309ea1a542b58fe516ce0f7c5af8009006a0354231851a81ab153c5a5400796b611847fa8b4303c201ec1af8009009e117c1bb8b67089644943028b7316ee127427a856d210500161bd800516d62d7c0038b7716d603545bb8b6b16ae10048af40d588be104c5b3836907e601260248b4e809f118426284c316863fd45ad4049858e2cfa003c009000e2d9c2098b63012606f40d6845f08c20e2c1cb8b5b15ce03ac8ad400786c601ec1af845f07e62d3c7f283ed03ca121c23f80f5002e01040798ae716b62d8c01483b9009a193c3788b70800b0dec04981bd035a117c2308049000a44b4003838b072e03ac0278c6d18a22c0c1dc80d9123e24942188922809f0dec0248005000e013c1fb8c77012606f40d6838b072e316c0758b0f00d30ee406c8920809f0dec024800522a6001e0038c69225a317c1fb8adf012606f40d6845508be118462e838b072e312c57f80eb01b2247c45e892d125624a41df81390b92105c204804e800f44b462f8c690ada002424f83f706c20354310861910d61a5437a8665000e12dc3048c650bce2aea003cc5d15be024c0de81ad08aa117c020838b15fe03ac625802901b224a40268b71081610241df8069125a24ac20b8415009d0016024837b001244b40b9835b094200d4002800718be31a41fa856d06e21b8c06a872d03be2e5a06ac461098a130c5dc8ff51895001e01a800909420d6c896846100f603e464080d508021d7c3728651000e2d446288ff51eca2eea07cc03507ea3eec37b837081ab0024250912d19022c0c200839306e2314437186ef01f20e9a002c04906f605cc01a8009094244b422f846108e211d40028c5f190210041b886e90e8a0354581839318a231b41dc8aad155e10cc7a440f9877231b206ad12d080200d425083710dca194420c8b9e800f088c5cf400588ea11c4024837b02e600d400484a108aa11841fa83710dc61c3409d8adf18d20b4c57f840f167a0f941f48007000a03e408f80d517723fd41ce40d58dc61a8c01a821716ca07d406a8bb1017e0b72207c3f5156e00d425083f506e21ba43a28475081d0b4e1bd813b18d201240b98035001212841fa83710dd21d1423a82d3156e103e219859485a700d425083f506e21bb433786e30e1a117c23083e9000e03d4556803f08be31740948ac102de0f4404e413b80920dec0b98035001212841fa83710dc61bbc238807b08260e9409d8baf05a62c3c1c98c5b077231da169c6e50ca2106209dc47506f601240b983f5006a002425083710dc61c3420983e901ea1bbc03d83a5093613ec37286510dd21c6c3a286ed0cde13cc238813b081e106457b8aed05a60c5c006823e8833128411184e2881f01ec032803f05a716542f2812902de028404e8445049e0f4405c907482770dec024817307ea11d401a800909420dc4371870d08260f941f4813b09361864313845f0b820bdc4bb8ad705a6073c34186c282e7103c61a40d582e6035408a809c881f31248968c3b00122b7422a8419180a04045c781df081e13cc27d8bd10c5606f41668c21062e0ad4646823a881f0fdc209856d093e0d7c7dd86fd0cb21d1432a86950b2a0f941f484bf0982130c2f185e50276103a20cc2c7171d0ed62308bc51fea316a1d0d12d18f101261bd804900662e8a024cc87225a31e42b68009093e318403d8419076a106c61e83fb08be11845598ab515520dc41f183a100921b8a20dc047202510668968c79001218ac30c845f190a31bc2af854d15862afc1ee8ab8876b077c5d14381977a3fd4629437b801215cc81183b506f60e0461e40498dde0d7c02483a6870300d400484a1225e31e403d835f08be11841c08ab3156a2aa4435837107c20f8c1d086e30093192c396804906fa10621c0d12f18f20e0422f8a5507ba294a1c0cba304aa0924642837f17ad0dee1da807b225e188433584a1006a1a4c20d836f0dda1b9c337838118fa12d427c80a1173e09241bd8bd489f3117c21c84f8883744bc20d865318f91a4e1fa8c148cd744bc310845f1876104c60a8ac1087a2b143018c4514aa09545c746638a0614921dad12f18be318461a83f5076a3194329c45f156a) (ReplayFast.packedGroup 6 0xdb21bdc1c902f10db60e4817a869f31a48a78bde83cb0b441648b86824f0a64071404189b60f840208127171e0b2c1f94041869e0db425c910303ca44bc0208b9b059616e4612404180820ed40de81ad1e8a03ac1c183b9228218ac30c84db165e317c06c892d079e159c1bd4383827611845b88acf123e193406c83d50e6a2c5c25184e0869f136c1a7436d89b60d3c8979103160612e4806804515ca03548a08b0522b22bfa0f2c12703ca16e41b641e5844208ac5c7910315d5049e1f481e509b6049c20a838307e2049c28d43f1800a013c58b803f07e1105626d83e1005e0ed42508041181a2c1a1c1c4db15ca2bac1658004824f0fa4110838303ca128426d8b17000a00c402080f706e21bb433c8415060e049a20ac45f02de114420a43e98b720fa220acb1702ea2e8a1f4cb8b07d208745f343e983ca128426d8415007616e4592800500820dc437686a107d22f9a20ac1e5162e04ec25084db000a00c4020847487070794250912f09b62cc4002803100820dc437686a1173e0fa45f841e583ca0e0c01c84a100820dc43728651225e04ec20c8b9f082a31b220cd12f17e10e0e26d804f225a11c45cf41e589b60f840f2851b070614645d5438380820e0c20c91571745106622f912118222e5a1c1c51b0832088410e8be7070601a4260451b8072128402083710dca194409d84e28a3308745fc41e58b720792260c21d058a2f8a0f2c1e506da08841138b8286db2f9c10e8b8a83cb0ed40f284a109820db437286511d4a2e6a260c4a1027600ec23ad0a506e1079626d804107ea013c02184c103ca30a415f8475182513060f28ba28707136c036c06d000a013c58c8b7b00860e0c5e282c708ea2eca1c1c1b90c4e16e45db82f3057e1792036c06d178a2dec16585b9176d01b61688b7a80d301641708b69090e0adc170862f037a15ca020c04100d201b4165838307e716e46104383a25e0ff4329406d80d2010403682d1189101b603480410222117c203900506d20fcc28d4069808201a45c78407175d01a6034912f173d01a602083fd171d01061da804108fe3f9425c864f22ca0e5c034404180820ed422f806d1e8a01a448a83ec80d301a458183ff01aa2c3a034c111192a45040de81ad07062c5c5cb8b9f01d601a45cd43838946088c0908fec80db1464327838307f22e7c5818c6d044600b402684c100da0514329c5b9184d130632f864d16e20ee48a08c5e8707193c09d845f174631e45828c6f0946088c02684c10cbe199c326873d16e20e0c27083dd079e2b02260c5b90981193e3278c8707fe31e2327c40507f2320228cc36308be0fcc8978519080a17265d7851b858a307a28ccba3098f321c1638c12898330a4582802b160d0ed61da811f88c2047a1dac4c7076a136c16382d10982146a263c4db0c9e001402784c70b72172428c464f859616e428c45c980860afc2e445e389723d122b9c31704dd157e0c590648277130c26284db0ae60ed42af8005009e131c09d8043058e172623a851a8abf130c26285730abe0ed228dc4610a3515ce2dc84c3098a06e4313846109b614642b983b50bc6013c09d82bf0b923fd417985e59e962eca2f1c4c3098a1464165813a8b93130c26284db000a013c263813b057e118c6034573859a04ea2afc2d10275146e6038ff5176514662308c231fea2eda263c461165913060278101088a013c0028b1f22762ca225fc48d08fe14aa23cc085183904ee230813a88eb04040c5812888e7021411e4471a25a16e461382bf181e118e080844583163d0a20cc21d04462bca1f0c34f009e00141f0840b831604aa1f8c5b9164a04b415f810116450f8e1fa8c1087c32c7c594434fa046013e002800916262cfc1f08b73009e128c8508b5700760dbc37286510dda1a8425a840b168e1c745a5404f96ee0d3c22f800516260f845b9912116be0d7c0048b3f0946077c0278b6307c62d5c25b83f108f219445a584158946087462b440b8946013c28184c716c2149a1f8c3e116e618ac30c84f30ace149a1f1c34f08be44845af835f0946077c027803b06de1b8c39684f309f62d1c042823f058e0c5c5a743e1800a2c4c22f846107e22cfc0ef83e10012128c1f18b62881300ec1b743e38812013c5bb834f06be11e4328854d09bd0f860048b3f09460f8c25c83e116ad102627a84f716be453c5a343e3967e0014589800907c63d145ab43f19f7e2d7a1f1c4a307c300ec1b786ed0d42131c7a3825116950d3e22f856d0ade2d9c88d8b4e85a72c6c8a78b2e846f062c19b40f3860a02860a5902d069d026e89e8bf0800f31942098c7c800b0014894800701362cfa003c0f301360014004914f16fe001c5d180a122822e3a050c4f7049a01e424e835b006a08dc5d7912d173e0fd47ec86ab0dc61bb4373830f0e1a19bc39f83e7014214745c3843b1679001e8a78b7f22822e3c01a849d06de13dc1268079006a001a11bc35b080212947c18fd881e72eac04dc0050012102c20a80f316e608dc04d83f118f908de23084c509860b4a04dc09b229e103c25181df08be118411b84f30759026e03c914f081e00cc251845f08c219a434c8f4706ee082c5868bc1007e3cd4069809b02de0ebc1bec01b025108de1b08f670e5a08dc2bb856d061e306c1f38c9281e7105427b8079000a453c205840f0812)))) (q (q (ReplayFast.packedGroup 6 0x24ac23e832703160fa45688251048636441688eb095a3062c4958327128e151c5558acd88fe0c2c15b85e4955723441e989bc9367086410d8cf69357304c4df48c391860a3456848c391860a4c4be4947921226cc4e388ff04fe28a2495c7611556271c49588fe91cf3fd47e1826a89df091c705437589de0dd45b886171606251c570839b12122b342a388cd1356089c50388e7142a0f445f54947873629f43b084bb119a2b344938227018a2cd4077875517910836113820d1c051bf636290f489df0dd45b88b0309de185c57089090a8e3dc45668225128e1bf44734947844a0a4c47288dd079e2faa277c4ef128d2b368748e3c928f1d845668a7d0976249c3aa894696070dd430b8bdb1f622b845814c1385260a3446f4c1191ce2374606c3cf11c927764ee82fb1295243e4878291052609ec481454f9e563c942a78f2297b72dc4597cbd517b5275e14689e6928f2f6c148828d165e275c17d8946980f017c1004c05980a33e41088cd0980b08a41078e7c9793252c4f782ff13b92e9e112820d196d12ee5e484ba86eb0dd41cd8ba695e311f423d902515e203ba5fcc1cd20e12ee67238d73059238ba5b0c08316c12b0e04380ac935723342a789aa92132424149827b051a234a3b0cac30ec22ee25f8c03d16852e9e5d38374976f2edc48d4055807a015402c807497d739441298d2086eb13bc1ba4be79572144c55d4be388822bb253eca7d052209ec14689ca97bf05ac1924375966a0dd45b8847d08f62f7c2a48a7d018e0d540784bdf9f6a2f6e4fe8289154929f653e89ef04ee274a5ecc06303fd198665b8211198d01be330806e968b017c5a24bd5851a2f0614889e69777144c4ff437586ea2dc22b4c61f0c56185c31285690ecd12ee70982451a4d0dd62df8bbb12122f545e084bb06ea02b458dc0c916352f065e08bbb17aa24241aa847b0c3e18ac30b862509760dd45a180ad0ece00545a2492f941a0a2c4974bd5919a3dc437e822911cd2f461238cb89793094c1238d18978b329c6654bc197762b0a5dfce51048e383a5ddc5bf16692ee6149829111b12ede14589fc953304e409b8a98863b06c418e826a976705ac0b1833492132ecc473827512112ece13c828b13a52ec618c82ba921f30fc4878277121129f6144827514f92b0e561876111cd15465d885530aa237ba5d8cde10a9e377a02ac62d0c5600f403a805520312e9e1cb84ba8dfb1bf469080d719852dc65b88a5897070c1c18289b896f723f414c89c496e7083c7034b7189de2cd25b7c2c91bf12d964df829911ed2d860c180a8936726cc140829911d52d3e0218ad8969725341408940968f04dc83d4add88fa11ec56e4b4585ce080225dc5b9097526ce468828713652cd64d5855116692d0e041818301612cf636390f4966b153c72749ab93563972597ce3d0a9e38ea18ec31d011a41e2596c31d047d2ca645b829912812c8e4a0829712a12b6e56d8acc963f063c0954b1b810a09aa58cd01d08d92c4e236812120392c3619482ba96132c24142829713652c264dc8281143d2c1e26284e095cb07545724b0383b202ba57fc62d0c56062c57bc0fd02512b365668af3836e03a256ecfb515b92bc6063854895db39fc7d586e095cb18f482286e095c73fac0354ae183b63ec256fcfb1031202ba56dc47d08f62b6c56ed0630a912b6e23e8a9507d2021419380b095b3062c617812895af2b5c143828511e12b5e50f829b11d52b560c880ae932304844c84ad185322312566c47d08f618b482780e9098203142a44a9d805e2a72561c28f051627ba55fc3d114c12aae55588f1052e2342556ca41052e26ea555c299053626e254ec06b0cc21d6254bc9c90532240254ac0c504d5155639287490aa926b61418a289357154c7284977818a25be0eb80f0926700f40564931a1460dba493c47d08f6249a496c1d701d124ae14a8a4a9253012c37186ed0dca1a8c33386511539249e13281ff002a08f2492c2650475248e89791109243073c846491f839e3ea211ac24d0469245624e8c88814700a405149118866415a1e0c3d1078123368758d64912f18d47f34763888642ba373d1010ec5194e37d86e6899b1334329436d886a0db2440c033207921ae25090148f6b00d41b84409895e10223d9c6491f610dde01683768ecb085c5b2475f80762d12395c1c921011c761ad875e8dc318f4370471b818e3e4238bc45f1ebd1c360d281b101dd1c0e26184c51d091bf606d80dd192d1bee13f82790fb11bc6378827704fa1f62378c7e704ea2032373c77304ea1dda361c4a10eb11a6e02290308d3343b410c8227198d1a564f983d113f50156042805500b21d94349d07904711a0e2188e7e8cf300fc096466b810a02047b543c388d61c0c1e1466982c610a232cc2cb059e332a32ac6250c3e162c803465389fa12c424c405d80ba06fa327c225045643c2317c1d7018606fa0fac4c503e917962f282c505a23c4a2f2cde3058e36ba2e7c5cf058e0b146ea45cf9b5a0b4478845738ae63c5c1688db08ae70b1c1628df08a370aa4104820515e114662c182ba8983118406381be88eb07340a5447183ce0d9426c85ce88a31ecc3da84988833071c0e881cd116510566ee8e4d05a23cea1f9c53f09310fc628986330aad0fa6042823e87c3185c30f86088707117c7fd436d82ae) (q (ReplayFast.packedGroup 6 0x293a475d01d08cd234e50c88d311d60a2413a890291d723c413e88ea91a7286446888d304ee236250cca1905160a5413f8a1e94332e641478279139526c602a89b1137623cc02a853d04fe28824d8c53d13620a2c13a8904936314f446d82791399262682d8bd90739253647e827f144d17b684c85ec916f22dc13f894c918b231413f89889203240413f8a2a80ab01544d8897292872d2c146827b128526ae4d58b28936301544d8828d129126c602a895293570a3414988b4919f233c4c2493794320a2c49b4991823204844d842db8232264202ac2db128e015416d8bb714b123d621e91688d1b0f4455840558a8e01522aac68d08d507061ea8af080ab2f2416d89d700aa143c30b852f03823ec417b85550a93152456e8121135507065e482db13ae015425884b50a1e185c29786250382076446185c102320bdc56e8555851a0a6447688fd11ea04dc31c83cf21de155256ecadd11ba18e41e7846d0e4619fc0a589db826e04e44ed4bc980aa12d425889d7178b185c3128bc1861617025dcce15048a34a257fcabf11fd233e4c9828b119d24d649a828b14e12bc61e788f491bb237414989bc95bb239414989c48a93073c0e588e485b7275c0ed80550906120423e847b0c5a18ac16d8549018e2b74578807100e60e4c1e380872242009429480b1020e1c5a16dc05513ae14a40ed832d08f62b7416d8af0947f08a410d8a3e8ae715cc51fca3f15fe397a2f2c5e51ca635dc1648e3087530ea45e24bb1976234741218d329763093c1228e0a96e305545144b35848a347a584c27515092bfe16482d11c692b8e196852893af2bfc4eb8ae314b12c0e31a843d08d12bfe4eb8aa495b7075c2604aad9f2a053a4ebcadb13ae2ab22aac3cf039e1552571c28913f92b365668229043a330a56dc29115592b5e215842502ce3fba566ce4f0436340a514c119145129868168474949718e423644658c72119251fc5731af9173e2e78bb89453070c817814a935b364c1218d80921f243c56b88ff135a292a259c4b314fa2c24525827d145128de18e81be93bb00ec1b84955809a2b8c61b492780862bfa2aac6390aaa11b2347c68f0295225e31e907a8d0304240df460d82de0cda0bfc03b151905c6265907680ab01540bf817103b62bc21bac109176105c60bf837502e2094469d824f124e34bc10289fd040a2f022b4c9b9060a2502259ca7d1612271a23cc0330556442c7a3417f80aa0dd423d817f04a2090c3068479040a086c34084b308fa11ec239905b1cc911e623c89fc82fb02940c1817c88f318341ba817f0486094402a827b139a11ec23c84b3807a0b6c5a180a502f911e630b81db15c2034c23e8569152a2b6c1f48317004e010c44b847919660b14679447988fa012c035865f0d4607d423c84b31e2a0b146f748979b120b1473c456988f6249c2b48b430016010c5b48d91058a3a9a306c17f06ea07b4306468199b6249c66a460d82fe2f544fe417f82fe29621d4cca7196a0b1467a433d879e25548458a5c82ff26ec140817100aa11ec0bf8a2103b611ec56e82db8c2e076c570803d01622d0c04285692031065e5d9842a82ff02940c18a2102fb076c30b8ae1018a15a48794171955a29620a3cf7f0751037e0be819502fd01561ba805505b6081406f82511a76093c4938d2e81bf065c16d821b040a08644a38547125611fc30b862511fe298422e80b9028e3ec453881a703b20f444ae899302322c0c06f8a75146e0ca417883bd1b75051e0cb88ff128e151c53082db0436081410c892b112e264c53880b908ba0f444ae811901be0c2c51b40df838a0cf409b81470cf61a0433f86c50cb614b439182df01be18340b8846a912f251c10d820512560c9c1968a7512ba28fc2e38a7113ba163444b8a6893bb23fc2a38a6114e20f4451f81d908fe11ec316862b06162b3451b82b713b9065e16d821b0432251c2a3828d053223d40cb88c311fa18e41e78b29023224820cbc2db051a0a644958327065a23bc54b85c71652065c47e858d112e23da0cbc2db051a0a6410d8205166905460a8819702992cd6495861703b23ec419389470a8e23d447e83cf11de076423f847b0c5a18ac1858acd11da3d544eec181213a0a8c2b48cce85b7251c495861705b62cd44e382511a76093c49385b91f62354c3aa89dc966b0b6c25989bb04a2093c46685531ac12c0e0e284410e562c0c391872101ae19fc34390c282f3066c0bc4ad18626270a16dc9bb04a234ec12782db062e35a41638d5085b711fc23e82511a76093c11f8d6900360b1c15d8d5080ab24ac30b8adf06ea251c4958b4f15a20874102821b05b612cc5b881ed166a264c02a8bc912b92dc6259821b040a08745a7828d16e2230c02a8b29179304646584b7189662cd61aa847b030615a402a8cd28ad3187c31586170c4a2d143b342db95a2086c102821d128e24ac5a78b3503da15a44c988ff038a0bdc1858a3700aa257409b8119028e32d433d82c70d8a0b6a2b4cb4f08fe060c193835506160adc02a8ca70ad12cd6568821b08fe0a3414c80af128e24ac1938b348ad3342c2b48cd6966b23bc5a7830b11da0adc02a82a3194e33d2568c5b9169e11f456889c704a2090c23ccb3505a20b1475884791e312cd66f98d91058e0fa418b8db295a32b440574b0388821cac7dc817e95a3) (ReplayFast.packedGroup 6 0x17040a0857f06f51526013830b02f20bdc4118139039e04840a5867f0db21b84520437b8eb60dea206c027129a009c3ec88eb101e009c401867d0a92234c30b862509e210347d885c103b2165c462890105f61992206c027100604dc0e782f70242052c33d86c50e220bdc33e8549092a124c01380550b7223e42ce90b50ed21032475c0270cfa152446985390c2e189418581410afe13c42e04823948e270413e8a249007286c4da827f11d91d6e3ad84990de2200a3adc80504fa1f6a37dc1d307a211b2345c43d15d905e647589be8237046c0e684430eb61b6436e867f0d1605e22a4c0550a6e14e42a4802710461bea47cc8f9138209fc51246fb8a7214dc01380550a921bec803476987b60a8432a467d8cfa29623a8c62d0c3e18ac31290070ed207a40f5875082830bc4177814103fd23ae52d8a448ef318d43bc46658c6a046433248dd836e03c2468c1b701dd22de30f862505621d463a882f4904b28645104823900a09fc3ed46fb8df6200a407c98b14451f6645b89408f4705547ea4779839e048421e91668ea306bc19246658882199235ec4fd0a4919f601389bb05022882332c1c308d21c8c390867f0d0e05e60bc814a8b17288c1428a448a8713f429343f38a860fca1e0c013003e02c2050c305039a0464050437b901a203c24c433d83d60da42c4849885b7073c589429d8f461e9424c417d9042208c24c4149947e0ea2013c53d14b205f4013854716460a5c5248a43148a18e41e781cf0292291a0bec53d004e151c4e38941137227144de89bf0c760f3c4dc81cd1382052609c8b83162504d60f481e71529037e16d8957024a24e2013c149004e14f409a895d14e229a406f80651f69037e29e81210c2e2b8417b854502a219f48128687012605f406f8992826b185c570830b05ee01542a085450a8e187c31285bf0b720dec09a88211046256c51a8a6b0932042c090859d053a054433d86c50e22162a14ec1db018a0a7209ac61715c20bdc06281db0a8a151c31c8135079e4094078817d00ca0cf44c741358c72185c57082f70a82151430f8625026a1c8c38986c707821e8c3d2894f12b212642ce813d0b17103485a83db0542162a1e0c61715c20bdc2a281cf021641ec58c806505b605f47ce437b92ae299c5188a5d14c6073c0858639079e0dec236429d80ca086c1148f9d124e35f209aca4b08ca3cf40e7843d12720cb44af40278c2e05240ed8ae105ee031406983490a7a151c12d862d0c56271c4a089c5137a26fc14e8639039e0f3c35e81211242199458c8065026604d47ce81bf00d6009c5a1437ba0f61c8c1078b3c829314f44d58a790a8e29ec53b837b0782052447f8067073616fc4d98cc2829326ac53b8617039e292c391867f053218e42df8fb111f2076409c88c3023605241128b188783073c2a3853d14f6185c4e388d114961c8c390867f0d0e270409c83c11f6207644be811b087e42ac0a443c185ee0f022a4c7790eee12621bdc37b065a14f44d58a7914ee073c2a38a7b0a82151402a86170c4a15243a88825104e29b44c984990272046c21f859722d623aa3a8c5470a7a29ec2a0854500aa0a643bc88f90eee126409c85970ea115262a0854500aa1f643ed85490b2e12621e0c1cf138e18e4589437b8a7a26ac53c8a770a8e29ec1e0837b11fe29b453a806702720c1c5ea437b8a8e14f453d85410a8a015430b8625152e0a6421e877911f21ddc24c81390ea216e42bf8fb1034e0764183812105e20dea3a8c639039e185c31285c105ee2c4a1e0c53d135629e453b81cf0a8e29ec2a0854500aa187c30b852f0fb2271c46e88d10fb6272431c8a4b07821264390839f0ea215242c685b90afa3ec40d28fdd085a270a2a4c53d0a8e185c3128bc50b820bdc2a44a7f80aa149a53dcaff15560a6457849ab9356257253ccb7b14e115264e3854912811a6634c822521d929de5b28a6893ef27dc13a827713d1296e13e8a22949b30544e2498993122efa4a6c94d138928664dd827f11e5275621e8a5a918b23144be498b91ee09fc4df490192022722481c90311e523d6044823c88cf119c47a827704ea27c247aca7f05122752233ca2b139209f45264055943223d402a8bc90a4227fc13a8a5a86f7073c4758467033604dc390837b1315286602a84ed143126261288988943323d402a853d0ac61484543437b8d0e0dea4fbca7b0512273a4c4ceaf04863942348c6cd0d2123d602a88f51312286413a89489363002c00a81d7016123d647a898900aa26c413a827713cd0c462e38310936314f453c8289139923d64c489b100aa305c02a861708f614f40ed8b9915c20c2c17b8a7704ea185c57082f713ee23d44fa4a77839e18d4275853d14ee273409b8b29146619fc3918469087a2a0260bcc1704ea27ea60bc53d15053056513827d14912f6e10e820519a52f5631a907a976f331410e8d069313015429e8bd513112d2e5a58bb697ab26ec13e8a209313290423d80550a7a13b44d88bc9096e262425a861715c22f6c5ea895297b727145138bc5146a299c0f985931c0e08747474bd585ee294c52888f5824223d25e4c4ed0ac52ede72782051d112e6682d901e969708741088e00965308a4107821b1c052b761218cda897734ec25d4ab18892414250fc3170475286629e896081bf10fc06f490387a2))) (q (q (ReplayFast.packedGroup 6 0xdf267fc045010e02aa384c50109311bce38486f28e0f121429346f98e0e1be267ec101025933e6350837699eb07b44fa43f38b2e16641f94cf3868a168c3184ba981222ea266dc4eb09d2126266cc0551eb52ee65dc824f048634f266bc011003a02b2669ccd305a20b1c6d54cd5863e431a669cd71059238b2659c53d1ee632cc1364cc78b060ada066c26d1ed603341004cbd802a03241008f728b0316142c08630996f10042038d7a9967032411f4cb189fe14aa656cdd1058a3c3a2bdc4cf040115e62bd85790c6105ee0e2809902f532ae2e98324994f19147cc4ca183a20a3c7ab4261817e09823aec53503e61d722cfc5a10b3e1262647c309191d324e32290110b3e165c2e04a2f853628ba647c067052a28cc8168fa4991b191c5704c8ba05a28ba641c6391905322631f86089907074c1ea846c98fb075c303819284b307b412c4c4b83e60b7a354c6490a76031c7ad8565162a1aa2622cc45042b312c11082151bed135626a863098f743ec012900b00b209c263ac205043239f2639c1e704e531c60e88f5698db15f41f54c659daa3bdc2018d9e98c7307476c8f07080e368a62fc4031dad2e4623d8b90988b3b346228e18939f3b6477f83fd1b450c5627f852484bf0e441e5419d83aa273a0ccc277045e18ec299831504be06640ce90da862b1ad435986cd0daa0c540ca904298bb421c84486d30d710106020800898b319142b34c5784ca30aa62acd4904923a7a626c1d5189930fe25d8c3e918f072c4634c518a6a41ba492c507124922062548880956317445584bd989b22f62625ce73040e389a622c20b1cd1105e20b836e98830e6c2b14c3f9ea22fac7a982491a9530ee1058e74982f416473a4c139826305c6b082491ca1306e5278a57079e29625a5cb4b183530d64ad85ed052e21ea612c4b10a4d2b7656e8c24985f053c816834a985701645b24c259e7e0ff46f84c239fa22d9256ec3fb080e2b741058de695bb0fec2038d7894332b7450c9002983f35241058d2a8bdb17b44fe4c1d983a36a42008d98983b10142018ede9837388477c820b1cdd305e6098eae954b134c0fe46618cc22a9260accdf1d9a085c7344c139826092c8304c139a42093470749d99292279c17f89d897d73d441258f528dbf33ac1118e288bdb17b44fd4557a0861b7c2ab4b5d80fe2d725edc62d0c5644420bacd1b1ada05d47124bd5896e150a32bc0530cad2f2655c8ab7079e2aa2330cb2917b619825e2c4ab1cbd2efe2df839c970736d46e283fb1b792dee10f8ccc967b12b4786422b84562cf46638cb7042a32fa59ecb3d0442081c6694b3d967a33e2115cb7b0456084c10f8e0296f72dec6fd82171c752dee11182091cf92d9626981fe967b082c6684b239646101c1fe8f2896473c741ff8f1a96432c846558cad07f632d2590cb21080e0ff46824b2199fe0ffc67e4b138a9a33aa57fc24b1b192a965798ce9154a32ea579caf31f9e37da579c223041239ca578cce9044232ea56ecadd20052bb66ce8da31b320f8c6d04add87fe101c76b4aab801e2c82552c223041633321d3c6f7074d2a5e6758cbb04963362543cefb04963a6a53dc083016114fe29f8faf131529e66508cbd199129de13288f880df1d64017806e8d4b03dc3524a75809a012c7354a6d84aa41323a1c4f7049a01e43a1809e94d7392c1dc8e4e94c72fac1288d61049e2faa52ece2104aa351252dce271d3e092c7844a4d9d2a092c70d4a499c3a092c74b4a478d66421a521c435156928fe316862b020e0fb251bc011003a02c2518cde507f6373a517c63b06a52896257817e8aaf18ec2ab4a199eea36824e7d0451f4927360ea863d208d11e61248478938f18ec5fc41f780a607da4e1cfc50df5231e0e681c3118d270631a83c2937b1c9c37d49b39f62069c17949ab896a148a4c9c62d0c560414340498f89a20e224c5c0c7078d25f60168f9a92bf006c15d495d834e2bca360c6c10dad23760d388dc92b72a9455183cf153d25662538a9c929b14141d84939810602040df46958d2a236a49bd0f3015d24be316862b04ca099c51b480f901e09e446f49278c5a18ac40188f51f0d0c6608483190569241e56e8cc892032c244fe48f98a0e08f2476c2a3216923ae0d2909691a314dc29548cf80860df405848c583d207ac4308bdf1091230e0d388d0904735ac1238d7e901f241c14589ce9007141c11d47d984f60a344e6476984a2093c68a475b84a237ca388c2650ea91bf687490e68cfb09441218d908bdb0f3c4f944679ffa0e72206c77505261ffa1bdc1e903ce07ac86441799186233a0a9c937051a0a4c474414d982624ba013c15314ce009c33e8539081a054c30b8a4d03b62e644e284f115c22ca417b830b12b604840138a27138a28d40f98137029a19ec37e8a6a82a7254c33e84f1081a158c28785390a6e009c02a86170c4a073c0a98ae10b8205e41bd858d0b2e119c2a4c635087a17b20a9c40d0a920c3417b85490cfa14dc01381db21a2009c33e853b09e214e40fe8a210c3e042c52981530e211b8637090f482a7073c22b8121029619ec3628153145e19960f990f482a71b1419f89bd136a02fc0a986648e2328c44df859d03e62ca416f86e1a17e28ca332d0b521ea0a8415181f3064a26da2a4c67d09e214e429b802700aa185c312854915c2) (ReplayFast.packedGroup 6 0xdb240cc1c509261204247848902fa222c42b88ad013202e41e9815520b91d6e321801f091e0d9c1b483290bee08fc6fc8d2720551d1e09c889e87e31d1c1f845eb8a2617aa367c3271965177e3c3885d1bce36cc0ec84930032007c2478489065a1b3c29e8649064e3ec411f85df19662d147b58201036206f46f946cf83b2006424486cf06ae0802367c01f0902123c19685250d9e36cc24980230b360c9c11f82bb04da1d6c6fe818b1666204a367c81905ee16346d98023003e123c1b1801306160c9c0968497047e32cc1368dfd18c6213c44a883b0d9e224a6fecdfd004d20660ec86471f611d6e709836306d2206471f8e8b0eb620ac21b881e90332064149889a9c270d8c1b3836918c63bcc7838f01082622526f3c01f002602ac6f34e0b87a20f544474e05813219d2701ce5b1c660b0c71c4dff9d723c1c1638e249bfb0a2c2064df98046006400f848f091232cc11f816d040240ac0d481bd036e3ec46f9c2e90ecd30661b383691831379e3e587eb102637960f68f5c9bc306a48154ddf8a8e0d941b380d10799373e278839c9b6b14ec1e24db382c642da6d8d09120e6421a6d7c139112536b60688f689b5743641894d93a29a361c08481309b230c2c2d182f1034e0d5a15ec47b090e13a415e45858b0a0faa5f1cbe313f536267ac8fd299a70a2c144890a8bfb391478e82cb1ba117ce2fe85f30c61300e0ed835686432ecc1908fd697c726045f189fe97af072421a8554944328844dd828114b10906285831f048108365eb820d1805310e66982051885334e696821d1a2d0e8666983a09afb13f427f86309af710f44ff4d79895e43f25f9c53d17e515262c985489ae726ec14789e69ae33f8424c85031ed524fe4c88125127d2afe0ae81d7037e03bc0528f6094e313f4281903e91ff23fc55f8a70995b281c1e88a14955b167409c8aad20d11a2e182868a990f165c2cc849898f719ac8664c79806a0dba63acc75042208747024c759cba08147464c738b460bd2637c6451aa1318602a86bc978b140c5e24c5398a637f41088e4298a708741028e80988f311c10e82051d0d311e72582111bfd310e1088d24987b031c06083b0987300d4614c4a1098a24c2601cbd71bf6084471d4bf38c82159a5f4c9bb14820a544794bd7843a31d2384c57d0e112f3e30a86250acd2f160b9823b011209c25dec66b18f52eb61e88b4a974b14ec4c74ba3818a09c25c6c50307d12e0e32284f120412dee3208d8a96d7009c2b04b559d7e0b146d4475b96aa0b143ad8da896ab3afc1288f188d872e9436143a187423912599cf0d1a9a093475146cf854642ec36790b4964f0ecc5d68ba920520eba591c2011fd2016c7b54b058152304a57ac47d091a166a574c12b18c51c5607e812c817b25c405e896a88d70aa4574820f1701107e2358715083d2a360f68cba81c309e405b80e094770b247154a23967e07945d74737847208ec00d8736943b12845f74a1b954a3fa42b348bf818a2a547b581bf0a8a301a3dac47b090e166a103c2070412337a3d6cb7b1cd11eae5918b828e6f121424682bb02811a0642e885b0049195e3d687ab004914760a881cd2129131e3128c2b05e50e9e24884830a550e866698cac873312845e2438f87720e9a1c0c1e918e504fe1a2813f0d020dfe2d182f0857b401c2b042ad89523dbc4404247855a310c5f48247222e2c9c129837f057a09f44dd42bd86822fa41568c43048e445c5938253068a28b41a18a3b068e08ec246823900360af41c7437f97d20ab46218247222e2c9c12983471441091e1568c4317d20d0c1a28347179e0dfc1238a1d14360e0485c838e87030d141a38a1b068628745aa8381071f0a8c601438186860d141a3911918fe30e462383ff14450ab65c68af5188e448c1a1834521720ab21bfc2a904ba2f3a0bfc1cd03a222fa0acc4f70a3904564cf8abb08822ada000c001174500160f086568003001400484a31ae20004637855317e5001608a8395187900060028115187a0564630837f0276138439a873d0c9a1a847a3837700022c141c78c530e6e0ee46374115822a2c14257837f070205fa08ac4af00760dfc08a8d7115190456257837f17e605fc10c820518522ef402c84cf16d216dc2634005966600cc1bf8115160a31bc0028c3d095e0e841b886ed0cde1ed404f82ab00f62f5c8a78c60800b04545828005073235c23dac0db17e500165998115160a1ed461e800522060b446434005873200123dac115160a2ccc019837f095e3d1c34f86eb0f6a0e861d08c87225e31e41fe839b00090e8620383fb07422daa642d0a90eb10e0610d8bf2822b2ccc019837f17e6086c06b8c8518c201ec04f83810229321622f8461229e2f5c23c84a9224e32121c0c461009601341c0437f9ae635ec1bf8d791af72f5c1218bf2874f0e9c2044d79990e0b445b58bf3049e2ccc619c085008630ca6b9cc8504a22fca6b8c009043a2fca4c2c94b02322612517c6490ac11a0e6418fab145d107621886830e2a10726b2c1a71f61354e1a385450c613546803856682cf05a40b34d3b8c0614aa384c367096a1c22699c4f10acd34be023900c82cf059c0124d2983ae3f1a693c1b1085934761e283c70c3e42b22ecc16b20d917562ea85d90931345622d84571579341606383ca9a070644229437d801a)) (q (ReplayFast.packedGroup 6 0xda457088330b7207cc44c812d1b09125e00c848904020d942ac871b1e5e1994420883303e6125a332c17703aa3e9436c867f0d8e199441e90530f5119960bb84930902123c244868508a219943d3468582ee423a2acc4f106c60d94233449782ee222c13086b70d8e43d444f42df850e21143f5841d02ee22843de88ad0b3a04f4519867b0cfe1b1436c849705bd0b660698ffd05b1125e0f988350e96025a16cc2d9092e1fac20e8177114222b43de859d027a323c51980970cf620d43628c4a892f0a1c1b183651b9e211220ec06505b221ea143c287083a01942df836306ca0e7220ec2870b720a1c00985591ffa0a94185817d06d205dc249802306ce16fc0968497083a0aec2ec86850cb61ec444d8daf113207345c1863d146620bc33f827d21251a160098023025a1e843f987ed0fe21fd409083dd0e0510762ac84970026008c143812d0b7e0c2c0be82d706c60d941b486850ffe1fc45c185cf074228646c287dd083a09dc5124685850e156400985a3092e0bd40998023025a16fc185817d02ee196c44c863d17f21ec232dc36306d228646c28c5304222b7224bc01300460a1c09685bf1ffa0a941b2836705c240245c187bd0ffe125c447889b0ae6173c2f28121043a0ee46ba4559850e16e42df85590cc20b840118013025a0ea22acc02306c6004c1b4812d16421fc20cec63d0339052e0bb814f029604843f880670f15125e143830b02fa1ef4450813902ee226c456812114c23e92143c87b050e2e0c2789009041a1f6a143c287170613c4804829b035e4024322817706ce0da42b3820d0c3e1f743f887f9085a09dc07c84310fe90a1e0be8647012e40246b2829a81c7074c1b283670c72320c14383d50e4a02e429687af092e038a0bbc17708190b661b183651b9d05de0bb82f7191a0b6220ec36703ee1a9c35186f50e6a11dc8838a6a85b30c140be40b981720f447ef86fa851f02641178d3082ef15640bb801f091e08fc1b487e50eea1f6c3f987f10ff20b646ef80970fda0a3c800841d08b61efc3fa871710010b663f28493004640243ee822f04f2398c16c82bb1d21156617b801f00260c241808ffd012e05f480486471f6219840d381d909e20a6c05489470efe1f144048f5d08b3081c3d64177860a05da14dc5a305e505de0be83270f960da41b385d9012e05f417b87e1064e1164009801f004604a40e18119191a02a43c881570536156441b882b0f3a0cfc05b80990cb61a140bb479190621e4440f82790132344214dc1c302ae10ec86086850d0e1c84409829b027221ba409c63508d11e1e1ea87868fc30ca40be47c3923e21ba3d2c43110d91e7e1b183691e5a101c79c475b9bc60fec6e5474d86c60d946ea83fb1b8d1c0e1b2836706d2375c6ed83b91ba51bde08c8d6c8d9f0bdc7d8449b839e2c6214dc7d509361e540ab829b0cb51a063218ae08bbf177c3b745eb976217aa307ce931c32092c76745eb9d2638641248d4088b718d46508fab0df5116622d845911390a6e05c80b70535177e15287ae8ab304e4451453185f2199226ece19144a3b0224dc339067e025c41942858c760a142ac429b9116377c419428785360a1c04b87a6892f02d41e3440d8046006400f80130cad0fc610d8205199d0f0e0da8630878300ec2578b1109350b6617b82a103e20b643f082ef8b460bba1b6c3b918f21bdc5ba4359895e3d1a0fbc4cb03ed0a9e2878bea841b083462242a586ca0d9c4c5417d8046006400f80130d01025e0be809710ba0f04812417d812e2174062801f21e6300c24b409790ba177c1b683f10bd61f2c04b87db0902004c6ef801f091e05f4195823f0a4e02b4206417d8f0e10bc43d88770c1e21fa04bc787085e377c04b81ed092612042478489102e209c0be80b90a620a641e981d31f9a1d3439282232069025e0c8801905ae122410084810926008c15c8787085e377c247835906ca0d9c293881310d221ec43b828b01720f4c29881d30c720f0c3a68d210e0638c47248e011ca2137404b807b054e0a9427a80048bd70b5c2f587bf091e0c9c24b8cb28bd70064247848904021b3c00c848904023dcc0d487b30026124c01182b90f0e1e7c7fe812900ce19842db83a8824f072c033812687e30db442e83f10bbd103660988771f7a21ea1f8c481003e123c1f885eb0f3e0644193823f081a1e92319c2e9040117ae1f8832d0f3d0fc63c383f11ffa18cc18585ea8c67004c011832d02521efc0338307195232fc168860519f517ae19687c4881b14ac61f43f18f0e3ff41f8882b108e20040f68067060e0c2c65f43f18f0e10bc6ef8ffd0eb6019c3f687bf0fb61f8418581d90f660c9c20687ff0fca0f4c319853107e217aa3adc481003e123c3e187bf0fb61f840ec830b0f66064419385250eb61ffa3e1c3070f860a2c54647c38926008c3e18809061632fc0c7832719520aec1628cee8eb708fc2898a7886db177c3ad881302de007c00980a90f0e377c1b68de50ff10db60b7801f002602a4217836d1bca1fb21b6c099038a0f441b6828b0cea21fa1b6c36706d2200439587210d0e40cc1b687e50bb21fd23adc85d0bbe05bc00f8013015220640b7875b0902007c2478329047e149c61f48198f0e05bc3ad8ddf104e1f6c14c816f003e004c217848f0652181c11f88191c162c1440946898d12) (ReplayFast.packedGroup 6 0x4c649459f8026167a1f9c01307e5194e00987508c03004c32a44cd802613322efc01321ed176e0098fa28baf004c7f045cf8026427a2d4c013200d15ce0098f60804b004c0124499802612622acc559048634da2acce0f048a348224bc4971cc1155668782d11a7914fe0098073177a03ba299c139112d125e12782511ad1123e0108011091e125c0968d6c892f125c0f5853304163aec1638f0a8a67125c0f381eb1cce0b1c73b448f8222125c0f5848f0ae6082c28dca3b1c2d125e0f385b90419124e74f820b1cc5123e0f581e70912381c1628e7a891307ac0f382d116dd12063228f7688d7073461743c38c3e159a0d9c1b307850f060f581e718e50db61fa83c0850b14cc1424207894e0db2102c205040d119e0ea868288cb09fc3ae4451925e0d9a0d0c16503410d6601d8358883b146c2354399895e0e62206c6491f3105fe0ea817e87e3194c13543dd8de209aa1d0c08519a90e061468b0886f707242aa43698a7e34121b3c507124d0d962be892286c72ca457942dfa052239a109c4591bee38641098cba85b72a1c71042a582b61b2213bc26b04ee09e43c1429d854a110414e42a58fa210cc3e9429d88762292144c1eb03ce0c2c17742878c2e06a47d8426b905a0b7c1358135053a0a241e882db0f2d09ae152882d04d604d43b9426b854a20b40f581e703d243ec7a0826b0c4a187c0d8837b064a1fec3f187df05460a1c75b42898512079c0f48f4111190b7e15287f685b7079c0f48f40854b20b40f381e91e820a9216cccab065d0a964168289026a0b64152829d0f2e0f4444642a583d620b487d861f03d2079c13581b1064a18941bd81350022406405982a505321e043be82a307e238c2152c1eb0f2e216442182a50f750b66416813503ce07a400888ab0f260a6414e901901650a96151806719e10a764168289054a0a743c942a5905a0a241ea83d311110a761e78788851303442a38380850f0a4c013427d8922120c29381e919ae30fa0b5c50f187d025e0b5809683430abc192419b8b5216c4318417d898a128c10584e282ef12bc2508e2682bf3bf46cf815185a238820a5c53b027b19142df856681e7004c2eb85db19b5038e278853b18b1025e0f581e90bba0c92011c42d084e1744229401f839a322c23a401989560dc2009c40d002604f400f809702fa006431c8023033e066c0d087c28047073c0bb801316320484088907b027a292c391867f0296402406980650c8e124c011836306ca300c57082b90b7e16e42e783a10ae619840268a1c8033007c04b8019027a20cc13d827c803f004c09e81770c762b940e6874701e6048444c4013803e004c00c813d0f2a0a4c13e401f80261e1c09e4013827a007c1e780130f71007e1b283671316222c1448883085e10c400f8886802704f40bb802300260d941e7812d1132048416c8703077236dc2dc874c8033008c0098019085e04b414380e3113e224c14481210539038e14380130032038c011812d06d20d9c2ec817706c60d9409c815f10ae2264090829d054a1eac2df839d00ca0b6c0a8817d0cf60c2c36288ed10810b6e09e8177138d0a9609e8177092612042dc85b50b3618046e0854d1b850a760bb836306d2376c6dd85b90eb5057e1438019085e04f4144815f20361192143c4930902123c244829c82bf004c00c8023025a10bc0bb836306ca0a2451982db02bd038e0bb802306c6004c1b2836901c6227c4538899025a1ee409083dd0e0636f444585bf054a119a071c019085e04f40bb84930046120424783630912004c1b28369025a0a2416d839d00ca0a1c07187b108a21edc2ef83dd0e063c7c2dc879e85b705dc2da85bf1e4d0a2609e836506ce0f3c1ea85df05b60a243c5898b11050b6e44282a50f190a2609e863902ee073c09c812122cd006600c801f86d20d9c60c8db306ca34742ec813d0926008c2408013025e166c00f8289079e220c3e7876311210a2624984810b36004c011812f113222c43b187d4803f124c240859b0026008c09782bb0bc9006624980230902123c2448013003204b4144801f113e224c228889d086204846ee4289827a1e1c43b401f8026008c096817706c60d9400f88990f6222543d282871e4201945df401f827a05dc00f83dd114e1edc31c8288803f0d8c1b48f2d1e6e100c6ed401986ca05dc011836300260da4096886d00320e742da85bf0f5500661b283671316019409e80230032007c00988770cae21a41e7828685b305dc1b1836706d2375c6e48db907f616e46ec428982720b6a143c13d0c7205dc83d8921024236ba13ec013004604b40bb836306d21ee444c8a19024216e46cb413d850e05dc20e87eb05b20b7c13e88450f320a9445087bd115a04f40e7814f0cf619fc362872321ea07cc41a8097069218f461a846c84fb191400c8489040205dc011801306ca0d9c27884970e363cbc13e817d0ab22b842dc812d188e2d2c32d883b0f62224c44181cf07722ab213ec01909120804797827d0512201224bc4f1003212241008ffd0cc10b7e16c87eb083a00641438489040205dc16f8497012e05f42ac86650efe1e343bd876f027a07cc370466589e2191400c84890402124c011836300260d941b383690e362b8415c85b9169604b450c883b105e220c2e781f3077239b22acc7951082191401183630026))))) (q (q (q (ReplayFast.packedGroup 6 0x56c08882a10369056e150804102b62d4c0dac5b90091068e00590b08327036464e40d5800e035400040418082056c0c94041834616d402041a385ee06e431381f105e6056c003800103261814897845f0b6a113c027816f03220b2c1608b17173e2e1c018857f0b362ce415b84b917560c5c5c78b7f07fa07ba0c9c193175e0b3c59f419385960b345bb415b800e44dc0004159802a434a0abc24b02b1047628186030a49045e06c8c84817f117c024911b051e2d9a04dc56d0ade026c5cf40bb89ea13dc5cb914f16fd026e89e8b86800f117c08b911b0176064c5608a5708c202fc7df8007023a094404d841317d9045e05d842f0c42186408b86090769045e22f8c6d0176117c0c98ac114ae045c05fc0bf02ae453c2078bab049a2dfa0abc00704aa047208bc11708be064c56084611f7e04740ab8413181e062c1628b6682af302c0c582c516bd02fe59b8b171662092c20982d28177064c05d84b502b6055c0da81a3017e2a4a0dac621036a0cac5ff8324834706e431382f105ea07c42db8040817f295c54d82a3017e2e1a0adc0bb0afe01420abc0bb0c060a7208ecb9708262e7a05dc0bb0769044e18189fa8177064c05d8970817f07b44fd40bb8bc2117c0c98ac110ea21c42308aaf14ae2af422a813902ae2694196832b15462a6c19c81cd060a172c0ad80bf15060a9c08e811303ca0484150844706261c6436880bb03450a9e22f8ac102b6172c0e68339157a04e4315845508ea1a3c364867a82af064c55e813908be2b0452b8157067628a418282a715450cee0de81ad07c502fe19d80bf0d221cc2144cb530b7e013a0c9c45f067e118420f8193171e0a241cf8b9f2252453c7df83f517562dfc58b824d14a10a2622f912d227a31b45114193822e10bc310861908be45040c98b970c1244bc8118b9f05122cfa20fc41f086229540f689f8883f33d45284193835a06d4850841b03250fc634b820087c7024c04c80ef12310ed622f83a3867e2b045648437156d0e7e22f8b9f171e0f8c5cb433f867e10f42188ac4867f2aec2198ab4854f18640d686ce853b117c14e8ac9158210ec4d2429d853a26a421989a2853b10d42208ac485233edc52b428f99020b445cf428988260fe455a404983ca01245bb428383aa0a420f2c1e50b91045e22f811704fb09f421f8a4284fb268c218899e84f3123423f852684ef180c29441f798ee0b445cd4195896e149a0bdc04b009a0ed2091c49f09462eba08bc9a509f22ada071c03d213503865cc89b103fd02a60c485ba800b001407180a881733adc77e82c71c4102de68d8d3f058e3532059ced11c320b1c75940a984fa2042030c6451a65001600280610f09025e65d90bd19b9018643383d110e5001600288110a9609f200ecda91b2a0b1c6b64005817202cc030800510e61f240e9826b003a02dc13c809901c214b439286db0e56433c43288490ba6231200ec26b086a045c4068283206d001605c80b300c209ac002882110aa1f4c04c80970652071407088a5115e19cc0ab829d0d0e05ea002c01d00c20044054826b017202cc0f481d3000a1f043e38279012e0ca43e887d7054e2442002c1d304d6001405b809901c214b4392872b1096025c19488a8816f202c04b881c800b074c22b826b016e0cfc0ab8435022e202c40a876d065214d4414872b0c6a24442e289c10bd21c7c20f8bd709ea1cbc2c88004822f074c13580990d12038205cc0b300c209ac19f87710f121dac3c987810392117405f8535012e1e3c0ab84350eee02e4194879b0e5618d448885c5138217a438f841f17ae1454288872f000b163c24483a30246045c2648004817309dc81b878281670fc4059806104d61dc43c487930eee07240aa822f210e1ae435a87270d9a1cc4305846c8167018413580b3111220843e9822f038a0264843907301c102ce00e8061002202a4059826b03d21f34147881481672044135822f1b6202643e4406180c20cb443e8061064e0fc413580b3017222244108855045e421c35a86cd06220a8c144883e81730c9c05c8851064e02e442684950042007424881f7032a170c2e2885307623fbc5c441f78b3a0a2441c419584d614d431a8457067e270a05cc8670b8e18d422b826b067e14d405c86b90e66421c117881b0b3a0a2440340b98c6a26f2059c26b0f121e4c3bb87810c6a171c11790870d721ad439386cd0e620654236406187e221e40308793139a1e0a030c26b00c202cc4e688af11120cac42a8821045e3174843839f0d6a2ac4366905f114902ce135885f10ca0cac424880d045e3174843839f0d6a2ac4366905f10c10186030887303a618d4059885f0fce02e40f384f106c502ce13590cf206e1b7436a84330cee1b4c359870510ce019413581e7211231448438261223a1c0432e80b303ed0186135806110c6222431b8c710daa1acc23287f680c3273442d4051896a014202ec06100b90a46148855681230244286823c8d931b2c82446c7819e0092074d0e501d1107e0ab81c9083d1ade1e98c0c8d4f110c56445d99f661762342c6250c2e1702273c121060a04e4530834a89cb011c88244d58a161262237c4e708de1392268c4d109a9004e0098c6e8d07004c6b8466580262afa32dc013190d0af600982bc8bab004c2ea41678026059a32bc0131aa10576009815c8cab) (q (ReplayFast.packedGroup 6 0x48c7ce86770af11a8e7d881530b7205342c984968b67191c6c585b28af3158c4668f711812298a131c64706ae0c2c38880d482471a8c04280ad04c60e8434c864706ae0c2c2d181230af21d5218ec0a709a9098e1d08699068e098c0d482670c8e15647d8426384c60c7404289370d3116ee4c7839c863b098c18e80850d320d1c06281db21e600dc55590e50285098e34c834704c63d6435185bb008a0e722ddc5bb01520c9c0c183e9006e121460346a39f6a1a62236ccd308d91a6659786770ac51a2631f80d48a8315142a04677868e140c34485ff0bea1a641948173002a006c33b827917ba2c3402a8bc51b2219ca34cc68917e62cba348c25b04d60d1c02082710b4a135c100468f8a7a41f2149c8b50526252a344c5290d071914810467d8a7a096c13583470c8a167c020467784b609ac1a3853d0a421974659467380a60802332c8e50526285232ec04100a61694100464f85d2010231bcb351c190c961928d0c8c67100c11846318462101c745462f81b6037464b8243193118ae7fb8f2e8c4f123411f462187a22a7a2a4c1cf0a91186618f83308c1742cc7fa45db839e22e22c0ce3f0462093c2ed85811aad150612d826b0a8217ce32d86848bd308c459081450f55176e1fe84071ac5173e07b85a780ee3fba2d2c5a70b4a12622e5c4410b9116ce220812b0b65172633e88228b8b33542ac45b78a1201022d9c7691a1a094c6bf45ad8b5616cc020459d8bea15622cacbc504d9164600d81428b1f38441228d248b07181c19b4581880a35522aac243049e155204dc09b030e060423a4579868e0e7427c8ff504ca42cc18f8040888311041498991127e25b22b6c5f50bfe01022acc5af0b7a01020d5c1ab037603c22abc52b0b9a126229ac59f0b81146e0bd81710a55146653d904e8a2b2c6c866451189ae18ca27cc2df0739008e011844c89ab08040ae8573006d134630e86130b8106560568a71032913261cf8d7689131bcc1eb4475828600da236cd7311b502b602280ac88c329c453f903e88bf11ec243801288bb1284498445783b603ba22ac04b098a31aa227c4b117b9111e07e80ac86e30dc428d44418882048409288b2888322f408c88ca886f0b2c1678e2a886b0b2c710441f9c563d34786440f94c6297477d43e39a463964712416782ce10a21edc1ab037603ba1dac10502850e7e16582cf1ca50dc61688b54869f2924773433b9c4a3a741258f0486731bf48748ece864b090c687414789ea051a16dc98905b50c3e83380930ab238841248e9a85a702ec15c416d8ba205b2079c34301e60102164c0bf21c905a600d81691ef610b2153cf33072e341a14ec4b70d050a3e0df821b043a342a144c3171b0d08ce25789dc831b017c02d8036822f00bc08b412d803604b201fc03f031908c611882331bd210046e6423387ea0fdc6e84231946237b20fbc5f50a5507d6046803683cb168c5e041bf9c563c2c1118cec837b0ec41d78509085106e61a08d9101aa02ec26a405d940610cc504400180020172071c00101c506b600084d0833700040cd41938002331a0c6c00115ed05ee0008d7c82e300042f9415b8002199209fc0010e2904ee00085ac825f000445f41238002354a08fc001027d041e000851881fb000449c40f780021602075c0010af103560008cf2817f000431740bb8002160a04dc00121b9025600090e280fb00042ed40778002041a036c0010b9d015e000805680d300043b3405380023fca027c0010dcd012600080fc808300043184037800206fa004c2f70c9e1a64578400787aa2812000c00700022c7c06a812f017e013c01b8baf167e16fc004812307fe001c00081bd035a11840208b8f22ca0e5c8a08b1715d62e6c0758193172d01061ff809b000e000422f886b0dd21d148a18594806f00dc1688041051100de06a8007000200dc8a08c6922ca2cec02780bf037a06b4230839703ee06e4075807c806f03545bb8037017e03dc0ef804f06c2056c003800103ca40142578049073607dc02683710dc6192c0298d7917de034c04a8ad51675014e06a818c809303540048049043a2ff2024c0d503ca00240278b7702b6401443586e30dda199c372865100ee2c3c351864d006e02fc07b81df06c201246bc8069037201b41ef805302e20d3c118864a80ef193402784af01aa2ddc01b82231f2e06e2027c15b01aa118403b828f1fea0e441c9806d0012013c0fb82090276048c168803707160794802871d12522ff203bc0d5017e0d845d7809b1726047c59f839107260ffc07b800915d6048c10b817b005601dc371871d07162e3a03bc1e10c9601dc09d81e10d461cb432581f5017608cc12d8bab21a62dfa147c0d516b60b4462d41f781aa2c3c1688ae683cb035462482d116ad06e65b180d503ed01a6034812e836b0954512411d896a04720c6c21b17f9056e1ed912f225a02fa097c04101aa30c40ad8c01000e00045c582d116a604040c7818d1842011c097418d808206e46168619035a3ec40da8bcd000e000406a8c3117160b445a9818f08be056c600911b184e0fec0c68b250d560c3c197418d80822e2c0ad8c0101aa30c41688b530202001c0c680008373001c8928000836b010406a8c3117160b445a9815b18020c5c0038001031e18640d68fb1065d056e0ad81b500820b2406a8c30836b) (ReplayFast.packedGroup 6 0xee438783de848701541214293942e27344f8428d80aa2c745fb82551701090e1218edc8517015454b4153a22a054a13dc5f51961098e08c851c8487015452642118322160a0c1c4fb071d05e602a860e82a701545e390df16390536250849d1db902fe02a8e931d9e09346a040a989522cf202ac055030602a4258827b12121d84108814d0616150c05f414d8422060c13d805501521d8414589090c8e12c40028fb102a606a40ec8f6b02f2175c63086030c0e0e6c1ca8119029a04ac4d682430bd210fc16685891c05094e264839f059a378a121cd8f048635ba108c0a900aa09ec22740c9896214aa046c08d165902a602a85bf00aa032410880a903061bf41cd8f71044a0e4453190e101ba3042108c2b3081a03220a9c1830519038e11f8cb3099e32f2064c18300aa13c44a340a980aa16fc14f834700aa060c15986471f6206a40ec80a90516094c2af80e3019216d41d0821104c61a4c18b832902a6053422085e50752164c06e82930b223712129c18300aa0a7c15986471f6202a414581a9068e00540428b1b04a609bc2318d90815306a4323800509d613a429e902b1ee606e4054800b0af50a7e02a85bf053d0ace0c1846c81c71ca4071429f8306251c469864915bd060e02a839b030603b2149c1ed16e5060e0c185bf00a9060e6468293018a0d1c1ee8055053e075c0528183014e0acc7978b2e853f015414f84b105260cf481f90390a850cf6149829f14e201542588527053e0e841498a7100aa12c4062853d0aba4394348429f965e0a7c14942b3899e063426a429f8a2a3e62149ca7d04f713c402a425d97e223aa129c05507360322128c0870799093e08c8dbe84230e840428a770275051623982da8193032410881450b91050e2858550824717745ef405580aa048c0a18563128d091632085608423084475482431c79084612884ee8287048c149805504f617fc30386030bea234c1968329015e41fc5dc81e5009e08441cb824f077e0e6440740e3807a2d8407141238286158c0a18293072601cc038805514fa300c0fd8123187e094c0488a63131617b2091c05507020a4c07281db068209141c98055024602941938191004a08e4230807707960da430f8668824701541f580b1119e048c04284ba82870a4c039807101a6015413d85ff0c0e180c2fa84f90a96148428f8567201a30ac342814311860acc1a481db06ce1514108846f0e761cf437586bf04ba0a7a159c29300aa159c61585390c4a0f744fb830d0cae0bd419e82b30cf216020a1c62d07261c6c07380e51f662d0c01b842b147e0fc41968c031556050a1f8c3dd061a0b8c30043998aaa32da13dc45f0a51097614983970b72093c1cc840918f2345c12e8d1884eb03f4058424584d609ec13a87fa84231514621821d042209146fa429389f2158c27c85190a3e015414988d3065208ec19680af07e20c3c31788da8b23235417d88b48a3313e402a82930a32234a2c7d0d306ce15e600a8590871300041c4424f8c6e090c1278d348aa30c7c11d40f781ee3fba2a2c58f0486093c69c429389f2158c07684f90526075c831818303562374164845f0c82159c2a0d0a10b75117e322845f0acd0a4e27c856301da0a4c51b90e5155613e40ed906320fa03c42ef80450b751466324907d08bf3364468429380aa435c27c8337065e0f74320852111d6117c2b3865701c2189445b82928a2b190419b43c38c260f0a27cc055120201543ec41e58c8e0792157c2af0bbd12ee4c285c888c317b416d412380aa09ec091855087d7250c4a54325831a07ea091c11912fd0326483825117a1017e56b83ea80ab1a0c02a8123165e017c064832d08c215142a0830b1fee1454192446180aa0cb4091805f18f612ec23080be8193048c02a8b2f00be032463084bb007a01d402c90188193048c02a8b2f0a523dac064805f126612ea02fd03f152a076c2a283571fed015602a868f00bd0fc60f6858f0452325c1228cb880bf015402f83f109f20c2c2a044f980be01541f88461065a048c81f8f6b02f2032414581190976157c2e444618c86180c0f243f18a52015402f812318060d5c0ec812b0b950fa629e825b04d60d1c097c51f0c8214842fa80cd8b4a010202ac12300aa40e42364055824624ac81f8055019a12ec7a28123125640fc2a284f8819b048c230892a817f033432185f503ed017e091805f017e191c09784bb064a14f47a0902b03ee016c2fa83f0864b048c25d828b019a0cb43018179023204ac1928555048a35aa0fbc34704da3dac02d8672819b2e4463080cc82c3016c100412f8246017c05f812f0a7a28bc7a0902b00b602bc19683f0825f048c02f80bf169e0a2c057832d0a521724090814c817f0d1c0628a9503b63e74137812f0016060c28c405f8246017c3b08f412056016c100847b090a191433e81f71b15017e091825b04d60d1c062903f152a09bc312861700aa002c02f85d702c20cbc05f81831259058614981610a310a4e7ed8b78851b1994146893485170a4c145828d1181048e09185790d32076419383e9065a19dc2d986471b161a8a2d9c699024615e40ec83271fa20fa612d826b068e02140c183e901c6015c2428507018a0c7413842539886094c63a45798af21a6433b85b30af2409434c46ab929204644c04579824602145be41238d32))) (q (ReplayFast.packedGroup 6 0x3aca14ec1350539107e24b841e8677015419d434f80aa0d3a12cc05504b1135602a8a5a82af12a40ab44c980aa2daa0f7c03503dd12ee02a900084af015412b40f38b0e03ca249c1c91f0104d609a800488bf0c5c23f847d12be08fa1a8c05506a1014e0f88052855b095415643c39b2e38641688ed086c70f245ec4237846e35b214fcef31dd22d7475142379b1a092468842158026123c49983970736004c247821520fa14ec29e845f11f225341c98236804f01540134237853e015411b429f9376295c4798bad149d08de187829f0d2a307c1248492842b004c247839b0c8a159c29d894d0a7a234c002853911f2117c29b821505ee31042a583c30cb60d8c1c984d5061e0f74303829f046e100467a43c38026123c1cd86450ace14ec4a6853d11a6117c29b821505ee0f0c620854b0a5612d41b183370976132222ac90b0c422a8a10ac39707362f3c6208013000a11541a0864920fa05ec29c85f3042911561cd80130a96138429e845f11a6083422a84e793ce0c144a444e18736316226ac9bb14ae23cc5208a4f07a20a5614a819c89932b242c98ab6897712ec2179051067d12ee09980f90b262a9a14fce1d1bee0a7c70f41839c3235047608ec31d8e3a4c76280790305123e0068f8a8913386c76e82551a8511d602a8d6d1b4e0954688446b807a324403a4459956e2aa41e88912885b35047638ec11d863b3c1038ec48857387470f8df71c420a7e14f8e0887d73b7c70d82d11b31094e1298f2687af16fc17942fd951e0bf21d4c11312d20c1c4f643a787f218cc79843a399ee086c71b438f843a3c8a1b8c109006d0bf64b382fd12c50d9e6028c1486c73c2c7158e77071e3b7a08dcac9134a046c55b43599d1618c472a823085ff045421e843f13510af610d8e56842b12fc157420f937225044e489bf0d162712102c645057907ce0888370829f264c15a406d89c242141ac4013802601b44dd41298216386465f820f1bf5042e22c82050436086466840f386360ada071c18d03fd038605280a7004901b632284f11706159c29c806d01da0384330406d89e219142b38013004e038c5c18c0300ca30ac10a806c81c713c432285670026009c071820d0ac60c3433083630b720e5c079832d0c0e2ba452840f38026009c79785b905ee03cc51a8a73144e299c0f985931ced03ce0948953039e042c0a7867b0cfe1b14391881314de28e42988a2a81c719140f38a1b207214f46538a7120423d6c07980e285b30c2417e894e85932f641ce42b38ba20102158c30903390976555842c84770b6419b42119372250417f89b4824743e41f78122832f07c40fe80538552014a0aec1cd09cd04a64ea8a5080db254c529813912a611ac5204057868a15cc012803702120bd2010c48f0fdd004e009806d07520e9c1968a3701da01b4009802100220ea41d3832d025228dc301849103ce07a40ed84f10a96065a009c06d03b61914570834109e20ea4009859d0a76057403681db06ae0ea4009851f0bea148433e84f10c8a2b841a086030b3a2a94194823b065a152c095819701ca09745558056832f0e5c06980ef07ba30f402a8177061e0e4c0cb83d700720dbc372865108de389c0d5c2d11e15065e187805507d606ac7048e1d067a387a009c01300da1aa403681db09e20ea483e815d81e203b40618540802705741d4869700da076c1ab862b097e1aa4278907d0786004c25a84b7025614dc1d4869720b612fc02a839308a6163c6318197224e045411b41979766065a0aec3a900da13c425f8013096a41f429b83c303b60d5c19382b70d2e18ac83f905b0d5201542a5807100e60e4c0ae8211032e449c1d182379ce23bdc74e8eed053e3b8a108c05501a6064458f830f01de30f41b883d6832f10a40cb8c3d17b5025631a900e80db02541d4806d097e0e9c32284f100aa0f0c12e856700260abc11b82110a7612d425b82f718c62cac2158ab7067e04ca157c645179e004c25a85c0812b025407641ab841606ac12483671ab106ae75682b31d5504ce55b80f91541015e02b8474812b0ea4036869709e21914810905b097e0e9c5e788c3002612d42e08073066e0cc418681d7012a0abc17a406d826601b41d4864509e206ac47588dd0ace0b2429d8540826701b41d486070c061914278805500ca00f407380e5179e09742b383970b8218b409f82f7006e318c099896d08d62a82036c0ed075214842fa851f0cfa191415881d709120d142d180d518561c3446180ef05ea31f41e080c1020201b2158c3a90a4217d428f867d0c8a12242d180d518560cbc46182f50562194a244c3a90c0613c43228bcf16f110e621f843d130d09f613e8ac1156e10e44d2446d930210fc4fa4009801243b2230c6ab15d910b67f7842c88bf14f4615436d9d823b147658eb31d920db470c445d9a9a38ac1248ea288ab35047668ec1041a30e4734444f9cd23b3470c838f1d8111065f189e681e7167c07943f19c363b7c1638eb487d739b4735833d1cc50d0e1a1803687cb0b1c75b43dd80aa350c70d82491d290f5e6ce8d9b067a36321d4c4f10ac50e7e02a90591bed0e3e01d84c5071d0d9e1b38d5e873331e426183e4871f082c22e4349894600b41a44381842e11521b3cd2d0566356a1a4c22312a90cf61dc83d70df22d72159c3df0772122214fc4fb00fe) (q (ReplayFast.packedGroup 6 0x3be41108d4508f23a6c10a82cd023a3bf20bec0391d8e16fc01c8ec7061a3b5401c85b91dfa3be4710839308123b8437284c30ca23f8c5a582e107c901ce03980391daa388420486e50ca205f41cd8ef882fb05f41658e6f1e6a367a039c0391d8e0c3401c80730b7e3be2039c0391daa351401a84a106de1b943288e2102fa0ee47374039872e0e6c01c839300e608541408286807300e4039828707820e4c15590e1013a136424782150a32083432385a500b2416c5938f7b00a50aae87083b71d8235047668ec3006a12841b786e30c9a11dc73490ff18560f2c0d48356850f01cc01c8215191a098a039c4df00e60a1c01c82ab11860e4c8708d05098e0bf2155c073050e00e41c983b721c2341461584f8850f0a1c10a8582850f01cc0698039013a3b040bb853106de1bb43378f6d05563502039c03907260a1c10a807321c2144428a83988a2313641c983b70cf2085428885158a0a1462288c4f920b6121c02883c285030f0414042ab9d2617ac1554505860e0c0c4b344f99d8238647618e69092f155420444379c32125c6cb42b386820164288905b18562e4413fc643056501ce1c990e1121d00e601c8341013a09fc0398456882314142db42d38682009c169427f807210441858215050e163c13f4281a1c209fe28c827f12360a044824421842a0a621e0c0c708ad0a1e10a8263886e157a0c1ca0b141a0f5446f414d804e40fc259403980720e4c10a814d21c212ca0a6c039042a0532099c5d30b3501ce0c18c3c80730e5c04e830d068a060c20888c3078201cc0388215026616e41a2818311860f0417b80650071060e28285090ab104ce0958c3d02b500e61a28c3d02b600e46318aa112da2ae44cf863b04c500e6217844d0266108450c4031806200e401a8d10813b0a1c04e9025042a0e6c2e4818289c316e418585e51fee121c5a644379f7a1a3448d4287842a0e6c14c8183830602741cb82871df2351476a8eeb006a01ec250836f0dda19bc27083bf9c420b2c1df8d9e850f02740c182f7191a0a1a216c4371ada0b346d44287813a060c17b8393050e0854003830701790a1e1e382870789060e04e839703063be46a28ed51dd63b1c250803506de01ec376866f085a1386069902508ae027c060840f21a60c3a216c5b9077e057a1dccf3505c20a7e6cf82c51d6d060e1cb839303060a7c1dc8393013a115c0609025131608542f680bd085a300c87f855d158e2a645658779157110b61948c1b047230fa14fc183013a0e5c1c9829f08ae030481285e8853f060c04e8457018240941c98397042a300c2dc90ff21a60a7c571812a853f10ac1f584090dc61934377829f0b21060e1cb83930306104421643b99db635247778ee5040e3c220c1c393072e08542088ecd1c3235047628ec303063b042518c7907721b8c32684771cd23cd408e83c2882313641cb82150b7219e42084227844e086472744df842a275a04ec21513ae02720b8c02702e10b660be84a31741053602a8c1a813b0e6c16c82f7013a08541cb839305fa137c2c18ef91a8a3b54770814d006a0dbc3728651220e088471044df878e0f1487081b7098d10d621a8d9e85b3027410a8065072e0e4c21685b909be08540328111077e19e44c581030a820b644ad80bd0a3a18f431d8ac689bf057c208898b0a82256c05e8c1d01f2057455e44118a8a0e9650c83ef003902761cb809c81df0b3477e409d8a2a027417b86030d0a134434482fc813b145404e83a50726230c1ed80710cf204ac00d810103ae0cac07780c508222f4c0c1441183ae16bc18682f5184615b20d5c1ab1c4d0e9604e870d0a2a31f41c983a50306138419743a5813a0e4c4c58515042a01942dc83a50a81027604e8603077e057c10a8545074b181c631409d842a0e4c1df809d074a2bd44d543a585ee1a140af83c50b0502761df839309b213e47608ec71d9a35047628ec303060274298817706de01ec26183b90dc61b9432686ef0ca20f7c1d284df1cd210441ea8c5707da0f142a88ace89f30efc26c821500ca16f42dc830d02f6148c23f8fef1432151427c409d9d8238646a08ec50a6201ec20486ed0cde183404e45e9a1a6060a2eec6890619172e06a86728b930154510438f871e38da2d9c6470b4613a214cc0550531169628c82f9060e0c0c4b18d9112cd16764dd830712a5164e6cf82d11df916466cd8d9d07be360a0d5c1ab1b4907ce45d897307aa25c20bdc3450b4605ea00ec1f3003916062c080908a6b18fc29a40cd868a03322c7cd8921c1161e81486ad1b590b6676a8efd07f63bd2108c2d904210e667678d411d823b1c7668ec3094e15341cc4531807614c22c1c0bd12b60c242f64581a1c23db216cc2d9145a0c044a8455f92322abc1e98ac68abb153461d8e288aab3e3423b429991e626ec14c8a588aa33b046cb83fd1d910bf617e89d88a8b2adc48983d5157115065e484f88a67054c2b6452588fe1492003cc11195a304435b80068063350c0188d988a6300d468d451993fa236c1ea89fa84ff09fc14c8a84879f269c4ce83cf1349145610a852889f711ec383426fa202016487f80c504dd13660078ff885bf2f6426c82de89f32a8455b8ab30a6625b2277cda51c4e0b1475d44eb80aa2fa214fc2cb05a2060c2dc829e89d30c2c4d944e19c32365c18b8497858a) (ReplayFast.packedGroup 6 0x8de02a8236851b0154244427f868209fa0a9c15305190816245820484cf141c13343a7800a004c3fd431d83ae0c720dcc6470371032e1c380ca838323fc0e088fd07a6297a137cf590cc1036e06e80db193d03467608d411d26337c768826f1d8d00fe01f80d084cf099c47a439f8bae3daa0d2c1a502290e66010800884a7098c12943898826245a1b8c2d119750dbe1ca866080b73d646d6805a819f0f245ec80ce86cf360c1688df686cb339c06c8d4686c73bfc6d183ff1e0d0d666768ce707ee3392147cefd1dee0fdc77a40cb81960f2a134c66105c205220c9c28f1cbe2e74665414f95fa064c134814e8293052400e43458452087466243439dee357406b8d0086470d1418642fb9dae3b7c1fb8ed885f3273c1fc8c5e85df0b8457e40cf878e0f140678b64820b3b5477c8ce3020a39ba175caf90ec90b965668e211df2088c67142b99c4a289476c42b39c4a3c0c1118ce685270b8c1728293036600da02dcbd903f62a9402d83cc84df12ac13740cb81961b1a00cc01909561d4a157cb95071104b6006812c852700dc191808284e717442c2426f80f2045a0fac01716d106964c0844313fd042608482b8830b14247d9416d830a111a00ac1fd00a6174c0f882a903fa07ec1928053002a005c0b6417b93f635ec4fa4159802a05ca083c4351d8d03ae72088d8819b02240fa406d8202041a02ec0270ac9013e278804f0c8a009c2b3404f89e201b417786450b4617042bf829b036e3dcc0d384e90026001402e817b096a16a424c804f0d2d017632285a30b8215fc1a283650026158429b853b04a2020c004820f00e611cc2ec8179089603ac02e833a80db13c42a5806d05fa113a036c06d09e2004c0028341019a094432a85a10ad90336278806d0c8a3ec40ec81a91ee6069419a8645002600145e78567055e170429d8fdb02b216ea036c4f1001201b417e8ecd1d82337c0828e6880db13c4322800900261584128853b1f620764036826f019901b627880090a9609cc03642878be2066a128c013000a14dc29c85f281030204128417780aa26ea036cec11cd23b3470c8177098a01b210cc219186d09ce3248fb103523dcc2a580551d82337c734802f04e60d9c6148ecc84e7078476784a706b6004c00284ed072215947638ec30b523f2c265856b0dc6193439683df09ee3b140488e928117022c1d9405d80ba0a1c1398292850f10cc471845b13d509ce1e888e884df27cc46d89fb130238144ff424d9206295a11dc9bf141e27a450588df08b62802118c9b9139a2712112c9e901f2282a10cccf90e79084e07e80aa84230bbc17e420d99f60b44654419d8432089466140e380a6038a0b4c3cb019e41520b2ce2119c6087c7634129842604a40858ba681a3151c068827282b7133c59141259c4a087c673411f99d632ec12a8c9a8237182c5ec411386c63fd2082c4c50d8503ae08989ec81cf063482a40cd819a0c1c17c894e819b250417d89b4813b031447a4083820a0aea03ec09d0ad101de5dd89fc80eb12342924071823625c202bc125024224f2027c5f90bde033201fcba9079100f61438ecc80430e6c0104039873e39d2010c0210462013c0138ba3049900861188021191a00e40738071068200fc02785b301ca00f42dc8341168600dc1da801c804308c4010804f004b004c2598027174500861cb82310072024c0108025007e2a245f08be5057e1d0201fc0e501ce00fa012c021046200e4073804f007a08340128093066602c403a808705de0fbc0b4844d08c100960278021041a08c403887e900720294049833301ca039c01e815b004a041417e8436804300e411880e501ce0c341a2803f061a168c1a28231007203940738071009e00f42dc802102b6015c041808501fa0b8c11d4021892a00842d38a1880eb02c42bc827480b327a40c1819d1415013e01c803d00b201d407380770c8e0d5c0274077807200f402c807501ca039c009910100fa015425980270a7e19ac7b5804900ee0e5c0b2811f1fee084423d84d701d60bac3d5854f14d1059601c803d00b201d40729101002612cc0138f6b0cd6171203ec039007a016403a80e501ce004c8808065072e0e4c0b2826f21fe3fdc870807d090e169c15942eb8ada198a159c2fd0aa21502137c165007200f402c807501ca039c88081e702b6047c0128083010a03f4175823a82cb00e401e805900ea039407391010b7a0594027c26f0742013a0b2c1e702b60b9c07e8037004a0594197424d8026172201fc18b007d01f607280e7068e01f41264105820a0dc2155c0130a510a1e2a68ece846311ac01c413386b208c420283a681d709341a385b1004e03ac5d1819b1fee142c23d8133047d0a066cc83f51b4109361378a94821304240828343056d085621683c283df10441d9417d83de3a4a04ec30706062542039c317187d00e61cb821500e6027481285c900710276210803980e600e404e8d451daa00d40be80d3204a115c1e080c101223a6c5e58efb094e093420b417d807205f41df8ec682fb00e4039839b1daa05f477d84a71a8a00d41b786ed0d421364710888116963cd4270417d8072085403983931dc23b54710809d0a02123c1d883b3076e438415984971cdd01ce26f839b02fa01cc06980391c423be41108ed51a8a0a040da8efa850300e476a8e21095e)))) (q (q (ReplayFast.packedGroup 6 0x3940a983171d6e0b142058d9e82a7153406080c50186039c00989fc8207027424281a9052500e606080c5005608e402a83170071039e5e186608073102c27740338c9a00b401580c501220154069822300d6199c376873d007200cc7788b6d07163b9a019c223006500e62048edd00671534237402b80aa039406380c50352034c16d828b00661354015829317b212141a7804d007200b4111834900d6153432f864d16da3ecc7784039818a00ac5ec834f03520a4c24282db0066135402a80c70182034c7148e090a9a0cf41d88e1e8057039414582db0066135402a801301a6198401c81e1098a012c0738e291c1225642a6849d122a13dc12187fd074e0e0439a80450e5a177c0158d6d08c6040c70b85771c45039e02584c501a600b4251806b0cce1cf42714033804a039414582db00aa031c06280c1035206c406980e70072012c019838d069e054c215802d041201ac32f864d07be3a641258ef08073015401c4033804a03941458243018a06a40d880e7018e030406981530722015453a842b0066082460b4153804a06144a6813a8067256454e84af1c5100960128032820b0654463838e80672e040198b49020a2fec63f82c517c104165c0803305a22d22019cb8115f6054c154810517ea2bec0198b1c820b0e5408282c102a60aa40128b810416091a160c09305b10416012810516920d1c1608c7f17f60b3c2df8be485832f845a485bf05822f92082c41d15f6054c1a381051702091e5128246820b10cc57d83db0c46186c314834102090d1e5fa8025855207c41a3834100490e7e25090d486a712d42d4819a81bb352c06c8efa81af035c06e8d60842f085c614426f809a09ba190cdeb045232ba126cc1b00260932149c421173101ee254807a837706ec149416d839a0d4a02ccafb00b101d603a816c823b004c08e431d8402121c0f3847b073e07ea0f4c1e70639071e2998c3e837307a40dc414f9602053a0e2c0471ec5065e1908196832b070c0e281c7117104765ee83cd0a5204741f28b8d010a065401084b121ca0f045d18fd30b750f0623d85d304ca1a24100423d9dfa38841668ec6823b14a4281823d07ca0df408e907f0652140c25983c087cb14a41f2832b20fd0f9629483e506562e321f2c1d71fa10ab625885bf09e230942a184ff0d120ab41a082fd08450ab661284ff0962150c09d429f896e2c520d9c29f1c41051e21b8d811b52086c10e82ac80f701ec440814709ea09541f2843b036510de0bb8da8855b32d41cd8df081ff128c2a680ff055905660ac8594883b008420e4433855207c41cd83950b7e013a211c2a903e20d1c1a0802517c90f8e02a83e31a8e09547824421818a0f1a199c04515850a4e044829285b32bec19941098816085205dc0bb021100ce019820b05b10ba62bc80cc80a7187430a805305d110661ea89a482b713fc2ab41598af605640ad4315896a0c5435e85ac8433128c1118218882f19b47c74025804a234a209c6430c8224aa208c18d0af50ffe009839500010fd61cc84dc876b2ed47ff85cd0c110bee17d82df076905f67678d4102fa3b021f7c4d10c110f96019911f06c10a4e66a826700810426149810883eb11fc23d81f51699096604c825887a70c6c19a429586120a521a9c29706120d4a1e6c02101d90f1e01080f087870ad415b801b0c4d0f0650f801c877f141427343b3860e28ca0a2c145081d0e967608e191d963b442008d788747076c1b2c02120c50d860198f4686873aec66e82231c2d0c8e65e817285d30ba40fe42af9a36326c1118d4880ef01dc4dd40e9818603a2139cfd30a8e193a137c06b1fd62d4211dc3610d49089e30f83a1207d072e02a8226836712a45368880811f0f3404781cb03650536009814c844f162c534420f811e0ec20e5c423076506b6256897c815302a4714849d1c4d05fe1a0904f1f3a0c9203ac17f00e905b60bf816d039624320b8c6c1069505b60bf807512d1046e62a8e26822732941b88cec820b009c4878347008101d60e985da80b302bc021816c800316fc2dc802100b20c8c1ce85af00ea0c3408983230c7e04ac08d85f50ada061c0c081ad004e0efc00081050746146208dc6610656046a089c11313ea05c41f78273003a009c3444171943205c409941138c7e0d9203ac30b0b5e016419182f704de0cb419486070ada009c574896d137e237c4c189e113b602645b8405980420c8c17b839d0b7a0abc11d81130a1e089c10780550256061c0c78b4f030200041a183a300ea01647f882fb05bf10041fa8f00822708ec09685bd0b5e0e7433082df0226046c53b8f9f175108ee157839d0b7a0f04107805505ee0e94631823b00b20e1c1d143a5885e0e9411243c186460d963308ff505be046c0318bd90a8e0c7c2e542af873a0abc09581d90646060400083650a510abe1ce826f055e14a483e853b004e318c46f8a0b14020f440af42af86460d54294907d0a760aba137c39d061609ba157c697055d0c8e1a08322877f2d1422882de87472e942b340958b8e0252065c00b002e032a1c7c419127505960b2819d833a0e8a113c3bf11c908861108227071d088677c8e2104423b1a1dfc8e9116a152446f43b98736013a1dbc2b3176e086c11480d71a4901c617f807115450d965d2907c86870d0c06dc0db06c90ed677f83fb1e0d) (q (ReplayFast.packedGroup 6 0xf8430480b5010502b602580bb015a029c03a832b0056181c2fb80e510061a22072cb7b0a32103a025c0bb015a029c03a80550236008403a823703d20b5c02a832b192a007405a82d106ce361c68d8e09197607842628e2300f2012c11d90ca8177029c03a8055016a0302056c07500aa029c196802b065606240c880ad016b00741708214815b024c02a80c1015a0f8430485610b8617441d0826d003a085421682a1017602d407288d913be27bc4f582a5139503960728a13142a279462689d281cb01541a686d50d9603944f188d707aa4102072c19906262742056c055003a085417180fd015a0002053c07500aa0cb41868214810718740a181bb04e101d6195802b000a0cb403a892b11a6009c2098083099217d4097824b0b2a07dc26b8322810701d4015832d1256009c469832b000a020c495841300b9020e097815880eb0074195802b065a0a846c38717014e28642168215022a168c17182e100ea29041a586d50d96020c1eb80c0814f0cb4522832d00560cac1508d870e2e029c0e880e50daa1b2c05240e58696433c18189c4814f23c447e88ef11f636ac86740a5865628f41508d8706261c5c532408395a226da03fc2f90502273a015c3cd041e0cb40a6808302a200ac05386fe8057051404180f1014a03a40c5807f1dd60ebc5e5844900563194528407f810605140538013026a177c0d8820f065603a4072818b1d36078c6718ed5018a06dc03f80f5021a06ca07acd9f005e0d6c07a8ef5021e0ff4710823305961b8c763864b05de012c737415182a2062c6cf415182a23bf2107c145018a0cac884414583ae0f1a09ac491090604d42938145102103c60eb83648107075c1b281d7079a008412680f100aa00ac0eb83cd00260cac301860704f2102c850801d18c6020c0638bc883d3015422e40c98a02032462c85010a762534107829f03d2004c0008027042a063c1be420f8026001429c861f0a0214ec1d6820f08521c242ad8685053e0002105c0130a42082c29d855b129a0034806800104a1082e2908013000a14042cf824a83d312d469d40258bde00920efc37f05f9073601081d70641045615a9163056d0386278907c81230e441ca80910771032e26d80c0807f27d455b803f055209ac5288315039a18ec08a86dd0e4e032c0ef80e109262a2a070d0e1070e03820efc2a9062a032c528803f022a1b7439381df0e562aea065c2a90196077c14140cb807e0c540108a51055209ac06380cb12de265a065c115039a18ec0f480cb01c1045631d816d06a225ea070d0e106f20f2406280210db21b74389872708d2045419f8ab303ae34a407083ab20d6029c105857315210a0e0098297139907a6009852f0a8e077c5f3828283bf004c5e440a183da1bda01fc03f05520c5431d81df12f226bc5698139014225e20efc03f0552267c4b68103156500fe01f82a900260a5c55b82b112d900fe0eb863f04d6008400980ed014a2a045e480c50a8e4384065838503be07a438b803e864303b4009852903290c560098ab8839b07540e68978852f01545348297137d0ba657682d980ae267a154c2a915010b060c6824085532a840108fb4853b015410a42199d863b3c7638cdf1d9a38642a68218828f0d8c14e8da107ee051a066c0cd19a90a761b183f9080a3c0207fc0ff19cd0a661879027081d009601283528517009456d413f804a04fa143c02505d1033601280cc84ff009420840bb804a02ea139c02504e509d601285a6825f00940974213804a084a036c02500d9095e012828681c7009407140f7804a03da041c025010507be01281ee849700942b64247804a09d204dc025013507a601281e8848300943394239804a0c920c6c0250319066e012819a81fb009407e422d804a1302105c025070501260128048808300940204037804a00da0efc0250b9d073e012865c83870b340a341b997b22d946824195805603c20c2c1cf038626920bbc29d000105a60128558827714f41ab81b91bc103a607484f1053203a409d85bf191904ee00989d681d303a40b4802102ee061409d812b08a606544d2899f05fe0484190419588a60464190811505fe1a9a09dc013027625cc14b8fb512cd06160108977027505a601384eb20fa0a62074c025027604d402a802701d2004c32085610a3e148447984eb1376167c28d832d04fe00840578291076d03a60138299004a18fc09d80551746008452c89bb052e290419681db1f3a300c07482270ce5054e00988f28277172400980551049015e0b7811900ae25b2081c1390c7a028207fc42f19da0d642028ca50c7e039e30485d10769030e012831481830084330409d804a111a048c53b21c205a2035c0ff210a2202019c4cd0d0900ae019802b018a099c0608241004a04ea019c02b00aa039404980331c4238a4713854d0182031406180e7045a0154063801304ae1abc4e98a47140d00ce02a803903be030406280e5018600ac073809d09e6024411c822d1a2a031c00980d300662bbc6758ce919c633842a6835f062e040c66e8ccd13a6281c2628b07210e0eec39a873b0e721aec396870b0e7e15d42b883d90a2e18d430840398952128c78440338056015401c81530066012c0818e7480670154015803902a63bec01680c1018a039406180e701a601ac019865e82a70314060823900aa) (ReplayFast.packedGroup 6 0x8400b8647002a3e847d88009035216d40298214802b191c1aa8033002a0c9c2dc8017009100ce0798319058100561aa80170c8e053c00a85b9003900562dc83550c8e005c00a8181031a0804010827f029e0d0c11c818b055e3d640df82c70ade38741ae809b1c4e127c25e825b000e00847a78e09046a1a5c36f4015829e079c19a801500660126095801c806716ac01985970091014e0d1837d0482335418e40178c8e008400b8075018202240048f59004e0d5402d858703fa08e402984850362023a02dc05b0652023481481fd032e08e2046c50d011a0c7c1604089804e01d432385a303ca0c2c6c880d500663e841e94075804e16fc00b86471f6206a412f4017811216fc323807503b60084044830b018205fc0488017088a0b4c2dc814880eb191c03a80890616029c01080550b7e070456640a789e208146c581fd018100d601a802f0076325a052c0a500960832052ccbf0cb2328a048c241044e07ea03ac089004e04f4044830b00e9022601080550c8e2b840138d330382067203ac4fb004e09e42df80c103fa058403a817681070364254836112fa1a7c001841680fb0ffc048401f927a02944d3807d003e266a03ec07d119202940ed808306ca0f3a041c0a5134e2694041830b133204dc17b8639093604844cf407d81060bdc4d280a5134e18e41ea846700fa266a041c0a7014a269c04480a70106269405289a7127a061452587250a5a1c8c33f898100ce049c0cf83b2814f266c49e80a5134e007e4cf89a102720c140748121003d029605280a7133a14ec07040a7814e260400988c900ce24f2053c0a5014e004c46489a507a2074c0748f890ce21acc4c080ad13321ecc07481a703520a6c1bf81f104c2265481581f908be04ea056c0e9004224f41808cde814f02944d2801311920c2c49e89991302019c05380131192074c074853d0a7626544ce846507a241cc7c440a789e241f4052c0a5133a052c052899d133626943e480e909e2120401282ff1c81009632a851f0a42121c0128534814b004c46489a507a2266c07489cc81131064041cc8d119101f617b830b127a26644c08067168d01d608e903e80d30404627405d885204c43da85d480b3035c06e404b8596070a020c055023d00ae7c18156803717c42fd804b01aa006c025802b0bc616642bf81eb0bae16e401088dd0c4a0bcc2da82c8806305e410c402b803600ac88180ec805703a400d802b0256034c2bf83750c0a180c2f0804100b204c403f8ba905b200c46d38d8d1a223664253874280b315fc0868fee808315fc1ba86050e9e446c2bf83750c0a1d3c00d802b025601fc174401b8096016402e86030afe0aec00d80410bf617c40348c3f0b3901a611f850701a901763028603000e01642bf82bb0036364c1f38041009617c402e823f0a0e066a02ec32f061602fc4c689530522093a02cc05906520efa02cc329062e180c0208007054216342dc80bf020a03a44c68953148204640b882d48097443c194831706563d2c30185f105fa16e40bc819b01be009c6cb40498b32175a020c007015d00de5128e2880331bfc0078b40800f00dc00c802b065a0cac02485b90082158c0108009000a16642cb825707e6175c003880305b608c2024c5b5003101062fd805d125500de3018018806717ec2f88040803301d4025841b00ea0064015800080330064196807d01d201d401b832b0066012c024801900d1012601b81b7009600ac02c4037809600ac5a7803700ea012c015841b000100de00c832d00fa0cb401580370092006403a804b00d3008420d80d0809324ac81588d2806f0cac03a804b025a05ca00cc07500960cb404180190656062c0c381810bfe17d4125806d009200dc0348173178a0bb414340698bd63dac071821080930cac00c804b00ea17fc036818b01060cb40db803303be17aa019c08902e5006603a808300aa012c0158005065a1784195818b030e063c0348049014a008489d80a70bd607a41ee83a90a6200cc2b58019061e100406d812501d5029e01084fd0c4a015439b892519663f4c09480070479029602a90b905fa02ca034c04b0302061c0c5861f0c2e1894041832d036e099c03485eb05e60bf2041c04b065a020c31286170c3e0cac0c58187031e060405281b700d2099c0db8625061a0bd408083bd1b0e15ac0f480550bc244ec1ee82fb0a620062034c06901c502960258187009201d4025802b22760002041c32d061a02d403ac04b065a062c03a8187031e0f840528c3f061a1a2431f80cd05ce020a052c04b031e0f8403a802b065a029449584130b7e1582052c02100560cb405389bf14ce291447b90cf0daa1b2c052809700ce255a053c04b031e0f84195802b014e23f431f8c8900da17446ff843111f5029e0258021031e03fc195818b07c218fc073806d016e036414740758c7e01d4196807d065a00ac025818b0656063c741807507c201b430480a70302061c0b783e11d0602b40db82f101760e541f740bb81d200841fa8e19074a09fc08540ad80923dac89d88d302fa3b4476584011d81029e0c781870d5a06ec66a8049001a441403e913b01d20db203ac04b03160cb41df8338809701d402a82150b7e18fc053807500aa0cac01580bb009602b483f83e9016a151c003815e816b17d434440ad815a012c053807500aa))) (q (q (ReplayFast.packedGroup 6 0x191c074808700fa014201fc9f50022019c489803f1542015e6018014807f27d4008806712262adc0098ab9007e019402b86db0e92022c065828501122f22045c9f50022019c48980131572015c36a86b3007e2adc03280e903e20984554808991ba23ac1458ab30206007a03ec01308b214ec7bb807d0acd021e2f0891313ea03a4010801100ce14a402dc08719d5014e16c812b194900765898ce88003002c0008019802609dc0098529000e008400c80ed01d2233c10a4019879a0aac00c801304f2016c04480e91556233c586801c8033016c09582ab0c0e17d408e830d065e17740d0812307da0084044830d00b603a417b801900262f5413e813300a60892044c6030026030a00cc5bf079a0aac04583290c0e180c0448021023a004c7d690a1209623ac655911b0266006412d81cb0429022e155808f0d020aaa044c40b0799021e5f38a5081031b7c114821d199100be017803b19750176017821680af18ec0b6405384d20022023c2f704210066099803e802300644ba801112e6254c289852901d243144a44031832a03b200cc00700322594194896712e2007c4a984bb12d900660038971003e07240aa801112e618e4074896d087e015c3d1837b0d0e07cc05e86d70042031c8678fa712cd004600c8011065a007c00988bb12a6026405780e91a3607b44a4401192e225d400c803103b20c9c4a989650022006402382a300a5011e00988bb03a618d4234871f0d9602542878019062208bc2068960806325d400f895309261c843588013117603a404c867512d6252412c850f090100960058000803325c44b380e912da006480b8974803325b44b8896701d2001c800801e802310f44b6400d80f20e54011838b072e00948278031008e34144c58d290c4a185c34284b90dfe0064006801103de0fcc229805c808f004c05e8bc90242005c18385ec8063008c4ae8013008e04ac6978cfd16160224694847b06fe0314101822b0bd900961c5839500f200140188263004a011c8118d2f09ca1a14268847d07960f1458f808d0115009603c80310a8a07cc0908025002d00c61ca800b0ac5009603c81f3060e1462005c0e900a200c406980250016001425b84fb0a86056c0b4400b896e04f429c853b0a7a0e5c806800b03fe0dbc34a40258062034c00284b7010209dc32285b50cae009425f408181d2106c10a4031810212dc294854317ba001c01888f3015e12dc074841b201a244c00781c70c2a181c30180f7028d02060098087123a12dc14f852b09fa0e542a580810026236c0748051018241f40678455123207541a886dd0e4e2c0c48940878026236c2a584b701d2001c040801f015e07b413d80870c0e387c7128175038a388c212838881230cc4047c007065d016e009805a80db191c6c880d5063601b2046c6690346059a01ac0350ebe33040148d1e811304ac0eb813e80bf15f402f40878a0214ac1058526810703a466f408182a6296203cc0e900a3014404085b51dfa020c2c48eb70b7e01e2041c0831fe20142040c0810107020c6cf408180a238840448e2100420b940438043008e35140768ed5036a0202044cec7059a2d6477e4087a20a0142042c0210739020e0418eb7058a3882041c051021a2d040af405180a238842c9802119c6388401680511dfa020c77c82e5010a0b1c16e8eb7020204b42228298810b020c77c80511dfa3bd40108ce30d3e1bac04280fb1da9021602880450171020e02880b91dea014477e83951daa0fec0108463010616fc0b240839daa38846bc8299001a33f2028c0831b3e408c2dc85b500a1020e08884350b723b1a028ced51d8e08840838e21144a0afc1668eb71dfa04042bf844500a2103a040c0011df501e61618ec680ef0bac38e40759c5201c61638ebc808b040489d403180460e5c0764023872e00c456a803106660e2c0188023072a002403a80450dfe2b64850807102f601e2038c045000e0f8405582450102094a018d0a10046011437f8395071601c400380090026011407480b10d3602144c580310bda03bc710407180460e5400480450dfe428400980d3071603a403b80a91c523c247738ceb005a09ba011c0711a06008c47580451efa020c00385d120620972038c083008a1bfc03885d121423222038c0890106011437f802305ee0e541c5836b11ba23ac0438f63201a11ec04680c10526076c03882b3068a0af4153408d8026069404685ed0829023611681db0881021e21484270c3e021c68281bc8113020c011839502c603a446e81cd05160934172817b1ded020e85080450dfe008c1ca838b11ba0234003808302560c34226827d011102367a2838b00460da4009808d0bda03a403b8efa811b11ec02286ff00460e54060829303ea075c095814881130da4009841504d217b2041c1db000e091a011c023008a020c1aa809c81070e5485085631e8a011401180830dfe0224003818b011a03040fa8148811b05ec28c84148113011401181dd0425020e0c8821306aa0772011c395035e069c0db8f45214211ec23f8563168a09d40608083032233fc0114083a14202bc003817b01d201dc78240799bba3c841678f3a80eb1a546da851880d70954041405b800e14a2029c357002a2512024c079095e092408b4033844601aa00bc0e91b2d005600a80210cc216fc0108128802b) (ReplayFast.packedGroup 6 0x26ea002c0e90042002c007801b0012001400680508017006c010800a801f008404c801b00160024713801300460052006c0990aa600aa003c007009e0034011800d010e003c00680190816015400180170676100c121400f801a0064205805500fe318c1d0805f1682003c04440198032015400681090116003200cc00d011616d402a8003000e0e640028513141d005e02a803e801b00342dc80170b623e8401385b500aa000c1cc80050a2627ec03c8a0f130e10e481d4017801a009c2dc8c3f0672186489f819b008e099403e400d801a015400180170031006e1cd801c802f005c287801b002e143c1468401163e0f8a00dc475080e0a3200bc50f083d003602a8021001a0e540054007802e001c02b40178136007c02a801700360a7400fc0010136007c23a401b8036027200ac0990006002c0288093000a00f42a68e271db60b3451282cb057e018a005c00100060144005802d002a32ec70d8e27005e153402e8df700663f0404a858d02922c7c7128401003100ce71380331c35005600a80370002000c028854d006900de000800300a200542a681ed000900ce00080030a9a3f2c372865108dd005600a85b9035500b61ce800b80760004011800b197633b40098036801700040118051005a005468d8e2701b2002a016c023005a346c6a682d11a2100b602880d90066389c005c00b005900ce0288003006606aa01bc3711949001600289fc806b001452c402d800a01da014c2d10051002e005802b8a9a000a014c02b005208540168021032500b600080031c563b7c0da808b1a9900ae2df821480530e5400282150002000c785839700a2064c2a689fc803b03a4205801d000601441c88395002600d465d8e1b1a363f2c376866f0eae38240288d1b1c36000c70e82070b02387a00ec2ad009d005601080010816004e0018013003a16341668015193602dc6a08045163e350c6a38401005635e4698820900d234aa00ac01d058e16340018029002a011475d802d012d0056014801d00260b1c1668039006e03041a182e1002a0c3201bc013003a000c440869d0e7e16340da83f1163e0ae4252807b006e3a5201cc00909b900de6338ed28053007416680290b7e020a014c0510026023a00ec013000612a4014801d19da00dc76f80510eb21bb433780a302de04aa01bcced072a3c2c016c03300a100762dc80050b6a00244fe800300a201ac00e4029800a000c6a685b5055e35244fe854d00a1004e00182550026107c2dc804d1a820afc69f40138006095400982cd1a81004e2c68003002643ac0208255016e2c7c1f1800302d60114039828900d2350c1e182df00c234aa009c00304aa16d420f82cd016e010c874400380060084675400380b638a40018ecf002639d401482bf008a3af2009c065006e01247148039005a014c78480131dce0164137401380b63d645ec8ff520520994036800500ca00dc0248e290072014c1c58edd00a20164009808500de057404040298092352c01b806500a600a4784404d80e60f9a001c049006e3c2402d85b91e1a000c61f8b1f1e0a013476e840100ea01cc034808d0785013602d85b91e1a38a40228070800716e478680491a9638a4016803700ca014c78483770d3e19b402c800303590126205805a8087102c61f807301220c2c1e1403787223b9c1ca8edd0b6a3c3426d804d00a238a410f8ecf0086352c0248ea103da00da021c05b008633f403a405b9c52016c6d382d10b723c32042c00513fa02141ea8a10809b3c240268edd0b6a3c342558a9d1c520b446d380750202111402c40378b6a3c34714803705a208246d3807500d239d2014c4c500520e7c76e406389aa015405080631ace2e146a740a19866369204fc2d1002d009e2da82570042001c04d85b9004e006c00486ab002e02766b682bf1b29026e003812a8133013c07486070032002c003860315d102562df85b9032500162788004811f0364018401f800e007a045c0e9011502360308e748117008c00f8191031616e46318018806f00dc76e40138026060a044c0131585021e0098ad4810b004c47040818026236203cc01311d101de009891a8063004c479401f815e004e00981d70101004e00f8031061a03a41e68077065e0cdc2e9863f21ca004c13981b90b7e0302009c3cd119e01e400983cf017a02841264081803e000403c8021010100c601081db003e000401883a3049a01e203bc07708da27ea03bc07701d2007c17b89fb01f2279a03bc0790042004c03b8fa6810323744758031045a093200fc3cd003e16d40748108803f02041cc808503b6007c4dd89fb13ce12ec00c4085873201e4010801320c617b2040c145073201e40098077818e17b201dc5b9001900ae01d85e7080200ac1b940639a2609546f74005800a158a030c2d700ed013e2948005801601842ad808501020e4c00280010716013c06480ce800b004c00280010a42190428f838b010214ec1c9804f00c611c40e74081871600047fa8393009d01f617e86250282134c023405b9b4e38a41658ece80af004408c801e80a70204684403f95fe35b2001c003013d00966b682231b4900660088021007e27d4074805715420c2466f8053004a004c00c805a804b2adc0088913052a00942a2848108b1015e010803f00ae2aec029c00701d2014a02bc9f500ae)) (q (ReplayFast.packedGroup 2 0xe5401080030b7200140008395004203a408981ab0446002a000c005000216e400085b50042000e004800a80030004045800e800300042df800e8003004c007800101d20084001802902260094006401381d20faa007c00f0042004c052821b0429004e0038a24801f012c04f85fc801b06d4688400b800e) (ReplayFast.packedGroup 0 0xe00c4010800b000603a4000400380ce0042000ccbb0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24424 : (runProg 6 (evenMask 217) (s24424,get4 s24424 0) p24424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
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
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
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
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h26 h38 h82 h84 h86 h88 h90 h94 h100 h102 h104 h108 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u100 Z2276 100) 108) 124)
  have u106 := (R u124 (R u108 (R u100 Z2282 100) 108) 124)
  have u112 := (R u124 (R u108 (R u100 Z2285 100) 108) 124)
  have u76 := (R u124 (R u108 (R u100 Z2288 100) 108) 124)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24424 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4252 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z967 u84 84),(R (R Z5285 u84 84) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2153,Z6404,Z2153,Z2153⟩,⟨Z3220,(R (R Z7181 u82 82) u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u65 Z221 65),(R Z4621 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1189,(R (R (R Z5474 u38 38) u102 102) u106 106),Z1189,Z1189⟩,⟨(R u113 Z2528 113),Z6672,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3436,Z7359,Z3436,Z3436⟩⟩,⟨⟨(R u65 Z440 65),(R Z4798 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1402,(R Z6002 u104 104),Z1402,Z1402⟩,⟨(R u113 Z2732 113),(R Z6865 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3670,(R Z7556 u88 88),Z3670,Z3670⟩⟩,⟨⟨(R u94 Z703 94),(R (R (R Z5064 u38 38) u84 84) u102 102),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1788 u36 36),(R (R Z6178 u82 82) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2952 113),(R Z7052 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4298 u86 86) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z985,(R (R (R Z5318 u38 38) u86 86) u102 102),Z985,Z985⟩,⟨Z2326,Z6456,Z2326,Z2326⟩,⟨(R u127 Z3255 127),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4684 u107 107),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1235,(R (R (R Z5718 u38 38) u102 102) u106 106),Z1235,Z1235⟩,⟨(R u49 Z2544 49),Z6729,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3496,(R Z7409 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u26 Z475 26),(R Z4877 u107 107),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u94 Z1483 94),Z6050,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2790,(R (R Z6910 u82 82) u104 104),Z2790,Z2790⟩,⟨Z3759,(R Z7669 u104 104),Z3759,Z3759⟩⟩,⟨⟨(R u15 Z736 15),(R (R (R Z5159 u38 38) u102 102) u107 107),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1885,(R Z6218 u82 82),Z1885,Z1885⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7089 u88 88),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,(R (R Z4056 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4456 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1075,(R (R (R Z5364 u38 38) u86 86) u102 102),Z1075,Z1075⟩,⟨Z2364,Z6560,Z2364,Z2364⟩,⟨(R u127 Z3292 127),(R Z7253 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4748 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1291 26),(R (R (R Z5807 u38 38) u102 102) u112 112),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u49 Z2596 49),(R Z6754 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3564,(R Z7502 u88 88),Z3564,Z3564⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4921 u76 76) u84 84) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6106,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z2847 127),(R Z6947 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3816⟩,⟨⟨Z758,(R (R (R Z5202 u84 84) u86 86) u107 107),Z758,Z758⟩,⟨Z2001,Z6288,Z2001,Z2001⟩,⟨(R u124 Z3119 124),Z7115,(R u124 Z3119 124),(R u124 Z3119 124)⟩,(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4534,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1154,(R Z5394 u86 86),Z1154,Z1154⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6616,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3352,(R Z7292 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z377,(R (R Z4778 u84 84) u107 107),Z377,Z377⟩,⟨Z1369,Z5942,Z1369,Z1369⟩,⟨(R Z2670 u36 36),(R Z6798 u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3620,(R (R Z7532 u88 88) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6142 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2907 u88 88),(R Z7020 u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3880⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5251 u84 84) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2095,(R Z6350 u88 88),Z2095,Z2095⟩,⟨Z3177,(R Z7156 u104 104),Z3177,Z3177⟩,(R Z4204 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4264 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z973,(R Z5291 u84 84),Z973,Z973⟩,⟨Z2203,Z6418,Z2203,Z2203⟩,⟨Z3224,(R (R Z7188 u82 82) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u65 Z232 65),(R Z4634 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1193,(R Z5489 u106 106),Z1193,Z1193⟩,⟨(R u113 Z2532 113),Z6702,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3455,(R Z7380 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z449 65),Z4810,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1411,Z6020,Z1411,Z1411⟩,⟨(R u113 Z2743 113),Z6881,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3691,(R Z7564 u88 88),Z3691,Z3691⟩⟩,⟨⟨(R u94 Z711 94),(R Z5073 u86 86),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1817 u107 107),(R Z6186 u82 82),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u113 Z2958 113),Z7066,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4018⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4310 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,(R Z5324 u86 86),Z989,Z989⟩,⟨Z2344,Z6480,Z2344,Z2344⟩,⟨(R u127 Z3259 127),(R (R Z7213 u82 82) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4706,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u26 Z1242 26),(R (R (R Z5789 u38 38) u102 102) u106 106),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u49 Z2548 49),Z6736,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3506,Z7432,Z3506,Z3506⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4883 u106 106) u107 107),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u94 Z1530 94),Z6064,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6916 u82 82),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3763,Z7677,Z3763,Z3763⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5164 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1896 u38 38),(R Z6226 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u124 (R u108 Z3100 108) 124),(R Z7094 u88 88),(R u124 (R u108 Z3100 108) 124),(R u124 (R u108 Z3100 108) 124)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨Z88,Z4470,Z88,Z88⟩,⟨Z1082,(R (R Z5369 u86 86) u112 112),Z1082,Z1082⟩,⟨Z2384,Z6568,Z2384,Z2384⟩,⟨(R u127 Z3299 127),(R (R Z7265 u82 82) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4759 u38 38) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1298 26),(R (R (R Z5813 u38 38) u102 102) u112 112),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u49 Z2608 49),(R Z6762 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3578,(R Z7506 u88 88),Z3578,Z3578⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R (R Z4928 u38 38) u76 76) u84 84) u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1606,(R Z6114 u88 88),Z1606,Z1606⟩,⟨Z2855,(R Z6956 u88 88),Z2855,Z2855⟩,Z3829⟩,⟨⟨(R u15 Z762 15),(R (R Z5207 u84 84) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2027 u104 104),(R Z6296 u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3138 63),Z7129,(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R (R Z4154 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4592 u38 38) u102 102),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1174,(R (R Z5400 u86 86) u106 106),Z1174,Z1174⟩,⟨(R Z2477 u44 44),Z6628,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3372,(R Z7308 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R Z400 u88 88),(R Z4783 u84 84),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1376,(R Z5962 u82 82),Z1376,Z1376⟩,⟨(R u124 Z2678 124),(R Z6803 u88 88),(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3637,(R Z7538 u88 88),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5008 u76 76) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6154,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2911 u88 88) u104 104),Z7036,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3886⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5261 u84 84) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2108,(R Z6362 u88 88),Z2108,Z2108⟩,⟨(R Z3200 u30 30),Z7162,(R Z3200 u30 30),(R Z3200 u30 30)⟩,(R (R (R Z4218 u38 38) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4278 u38 38) u86 86) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z977,(R (R (R Z5299 u84 84) u107 107) u112 112),Z977,Z977⟩,⟨Z2295,Z6434,Z2295,Z2295⟩,⟨(R u63 Z3247 63),(R Z7199 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4648,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1197,(R (R (R Z5618 u38 38) u102 102) u106 106),Z1197,Z1197⟩,⟨(R u113 Z2536 113),Z6710,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3462,(R Z7398 u88 88),Z3462,Z3462⟩⟩,⟨⟨Z459,(R (R Z4868 u38 38) u102 102),Z459,Z459⟩,⟨(R Z1469 u30 30),Z6030,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2762,(R Z6887 u88 88),Z2762,Z2762⟩,⟨Z3716,Z7604,Z3716,Z3716⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z5081 u86 86) u106 106),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z6198 u82 82),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u26 Z2983 26),Z7080,(R u26 Z2983 26),(R u26 Z2983 26)⟩,Z4032⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4352,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1026,(R (R Z5345 u86 86) u106 106),Z1026,Z1026⟩,⟨Z2349,Z6492,Z2349,Z2349⟩,⟨(R u127 Z3263 127),(R (R Z7220 u82 82) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4720 u112 112),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1274,(R (R Z5793 u38 38) u102 102),Z1274,Z1274⟩,⟨(R u113 Z2568 113),Z6745,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3528,Z7488,Z3528,Z3528⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4891 u107 107),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z6080,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u63 Z2814 63),(R Z6932 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3773,Z7758,Z3773,Z3773⟩⟩,⟨⟨(R u79 Z748 79),(R Z5175 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1920 u102 102),Z6242,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u124 (R u108 Z3109 108) 124),Z7104,(R u124 (R u108 Z3109 108) 124),(R u124 (R u108 Z3109 108) 124)⟩,(R (R Z4096 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4490 u107 107),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1089,(R (R (R (R Z5383 u38 38) u86 86) u102 102) u106 106),Z1089,Z1089⟩,⟨(R (R Z2398 u102 102) u112 112),Z6580,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3320,(R (R Z7276 u82 82) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4768 u84 84) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1308 26),(R Z5822 u106 106),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u113 Z2632 113),Z6767,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3595,(R Z7511 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4941 u76 76) u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1630 u30 30),Z6122,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2875,Z6969,Z2875,Z2875⟩,Z3847⟩,⟨⟨(R u15 Z766 15),(R Z5217 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2039,Z6312,Z2039,Z2039⟩,⟨(R u127 Z3153 127),Z7136,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4170⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R (R Z4605 u38 38) u102 102) u112 112),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1180 u88 88),(R (R Z5412 u86 86) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u49 Z2514 49),(R Z6642 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3392,(R Z7316 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4788 u86 86),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1390,(R Z5974 u88 88),Z1390,Z1390⟩,⟨(R u124 (R u100 Z2690 100) 124),(R Z6811 u104 104),(R u124 (R u100 Z2690 100) 124),(R u124 (R u100 Z2690 100) 124)⟩,⟨Z3644,(R Z7544 u88 88),Z3644,Z3644⟩⟩,⟨⟨Z680,(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112),Z680,Z680⟩,⟨(R Z1736 u36 36),Z6162,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2927 49),(R Z7043 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3978⟩,⟨⟨Z917,(R Z5267 u84 84),Z917,Z917⟩,⟨(R Z2134 u106 106),(R Z6380 u88 88),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u94 Z3210 94),Z7171,(R u94 Z3210 94),(R u94 Z3210 94)⟩,(R (R Z4228 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4288 u86 86) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z981,(R Z5311 u84 84),Z981,Z981⟩,⟨Z2312,Z6442,Z2312,Z2312⟩,⟨(R u127 Z3251 127),(R (R Z7203 u82 82) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z261,(R (R Z4660 u106 106) u112 112),Z261,Z261⟩,⟨Z1201,(R Z5640 u107 107),Z1201,Z1201⟩,⟨(R u113 Z2540 113),Z6716,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3488,(R Z7403 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u26 Z471 26),(R (R (R Z4872 u38 38) u102 102) u112 112),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u94 Z1479 94),Z6040,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2775,(R Z6902 u82 82),Z2775,Z2775⟩,⟨Z3742,Z7632,Z3742,Z3742⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5118 u38 38) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1860 100),(R (R Z6206 u82 82) u104 104),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u124 Z3002 124),(R Z7085 u88 88),(R u124 Z3002 124),(R u124 Z3002 124)⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4422,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1070 u86 86),(R Z5351 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2355,Z6546,Z2355,Z2355⟩,⟨(R u63 Z3272 63),(R Z7234 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4740 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1285 u90 90),(R (R (R Z5799 u38 38) u102 102) u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2575 113),(R Z6749 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3542,(R Z7497 u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4905 u76 76) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6098,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2837 127),Z6943,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3795,(R Z7822 u104 104),Z3795,Z3795⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5197 u84 84) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1978,Z6264,Z1978,Z1978⟩,⟨(R u124 (R u108 Z3113 108) 124),Z7110,(R u124 (R u108 Z3113 108) 124),(R u124 (R u108 Z3113 108) 124)⟩,(R (R Z4108 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4502,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z5387 u38 38) u86 86) u102 102),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6596,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3326,(R Z7288 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z366,(R Z4773 u84 84),Z366,Z366⟩,⟨Z1343,(R (R Z5849 u106 106) u112 112),Z1343,Z1343⟩,⟨(R u113 Z2636 113),(R Z6779 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3616,(R Z7527 u88 88),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z633 15),(R (R (R Z4946 u76 76) u86 86) u107 107),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1659,Z6134,Z1659,Z1659⟩,⟨Z2884,Z7006,Z2884,Z2884⟩,Z3866⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5238 u38 38) u84 84) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6340,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z3164 127),Z7151,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4190 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4610 u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1185,(R (R Z5455 u38 38) u102 102),Z1185,Z1185⟩,⟨(R u49 Z2524 49),Z6660,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3420,Z7330,Z3420,Z3420⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4793 u86 86) u107 107),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1396 26),Z5990,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u49 Z2713 49),Z6826,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3663,(R (R Z7549 u88 88) u104 104),Z3663,Z3663⟩⟩,⟨⟨(R Z694 u30 30),(R (R (R Z5038 u76 76) u106 106) u112 112),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1765,(R Z6170 u82 82),Z1765,Z1765⟩,⟨(R u113 Z2940 113),(R Z7047 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z3988 u86 86)⟩,⟨⟨Z961,(R (R (R Z5280 u38 38) u84 84) u102 102),Z961,Z961⟩,⟨Z2143,(R Z6396 u88 88),Z2143,Z2143⟩,⟨Z3214,(R Z7175 u82 82),Z3214,Z3214⟩,(R (R Z4240 u84 84) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4254 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z969,(R Z5287 u84 84),Z969,Z969⟩,⟨Z2154,Z6410,Z2154,Z2154⟩,⟨(R u94 Z3221 94),(R Z7185 u82 82),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4624 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1190,(R (R (R Z5477 u38 38) u102 102) u112 112),Z1190,Z1190⟩,⟨(R u113 Z2529 113),Z6692,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3437,Z7361,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z441 65),Z4802,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1405 26),Z6008,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u113 Z2733 113),(R Z6866 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3684,(R Z7561 u88 88),Z3684,Z3684⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z5066 u84 84) u106 106),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1789 u36 36),(R (R Z6180 u82 82) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2953 113),(R Z7054 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4300 u86 86) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,(R (R Z5320 u86 86) u106 106),Z986,Z986⟩,⟨Z2341,Z6460,Z2341,Z2341⟩,⟨(R u127 Z3256 127),(R (R Z7209 u82 82) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4692 u107 107),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u26 Z1236 26),(R (R (R Z5721 u38 38) u102 102) u112 112),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u49 Z2545 49),(R Z6731 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3498,(R Z7410 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u26 Z476 26),Z4878,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1492,Z6052,Z1492,Z1492⟩,⟨(R Z2800 u102 102),(R Z6913 u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3760,(R Z7670 u104 104),Z3760,Z3760⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5160 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1886,(R Z6220 u82 82),Z1886,Z1886⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7091 u88 88),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,(R (R Z4058 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4458,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,(R Z5365 u86 86),Z1077,Z1077⟩,⟨Z2367,Z6562,Z2367,Z2367⟩,⟨(R u127 Z3294 127),(R Z7254 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4751 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1292 26),(R (R Z5808 u38 38) u102 102),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u49 Z2597 49),(R (R Z6757 u82 82) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3569,(R Z7503 u88 88),Z3569,Z3569⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R Z4922 u76 76) u84 84),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6108,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2849 127),(R Z6949 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3817⟩,⟨⟨(R u15 Z759 15),(R (R Z5203 u84 84) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2002,Z6290,Z2002,Z2002⟩,⟨Z3124,Z7116,Z3124,Z3124⟩,(R Z4128 u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4538 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,(R (R (R Z5397 u86 86) u106 106) u107 107),Z1167,Z1167⟩,⟨Z2468,Z6620,Z2468,Z2468⟩,⟨Z3353,(R Z7293 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z378,(R Z4779 u84 84),Z378,Z378⟩,⟨Z1370,Z5954,Z1370,Z1370⟩,⟨(R (R Z2671 u36 36) u60 60),(R (R Z6799 u88 88) u104 104),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,⟨Z3632,(R Z7535 u88 88),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6144 u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2908 u88 88) u104 104),Z7026,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3881⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5254 u84 84) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2096,(R Z6352 u88 88),Z2096,Z2096⟩,⟨Z3183,(R Z7157 u104 104),Z3183,Z3183⟩,(R Z4206 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4266 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z974,(R (R (R Z5294 u84 84) u106 106) u112 112),Z974,Z974⟩,⟨Z2204,Z6420,Z2204,Z2204⟩,⟨(R u63 Z3232 63),(R Z7190 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4636 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1194,(R Z5493 u106 106),Z1194,Z1194⟩,⟨(R u113 Z2533 113),Z6704,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3456,Z7387,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4850 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u124 Z1427 124),Z6022,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u113 Z2744 113),Z6882,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3694,(R Z7565 u88 88),Z3694,Z3694⟩⟩,⟨⟨(R u94 Z714 94),(R Z5075 u86 86),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z6188 u82 82),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2961,Z7067,Z2961,Z2961⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4312 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z990,(R Z5326 u86 86),Z990,Z990⟩,⟨Z2345,Z6484,Z2345,Z2345⟩,⟨(R u127 Z3260 127),(R (R Z7214 u82 82) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4710 u112 112),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1251,(R (R (R Z5790 u38 38) u102 102) u107 107),Z1251,Z1251⟩,⟨(R u49 Z2549 49),Z6738,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3517,Z7458,Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4884 u106 106),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u94 Z1536 94),Z6066,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6918 u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3764,Z7685,Z3764,Z3764⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5172 u106 106) u107 107),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1912,(R Z6228 u82 82),Z1912,Z1912⟩,⟨(R u124 Z3101 124),Z7097,(R u124 Z3101 124),(R u124 Z3101 124)⟩,(R (R (R Z4086 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4478 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1083,(R Z5370 u86 86),Z1083,Z1083⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6572,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨Z3317,(R Z7269 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z341 79),(R Z4761 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1302 26),(R (R Z5815 u38 38) u102 102),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u49 Z2610 49),(R Z6763 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3589,(R Z7508 u88 88),Z3589,Z3589⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4934 u76 76) u84 84),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1627 u30 30),(R Z6116 u88 88),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2859,(R Z6957 u88 88),Z2859,Z2859⟩,Z3830⟩,⟨⟨(R u15 Z763 15),(R Z5211 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2028 u104 104),Z6298,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3140 63),(R Z7130 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4156 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z4593 u38 38) u102 102) u106 106),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1176 u88 88),(R (R (R Z5404 u86 86) u107 107) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2478,(R Z6630 u104 104),Z2478,Z2478⟩,⟨Z3375,(R Z7311 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R Z401 u104 104),(R Z4784 u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1381,(R Z5964 u82 82),Z1381,Z1381⟩,⟨(R u124 Z2684 124),(R Z6804 u88 88),(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3639,(R (R Z7539 u88 88) u104 104),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1712,Z6156,Z1712,Z1712⟩,⟨Z2912,(R Z7038 u82 82),Z2912,Z2912⟩,Z3895⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5263 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2130 u106 106) u107 107),(R Z6368 u88 88),(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨(R Z3201 u30 30),Z7167,(R Z3201 u30 30),(R Z3201 u30 30)⟩,(R (R (R Z4220 u38 38) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4280 u38 38) u86 86) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z978,(R Z5304 u84 84),Z978,Z978⟩,⟨Z2300,Z6436,Z2300,Z2300⟩,⟨(R u127 Z3248 127),(R Z7200 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z247,(R (R Z4652 u106 106) u107 107),Z247,Z247⟩,⟨Z1198,(R (R (R Z5621 u38 38) u102 102) u112 112),Z1198,Z1198⟩,⟨(R u113 Z2537 113),Z6712,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3463,(R Z7399 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u26 Z462 26),(R (R (R Z4869 u38 38) u102 102) u106 106),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R Z1470 u30 30),Z6032,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2768,Z6898,Z2768,Z2768⟩,⟨Z3719,(R Z7617 u104 104),Z3719,Z3719⟩⟩,⟨⟨Z719,(R Z5085 u86 86),Z719,Z719⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z6200 u82 82),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u26 Z2984 26),Z7081,(R u26 Z2984 26),(R u26 Z2984 26)⟩,(R Z4034 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4356 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1039,(R (R Z5346 u86 86) u107 107),Z1039,Z1039⟩,⟨Z2351,Z6534,Z2351,Z2351⟩,⟨(R u63 Z3266 63),(R Z7223 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4733 u76 76),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1277,(R (R (R (R Z5796 u38 38) u102 102) u106 106) u107 107),Z1277,Z1277⟩,⟨(R u113 Z2569 113),Z6746,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3536,(R Z7489 u88 88),Z3536,Z3536⟩⟩,⟨⟨Z512,Z4895,Z512,Z512⟩,⟨(R u94 (R Z1549 u90 90) 94),Z6088,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u63 Z2815 63),Z6934,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3774,Z7763,Z3774,Z3774⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5193 u84 84) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1922 u102 102),Z6244,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u124 Z3110 124),Z7105,(R u124 Z3110 124),(R u124 Z3110 124)⟩,(R (R Z4098 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4494,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1092,(R (R (R (R Z5384 u38 38) u86 86) u102 102) u107 107),Z1092,Z1092⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6588,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨Z3321,(R (R Z7277 u82 82) u104 104),Z3321,Z3321⟩⟩,⟨⟨Z353,(R Z4769 u84 84),Z353,Z353⟩,⟨(R (R u26 Z1309 26) u30 30),(R (R (R Z5839 u106 106) u107 107) u112 112),(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,⟨(R u113 Z2633 113),Z6776,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3613,(R Z7523 u88 88),Z3613,Z3613⟩⟩,⟨⟨Z618,(R (R (R (R Z4943 u38 38) u76 76) u86 86) u102 102),Z618,Z618⟩,⟨Z1631,Z6124,Z1631,Z1631⟩,⟨Z2878,Z6980,Z2878,Z2878⟩,Z3848⟩,⟨⟨(R u15 Z767 15),(R Z5219 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2040,(R Z6322 u104 104),Z2040,Z2040⟩,⟨(R u127 Z3154 127),Z7139,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4174 u112 112)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R (R Z4606 u38 38) u102 102) u112 112),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1181,(R (R Z5414 u86 86) u112 112),Z1181,Z1181⟩,⟨(R u49 Z2515 49),(R Z6644 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3393,(R Z7317 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R (R Z4790 u38 38) u86 86) u102 102),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1392,(R Z5976 u88 88),Z1392,Z1392⟩,⟨Z2700,Z6816,Z2700,Z2700⟩,⟨Z3645,(R Z7545 u88 88),Z3645,Z3645⟩⟩,⟨⟨Z686,(R (R (R Z5026 u38 38) u76 76) u102 102),Z686,Z686⟩,⟨(R Z1737 u38 38),Z6164,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2929 49),(R Z7044 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩,(R Z3982 u84 84)⟩,⟨⟨Z922,(R (R (R Z5277 u38 38) u84 84) u102 102),Z922,Z922⟩,⟨(R Z2135 u107 107),(R Z6388 u88 88),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3211,Z7172,Z3211,Z3211⟩,(R (R Z4232 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4290 u86 86) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z982,(R Z5314 u86 86),Z982,Z982⟩,⟨Z2313,Z6444,Z2313,Z2313⟩,⟨(R u127 Z3252 127),(R (R Z7205 u82 82) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z268,(R Z4664 u106 106),Z268,Z268⟩,⟨Z1202,(R (R (R Z5676 u38 38) u102 102) u112 112),Z1202,Z1202⟩,⟨Z2541,(R Z6717 u88 88),Z2541,Z2541⟩,⟨Z3489,(R (R Z7404 u88 88) u104 104),Z3489,Z3489⟩⟩,⟨⟨Z472,(R (R Z4873 u38 38) u102 102),Z472,Z472⟩,⟨(R u94 Z1480 94),Z6044,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2776 u38 38),(R (R Z6903 u82 82) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3746,Z7646,Z3746,Z3746⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5139 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z6208 u82 82) u104 104),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7086 u88 88),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z4046⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4444 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1071 u86 86),(R Z5352 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2358,Z6548,Z2358,Z2358⟩,⟨(R u63 Z3273 63),(R Z7235 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1286 u90 90),(R (R (R Z5801 u38 38) u102 102) u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2593 u82 82),(R (R Z6750 u82 82) u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3543,(R Z7498 u88 88),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z525 15),(R Z4910 u76 76),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6100,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2840 127),Z6944,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3799,(R Z7829 u104 104),Z3799,Z3799⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R (R Z5199 u38 38) u84 84) u86 86) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1980,Z6272,Z1980,Z1980⟩,⟨(R u124 (R u108 Z3114 108) 124),(R Z7111 u104 104),(R u124 (R u108 Z3114 108) 124),(R u124 (R u108 Z3114 108) 124)⟩,(R Z4110 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4518 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1129,(R (R (R Z5389 u38 38) u86 86) u102 102),Z1129,Z1129⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6600,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3327,(R Z7289 u82 82),Z3327,Z3327⟩⟩,⟨⟨Z369,(R (R (R Z4775 u38 38) u84 84) u102 102),Z369,Z369⟩,⟨Z1362,(R Z5851 u106 106),Z1362,Z1362⟩,⟨Z2647,Z6791,Z2647,Z2647⟩,⟨Z3617,(R Z7528 u88 88),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4948 u76 76) u86 86) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6136,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2886,Z7013,Z2886,Z2886⟩,Z3868⟩,⟨⟨(R u79 Z792 79),(R (R Z5241 u84 84) u107 107),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2083,Z6344,Z2083,Z2083⟩,⟨(R u127 Z3165 127),(R Z7152 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4192 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4612 u38 38) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1186,(R Z5457 u106 106),Z1186,Z1186⟩,⟨(R u113 Z2525 113),Z6664,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3432,Z7331,Z3432,Z3432⟩⟩,⟨⟨(R u1 Z426 1),(R Z4794 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1397 26),Z5994,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2719 49),Z6828,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3665,(R (R Z7550 u88 88) u104 104),Z3665,Z3665⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z5041 u76 76) u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1782,(R Z6172 u82 82),Z1782,Z1782⟩,⟨(R u113 Z2943 113),(R Z7049 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3992⟩,⟨⟨(R Z964 u84 84),(R (R (R (R Z5281 u38 38) u84 84) u102 102) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2144,(R Z6398 u88 88),Z2144,Z2144⟩,⟨(R u94 Z3216 94),(R Z7176 u82 82),(R u94 Z3216 94),(R u94 Z3216 94)⟩,(R Z4242 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4256 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z971,(R (R Z5288 u84 84) u112 112),Z971,Z971⟩,⟨Z2155,Z6412,Z2155,Z2155⟩,⟨(R u94 Z3222 94),(R Z7186 u82 82),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4628 u107 107),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1191,(R (R Z5478 u38 38) u102 102),Z1191,Z1191⟩,⟨(R u113 Z2530 113),Z6696,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3451,(R Z7363 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4804 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1406 26),Z6016,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2738 113),Z6873,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3686,(R Z7562 u88 88),Z3686,Z3686⟩⟩,⟨⟨Z708,(R Z5070 u84 84),Z708,Z708⟩,⟨(R u100 Z1797 100),(R Z6182 u82 82),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2955 113),Z7058,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4014 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4302 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z987,(R (R Z5321 u86 86) u107 107),Z987,Z987⟩,⟨Z2342,(R Z6468 u104 104),Z2342,Z2342⟩,⟨(R u127 Z3257 127),(R (R Z7211 u82 82) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z275,(R Z4694 u112 112),Z275,Z275⟩,⟨(R u26 Z1238 26),(R (R Z5722 u38 38) u102 102),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u49 Z2546 49),(R Z6734 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3500,(R Z7416 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u26 Z478 26),(R Z4879 u112 112),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1499,Z6056,Z1499,Z1499⟩,⟨(R Z2801 u86 86),(R Z6914 u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3761,(R Z7671 u104 104),Z3761,Z3761⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5161 u38 38) u102 102) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1893 u38 38),(R Z6222 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3057 127),(R Z7092 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4060 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4460,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,(R (R Z5366 u86 86) u106 106),Z1079,Z1079⟩,⟨(R Z2370 u38 38),Z6564,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7256 u82 82),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4752 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1296 26),(R (R Z5810 u38 38) u102 102),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u49 Z2598 49),(R Z6760 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3572,(R Z7504 u88 88),Z3572,Z3572⟩⟩,⟨⟨Z579,(R (R Z4924 u76 76) u84 84),Z579,Z579⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6110,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2850 127),(R (R Z6952 u88 88) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3823⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5204 u84 84) u86 86) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2024 u104 104),Z6292,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3127 63),Z7117,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4140⟩⟩,⟨⟨⟨Z141,Z4550,Z141,Z141⟩,⟨Z1168,(R (R Z5398 u86 86) u106 106),Z1168,Z1168⟩,⟨(R Z2475 u44 44),Z6624,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3357,Z7305,Z3357,Z3357⟩⟩,⟨⟨Z380,(R (R Z4780 u84 84) u112 112),Z380,Z380⟩,⟨Z1371,Z5956,Z1371,Z1371⟩,⟨(R (R Z2672 u36 36) u60 60),(R Z6800 u88 88),(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,⟨Z3633,(R Z7536 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6146,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2909 u88 88) u104 104),Z7034,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3883⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5255 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2104,(R Z6354 u88 88),Z2104,Z2104⟩,⟨Z3189,Z7159,Z3189,Z3189⟩,(R Z4208 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4270 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z975,(R (R Z5295 u84 84) u106 106),Z975,Z975⟩,⟨(R Z2212 u44 44),(R Z6422 u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3233 63),(R Z7192 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4638,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1195,(R (R Z5589 u38 38) u102 102),Z1195,Z1195⟩,⟨(R u113 Z2534 113),Z6706,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3458,Z7395,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z452 65),(R Z4855 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6024,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u113 Z2745 113),(R Z6884 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3697,(R Z7566 u88 88),Z3697,Z3697⟩⟩,⟨⟨Z715,(R (R (R Z5079 u38 38) u86 86) u102 102),Z715,Z715⟩,⟨(R u100 Z1847 100),(R Z6194 u82 82),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2965,(R Z7068 u88 88),Z2965,Z2965⟩,(R Z4028 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4334 u38 38) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R Z5341 u86 86),Z1023,Z1023⟩,⟨Z2347,Z6488,Z2347,Z2347⟩,⟨(R u127 Z3261 127),(R Z7217 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4712 u112 112),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1254,(R (R Z5791 u38 38) u102 102),Z1254,Z1254⟩,⟨(R u49 Z2550 49),Z6742,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3525,Z7465,Z3525,Z3525⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R Z4885 u106 106) u112 112),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u94 Z1542 94),Z6068,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6929,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3765,(R Z7748 u104 104),Z3765,Z3765⟩⟩,⟨⟨(R u79 Z746 79),(R Z5173 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1918 u102 102),(R Z6230 u82 82),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u124 (R u108 Z3105 108) 124),Z7098,(R u124 (R u108 Z3105 108) 124),(R u124 (R u108 Z3105 108) 124)⟩,(R (R (R Z4088 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4482,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1086,(R Z5372 u86 86),Z1086,Z1086⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z6574 u104 104),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨Z3318,(R (R Z7274 u82 82) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z343 79),Z4763,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1303 26),(R (R Z5817 u106 106) u107 107),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u113 Z2621 113),(R Z6765 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3591,(R Z7509 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4937 u76 76) u86 86),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1628 u30 30),Z6118,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2871,(R Z6958 u88 88),Z2871,Z2871⟩,Z3831⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5213 u38 38) u84 84) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2029,Z6304,Z2029,Z2029⟩,⟨(R u127 Z3151 127),Z7131,(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4158⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z4596 u38 38) u102 102) u106 106),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1177 u88 88),(R (R Z5405 u86 86) u107 107),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2479 u44 44),(R Z6632 u104 104),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3378,(R Z7312 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4786 u86 86),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1387,Z5972,Z1387,Z1387⟩,⟨(R u100 Z2685 100),(R Z6805 u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3641,(R Z7542 u88 88),Z3641,Z3641⟩⟩,⟨⟨Z669,(R (R (R (R Z5022 u38 38) u76 76) u102 102) u106 106),Z669,Z669⟩,⟨(R (R Z1733 u36 36) u38 38),Z6158,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2920 49),(R (R Z7039 u82 82) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z3911 u86 86)⟩,⟨⟨(R u26 Z875 26),(R (R Z5264 u84 84) u112 112),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6372 u88 88),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R Z3203 u30 30),Z7169,(R Z3203 u30 30),(R Z3203 u30 30)⟩,(R Z4224 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4282 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z979,(R (R Z5307 u84 84) u112 112),Z979,Z979⟩,⟨Z2301,Z6438,Z2301,Z2301⟩,⟨(R u127 Z3249 127),(R Z7201 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z250,(R Z4656 u106 106),Z250,Z250⟩,⟨Z1199,(R Z5625 u106 106),Z1199,Z1199⟩,⟨(R u113 Z2538 113),Z6713,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3465,(R Z7401 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z463,(R (R (R Z4870 u38 38) u102 102) u107 107),Z463,Z463⟩,⟨(R Z1471 u30 30),(R Z6034 u82 82),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2771,Z6899,Z2771,Z2771⟩,⟨Z3735,Z7630,Z3735,Z3735⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5093 u38 38) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z6202 u82 82),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R Z2986 u60 60),(R Z7082 u88 88),(R Z2986 u60 60),(R Z2986 u60 60)⟩,(R Z4036 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4360,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,(R (R Z5348 u86 86) u112 112),Z1046,Z1046⟩,⟨Z2352,Z6540,Z2352,Z2352⟩,⟨(R u63 Z3267 63),(R Z7224 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z300,(R (R Z4734 u76 76) u84 84),Z300,Z300⟩,⟨(R Z1282 u90 90),(R (R (R Z5797 u38 38) u102 102) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2572 113),Z6747,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3538,(R Z7491 u88 88),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z517 15),(R Z4898 u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z6092,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u63 Z2826 63),Z6936,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3793,Z7765,Z3793,Z3793⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5195 u84 84) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1923,Z6246,Z1923,Z1923⟩,⟨(R u124 (R u108 Z3111 108) 124),Z7108,(R u124 (R u108 Z3111 108) 124),(R u124 (R u108 Z3111 108) 124)⟩,(R (R Z4100 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4498 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,(R (R (R Z5385 u38 38) u86 86) u102 102),Z1095,Z1095⟩,⟨Z2401,Z6592,Z2401,Z2401⟩,⟨Z3324,(R Z7279 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z364,(R Z4771 u84 84),Z364,Z364⟩,⟨(R (R u26 Z1311 26) u30 30),(R (R Z5842 u106 106) u107 107),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R u113 Z2634 113),Z6777,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3614,(R (R Z7524 u88 88) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4944 u76 76) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 Z1644 94),Z6130,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2880,Z6997,Z2880,Z2880⟩,Z3854⟩,⟨⟨(R u15 Z768 15),(R Z5221 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2050,Z6328,Z2050,Z2050⟩,⟨(R u127 Z3162 127),Z7144,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4176 u112 112)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4607 u38 38) u102 102) u112 112),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1183,(R Z5416 u86 86),Z1183,Z1183⟩,⟨(R u49 Z2518 49),(R Z6648 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3395,(R Z7318 u88 88),Z3395,Z3395⟩⟩,⟨⟨Z406,(R Z4791 u86 86),Z406,Z406⟩,⟨Z1393,Z5978,Z1393,Z1393⟩,⟨(R u49 Z2706 49),Z6817,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3649,(R (R Z7546 u88 88) u104 104),Z3649,Z3649⟩⟩,⟨⟨Z689,(R (R (R Z5028 u38 38) u76 76) u102 102),Z689,Z689⟩,⟨(R u100 Z1754 100),Z6166,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2930 49),(R Z7045 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R Z3984 u84 84)⟩,⟨⟨Z940,(R (R (R (R Z5278 u38 38) u84 84) u102 102) u106 106),Z940,Z940⟩,⟨Z2141,(R Z6390 u88 88),Z2141,Z2141⟩,⟨(R u94 Z3212 94),(R Z7173 u82 82),(R u94 Z3212 94),(R u94 Z3212 94)⟩,(R Z4236 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4294 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z983,(R Z5315 u86 86),Z983,Z983⟩,⟨Z2318,Z6446,Z2318,Z2318⟩,⟨(R u127 Z3253 127),(R (R Z7206 u82 82) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4676 u107 107),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1203,(R Z5688 u106 106),Z1203,Z1203⟩,⟨(R u49 Z2542 49),Z6721,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3491,(R Z7407 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4875 u38 38) u102 102),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u94 Z1481 94),(R Z6046 u88 88),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2778 u38 38),(R Z6905 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3756,Z7651,Z3756,Z3756⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5157 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z6210 u82 82),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u63 Z3037 63),(R Z7087 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4048⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4448 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1072 u86 86),(R (R Z5356 u86 86) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2360,Z6556,Z2360,Z2360⟩,⟨(R u63 Z3274 63),(R Z7236 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4744 u76 76) u106 106),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1287,(R (R (R (R Z5803 u38 38) u102 102) u107 107) u112 112),Z1287,Z1287⟩,⟨Z2594,(R Z6751 u82 82),Z2594,Z2594⟩,⟨Z3550,(R Z7499 u88 88),Z3550,Z3550⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6102 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2841 127),Z6945,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3800,Z7839,Z3800,Z3800⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5200 u84 84) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1983,Z6280,Z1983,Z1983⟩,⟨(R u124 (R u108 Z3116 108) 124),Z7112,(R u124 (R u108 Z3116 108) 124),(R u124 (R u108 Z3116 108) 124)⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4520 u38 38) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1130,(R (R Z5390 u86 86) u106 106),Z1130,Z1130⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6604 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3328,(R Z7290 u82 82),Z3328,Z3328⟩⟩,⟨⟨Z372,(R Z4776 u84 84),Z372,Z372⟩,⟨Z1364,Z5914,Z1364,Z1364⟩,⟨Z2660,(R Z6793 u88 88),Z2660,Z2660⟩,⟨Z3618,(R Z7529 u88 88),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4949 u76 76) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6138,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2896,(R Z7018 u104 104),Z2896,Z2896⟩,Z3874⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5244 u84 84),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z2084,Z6346,Z2084,Z2084⟩,⟨(R u127 Z3166 127),(R Z7154 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4196 u84 84)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4618 u38 38) u102 102),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1187,Z5461,Z1187,Z1187⟩,⟨(R u113 Z2526 113),Z6668,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3433,Z7340,Z3433,Z3433⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4795 u86 86) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1399,Z5998,Z1399,Z1399⟩,⟨(R u113 Z2727 113),Z6842,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3666,(R (R Z7551 u88 88) u104 104),Z3666,Z3666⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z5057 u84 84) u86 86),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1783,(R Z6174 u82 82),Z1783,Z1783⟩,⟨(R u113 Z2946 113),(R Z7050 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3998⟩,⟨⟨(R Z965 u84 84),(R (R (R Z5282 u38 38) u84 84) u102 102),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2145,(R Z6400 u88 88),Z2145,Z2145⟩,⟨Z3217,(R Z7178 u82 82),Z3217,Z3217⟩,(R Z4243 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4262 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z972,(R Z5289 u84 84),Z972,Z972⟩,⟨Z2156,Z6416,Z2156,Z2156⟩,⟨(R u94 Z3223 94),(R Z7187 u82 82),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u65 Z227 65),Z4632,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1192,(R (R Z5480 u38 38) u102 102),Z1192,Z1192⟩,⟨(R u113 Z2531 113),Z6700,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3452,Z7374,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z447 65),(R Z4806 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1408 26),Z6018,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2739 113),Z6878,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3690,(R Z7563 u88 88),Z3690,Z3690⟩⟩,⟨⟨(R u94 Z709 94),(R Z5072 u84 84),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u100 Z1798 100),(R Z6184 u82 82),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2956 113),Z7062,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4016 u38 38) u102 102)⟩⟩,⟨⟨⟨Z35,(R Z4304 u86 86),Z35,Z35⟩,⟨Z988,(R (R Z5323 u86 86) u112 112),Z988,Z988⟩,⟨Z2343,Z6472,Z2343,Z2343⟩,⟨(R u127 Z3258 127),(R (R Z7212 u82 82) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z284,(R Z4696 u112 112),Z284,Z284⟩,⟨(R u26 Z1239 26),(R (R Z5724 u38 38) u102 102),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u49 Z2547 49),Z6735,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3505,Z7421,Z3505,Z3505⟩⟩,⟨⟨Z481,Z4880,Z481,Z481⟩,⟨(R u94 Z1529 94),Z6062,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6915 u82 82),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3762,(R Z7672 u104 104),Z3762,Z3762⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5162 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1894 u38 38),(R Z6224 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3062 127),(R Z7093 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4468,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1080,(R (R Z5367 u86 86) u107 107),Z1080,Z1080⟩,⟨(R Z2374 u38 38),Z6566,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7264 u82 82),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4757,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1297 26),(R (R (R Z5811 u38 38) u102 102) u112 112),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u49 Z2606 49),(R Z6761 u82 82),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3575,(R (R Z7505 u88 88) u104 104),Z3575,Z3575⟩⟩,⟨⟨Z586,(R (R Z4926 u76 76) u84 84),Z586,Z586⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6112,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2852 127),(R Z6955 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3827⟩,⟨⟨(R u15 Z761 15),(R (R Z5205 u84 84) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2025 u104 104),(R Z6294 u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3128 63),Z7128,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4142⟩⟩,⟨⟨⟨Z158,(R (R Z4590 u38 38) u102 102),Z158,Z158⟩,⟨Z1171,(R (R (R Z5399 u86 86) u106 106) u112 112),Z1171,Z1171⟩,⟨(R Z2476 u44 44),Z6626,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3359,(R Z7307 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z390,(R Z4781 u84 84),Z390,Z390⟩,⟨Z1375,Z5960,Z1375,Z1375⟩,⟨(R (R Z2673 u36 36) u60 60),(R Z6802 u88 88),(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,⟨Z3635,(R Z7537 u88 88),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5003 u38 38) u76 76) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6148,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2910 u88 88) u104 104),Z7035,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3885⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5259 u38 38) u84 84) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2107,(R Z6356 u88 88),Z2107,Z2107⟩,⟨Z3194,Z7160,Z3194,Z3194⟩,(R Z4210 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4272 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z976,(R (R Z5297 u84 84) u106 106),Z976,Z976⟩,⟨(R Z2214 u44 44),Z6428,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3238 63),(R (R Z7195 u82 82) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4640,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1196,(R (R Z5599 u38 38) u102 102),Z1196,Z1196⟩,⟨(R u113 Z2535 113),Z6708,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3460,Z7396,Z3460,Z3460⟩⟩,⟨⟨Z455,Z4856,Z455,Z455⟩,⟨Z1447,Z6028,Z1447,Z1447⟩,⟨Z2753,Z6886,Z2753,Z2753⟩,⟨Z3703,Z7596,Z3703,Z3703⟩⟩,⟨⟨(R u94 Z716 94),(R Z5080 u86 86),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u100 Z1848 100),(R Z6196 u82 82),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u26 Z2972 26),Z7070,(R u26 Z2972 26),(R u26 Z2972 26)⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4344 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1025,(R (R (R Z5343 u38 38) u86 86) u102 102),Z1025,Z1025⟩,⟨Z2348,Z6490,Z2348,Z2348⟩,⟨(R u127 Z3262 127),(R Z7218 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4718 u112 112),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1273,(R (R (R Z5792 u38 38) u102 102) u112 112),Z1273,Z1273⟩,⟨(R u49 Z2551 49),Z6744,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3527,(R Z7472 u104 104),Z3527,Z3527⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4886 u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z6072,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨Z2806,Z6930,Z2806,Z2806⟩,⟨Z3767,Z7755,Z3767,Z3767⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5174 u106 106) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1919 u102 102),(R Z6232 u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u124 (R u108 Z3107 108) 124),(R Z7100 u104 104),(R u124 (R u108 Z3107 108) 124),(R u124 (R u108 Z3107 108) 124)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4488 u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1088,(R (R (R Z5382 u38 38) u86 86) u102 102),Z1088,Z1088⟩,⟨(R (R Z2397 u106 106) u112 112),Z6578,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3319,(R (R Z7275 u82 82) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z344 79),Z4765,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1304 26),(R (R Z5819 u106 106) u112 112),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u113 Z2624 113),Z6766,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3593,(R Z7510 u88 88),Z3593,Z3593⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4939 u76 76) u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1629 u30 30),Z6120,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2872,Z6968,Z2872,Z2872⟩,Z3832⟩,⟨⟨(R u15 Z765 15),(R (R Z5215 u84 84) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2038,Z6310,Z2038,Z2038⟩,⟨(R u127 Z3152 127),Z7133,(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4160⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R (R Z4600 u38 38) u102 102) u107 107),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1179 u88 88),(R (R Z5407 u86 86) u107 107),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2509 49),(R Z6640 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3380,(R (R Z7313 u88 88) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4787 u86 86),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1389,(R Z5973 u88 88),Z1389,Z1389⟩,⟨(R u124 (R u100 Z2687 100) 124),Z6806,(R u124 (R u100 Z2687 100) 124),(R u124 (R u100 Z2687 100) 124)⟩,⟨Z3642,(R Z7543 u88 88),Z3642,Z3642⟩⟩,⟨⟨Z671,(R (R (R Z5024 u38 38) u76 76) u102 102),Z671,Z671⟩,⟨(R (R Z1735 u36 36) u38 38),Z6160,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2921 49),(R Z7041 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z3976 u76 76)⟩,⟨⟨Z887,(R Z5265 u84 84),Z887,Z887⟩,⟨(R (R Z2133 u106 106) u107 107),(R (R Z6374 u88 88) u104 104),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨Z3208,Z7170,Z3208,Z3208⟩,(R (R Z4226 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4284 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,(R (R Z5309 u84 84) u112 112),Z980,Z980⟩,⟨Z2302,Z6440,Z2302,Z2302⟩,⟨(R u127 Z3250 127),(R (R Z7202 u82 82) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z259,(R (R Z4657 u106 106) u112 112),Z259,Z259⟩,⟨Z1200,(R (R Z5634 u106 106) u112 112),Z1200,Z1200⟩,⟨(R u113 Z2539 113),(R Z6714 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3467,(R Z7402 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u26 Z465 26),(R (R Z4871 u38 38) u102 102),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u94 Z1478 94),(R Z6036 u82 82),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2774 u38 38),(R Z6901 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3741,Z7631,Z3741,Z3741⟩⟩,⟨⟨(R u15 Z727 15),(R Z5095 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z6204 u82 82),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u124 Z2992 124),(R Z7083 u88 88),(R u124 Z2992 124),(R u124 Z2992 124)⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4368,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1048,(R Z5349 u86 86),Z1048,Z1048⟩,⟨Z2354,(R Z6542 u104 104),Z2354,Z2354⟩,⟨(R u63 Z3268 63),(R (R Z7231 u82 82) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4735 u76 76) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1283 u90 90),(R (R (R (R Z5798 u38 38) u102 102) u106 106) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2573 113),(R Z6748 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3539,(R (R Z7494 u88 88) u104 104),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z518 15),Z4902,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),Z6096,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u127 Z2834 127),(R Z6939 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3794,(R Z7819 u104 104),Z3794,Z3794⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5196 u84 84) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1977,Z6248,Z1977,Z1977⟩,⟨(R u124 Z3112 124),Z7109,(R u124 Z3112 124),(R u124 Z3112 124)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4500 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1097 u30 30),(R (R (R (R Z5386 u38 38) u86 86) u102 102) u112 112),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6594,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3325,(R Z7287 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z365,(R Z4772 u84 84),Z365,Z365⟩,⟨Z1341,(R (R Z5843 u106 106) u112 112),Z1341,Z1341⟩,⟨(R u113 Z2635 113),Z6778,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3615,(R Z7525 u88 88),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1657 u88 88),Z6132,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2883,Z7000,Z2883,Z2883⟩,Z3861⟩,⟨⟨(R u79 Z786 79),(R Z5236 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6336,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3163 127),Z7146,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4186⟩⟩,⟨⟨⟨Z194,(R (R (R Z4608 u38 38) u102 102) u112 112),Z194,Z194⟩,⟨Z1184,(R (R Z5434 u38 38) u102 102),Z1184,Z1184⟩,⟨(R u49 Z2520 49),(R Z6652 u104 104),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3397,(R Z7319 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4792 u86 86) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1394,Z5980,Z1394,Z1394⟩,⟨(R u49 Z2707 49),(R Z6822 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3661,(R (R Z7548 u88 88) u104 104),Z3661,Z3661⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z5037 u76 76) u106 106),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6168,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2932 49),(R (R Z7046 u82 82) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z3986 u86 86)⟩,⟨⟨Z941,(R (R (R (R Z5279 u38 38) u84 84) u102 102) u107 107),Z941,Z941⟩,⟨Z2142,(R Z6394 u88 88),Z2142,Z2142⟩,⟨(R u94 Z3213 94),(R (R Z7174 u82 82) u88 88),(R u94 Z3213 94),(R u94 Z3213 94)⟩,(R (R Z4238 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4296 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z984,(R Z5316 u86 86),Z984,Z984⟩,⟨Z2319,Z6448,Z2319,Z2319⟩,⟨(R u127 Z3254 127),(R (R Z7207 u82 82) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4680 u107 107) u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1207,(R (R Z5717 u38 38) u102 102),Z1207,Z1207⟩,⟨(R u49 Z2543 49),Z6727,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3495,(R Z7408 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z474,(R Z4876 u106 106),Z474,Z474⟩,⟨(R u94 Z1482 94),(R Z6048 u88 88),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2781,(R Z6907 u82 82),Z2781,Z2781⟩,⟨Z3758,(R Z7667 u104 104),Z3758,Z3758⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5158 u38 38) u102 102) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1871,(R Z6212 u82 82),Z1871,Z1871⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R Z7088 u88 88) u104 104),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4454 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1074 u86 86),(R Z5360 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2361,Z6558,Z2361,Z2361⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7251 u82 82),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4747 u76 76) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1290 26),(R (R (R Z5804 u38 38) u102 102) u107 107),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u49 Z2595 49),(R Z6752 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3551,(R Z7500 u88 88),Z3551,Z3551⟩⟩,⟨⟨(R u79 Z550 79),(R Z4918 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6104 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2846 127),(R Z6946 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3813,Z7841,Z3813,Z3813⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5201 u84 84) u86 86) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1984,Z6284,Z1984,Z1984⟩,⟨(R u124 (R u108 Z3117 108) 124),Z7114,(R u124 (R u108 Z3117 108) 124),(R u124 (R u108 Z3117 108) 124)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4522,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1153,(R (R Z5393 u86 86) u112 112),Z1153,Z1153⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6608,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3351,(R Z7291 u82 82),Z3351,Z3351⟩⟩,⟨⟨Z375,(R (R Z4777 u84 84) u106 106),Z375,Z375⟩,⟨Z1366,Z5922,Z1366,Z1366⟩,⟨(R (R Z2668 u36 36) u60 60),(R Z6794 u88 88),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,⟨Z3619,(R Z7530 u88 88),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4951 u76 76) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6140,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2906 u104 104),(R Z7019 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3875⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5247 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2089,Z6348,Z2089,Z2089⟩,⟨Z3175,(R Z7155 u104 104),Z3175,Z3175⟩,(R Z4202 u84 84)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4620 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1188,Z5463,Z1188,Z1188⟩,⟨(R u113 Z2527 113),Z6670,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3434,Z7356,Z3434,Z3434⟩⟩,⟨⟨(R u65 Z437 65),(R Z4796 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1400,Z6000,Z1400,Z1400⟩,⟨(R u113 Z2731 113),Z6847,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3668,(R Z7553 u88 88),Z3668,Z3668⟩⟩,⟨⟨(R Z697 u30 30),(R Z5058 u84 84),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1785,(R Z6176 u82 82),Z1785,Z1785⟩,⟨(R u113 Z2947 113),(R Z7051 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4000⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5284 u38 38) u84 84) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2146,Z6402,Z2146,Z2146⟩,⟨(R u94 Z3218 94),(R Z7180 u82 82),(R u94 Z3218 94),(R u94 Z3218 94)⟩,(R Z4244 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24424 ok24424)
