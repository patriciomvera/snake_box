import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s35505 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 6567806592340562624548) (lf 57349)) (node (lf 15101075617) (lf 1080943082922541072) (lf 15101075617) (lf 15101075617)) (node (lf 53331750412305) (lf 7896071250339426730030) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880275) (lf 122609103142986) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731907717) (lf 878301992559493136) (lf 7453367402570055188518) (lf 9731907717)) (node (lf 62125695688749) (lf 113259898847256) (lf 62125695688749) (lf 62125695688749)) (node (lf 138003407855819) (lf 1008926169741606996) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255332411) (lf 9002749773083725561864) (lf 8255332411) (lf 8255332411))) (node (node (lf 5570453523) (lf 1335380) (lf 1099005860212703280) (lf 5570453523)) (node (lf 66524816023577) (lf 1080963973643681820) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925351) (lf 990868890211549196) (lf 1925351) (lf 1925351)) (node (lf 8658067521) (lf 891789696731316236) (lf 8658067521) (lf 8658067521))) (node (node (lf 10805780617) (lf 963877535526600768) (lf 8117513259410799607882) (lf 10805780617)) (node (lf 8486466157489704943750) (lf 138551351017536) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726091) (lf 1004418176765280294) (lf 15906726091) (lf 15906726091)) (node (lf 3457325) (lf 765693303735009300) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3514795) (lf 1098968476816900132) (lf 1597579)) (node (lf 125355399856260) (lf 927820693310373904) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410953375891) (lf 1008906378532257846) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028083) (lf 129757338239056) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1155085) (lf 1135014318145765392) (lf 8707664936990316838954) (lf 1155085)) (node (lf 102816619585683) (lf 1134990677302935576) (lf 102816619585683) (lf 102816619585683)) (node (lf 6241869853) (lf 9150666047623862812768) (lf 6241869853) (lf 6241869853)) (node (lf 14020102025499227553884) (lf 9002920909869565952008) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1677893637) (lf 113260637044780) (lf 882806687403638840) (lf 1677893637)) (node (lf 16845856947) (lf 1080981565829988380) (lf 16845856947) (lf 16845856947)) (node (lf 7315693605) (lf 828743701672427540) (lf 7315693605) (lf 7315693605)) (node (lf 17248821441) (lf 8560117989505461846028) (lf 17248821441) (lf 17248821441))) (node (node (lf 981886983751221386) (lf 1080977171206242382) (lf 9003074078436385194076) (lf 981886983751221386)) (node (lf 120410416439435) (lf 131955757547606) (lf 120410416439435) (lf 120410416439435)) (node (lf 1135039063399416036) (lf 129755190755376) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359035) (lf 6789203541226405904404) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 7453367401470543560740) (lf 10000343173)) (node (lf 837765199679471754) (lf 927820693713305616) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12544308438262509879316) (lf 1008911876090396736) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880279) (lf 1099005865245966440) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301723143) (lf 1080971123154092056) (lf 882803388063301680) (lf 5301723143)) (node (lf 7852204053) (lf 8265105198911463276568) (lf 7852204053) (lf 7852204053)) (node (lf 138553499295962) (lf 738665112055087112) (lf 138553499295962) (lf 138553499295962)) (node (lf 16980549853) (lf 7231790286609372577804) (lf 16980549853) (lf 16980549853))) (node (node (lf 5838921751) (lf 927848737299611694) (lf 9002956965054864048184) (lf 5838921751)) (node (lf 1564859) (lf 16107044908) (lf 1564859) (lf 1564859)) (node (lf 7986815079) (lf 1062972117538930708) (lf 7986815079) (lf 7986815079)) (node (lf 3490065) (lf 8707773006888699510796) (lf 3490065) (lf 3490065))) (node (node (lf 778263) (lf 1080981571400237142) (lf 778263) (lf 778263)) (node (lf 6241787973) (lf 963870381587218476) (lf 6241787973) (lf 6241787973)) (node (lf 16040911055) (lf 1098983324787834936) (lf 16040911055) (lf 16040911055)) (node (lf 3342661) (lf 9002839851673342902292) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 1098968476817162276) (lf 9597689991)) (node (lf 11068532859376786243596) (lf 9298239956233342550032) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 2040033) (lf 963883575726997582) (lf 2040033) (lf 2040033)) (node (lf 16712130793) (lf 6789068426640514777096) (lf 16712130793) (lf 16712130793))) (node (node (lf 44531361882121) (lf 136352529055772) (lf 1062957271447273520) (lf 44531361882121)) (node (lf 135801968320663) (lf 16107044892) (lf 135801968320663) (lf 135801968320663)) (node (lf 106390194929471084095471648) (lf 1062954524547579912) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105583) (lf 8560027917512914272268) (lf 2105583) (lf 2105583))) (node (node (lf 10330320810210796666888) (lf 1135014320695902262) (lf 1098986069003206724) (lf 10330320810210796666888)) (node (lf 1630403) (lf 123157516910646) (lf 1630403) (lf 1630403)) (node (lf 1621357445551800420) (lf 945846088077295652) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3440927) (lf 6272631656766815633428) (lf 3440927) (lf 3440927))) (node (node (lf 1318945) (lf 1135043458626453624) (lf 1318945) (lf 1318945)) (node (lf 61028197556295) (lf 123151745450028) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192107241) (lf 1098986069003329604) (lf 132507192107241) (lf 132507192107241)) (node (lf 3457359) (lf 1044916484390387732) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 8707628904894762926116) (lf 77978150488493595035746308)) (node (lf 352291) (lf 102264245534736) (lf 352291) (lf 352291)) (node (lf 7583965201) (lf 9150449847353957941294) (lf 7583965201) (lf 7583965201)) (node (lf 16309182643) (lf 1044946171204460618) (lf 16309182643) (lf 16309182643))) (node (node (lf 1006739467) (lf 927831143100301328) (lf 1062940778772955174) (lf 1006739467)) (node (lf 35737416605713) (lf 123155503644696) (lf 35737416605713) (lf 35737416605713)) (node (lf 9224371956933029675162) (lf 1135030259721961556) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599003) (lf 828737101985349640) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161191059) (lf 15033720928) (lf 9002893911361545863218) (lf 14161191059)) (node (lf 105565532897432) (lf 1080969471201902620) (lf 105565532897432) (lf 105565532897432)) (node (lf 1990891) (lf 1062926485121916940) (lf 1990891) (lf 1990891)) (node (lf 8657969249) (lf 990868890009862156) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269787) (lf 1008913531800387648) (lf 990907372917112912) (lf 1269787)) (node (lf 1908935) (lf 123159127523406) (lf 1908935) (lf 1908935)) (node (lf 16846250187) (lf 860285396771553322) (lf 16846250187) (lf 16846250187)) (node (lf 3506479) (lf 8117333085738890510356) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1089541) (lf 3309923) (lf 801730898994544676) (lf 1089541)) (node (lf 10847144912192639614982) (lf 1116971880478507024) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1089990970752647314) (lf 8265123229802647207990) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 138555110105330) (lf 1044957723190165586) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 3020038157) (lf 107212584615960) (lf 9002839863767970807850) (lf 3020038157)) (node (lf 837769598262853778) (lf 864774696976515096) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332555767837) (lf 105013293342740) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599029) (lf 1098953083654373384) (lf 16980599029) (lf 16980599029))) (node (node (lf 83418980732527781374738436) (lf 117658683621420) (lf 8707746009480191049784) (lf 83418980732527781374738436)) (node (lf 9224227823600260169882) (lf 1080987063388209180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443580645) (lf 1004411578487455764) (lf 16443580645) (lf 16443580645)) (node (lf 3285391) (lf 7453367388276404027404) (lf 3285391) (lf 3285391))) (node (node (lf 10478164982626875818004) (lf 1135020366734786638) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1053962173196812426) (lf 131956025983066) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 138554371817700) (lf 882803389875388466) (lf 138554371817700) (lf 138554371817700)) (node (lf 3350935) (lf 7748434233061047418900) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 8560172045895129923620) (lf 11074117765)) (node (lf 8633913991695749628042) (lf 963849490866536464) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12618104422856248573974) (lf 8043744292016778559552) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577650871) (lf 5460866824533992112136) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745239183) (lf 10939105308) (lf 882806686598234160) (lf 11745239183)) (node (lf 1499191) (lf 8855446045267516456984) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 828737104602660872) (lf 794719) (lf 794719)) (node (lf 1056887) (lf 8707529812508821061644) (lf 1056887) (lf 1056887))) (node (node (lf 14429659287) (lf 1008901984982138926) (lf 7453376426261984362564) (lf 14429659287)) (node (lf 11806208975238511067168) (lf 102266258800686) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 6912794663) (lf 860278799299035172) (lf 6912794663) (lf 6912794663)) (node (lf 3408153) (lf 1044912086343876620) (lf 3408153) (lf 3408153))) (node (node (lf 1319055) (lf 1008926176385433690) (lf 1319055) (lf 1319055)) (node (lf 6241787917) (lf 1116994970222805036) (lf 6241787917) (lf 6241787917)) (node (lf 1974385) (lf 1004413780731969604) (lf 1974385) (lf 1974385)) (node (lf 3260743) (lf 7748515297854340235284) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208351879) (lf 3506559) (lf 8707908128071660404772) (lf 11208351879)) (node (lf 91277957943849737030778894) (lf 783709901133414424) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 136354475983000) (lf 8043744299713359953998) (lf 136354475983000) (lf 136354475983000)) (node (lf 141303956283577) (lf 7748299118475156291592) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 82209907429036952849072140) (lf 1597484) (lf 111056043720752) (lf 82209907429036952849072140)) (node (lf 9076653869361651826838) (lf 113254932512796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1153045214564941984) (lf 1004384090159480844) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056431) (lf 747674509326467084) (lf 2056431) (lf 2056431))) (node (node (lf 10330428900450345582600) (lf 927848738104918074) (lf 8707854102468317904964) (lf 10330428900450345582600)) (node (lf 11953940565910645915652) (lf 105565599039546) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175145191) (lf 1044925280483532836) (lf 16175145191) (lf 16175145191)) (node (lf 3178789) (lf 7231862348601457147924) (lf 3178789) (lf 3178789))) (node (node (lf 6509830173) (lf 6715299469142098378768) (lf 6509830173) (lf 6509830173)) (node (lf 113813078204559) (lf 1008923970718318636) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507124990184) (lf 945864779774967878) (lf 132507124990184) (lf 132507124990184)) (node (lf 3244369) (lf 9002956945263654748180) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 882795691481890852) (lf 1335429)) (node (lf 1400995) (lf 117657408552976) (lf 1400995) (lf 1400995)) (node (lf 50033618231379) (lf 1008901980485746734) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389566579) (lf 1098989367538212938) (lf 8389566579) (lf 8389566579))) (node (node (lf 10403029131) (lf 981874338628845584) (lf 828755793683021866) (lf 10403029131)) (node (lf 11215908654132681342992) (lf 837753097467297816) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332555817045) (lf 9150566962934502342742) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846250203) (lf 8560090965708674318344) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161240211) (lf 16107724912) (lf 1098976173398556722) (lf 14161240211)) (node (lf 1116998273120780440) (lf 1080977167783411740) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1990819) (lf 738671709124853780) (lf 1990819) (lf 1990819)) (node (lf 17249050865) (lf 8117369110137863028748) (lf 17249050865) (lf 17249050865))) (node (node (lf 6107144219) (lf 1135012670153392192) (lf 1044956066809086032) (lf 6107144219)) (node (lf 1613961) (lf 14362001492) (lf 1613961) (lf 1613961)) (node (lf 68726792478765) (lf 1004423674591936554) (lf 68726792478765) (lf 68726792478765)) (node (lf 3162419) (lf 828743699055116308) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630585349) (lf 3342697) (lf 7231952429390097743908) (lf 4630585349)) (node (lf 1035927981531652258) (lf 8264961079325340647440) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51132995624981) (lf 8265105217603160948794) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023543) (lf 1044957723861254236) (lf 2023543) (lf 2023543))) (node (node (lf 79174300680324) (lf 927848735823216664) (lf 8117477213021594533930) (lf 79174300680324)) (node (lf 3825623077) (lf 927825091759816728) (lf 3825623077) (lf 3825623077)) (node (lf 8389369941) (lf 105015709261880) (lf 8389369941) (lf 8389369941)) (node (lf 141304224719085) (lf 8707908112678497615880) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 83572884127876) (lf 123156241842220) (lf 909828285167910968) (lf 83572884127876)) (node (lf 16913006778) (lf 12214255660) (lf 16913006778) (lf 16913006778)) (node (lf 15906676933) (lf 122605479264276) (lf 15906676933) (lf 15906676933)) (node (lf 3383707) (lf 8560172032700990390284) (lf 3383707) (lf 3383707))) (node (node (lf 270363) (lf 123156241842260) (lf 270363) (lf 270363)) (node (lf 7315529803) (lf 138553498501216) (lf 7315529803) (lf 7315529803)) (node (lf 7584210991) (lf 97862910869554) (lf 7584210991) (lf 7584210991)) (node (lf 3473729) (lf 7231952420594004721684) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 9002902910864219226148) (lf 13221798021)) (node (lf 24741897609229) (lf 1116971880478834704) (lf 24741897609229) (lf 24741897609229)) (node (lf 135804116164807) (lf 8265123235300205346880) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077753) (lf 6789032397843495747592) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11745222791) (lf 107215269134364) (lf 990893079265738800) (lf 11745222791)) (node (lf 101717107957927) (lf 12214255644) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843423) (lf 891787499385962504) (lf 1843423) (lf 1843423)) (node (lf 1007727) (lf 738667307924226060) (lf 1007727) (lf 1007727))) (node (node (lf 14429642887) (lf 878307492667850806) (lf 7748542345840383574084) (lf 14429642887)) (node (lf 12953526433) (lf 117659421818926) (lf 12953526433) (lf 12953526433)) (node (lf 16040911047) (lf 860288694903832612) (lf 16040911047) (lf 16040911047)) (node (lf 3375389) (lf 9002956940865608237068) (lf 3375389) (lf 3375389))) (node (node (lf 1269903) (lf 1135026965952036954) (lf 1269903) (lf 1269903)) (node (lf 7315431437) (lf 1008911876090232876) (lf 7315431437) (lf 7315431437)) (node (lf 62129722695761) (lf 990899676537126980) (lf 62129722695761) (lf 62129722695761)) (node (lf 3195211) (lf 7748524305053594992660) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13356032135) (lf 878285499884830736) (lf 828753594659766310) (lf 13356032135)) (node (lf 131403384938639) (lf 1080947480969052184) (lf 131403384938639) (lf 131403384938639)) (node (lf 104575551798932480008470554) (lf 8855446074954330406990) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 17249018089) (lf 9002677715489687502856) (lf 17249018089) (lf 17249018089))) (node (node (lf 720655664502898824) (lf 13087653934) (lf 120952453726256) (lf 720655664502898824)) (node (lf 3825655833) (lf 131948911886364) (lf 3825655833) (lf 3825655833)) (node (lf 843843) (lf 882782499154460684) (lf 843843) (lf 843843)) (node (lf 2023615) (lf 6789167508031340363788) (lf 2023615) (lf 2023615))) (node (node (lf 10268893321) (lf 1008908582051905594) (lf 9003074065242245660740) (lf 10268893321)) (node (lf 12027736550504854511682) (lf 136351925076026) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712081641) (lf 1098968476817285156) (lf 16712081641) (lf 16712081641)) (node (lf 3326245) (lf 7748371182666264117268) (lf 3326245) (lf 3326245))) (node (node (lf 4362346513) (lf 8264825971336519286800) (lf 4362346513) (lf 4362346513)) (node (lf 999912930287337614) (lf 1117015860944044076) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1990771) (lf 1044943972181205062) (lf 1990771) (lf 1990771)) (node (lf 3162451) (lf 9003056024455457079316) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 945846087204601892) (lf 1335431)) (node (lf 10773348923200854310916) (lf 136349106503696) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 102158438002440724053245970) (lf 9150593962542034059310) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121131109) (lf 127556167467088) (lf 8121131109) (lf 8121131109))) (node (node (lf 13624270987) (lf 1080953530431176720) (lf 93463857463338) (lf 13624270987)) (node (lf 11216124835161333661712) (lf 981868287690637336) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6241869909) (lf 9150666042126304673878) (lf 6241869909) (lf 6241869909)) (node (lf 68727732084845) (lf 7748515291257270468616) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1677893651) (lf 100066497314860) (lf 9003056040948131495986) (lf 1677893651)) (node (lf 11585104751532957909018) (lf 136347495596060) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7852597349) (lf 81370236190740) (lf 7852597349) (lf 7852597349)) (node (lf 17249018081) (lf 7231952416195958210572) (lf 17249018081) (lf 17249018081))) (node (node (lf 14698111123) (lf 963883583041880142) (lf 1099005860212703312) (lf 14698111123)) (node (lf 6107553867) (lf 16643981396) (lf 6107553867) (lf 6107553867)) (node (lf 68726792429613) (lf 6375997488) (lf 68726792429613) (lf 68726792429613)) (node (lf 3359031) (lf 945837291111579668) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 3457393) (lf 8117396144929766834212) (lf 2483200005)) (node (lf 1400875) (lf 864770298930003984) (lf 1400875) (lf 1400875)) (node (lf 64327672045637) (lf 8265069192104676802624) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130803) (lf 1099000919389798492) (lf 16712130803) (lf 16712130803))) (node (node (lf 1171471) (lf 981891931351760920) (lf 1098971775352045610) (lf 1171471)) (node (lf 7852154917) (lf 963853888913047576) (lf 7852154917) (lf 7852154917)) (node (lf 105181121531399715726983196) (lf 129755190755423) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 17249050861) (lf 6272559594774731063308) (lf 17249050861) (lf 17249050861))) (node (node (lf 1677910035) (lf 136352529055788) (lf 1044936275599687736) (lf 1677910035)) (node (lf 516155) (lf 688172) (lf 516155) (lf 516155)) (node (lf 15369543845) (lf 1004423673115541524) (lf 15369543845) (lf 15369543845)) (node (lf 3326217) (lf 9002902897670079692812) (lf 3326217) (lf 3326217))) (node (node (lf 221207) (lf 138551552344148) (lf 221207) (lf 221207)) (node (lf 5033730061) (lf 864786790262095916) (lf 5033730061) (lf 5033730061)) (node (lf 16175194319) (lf 1062947375842844722) (lf 16175194319) (lf 16175194319)) (node (lf 3178821) (lf 7748461254658811691028) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543577607) (lf 3441021) (lf 9002920925262728740900) (lf 1543577607)) (node (lf 59926672416805) (lf 8265123208911926280208) (lf 59926672416805) (lf 59926672416805)) (node (lf 15101255833) (lf 9298167925027583557696) (lf 15101255833) (lf 15101255833)) (node (lf 13872528070710259417144) (lf 9002641686692668473352) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1187857) (lf 119857706909724) (lf 909834881834975280) (lf 1187857)) (node (lf 135802102669479) (lf 688156) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843297) (lf 945860934235734024) (lf 1843297) (lf 1843297)) (node (lf 974943) (lf 7305649320498383061004) (lf 974943) (lf 974943))) (node (node (lf 13745439023113) (lf 1008906383028650038) (lf 945863679390908484) (lf 13745439023113)) (node (lf 581699) (lf 138550143057966) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 1004411579561197604) (lf 15503777959) (lf 15503777959)) (node (lf 3490077) (lf 8707908114877520871436) (lf 3490077) (lf 3490077))) (node (node (lf 1826967) (lf 1117015865977405536) (lf 1826967) (lf 1826967)) (node (lf 12249124504285399777292) (lf 1080977167783411756) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 62129454063665) (lf 1044957722250641476) (lf 62129454063665) (lf 62129454063665)) (node (lf 3391821) (lf 8117477200926966628372) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1188963496839159812) (lf 13087408144) (lf 8707664934791293583398) (lf 1188963496839159812)) (node (lf 1071961176664227982) (lf 95667712540696) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510733439131) (lf 981902372551442516) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445854497302812360888) (lf 7453223270889304653832) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 87970662170760) (lf 13087752250) (lf 1098993765584617520) (lf 87970662170760)) (node (lf 66524279136281) (lf 95663149137948) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925349) (lf 1004413776973873164) (lf 1925349) (lf 1925349)) (node (lf 2105473) (lf 9002776796880513089548) (lf 2105473) (lf 2105473))) (node (node (lf 101715094446217) (lf 927847087293972544) (lf 990902974870585418) (lf 101715094446217)) (node (lf 14430101703) (lf 119859653066816) (lf 14430101703) (lf 14430101703)) (node (lf 7315742763) (lf 1004403883113906214) (lf 7315742763) (lf 7315742763)) (node (lf 3326247) (lf 9002749779680795328532) (lf 3326247) (lf 3326247))) (node (node (lf 12953329817) (lf 864770297587531792) (lf 12953329817) (lf 12953329817)) (node (lf 6510223439) (lf 837765193840148526) (lf 6510223439) (lf 6510223439)) (node (lf 16577896691) (lf 1098987173548294214) (lf 16577896691) (lf 16577896691)) (node (lf 3391829) (lf 6789149506826970382372) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 6789167521225479897124) (lf 155653)) (node (lf 1335331) (lf 9664036880) (lf 1335331) (lf 1335331)) (node (lf 62127843434513) (lf 8043645202929371578414) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880243) (lf 945866978798223434) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268778629) (lf 837759150552727568) (lf 882796791798988838) (lf 10268778629)) (node (lf 35737416622097) (lf 10201235480) (lf 35737416622097) (lf 35737416622097)) (node (lf 138003407855771) (lf 1135026961187029076) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255135803) (lf 765686706665242632) (lf 8255135803) (lf 8255135803))) (node (node (lf 10134659219) (lf 1597524) (lf 1099008059235991600) (lf 10134659219)) (node (lf 106115288719513) (lf 105558753935388) (lf 106115288719513) (lf 106115288719513)) (node (lf 1990887) (lf 1004423672578670604) (lf 1990887) (lf 1990887)) (node (lf 8658034801) (lf 909804095509233676) (lf 8658034801) (lf 8658034801))) (node (node (lf 12416458905) (lf 981890282822516800) (lf 9002956974950468698186) (lf 12416458905)) (node (lf 1630405) (lf 13825114190) (lf 1630405) (lf 1630405)) (node (lf 15906726059) (lf 1062972118746890278) (lf 15906726059) (lf 15906726059)) (node (lf 3506477) (lf 6567806583544469602324) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335443) (lf 3539297) (lf 6789203550022498926628) (lf 1335443)) (node (lf 1368103) (lf 79170474704912) (lf 1368103) (lf 1368103)) (node (lf 1089990970954113218) (lf 8043744286519220420662) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104933028069) (lf 134148203995216) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1946263563) (lf 10939990040) (lf 9002812842170206535722) (lf 1946263563)) (node (lf 133603213631667) (lf 7084369463003828371480) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718605853) (lf 9298240000213807661152) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020088513050675347548) (lf 945830694042075144) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5704458261) (lf 113262784528428) (lf 7748515317645549535288) (lf 5704458261)) (node (lf 12550758555) (lf 1117010363385823260) (lf 12550758555) (lf 12550758555)) (node (lf 7852564549) (lf 882786897200971796) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 8707691942095406694412) (lf 3162371) (lf 3162371))) (node (node (lf 51129237020685) (lf 1080977173353726030) (lf 9003074085033454960744) (lf 51129237020685)) (node (lf 1053962173398212802) (lf 136353804124246) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1135039063399416036) (lf 129749620613168) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3391803) (lf 7231925398996240449556) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074084997) (lf 3375481) (lf 882795692287361060) (lf 11074084997)) (node (lf 1053944579064422562) (lf 8265069165716397735952) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1761367) (lf 1080969471202066496) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 1099005860212703327) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301985295) (lf 1116999920173121560) (lf 97861903990832) (lf 5301985295)) (node (lf 7852040213) (lf 9150548914451132366872) (lf 7852040213) (lf 7852040213)) (node (lf 16913244378) (lf 1004393985495842824) (lf 16913244378) (lf 16913244378)) (node (lf 16980484317) (lf 7748299120674179547148) (lf 16980484317) (lf 16980484317))) (node (node (lf 10268893331) (lf 107214061338670) (lf 8707854095871248138296) (lf 10268893331)) (node (lf 1564855) (lf 16643981356) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 1098983322371915796) (lf 7047274567) (lf 7047274567)) (node (lf 3522833) (lf 9002920912068589207564) (lf 3522833) (lf 3522833))) (node (node (lf 86441664369572614215221262) (lf 1117010368419266646) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7315529797) (lf 1008906378532012076) (lf 7315529797) (lf 7315529797)) (node (lf 16040911023) (lf 891820484734795844) (lf 16040911023) (lf 16040911023)) (node (lf 3162439) (lf 7305793440084505690132) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134560903) (lf 3408255) (lf 8117513238520078680100) (lf 10134560903)) (node (lf 1433647) (lf 9298275985030361579536) (lf 1433647) (lf 1433647)) (node (lf 1843353) (lf 981897974504915022) (lf 1843353) (lf 1843353)) (node (lf 136905775456441) (lf 7231790284410349322248) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 44533509398541) (lf 138549404860444) (lf 1098986069003108400) (lf 44533509398541)) (node (lf 7010591510958326464662) (lf 16643981340) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450596896) (lf 1062924286098661384) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105567) (lf 8707601870102859120652) (lf 2105567) (lf 2105567))) (node (node (lf 10330428900450345598996) (lf 864793393975787578) (lf 8117513256112264724548) (lf 10330428900450345598996)) (node (lf 1663171) (lf 131953610063926) (lf 1663171) (lf 1663171)) (node (lf 1621361843598311524) (lf 990882084351082532) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3473695) (lf 738671705970737172) (lf 3473695) (lf 3473695))) (node (node (lf 2214830105) (lf 684626310076760080) (lf 2214830105) (lf 2214830105)) (node (lf 100949364644900102929465358) (lf 131948912214060) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419347177) (lf 909835982755938374) (lf 141303419347177) (lf 141303419347177)) (node (lf 3490127) (lf 1062930883168305172) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 9002776810074652622884) (lf 1106053)) (node (lf 417827) (lf 105562780467216) (lf 417827) (lf 417827)) (node (lf 62128917192721) (lf 927837186387722286) (lf 62128917192721) (lf 62128917192721)) (node (lf 9224480056519836713138) (lf 1044957722653294666) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2885787659) (lf 927848735286345744) (lf 1098969576328790054) (lf 2885787659)) (node (lf 62126769446957) (lf 131951596797976) (lf 62126769446957) (lf 62126769446957)) (node (lf 9224371956933029609626) (lf 1117024657037197396) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980598971) (lf 74772159791112) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013723795) (lf 15033983072) (lf 8707755013380910923826) (lf 12013723795)) (node (lf 136352328261814) (lf 1135012667535654940) (lf 136352328261814) (lf 136352328261814)) (node (lf 1925315) (lf 1062972117002059788) (lf 1925315) (lf 1925315)) (node (lf 8657969217) (lf 1044912086343614476) (lf 8657969217) (lf 8657969217))) (node (node (lf 1946378259) (lf 1080969474624847936) (lf 1044950569250865232) (lf 1946378259)) (node (lf 1630345) (lf 131955220676686) (lf 1630345) (lf 1630345)) (node (lf 16846250155) (lf 882798991828877354) (lf 16846250155) (lf 16846250155)) (node (lf 3211569) (lf 8707628896098669903892) (lf 3211569) (lf 3211569)))) (node (node (node (lf 872488965) (lf 3178857) (lf 8117369123332002562084) (lf 872488965)) (node (lf 100617059360903) (lf 7084333429808762830864) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929206034056095482002) (lf 8855446061760190873654) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136355885498596) (lf 1062964968028889170) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 3020136461) (lf 878297595049787416) (lf 882798990822244394) (lf 3020136461)) (node (lf 1089973376620322978) (lf 8265006119719660945432) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8389402717) (lf 105014367084580) (lf 8389402717) (lf 8389402717)) (node (lf 139105067180253) (lf 9002956938666584981512) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 83572884127876) (lf 117660831105068) (lf 9002893914660080746552) (lf 83572884127876)) (node (lf 16980123835) (lf 1117015860944044060) (lf 16980123835) (lf 16980123835)) (node (lf 15638241477) (lf 909808494965243924) (lf 15638241477) (lf 15638241477)) (node (lf 3293443) (lf 882782498147827724) (lf 3293443) (lf 3293443))) (node (node (lf 10478164982626875817996) (lf 1135020368882270286) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8634058124478159274122) (lf 136354072559706) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 138554573168868) (lf 891817741525762098) (lf 138554573168868) (lf 138554573168868)) (node (lf 3375425) (lf 8560090972305744085012) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221601413) (lf 3506553) (lf 8707745998485074772004) (lf 13221601413)) (node (lf 26941055131685) (lf 981863889644453904) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134471) (lf 8265105220901695832128) (lf 14430134471) (lf 14430134471)) (node (lf 9150697582724241866934) (lf 6051162634893771505672) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892722831) (lf 102265520603164) (lf 891813885987192880) (lf 13892722831)) (node (lf 31339772796967) (lf 9150666008041444212760) (lf 31339772796967) (lf 31339772796967)) (node (lf 778331) (lf 882810539452432392) (lf 778331) (lf 778331)) (node (lf 1056879) (lf 9002677717688710758412) (lf 1056879) (lf 1056879))) (node (node (lf 12282159251) (lf 1008913530592428078) (lf 891820483728162884) (lf 12282159251)) (node (lf 11806492703664705568800) (lf 105564793733166) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040927463) (lf 1004393987374891044) (lf 16040927463) (lf 16040927463)) (node (lf 3424537) (lf 1062926485121794060) (lf 3424537) (lf 3424537))) (node (node (lf 1564833) (lf 1080983770423492698) (lf 1564833) (lf 1564833)) (node (lf 7315529741) (lf 927847081589604396) (lf 7315529741) (lf 7315529741)) (node (lf 62129856946281) (lf 107758515519556) (lf 62129856946281) (lf 62129856946281)) (node (lf 3293511) (lf 8117450179329202356244) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355835527) (lf 89619861889040) (lf 9003056033251550101540) (lf 13355835527)) (node (lf 96218744414351) (lf 864774695634042904) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398278219) (lf 8265105228598277226574) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712114409) (lf 8117233999950018412552) (lf 16712114409) (lf 16712114409))) (node (node (lf 82209907429036952849072136) (lf 11677319203) (lf 990902974870536240) (lf 82209907429036952849072136)) (node (lf 9076653868811560468630) (lf 5637505052) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843877) (lf 738667311078342668) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 9002758782482003574796) (lf 2056383) (lf 2056383))) (node (node (lf 84122774184073) (lf 102265520816186) (lf 9003002007648207601732) (lf 84122774184073)) (node (lf 15369543813) (lf 12482936890) (lf 15369543813) (lf 15369543813)) (node (lf 136905372803301) (lf 1062954526426628132) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195173) (lf 7305649324896429572116) (lf 3195173) (lf 3195173))) (node (node (lf 2214797329) (lf 7084234350616960499728) (lf 2214797329) (lf 2214797329)) (node (lf 131405532717199) (lf 1080981565829988396) (lf 131405532717199) (lf 131405532717199)) (node (lf 140753663541484) (lf 1004418178912763974) (lf 140753663541484) (lf 140753663541484)) (node (lf 3260753) (lf 8707854076080038838292) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1597573) (lf 3277149) (lf 891802890870849572) (lf 1597573)) (node (lf 1466531) (lf 119856431841296) (lf 1466531) (lf 1466531)) (node (lf 47834460741651) (lf 1116988373153251374) (lf 47834460741651) (lf 47834460741651)) (node (lf 68727597867093) (lf 115455096930384) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11476770955) (lf 981891930814890000) (lf 882798990016774186) (lf 11476770955)) (node (lf 11216124835161333678124) (lf 864774695634173976) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6510321755) (lf 8855446079352376918102) (lf 6510321755) (lf 6510321755)) (node (lf 16846250171) (lf 8707664918298619166728) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161436819) (lf 16644595832) (lf 9002956961756329164850) (lf 14161436819)) (node (lf 136352328261784) (lf 119852807913500) (lf 136352328261784) (lf 136352328261784)) (node (lf 8929278100447367282850) (lf 1004392886789505044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050849) (lf 8560090967907697573900) (lf 17249050849) (lf 17249050849))) (node (node (lf 6107127819) (lf 1135014321366990912) (lf 1062970465587003472) (lf 6107127819)) (node (lf 1908873) (lf 14630469716) (lf 1908873) (lf 1908873)) (node (lf 8389533805) (lf 1062942977796333610) (lf 8389533805) (lf 8389533805)) (node (lf 3391797) (lf 882786895388868628) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 7305739405685070168100) (lf 1409392645)) (node (lf 1035923583015338118) (lf 8855256889685120040976) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 64327135158341) (lf 9150666026733141884986) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147479) (lf 1062970465587028060) (lf 8121147479) (lf 8121147479))) (node (node (lf 9664831626) (lf 107212584943640) (lf 8707773023381373927466) (lf 9664831626)) (node (lf 3825623061) (lf 7896134288639582126104) (lf 3825623061) (lf 3825623061)) (node (lf 6241820701) (lf 107764958093380) (lf 6241820701) (lf 6241820701)) (node (lf 141304224719069) (lf 9003056017858387312648) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10000416900) (lf 123158389325868) (lf 8707773031077955321912) (lf 10000416900)) (node (lf 2064570) (lf 12482723884) (lf 2064570) (lf 2064570)) (node (lf 15906676901) (lf 945837291984273428) (lf 15906676901) (lf 15906676901)) (node (lf 3178761) (lf 8707745985290935238668) (lf 3178761) (lf 3178761))) (node (node (lf 270359) (lf 123158389325908) (lf 270359) (lf 270359)) (node (lf 5436432397) (lf 136355548954736) (lf 5436432397) (lf 5436432397)) (node (lf 7449731119) (lf 1044940128856637490) (lf 7449731119) (lf 7449731119)) (node (lf 3506497) (lf 7305739396888977145876) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7231862348606289805445) (lf 3375485) (lf 909817290051633188) (lf 7231862348606289805445)) (node (lf 59926403964965) (lf 1134986279256752144) (lf 59926403964965) (lf 59926403964965)) (node (lf 9076798001593970114710) (lf 8855419045659984740416) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259515496) (lf 630578719991365640) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13892706439) (lf 113260637044764) (lf 1044936275599491120) (lf 13892706439)) (node (lf 101717107957911) (lf 12482723868) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827035) (lf 1004411577682149384) (lf 1827035) (lf 1827035)) (node (lf 1007711) (lf 6567779557548658819084) (lf 1007711) (lf 1007711))) (node (node (lf 14429905047) (lf 927848737836482614) (lf 8117477227315245695044) (lf 14429905047)) (node (lf 17248559289) (lf 123156980039726) (lf 17248559289) (lf 17248559289)) (node (lf 16040911015) (lf 882810541331480612) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 8560280119092047478796) (lf 3391773) (lf 3391773))) (node (node (lf 1564827) (lf 1080987066810892384) (lf 1564827) (lf 1564827)) (node (lf 7315628045) (lf 1080969471201902636) (lf 7315628045) (lf 7315628045)) (node (lf 62129722695729) (lf 1004423676336767044) (lf 62129722695729) (lf 62129722695729)) (node (lf 3244363) (lf 8707754996888236507156) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 89619861569552) (lf 91264834207782) (lf 1122313)) (node (lf 855780147877691534) (lf 1116976278524887064) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 104576584825608357357961242) (lf 9150593980134220103758) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956185273) (lf 6272631650169745866760) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 720655664502898824) (lf 12215148598) (lf 127550328799280) (lf 720655664502898824)) (node (lf 8120639543) (lf 136347495268380) (lf 8120639543) (lf 8120639543)) (node (lf 843811) (lf 891789698409218060) (lf 843811) (lf 843811)) (node (lf 1958111) (lf 7231889365801174908940) (lf 1958111) (lf 1958111))) (node (node (lf 12416393367) (lf 1008913531397734458) (lf 990900775847329862) (lf 12416393367)) (node (lf 12027664488512300269574) (lf 113262583201856) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1117024664621465828) (lf 860285396503117862) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162407) (lf 8117306064141126238228) (lf 3162407) (lf 3162407))) (node (node (lf 6509830161) (lf 8855121781696298680336) (lf 6509830161) (lf 6509830161)) (node (lf 1071978770998050958) (lf 1135030259721961516) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679251) (lf 1044957722384859206) (lf 7852679251) (lf 7852679251)) (node (lf 3195219) (lf 9003074038853966594068) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1597575) (lf 3440993) (lf 990882084149395492) (lf 1597575)) (node (lf 11074289796) (lf 138548129792016) (lf 11074289796) (lf 11074289796)) (node (lf 102158438020455122562727954) (lf 9298276001523035996206) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121131093) (lf 127550328922192) (lf 8121131093) (lf 8121131093))) (node (node (lf 11476885643) (lf 1080971122617221136) (lf 990885382684278826) (lf 11476885643)) (node (lf 1466419) (lf 1008889885857513496) (lf 1466419) (lf 1466419)) (node (lf 68725718605909) (lf 9298276023513268551766) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658419804) (lf 9002893888271801679880) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1946329107) (lf 102265520603180) (lf 9003074055346641010738) (lf 1946329107)) (node (lf 11585104751532957843482) (lf 138546787287068) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7047258181) (lf 122605479002132) (lf 7047258181) (lf 7047258181)) (node (lf 17249018049) (lf 7453313345080875483148) (lf 17249018049) (lf 17249018049))) (node (node (lf 12550627467) (lf 981897981551394894) (lf 1099008059235991632) (lf 12550627467)) (node (lf 50033081278475) (lf 16912449620) (lf 50033081278475) (lf 50033081278475)) (node (lf 8389500973) (lf 120952655151152) (lf 8389500973) (lf 8389500973)) (node (lf 3424567) (lf 990873288056373268) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 8560118002699601379364) (lf 4630683653)) (node (lf 32438747504683) (lf 7896071233846752313360) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995510293) (lf 8855365002464456196160) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 1062977068226936936) (lf 16712130791) (lf 16712130791))) (node (node (lf 3154255887) (lf 1008895936929988632) (lf 8707908131370195288106) (lf 3154255887)) (node (lf 7852154901) (lf 981868287690965016) (lf 7852154901) (lf 7852154901)) (node (lf 139103322218715) (lf 860268901815189512) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050845) (lf 666609713886167052) (lf 17249050845) (lf 17249050845))) (node (node (lf 1677910023) (lf 138549404860460) (lf 1062950674377605176) (lf 1677910023)) (node (lf 516151) (lf 14362001452) (lf 516151) (lf 516151)) (node (lf 9003074085041038983332) (lf 1044916484390510612) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375377) (lf 909804095912099852) (lf 3375377) (lf 3375377))) (node (node (lf 221199) (lf 981902379597906006) (lf 221199) (lf 221199)) (node (lf 7315628107) (lf 1080959575597105196) (lf 7315628107) (lf 7315628107)) (node (lf 16175194287) (lf 1098983324385181746) (lf 16175194287) (lf 16175194287)) (node (lf 3195205) (lf 8117396136133673811988) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617319431) (lf 3506557) (lf 990882084149657636) (lf 2617319431)) (node (lf 59926672416781) (lf 8855446040869469945872) (lf 59926672416781) (lf 59926672416781)) (node (lf 2040023) (lf 9150666030031676768320) (lf 2040023) (lf 2040023)) (node (lf 13872528070710125199416) (lf 6051198663690790535176) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 26939175854093) (lf 119859854393372) (lf 107757508788272) (lf 26939175854093)) (node (lf 135802102669463) (lf 14362001436) (lf 135802102669463) (lf 135802102669463)) (node (lf 12987084341976450695248) (lf 990896930509520904) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 115457138689183988937637950) (lf 7453223273088327909388) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 18143619751945) (lf 1008913531129298998) (lf 990899676335702084) (lf 18143619751945)) (node (lf 614467) (lf 105565330604086) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 909817291058266148) (lf 1908841) (lf 1908841)) (node (lf 3522845) (lf 9003056020057410568204) (lf 3522845) (lf 3522845))) (node (node (lf 1564815) (lf 1135030262339436640) (lf 1564815) (lf 1564815)) (node (lf 12249124504285802430476) (lf 1117005965339246636) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 111225898279995991999184976) (lf 1062957271447494724) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3457357) (lf 9002920916466635718676) (lf 3457357) (lf 3457357)))) (node (node (node (lf 84122371432583) (lf 89619861700624) (lf 9002812839971183280166) (lf 84122371432583)) (node (lf 8781505959233624260750) (lf 100065759117336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003542139083) (lf 1008923970718318676) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056315) (lf 738665111048454152) (lf 2056315) (lf 2056315))) (node (node (lf 87970662154376) (lf 12886237248) (lf 1062970465587003440) (lf 87970662154376)) (node (lf 4362543129) (lf 981880382318559260) (lf 4362543129) (lf 4362543129)) (node (lf 1990885) (lf 76972189941772) (lf 1990885) (lf 1990885)) (node (lf 8658067577) (lf 801717702841729036) (lf 8658067577) (lf 8658067577))) (node (node (lf 10268876937) (lf 927848738507571264) (lf 1044946171204337738) (lf 10268876937)) (node (lf 15503843527) (lf 123158187999296) (lf 15503843527) (lf 15503843527)) (node (lf 7181262891) (lf 1004410480183771174) (lf 7181262891) (lf 7181262891)) (node (lf 3375405) (lf 6567788569145960087572) (lf 3375405) (lf 3375405))) (node (node (lf 15100813465) (lf 79170474573840) (lf 15100813465) (lf 15100813465)) (node (lf 7583965263) (lf 9150422825756193669166) (lf 7583965263) (lf 7583965263)) (node (lf 16846332147) (lf 1098987168514957382) (lf 16846332147) (lf 16846332147)) (node (lf 3424597) (lf 747687703466000420) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 548869) (lf 3490135) (lf 7231889378995314442276) (lf 548869)) (node (lf 303139) (lf 95667175669776) (lf 303139) (lf 303139)) (node (lf 7584096337) (lf 8265006131814288850990) (lf 7584096337) (lf 7584096337)) (node (lf 16846315731) (lf 990902975072010314) (lf 16846315731) (lf 16846315731))) (node (node (lf 10268844169) (lf 864780748316999696) (lf 891803991053746214) (lf 10268844169)) (node (lf 62126769446959) (lf 117657945423896) (lf 62126769446959) (lf 62126769446959)) (node (lf 9224371956933029675210) (lf 1080987063388209236) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599027) (lf 8707628889501600137224) (lf 16980599027) (lf 16980599027))) (node (node (lf 10403094675) (lf 14362894422) (lf 828760193340211250) (lf 10403094675)) (node (lf 136902151184567) (lf 963875879145439260) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892547) (lf 1044912086343999500) (lf 1892547) (lf 1892547)) (node (lf 8658034785) (lf 76971183046668) (lf 8658034785) (lf 8658034785))) (node (node (lf 12416393353) (lf 981891934036115520) (lf 8707854105766852788298) (lf 12416393353)) (node (lf 15637995717) (lf 117661569302606) (lf 15637995717) (lf 15637995717)) (node (lf 16040943819) (lf 1098983323579875366) (lf 16040943819) (lf 16040943819)) (node (lf 3359023) (lf 6789167512429386874900) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597587) (lf 3162467) (lf 7231925407792333471780) (lf 1597587)) (node (lf 56628540203047) (lf 1008885487811002384) (lf 56628540203047) (lf 56628540203047)) (node (lf 981902380672499858) (lf 8265105215404137693238) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1135043461982863588) (lf 990907373118521426) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 24740957921293) (lf 13087473688) (lf 7231952432688632627242) (lf 24740957921293)) (node (lf 133602945163411) (lf 8855256894083166552088) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510321749) (lf 9298276037806919712880) (lf 6510321749) (lf 6510321749)) (node (lf 14020102025498824900700) (lf 990866690986868744) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1946329093) (lf 10939433004) (lf 8117450199120411656248) (lf 1946329093)) (node (lf 16845856939) (lf 1080983764853276700) (lf 16845856939) (lf 16845856939)) (node (lf 6778560549) (lf 1004410478975811604) (lf 6778560549) (lf 6778560549)) (node (lf 3187075) (lf 9002839847275296391180) (lf 3187075) (lf 3187075))) (node (node (lf 10477894764999764770828) (lf 1117005968225271886) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 981897982089117834) (lf 138552827412566) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131957302051044) (lf 860288695843356722) (lf 131957302051044) (lf 131957302051044)) (node (lf 3506491) (lf 7305712375291212873748) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221568645) (lf 3408249) (lf 7748515306650433257508) (lf 13221568645)) (node (lf 1053937981793255562) (lf 8855364976076177129488) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12617996332616565440534) (lf 1116998268757901376) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577781975) (lf 1099005867393450088) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956875) (lf 1135014318682636312) (lf 1062947375842476080) (lf 9731956875)) (node (lf 1387172460663029780) (lf 9298122867041077215256) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 16913268957) (lf 860280996443275272) (lf 16913268957) (lf 16913268957)) (node (lf 9445872513900345131228) (lf 8117234002149041668108) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10268893319) (lf 963877534318641198) (lf 8707908139066776682552) (lf 10268893319)) (node (lf 1564847) (lf 16912449580) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 1098959680724262932) (lf 7047274535) (lf 7047274535)) (node (lf 3326229) (lf 945832893065330700) (lf 3326229) (lf 3326229))) (node (node (lf 1319067) (lf 1135024766928781398) (lf 1319067) (lf 1319067)) (node (lf 5436383245) (lf 1116992771199516716) (lf 5436383245) (lf 5436383245)) (node (lf 16040714415) (lf 1004411581708681284) (lf 16040714415) (lf 16040714415)) (node (lf 3211591) (lf 7453367392674450538516) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208302727) (lf 3441023) (lf 8707854084876131860516) (lf 11208302727)) (node (lf 26941189349415) (lf 10200776728) (lf 26941189349415) (lf 26941189349415)) (node (lf 16711950489) (lf 1008919572671791182) (lf 16711950489) (lf 16711950489)) (node (lf 16712130745) (lf 7453151213295266594824) (lf 16712130745) (lf 16712130745))) (node (node (lf 44533509398537) (lf 138551552344092) (lf 108857020432432) (lf 44533509398537)) (node (lf 9076653869361651925158) (lf 16912449564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17248821469) (lf 1098953083654496264) (lf 17248821469) (lf 17248821469)) (node (lf 2105535) (lf 9002749775282748817420) (lf 2105535) (lf 2105535))) (node (node (lf 10330428896601853558792) (lf 878307492936286266) (lf 8707809066472044118084) (lf 10330428896601853558792)) (node (lf 1728707) (lf 136351656640566) (lf 1728707) (lf 1728707)) (node (lf 1621361844068098148) (lf 1004423674189283364) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3490079) (lf 6567779561946705330196) (lf 3490079) (lf 3490079))) (node (node (lf 2214830097) (lf 83572547584016) (lf 2214830097) (lf 2214830097)) (node (lf 100949364644900102929432590) (lf 136347495596076) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153054011731837160) (lf 1004413780866187334) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3178833) (lf 1098959680724140052) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 801730896981262372) (lf 1138821)) (node (lf 1351843) (lf 113259361976336) (lf 1351843) (lf 1351843)) (node (lf 12396716473473078771728) (lf 9150512897748741242926) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007157) (lf 1062960569982378058) (lf 2007157) (lf 2007157))) (node (node (lf 5033517067) (lf 107212048072720) (lf 9003074048749571244070) (lf 5033517067)) (node (lf 62125695672337) (lf 136349643374616) (lf 62125695672337) (lf 62125695672337)) (node (lf 9224371956382669815962) (lf 1135039055815114836) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315739) (lf 1062924286098276360) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161207443) (lf 16107462768) (lf 9002902918560800620594) (lf 14161207443)) (node (lf 1116998273120780440) (lf 963883575726948380) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1925283) (lf 1098955282677751820) (lf 1925283) (lf 1925283)) (node (lf 8657838145) (lf 1062926485121531916) (lf 8657838145) (lf 8657838145))) (node (node (lf 1946378251) (lf 1080971125838446656) (lf 1062964968028782672) (lf 1946378251)) (node (lf 15637995657) (lf 136353267253326) (lf 15637995657) (lf 15637995657)) (node (lf 15772246187) (lf 93464864358442) (lf 15772246187) (lf 15772246187)) (node (lf 3244337) (lf 9002776801278559600660) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 3211625) (lf 8560090981101837107236) (lf 1409359877)) (node (lf 127005875364007) (lf 7895990169053459496976) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132995625029) (lf 9150666024534118629430) (lf 51132995625029) (lf 51132995625029)) (node (lf 138554908754148) (lf 1098993765584724050) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 79174300680324) (lf 878301993096364056) (lf 8707746001783609655338) (lf 79174300680324)) (node (lf 1089971177395601554) (lf 9150449835259330035736) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510321693) (lf 122606687084582) (lf 6510321693) (lf 6510321693)) (node (lf 16980599021) (lf 8707854069482969071624) (lf 16980599021) (lf 16980599021))) (node (node (lf 83572884127876) (lf 119857706909740) (lf 7748524324844804292664) (lf 83572884127876)) (node (lf 1573050) (lf 1117024657037197340) (lf 1573050) (lf 1573050)) (node (lf 15638241445) (lf 1004413777510744084) (lf 15638241445) (lf 15638241445)) (node (lf 3350935) (lf 7748515293456293724172) (lf 3350935) (lf 3350935))) (node (node (lf 10478164980977407000588) (lf 117660831105108) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5436432453) (lf 131956428636256) (lf 5436432453) (lf 5436432453)) (node (lf 1957999) (lf 1004411580500721714) (lf 1957999) (lf 1957999)) (node (lf 3408193) (lf 8707664924895688933396) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074183301) (lf 3539321) (lf 9002893903664964468772) (lf 11074183301)) (node (lf 26941055131661) (lf 1008885487811330064) (lf 26941055131661) (lf 26941055131661)) (node (lf 16577650899) (lf 8855401031261475225664) (lf 16577650899) (lf 16577650899)) (node (lf 2039929) (lf 6272523563778688778248) (lf 2039929) (lf 2039929))) (node (node (lf 11745222795) (lf 107214866432028) (lf 909828284765110320) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 360476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778327) (lf 882780300131205128) (lf 778327) (lf 778327)) (node (lf 1056863) (lf 6125057699778824273932) (lf 1056863) (lf 1056863))) (node (node (lf 14429642899) (lf 1080971124630487086) (lf 9002902928456405270596) (lf 14429642899)) (node (lf 11806492703664705503264) (lf 113261375242286) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16577798375) (lf 90166329212964) (lf 16577798375) (lf 16577798375)) (node (lf 3490073) (lf 1098955282677628940) (lf 3490073) (lf 3490073))) (node (node (lf 1826977) (lf 1117012567442522202) (lf 1826977) (lf 1826977)) (node (lf 7315628101) (lf 105558753935404) (lf 7315628101) (lf 7315628101)) (node (lf 62129856913457) (lf 122608700489796) (lf 62129856913457) (lf 62129856913457)) (node (lf 3342663) (lf 8707745989688981749780) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208417415) (lf 10939293740) (lf 9003074047650059616292) (lf 11208417415)) (node (lf 131403384971431) (lf 963853888912588824) (lf 131403384971431) (lf 131403384971431)) (node (lf 50033349713947) (lf 9150548944137946316878) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905641238713) (lf 8559955857719852957704) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 79724190736521) (lf 11678277678) (lf 1062960569982206000) (lf 79724190736521)) (node (lf 1515577) (lf 117653515894812) (lf 1515577) (lf 1515577)) (node (lf 942181) (lf 1004393985764278284) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 765688905688498188) (lf 2023663) (lf 2023663))) (node (node (lf 10268893333) (lf 107214866645050) (lf 8707908145663846449220) (lf 10268893333)) (node (lf 125357547602052) (lf 123157785346106) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175145189) (lf 1062939679261450276) (lf 16175145189) (lf 16175145189)) (node (lf 3227941) (lf 7453223277486374420500) (lf 3227941) (lf 3227941))) (node (node (lf 4362346521) (lf 7600743184681767469072) (lf 4362346521) (lf 4362346521)) (node (lf 131405532684431) (lf 1008926169741606956) (lf 131405532684431) (lf 131405532684431)) (node (lf 140753663541480) (lf 990900776048754758) (lf 140753663541480) (lf 140753663541480)) (node (lf 3293521) (lf 9003001981259928535060) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 909817289648767012) (lf 1138823)) (node (lf 1351717) (lf 123154966773776) (lf 1351717) (lf 1351717)) (node (lf 102158438020456222141603906) (lf 8855401021365870575662) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389599349) (lf 120952655151184) (lf 8389599349) (lf 8389599349))) (node (node (lf 13624254603) (lf 1008895936393117712) (lf 891806189405732906) (lf 13624254603)) (node (lf 11216124826914795126800) (lf 927825091356885016) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 68725987057755) (lf 9150593984532266614870) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846119099) (lf 9002812823478508863496) (lf 16846119099) (lf 16846119099))) (node (node (lf 7748434236364146507923) (lf 16913031292) (lf 9003001997752602951730) (lf 7748434236364146507923)) (node (lf 1531963) (lf 123151745450012) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 860278798225293332) (lf 1876069) (lf 1876069)) (node (lf 17249050817) (lf 8707664920497642422284) (lf 17249050817) (lf 17249050817))) (node (node (lf 6107389979) (lf 113260637093966) (lf 1098999263142838352) (lf 6107389979)) (node (lf 127556637982856) (lf 15033172052) (lf 127556637982856) (lf 127556637982856)) (node (lf 68727060930605) (lf 105015708942384) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424565) (lf 909808493555744788) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3375473) (lf 7453313358275015016484) (lf 2483134469)) (node (lf 1035927981061849222) (lf 9150404794865009737744) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 46734814781461) (lf 927847081992372288) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 1062972122370768988) (lf 8121147447) (lf 8121147447))) (node (node (lf 9463480452) (lf 963859940656201752) (lf 990885382684540970) (lf 9463480452)) (node (lf 7852204083) (lf 8265069170114444247064) (lf 7852204083) (lf 7852204083)) (node (lf 68725718556701) (lf 122608834625599) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050869) (lf 9003074032256896827400) (lf 17249050869) (lf 17249050869))) (node (node (lf 10201768068) (lf 131952334995500) (lf 945857082321141816) (lf 10201768068)) (node (lf 2064576) (lf 12885426220) (lf 2064576) (lf 2064576)) (node (lf 16443547845) (lf 1004418175557320724) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 9002893890470824935436) (lf 3211529) (lf 3211529))) (node (node (lf 270351) (lf 131954482479188) (lf 270351) (lf 270351)) (node (lf 6241738821) (lf 138554572243056) (lf 6241738821) (lf 6241738821)) (node (lf 16175194347) (lf 1044957721042681906) (lf 16175194347) (lf 16175194347)) (node (lf 3522881) (lf 7453313349478921994260) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 3391869) (lf 8117477209723059650596) (lf 1105927)) (node (lf 59926403964941) (lf 8265105194513416765456) (lf 59926403964941) (lf 59926403964941)) (node (lf 1843415) (lf 8855446067257749012544) (lf 1843415) (lf 1843415)) (node (lf 13872528070710259515448) (lf 8117197971152999383048) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13892968591) (lf 113262784528412) (lf 1062950674377408560) (lf 13892968591)) (node (lf 135802102669491) (lf 12885426204) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827031) (lf 909832137216704520) (lf 1827031) (lf 1827031)) (node (lf 1007679) (lf 6789140486433576091660) (lf 1007679) (lf 1007679))) (node (node (lf 7896026202252887867526) (lf 107214598209590) (lf 8707773037675025088580) (lf 7896026202252887867526)) (node (lf 1153027620231119008) (lf 131953073193006) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781959) (lf 882795693293994020) (lf 16577781959) (lf 16577781959)) (node (lf 3440925) (lf 8707854071681992327180) (lf 3440925) (lf 3440925))) (node (node (lf 1826971) (lf 1080987068958376032) (lf 1826971) (lf 1826971)) (node (lf 12249052440094292082700) (lf 113255335444524) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 62129722499121) (lf 1044942878508122180) (lf 62129722499121) (lf 62129722499121)) (node (lf 3260747) (lf 9002902902068126203924) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1188959098322862084) (lf 107212047613968) (lf 1062940778772693030) (lf 1188959098322862084)) (node (lf 1071961176664260774) (lf 1134990677302804504) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 104576584825608357357895706) (lf 9298167932724164952142) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018041) (lf 738665108900970504) (lf 17249018041) (lf 17249018041))) (node (node (lf 79724123619464) (lf 13087719478) (lf 129749620490288) (lf 79724123619464)) (node (lf 35737953558553) (lf 864786790262095900) (lf 35737953558553) (lf 35737953558553)) (node (lf 106994141370981130044981282) (lf 1004411577950584844) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958079) (lf 765688907835981836) (lf 1958079) (lf 1958079))) (node (node (lf 88520954912905) (lf 1116999922454822970) (lf 1098987168514834502) (lf 88520954912905)) (node (lf 12027736546106338197510) (lf 12885590080) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 1004400584578973734) (lf 1925227) (lf 1925227)) (node (lf 3227943) (lf 8560027921910960783380) (lf 3227943) (lf 3227943))) (node (node (lf 6510092321) (lf 9150269686876188377104) (lf 6510092321) (lf 6510092321)) (node (lf 1071978770998018190) (lf 1117024657037197356) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679219) (lf 1062958370959122502) (lf 7852679219) (lf 7852679219)) (node (lf 3227987) (lf 747687701318516772) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1204363) (lf 3473761) (lf 1044925280483147812) (lf 1204363)) (node (lf 15302172834) (lf 783705503087034384) (lf 15302172834) (lf 15302172834)) (node (lf 102158438020456222074355730) (lf 9150449851752004452406) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389566565) (lf 127558314950736) (lf 8389566565) (lf 8389566565))) (node (node (lf 13624369291) (lf 1116999919636250640) (lf 1044928579018031146) (lf 13624369291)) (node (lf 3959873587) (lf 1080947480969183256) (lf 3959873587) (lf 3959873587)) (node (lf 51133398294557) (lf 9150593986731289870426) (lf 51133398294557) (lf 51133398294557)) (node (lf 14020102025499227619436) (lf 9002902895471056437256) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1946361877) (lf 105564055535660) (lf 7305793459875714990136) (lf 1946361877)) (node (lf 12550824107) (lf 981902372551442460) (lf 12550824107) (lf 12550824107)) (node (lf 7047258149) (lf 860285395295158292) (lf 7047258149) (lf 7047258149)) (node (lf 17248952545) (lf 828739302619283468) (lf 17248952545) (lf 17248952545))) (node (node (lf 14698111115) (lf 1008919577168183374) (lf 8707854110164899299410) (lf 14698111115)) (node (lf 99740291233317385788735498) (lf 119861129461846) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104396091627) (lf 122610311200816) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506487) (lf 1062930883168043028) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630814725) (lf 3506545) (lf 8707691955289546227748) (lf 4630814725)) (node (lf 58827831894059) (lf 8855301925681393827856) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327672045589) (lf 963875879145603136) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130775) (lf 1062977062656868447) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301739535) (lf 1008913529116033048) (lf 9003074050948594499626) (lf 5301739535)) (node (lf 3825508373) (lf 1008889885857841176) (lf 3825508373) (lf 3825508373)) (node (lf 138553499295962) (lf 666607518017028104) (lf 138553499295962) (lf 138553499295962)) (node (lf 139104664527069) (lf 6567707499954620760076) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3691192343) (lf 878301994572759086) (lf 1098979471933440056) (lf 3691192343)) (node (lf 516143) (lf 14630469676) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 1044957719029415956) (lf 1892455) (lf 1892455)) (node (lf 3408145) (lf 7748542315054057996300) (lf 3408145) (lf 3408145))) (node (node (lf 778267) (lf 1008923975214694486) (lf 778267) (lf 778267)) (node (lf 6241738765) (lf 1116988373152940076) (lf 6241738765) (lf 6241738765)) (node (lf 16040943823) (lf 1004411580903374904) (lf 16040943823) (lf 16040943823)) (node (lf 3260741) (lf 8560117993903508357140) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764803079) (lf 3539325) (lf 1044925280483409956) (lf 4764803079)) (node (lf 59926403915789) (lf 9150593946049359642640) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761433) (lf 9298239982621621616704) (lf 1761433) (lf 1761433)) (node (lf 16712130805) (lf 666607514862911496) (lf 16712130805) (lf 16712130805))) (node (node (lf 26939175854089) (lf 123156241842204) (lf 945863679390810160) (lf 26939175854089)) (node (lf 100617327796375) (lf 14630469660) (lf 100617327796375) (lf 100617327796375)) (node (lf 12986944728738600452128) (lf 1004423672310235144) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105595) (lf 738667310071709708) (lf 2105595) (lf 2105595))) (node (node (lf 31337759285257) (lf 1080971125167358006) (lf 1044942872669454404) (lf 31337759285257)) (node (lf 680003) (lf 12214501430) (lf 680003) (lf 680003)) (node (lf 13282196226605860044900) (lf 105014366961700) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359007) (lf 9003074034455920082956) (lf 3359007) (lf 3359007))) (node (node (lf 1826959) (lf 1135030264486920288) (lf 1826959) (lf 1826959)) (node (lf 1695823) (lf 117653516222508) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991998988336) (lf 1062972120760156228) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3359055) (lf 945837291111841812) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9731907719) (lf 107212047745040) (lf 7231952430489609371686) (lf 9731907719)) (node (lf 35737416622125) (lf 102264782405656) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510733373595) (lf 1080981565829988436) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615707) (lf 8117306057544056471560) (lf 8389615707) (lf 8389615707))) (node (node (lf 1204243) (lf 13087801408) (lf 1098999263142838320) (lf 1204243)) (node (lf 8120705081) (lf 1008901980485435420) (lf 8120705081) (lf 8120705081)) (node (lf 1876163) (lf 122604942393356) (lf 1876163) (lf 1876163)) (node (lf 8658067569) (lf 828739301008605196) (lf 8658067569) (lf 8658067569))) (node (node (lf 12416393365) (lf 107215269298240) (lf 1062960569982255178) (lf 12416393365)) (node (lf 13893165191) (lf 131954281152576) (lf 13893165191) (lf 13893165191)) (node (lf 16040960235) (lf 1004411579695415334) (lf 16040960235) (lf 16040960235)) (node (lf 3391789) (lf 8707610881700160389140) (lf 3391789) (lf 3391789))) (node (node (lf 12953329809) (lf 963849490866077712) (lf 12953329809) (lf 12953329809)) (node (lf 5436465169) (lf 7600923345159537033262) (lf 5436465169) (lf 5436465169)) (node (lf 16443662547) (lf 1099000917913403462) (lf 16443662547) (lf 16443662547)) (node (lf 3539285) (lf 8707610890496253411364) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 155655) (lf 3539287) (lf 765702101975515172) (lf 155655)) (node (lf 319523) (lf 100065222246416) (lf 319523) (lf 319523)) (node (lf 6510223377) (lf 8855301942174068244526) (lf 6510223377) (lf 6510223377)) (node (lf 16846315699) (lf 1004423676739420234) (lf 16846315699) (lf 16846315699))) (node (node (lf 684626317392527492) (lf 878307490117713936) (lf 909818389563260966) (lf 684626317392527492)) (node (lf 62125695688721) (lf 119856968712216) (lf 62125695688721) (lf 62125695688721)) (node (lf 8191345281055680184474) (lf 1117015860944044116) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599019) (lf 801715503818473480) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013707411) (lf 14631329882) (lf 7453367409167124955186) (lf 12013707411)) (node (lf 136902151184537) (lf 1008911876090232860) (lf 136902151184537) (lf 136902151184537)) (node (lf 1892515) (lf 1044957718492545036) (lf 1892515) (lf 1892515)) (node (lf 8658034753) (lf 945832893065068556) (lf 8658034753) (lf 8658034753))) (node (node (lf 6789122479188201341064) (lf 1008911880586788928) (lf 9003002010946742485066) (lf 6789122479188201341064)) (node (lf 13356277897) (lf 119860592590926) (lf 13356277897) (lf 13356277897)) (node (lf 16040943787) (lf 1099000915765919782) (lf 16040943787) (lf 16040943787)) (node (lf 3408175) (lf 7453250299084138692628) (lf 3408175) (lf 3408175)))) (node (node (node (lf 7158066364012550996100) (lf 3195235) (lf 7305712384087305895972) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 1080943082922672144) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1089988771729391762) (lf 8855401025763917086774) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135043461982863588) (lf 1044950569250971730) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1946296333) (lf 89620398571544) (lf 8707691958588081111082) (lf 1946296333)) (node (lf 133603213598867) (lf 9150404799263056248856) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725987057749) (lf 105012756471820) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067245805) (lf 1062924286098538504) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5704491029) (lf 13086916652) (lf 8560172056890246201400) (lf 5704491029)) (node (lf 102816351084699) (lf 1135026961187029020) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906709733) (lf 891794096455729172) (lf 15906709733) (lf 15906709733)) (node (lf 3219847) (lf 7305793435686459179020) (lf 3219847) (lf 3219847))) (node (node (lf 85837127537679366701088780) (lf 1117005970372755534) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1053955576127045770) (lf 123159932829786) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 138554573168874) (lf 882810542271004722) (lf 138554573168874) (lf 138554573168874)) (node (lf 3522875) (lf 801722102901522452) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000375941) (lf 3424633) (lf 8117450188125295378468) (lf 10000375941)) (node (lf 1053944578863022218) (lf 9150512881256066826256) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12618104422856248672278) (lf 1135012667535818816) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781943) (lf 1099008059235991647) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956871) (lf 1597468) (lf 1098976173398310960) (lf 9731956871)) (node (lf 1387172460662915092) (lf 8265123213309972791320) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 1826911) (lf 860285394489851912) (lf 1826911) (lf 1826911)) (node (lf 1056891) (lf 8559955859918876213260) (lf 1056891) (lf 1056891))) (node (node (lf 12282175639) (lf 981891932828155950) (lf 9003074058645175894072) (lf 12282175639)) (node (lf 1581121) (lf 100067235512366) (lf 1581121) (lf 1581121)) (node (lf 7986798663) (lf 1099000914557960212) (lf 7986798663) (lf 7986798663)) (node (lf 3375385) (lf 990868890010124300) (lf 3375385) (lf 3375385))) (node (node (lf 1319063) (lf 1008926174237950042) (lf 1319063) (lf 1319063)) (node (lf 7315628113) (lf 1135007169977434156) (lf 7315628113) (lf 7315628113)) (node (lf 8855513644349823500462) (lf 909834883244310596) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3227975) (lf 882786896194338836) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355786375) (lf 3473791) (lf 9003001990056021557284) (lf 13355786375)) (node (lf 91277957943850287122169870) (lf 83565836730392) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 2039961) (lf 1080977167783460942) (lf 2039961) (lf 2039961)) (node (lf 17249018101) (lf 666607517010395144) (lf 17249018101) (lf 17249018101))) (node (node (lf 82209907356971112272592904) (lf 1335340) (lf 1062958370958917680) (lf 82209907356971112272592904)) (node (lf 9076653869361651925142) (lf 105557411594268) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304993) (lf 666609717040283660) (lf 15101304993) (lf 15101304993)) (node (lf 2056439) (lf 7231871351402665394188) (lf 2056439) (lf 2056439))) (node (node (lf 10330428900450345598984) (lf 927843788759089210) (lf 9002956971651933814852) (lf 10330428900450345598984)) (node (lf 1613893) (lf 138550679928886) (lf 1613893) (lf 1613893)) (node (lf 136905372803303) (lf 1044940127917113380) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522847) (lf 6789140490831622602772) (lf 3522847) (lf 3522847))) (node (node (lf 4362346525) (lf 684626311150501904) (lf 4362346525) (lf 4362346525)) (node (lf 131405532717255) (lf 138546787287084) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153054011731837160) (lf 108858027147334) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3211601) (lf 8117513229723985657876) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 828752495148138532) (lf 1204357)) (node (lf 1368227) (lf 9664364560) (lf 1368227) (lf 1368227)) (node (lf 1728595) (lf 981880382318870574) (lf 1728595) (lf 1728595)) (node (lf 66528306159701) (lf 1062972121162809418) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9597722763) (lf 963877532305375248) (lf 801734195516145706) (lf 9597722763)) (node (lf 62126769446929) (lf 138548666662936) (lf 62126769446929) (lf 62126769446929)) (node (lf 1810525) (lf 8265123247394833252438) (lf 1810525) (lf 1810525)) (node (lf 16846315707) (lf 1098953083654111240) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013756563) (lf 16107044931) (lf 9002920932959310135346) (lf 12013756563)) (node (lf 136351858475160) (lf 1008919572671741980) (lf 136351858475160) (lf 136351858475160)) (node (lf 1990851) (lf 860277698713649172) (lf 1990851) (lf 1990851)) (node (lf 17249050873) (lf 1098955282677366796) (lf 17249050873) (lf 17249050873))) (node (node (lf 3959660571) (lf 1116999922857476160) (lf 1098993765584617552) (lf 3959660571)) (node (lf 1908933) (lf 138552290541646) (lf 1908933) (lf 1908933)) (node (lf 1941613) (lf 990885382885965866) (lf 1941613) (lf 1941613)) (node (lf 3309873) (lf 801722100888240148) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483101701) (lf 3309929) (lf 9002812838871671652388) (lf 2483101701)) (node (lf 819750800901554310) (lf 8855220860888101011472) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 64327672045651) (lf 8855301948771138011194) (lf 64327672045651) (lf 64327672045651)) (node (lf 138555110105316) (lf 1044956066809110620) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 79174300680324) (lf 878307490654584856) (lf 8707755008982864412714) (lf 79174300680324)) (node (lf 1089973376418857106) (lf 9298023787849274884120) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725987057693) (lf 105015306608690) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599005) (lf 9003001974662858768392) (lf 16980599005) (lf 16980599005))) (node (node (lf 10201768082) (lf 119859854393388) (lf 9002902921859335503928) (lf 10201768082)) (node (lf 16913006778) (lf 11677319212) (lf 16913006778) (lf 16913006778)) (node (lf 16443613413) (lf 81370236452884) (lf 16443613413) (lf 16443613413)) (node (lf 3482023) (lf 8117450174931155845132) (lf 3482023) (lf 3482023))) (node (node (lf 10478164982626875768844) (lf 119859854393428) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 6241787979) (lf 136354475212896) (lf 6241787979) (lf 6241787979)) (node (lf 7584211023) (lf 909824987639660594) (lf 7584211023) (lf 7584211023)) (node (lf 3440961) (lf 9002812830075578630164) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 891802891542118436) (lf 13221666949)) (node (lf 59926672416811) (lf 1080943082922999824) (lf 59926672416811) (lf 59926672416811)) (node (lf 14430134423) (lf 9298122889031309770816) (lf 14430134423) (lf 14430134423)) (node (lf 70926621122665) (lf 630578717843881992) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13892706443) (lf 105564055535644) (lf 101160438923312) (lf 13892706443)) (node (lf 93696104730989123407757334) (lf 11677319196) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778319) (lf 891817738707189768) (lf 778319) (lf 778319)) (node (lf 1007735) (lf 6272631652368769122316) (lf 1007735) (lf 1007735))) (node (node (lf 12282159239) (lf 1116999921649516590) (lf 909834882237677636) (lf 12282159239)) (node (lf 96718788228421268019740704) (lf 11677630510) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15638257831) (lf 860285396368900132) (lf 15638257831) (lf 15638257831)) (node (lf 3522841) (lf 8117513225325939146764) (lf 3522841) (lf 3522841))) (node (node (lf 1269911) (lf 1135026963804553306) (lf 1269911) (lf 1269911)) (node (lf 6241689613) (lf 981890277923356716) (lf 6241689613) (lf 6241689613)) (node (lf 70926084186217) (lf 945863680263340100) (lf 70926084186217) (lf 70926084186217)) (node (lf 3162443) (lf 9002893894868871446548) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355901063) (lf 123156241842243) (lf 765703199339659302) (lf 13355901063)) (node (lf 131403384971407) (lf 1008889885857382424) (lf 131403384971407) (lf 131403384971407)) (node (lf 67626072694811) (lf 9298122896727891165262) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712114361) (lf 8707529810309797806088) (lf 16712114361) (lf 16712114361))) (node (node (lf 88520417976457) (lf 11677491246) (lf 115454224498736) (lf 88520417976457)) (node (lf 4362543159) (lf 123151745122332) (lf 4362543159) (lf 4362543159)) (node (lf 942183) (lf 801717705861644300) (lf 942183) (lf 942183)) (node (lf 2023647) (lf 6567806579146423091212) (lf 2023647) (lf 2023647))) (node (node (lf 101715094462601) (lf 981886984287633466) (lf 9003056050843736145988) (lf 101715094462601)) (node (lf 1630279) (lf 131953878499386) (lf 1630279) (lf 1630279)) (node (lf 16712016101) (lf 1098983323445657636) (lf 16712016101) (lf 16712016101)) (node (lf 3309861) (lf 738671708118220820) (lf 3309861) (lf 3309861))) (node (node (lf 6509830169) (lf 684626313834856464) (lf 6509830169) (lf 6509830169)) (node (lf 1071978770998051014) (lf 1080987063388209196) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140753663525096) (lf 1004423676470984774) (lf 140753663525096) (lf 140753663525096)) (node (lf 3342673) (lf 8707908119275567382548) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 90165322580004) (lf 1204359)) (node (lf 3020201989) (lf 131951059927056) (lf 3020201989) (lf 3020201989)) (node (lf 102157552558725185994768402) (lf 9150566940944269787182) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528306045013) (lf 122610311200848) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 11476787339) (lf 1008913528579162128) (lf 909820588183650346) (lf 11476787339)) (node (lf 11216124835161333678096) (lf 83568521216024) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53332555816989) (lf 9298167937122211463254) (lf 53332555816989) (lf 53332555816989)) (node (lf 2072701) (lf 828737103596027912) (lf 2072701) (lf 2072701))) (node (node (lf 1220629) (lf 95668450738220) (lf 8707908135768241799218) (lf 1220629)) (node (lf 11584834533905444192282) (lf 131948912214044) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7315726437) (lf 1004393986301149204) (lf 7315726437) (lf 7315726437)) (node (lf 17249018097) (lf 9002812825677532119052) (lf 17249018097) (lf 17249018097))) (node (node (lf 12550627475) (lf 113262784577614) (lf 1062977062656868432) (lf 12550627475)) (node (lf 1663051) (lf 16107044948) (lf 1663051) (lf 1663051)) (node (lf 7584194605) (lf 107758515421232) (lf 7584194605) (lf 7584194605)) (node (lf 3506485) (lf 81369229557780) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630618117) (lf 3408241) (lf 828752496758816804) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 7600923328666862616592) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327135158293) (lf 7896134310629814681664) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 1098999263142862940) (lf 7986667575) (lf 7986667575))) (node (node (lf 9664831620) (lf 963877532842246168) (lf 1062942977796210730) (lf 9664831620)) (node (lf 3422855189) (lf 8855364980474223640600) (lf 3422855189) (lf 3422855189)) (node (lf 8389369885) (lf 120959097626716) (lf 8389369885) (lf 8389369885)) (node (lf 141304224653533) (lf 6051198665889813790732) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1237015) (lf 136350381572140) (lf 990893079265935416) (lf 1237015)) (node (lf 532543) (lf 13825065004) (lf 532543) (lf 532543)) (node (lf 16443547813) (lf 990873288258060308) (lf 16443547813) (lf 16443547813)) (node (lf 3293449) (lf 8117459182130410602508) (lf 3293449) (lf 3293449))) (node (node (lf 778273) (lf 136352529055828) (lf 778273) (lf 778273)) (node (lf 7315480645) (lf 138555109113976) (lf 7315480645) (lf 7315480645)) (node (lf 16175194343) (lf 1062954527366152242) (lf 16175194343) (lf 16175194343)) (node (lf 3547567) (lf 828743700665794580) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3416479) (lf 8707773020082839044132) (lf 1006706695)) (node (lf 26941055082509) (lf 8855401004873196158992) (lf 26941055082509) (lf 26941055082509)) (node (lf 16711950551) (lf 9150593972437638709312) (lf 16711950551) (lf 16711950551)) (node (lf 13872496543863466164280) (lf 8707493781512778776584) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7600842263877932630150) (lf 13086916636) (lf 1098979471933243440) (lf 7600842263877932630150)) (node (lf 101717107859607) (lf 13825064988) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827023) (lf 74773166686216) (lf 1827023) (lf 1827023)) (node (lf 974959) (lf 7231862344203410636812) (lf 974959) (lf 974959))) (node (node (lf 1253401) (lf 981891933365026870) (lf 9002920942854914785348) (lf 1253401)) (node (lf 565315) (lf 136351119769646) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 891802892548751396) (lf 16577781927) (lf 16577781927)) (node (lf 3473693) (lf 9003001976861882023948) (lf 3473693) (lf 3473693))) (node (node (lf 1237135) (lf 1117015863829921888) (lf 1237135) (lf 1237135)) (node (lf 12249124504285802479628) (lf 1008919572671741996) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 70926084153393) (lf 1044942872669577284) (lf 70926084153393) (lf 70926084153393)) (node (lf 3375437) (lf 7748542319452104507412) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1188963496369373188) (lf 10939924496) (lf 1098969576328527910) (lf 1188963496369373188)) (node (lf 1071961176664260750) (lf 10200907800) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510733439179) (lf 9150666037728258162766) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712016057) (lf 6567779555349635563528) (lf 16712016057) (lf 16712016057))) (node (node (lf 87970662170764) (lf 12483584058) (lf 134148203872304) (lf 87970662170764)) (node (lf 66524816023607) (lf 927837185984806940) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892581) (lf 909804096918732812) (lf 1892581) (lf 1892581)) (node (lf 9445859000902036996286) (lf 8707628891700623392780) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10805780629) (lf 1135014320964337722) (lf 945866977925791818) (lf 10805780629)) (node (lf 12027736550504384708614) (lf 117660629778496) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742795) (lf 860288695038050342) (lf 7315742795) (lf 7315742795)) (node (lf 3309863) (lf 8707601874500905631764) (lf 3309863) (lf 3309863))) (node (node (lf 10805780625) (lf 9663905808) (lf 10805780625) (lf 10805780625)) (node (lf 8781650092016033906830) (lf 1135043453861691436) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 1062972120894373958) (lf 7718199347) (lf 7718199347)) (node (lf 3277139) (lf 6567788577942053109796) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1335435) (lf 3490145) (lf 1062939679261065252) (lf 1335435)) (node (lf 125355399856260) (lf 864770297587662864) (lf 125355399856260) (lf 125355399856260)) (node (lf 133605361377491) (lf 8265069186607118663734) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389566549) (lf 129749620613200) (lf 8389566549) (lf 8389566549))) (node (node (lf 13624500363) (lf 1134996725959720976) (lf 1062942977795948586) (lf 13624500363)) (node (lf 92487031319406406267060242) (lf 1116976278525018136) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8389369947) (lf 9150666044325327929434) (lf 8389369947) (lf 8389369947)) (node (lf 14020102025499227619420) (lf 7748542312855034740744) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 46731190542357) (lf 107215269134380) (lf 7453367412465659838520) (lf 46731190542357)) (node (lf 12550824091) (lf 1008923970718318620) (lf 12550824091) (lf 12550824091)) (node (lf 7315693637) (lf 1004400583371014164) (lf 7315693637) (lf 7315693637)) (node (lf 17248952513) (lf 8117396131735627300876) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698373275) (lf 1008919579315667022) (lf 9003002015344788996178) (lf 14698373275)) (node (lf 129207314800843) (lf 123159664394326) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091621) (lf 127550328922160) (lf 139104396091621) (lf 139104396091621)) (node (lf 3522871) (lf 1098959680723877908) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9463472261) (lf 3539313) (lf 9002839860469435924516) (lf 9463472261)) (node (lf 102816082649227) (lf 9150449830861283524624) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135043605) (lf 981890277923520576) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130743) (lf 1062977070374420584) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301723147) (lf 1080953530968047640) (lf 828760191729549360) (lf 5301723147)) (node (lf 7852204069) (lf 8043744270026546003992) (lf 7852204069) (lf 7852204069)) (node (lf 15034196186) (lf 1004384089891045384) (lf 15034196186) (lf 15034196186)) (node (lf 16980549869) (lf 6789068428839538032652) (lf 16980549869) (lf 16980549869))) (node (node (lf 5838675991) (lf 878307492130979886) (lf 8117513249515194957880) (lf 5838675991)) (node (lf 1581247) (lf 15033172012) (lf 1581247) (lf 1581247)) (node (lf 7449944167) (lf 1062930883168428052) (lf 7449944167) (lf 7449944167)) (node (lf 3457297) (lf 8117477196528920117260) (lf 3457297) (lf 3457297))) (node (node (lf 188431) (lf 1008923977362178134) (lf 188431) (lf 188431)) (node (lf 7315480589) (lf 837769590141796396) (lf 7315480589) (lf 7315480589)) (node (lf 16040943791) (lf 101161445752888) (lf 16040943791) (lf 16040943791)) (node (lf 3293509) (lf 8707691946493453205524) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 1062939679261327396) (lf 4765048839)) (node (lf 11068532859376786292748) (lf 9150666003643397701648) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16711868569) (lf 9298276011418640646208) (lf 16711868569) (lf 16711868569)) (node (lf 136905775554745) (lf 6567707497755597504520) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 26939175837705) (lf 123158389325852) (lf 990899676335603760) (lf 26939175837705)) (node (lf 135801968418983) (lf 15033171996) (lf 135801968418983) (lf 135801968418983)) (node (lf 12987084341976450695200) (lf 1044909887320743944) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105591) (lf 8117306059743079727116) (lf 2105591) (lf 2105591))) (node (node (lf 84626873552489231146975240) (lf 1116999922186387510) (lf 1062957271447371844) (lf 84626873552489231146975240)) (node (lf 1614019) (lf 117659958689846) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860044900) (lf 90166329475108) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408159) (lf 6125057704176870785044) (lf 3408159) (lf 3408159))) (node (node (lf 8191210140627507527822) (lf 1117024662070427760) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 44535523139655) (lf 119852807913516) (lf 44535523139655) (lf 44535523139655)) (node (lf 111225898279995991730552880) (lf 1098986074036666436) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3408207) (lf 990873288056635412) (lf 3408207) (lf 3408207)))) (node (node (node (lf 84122371432581) (lf 878297594512916496) (lf 828753596270444582) (lf 84122371432581)) (node (lf 26941189365777) (lf 105563317338136) (lf 26941189365777) (lf 26941189365777)) (node (lf 138003542139035) (lf 1117010363385823316) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389615675) (lf 8707601867903835865096) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570207763) (lf 13826023502) (lf 1062977062656868400) (lf 5570207763)) (node (lf 8120639513) (lf 1116988373152940060) (lf 8120639513) (lf 8120639513)) (node (lf 1876131) (lf 945832893937762316) (lf 1876131) (lf 1876131)) (node (lf 8658067553) (lf 882782497342357516) (lf 8658067553) (lf 8658067553))) (node (node (lf 101715631349897) (lf 963875884313002048) (lf 1098989367538090058) (lf 101715631349897)) (node (lf 127008023109831) (lf 136352327729216) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846266603) (lf 1004413778718703654) (lf 16846266603) (lf 16846266603)) (node (lf 3440941) (lf 9002758786880050085908) (lf 3440941) (lf 3440941))) (node (node (lf 15100813457) (lf 1008885487810871312) (lf 15100813457) (lf 15100813457)) (node (lf 62128917192783) (lf 864786791604420654) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662515) (lf 111057050402890) (lf 16443662515) (lf 16443662515)) (node (lf 3359063) (lf 765702099828031524) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p35505 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8c400584f7043d4b56298836ca5a716742cf8512a5a306748e152cf8dee09c40ef52cd80e215641c052cb81a20334013436986ae0da2964c505003608ca963c4c90e1a137a213c365084d4a662549298a58b0d1406491c6a587079c0c781a8a58310dc8b152bd8e0a133495a84111012202c4308857102e200495e84dea57f063c26692b508222024405886110ae1d4440081a9257b06cc22352bb8e0a12a495792b983d24ade41181a90eb71edc3ad529983ea4a6295ac1950d061044239504583ee061a7b8cf71208a3da4218904689c7132427152b38b6e16d428952b19036211e4248846a55f13240f484a909bd4ab69568a7f05ee29ea956c30105f22d6a955c8a5060223f2954cb7516ee10445bc52a7988631342088c52a54b153c2b952a38082021a950c53924a54a7e7f6916b086a467a94ec6df0dce1b12213c609084d43e68718f9f086a43e2213c113084d2cae25984a516554a6e38891fb24fe144a94cc4c90e1a137c903834ca52f06442088470a52b0d8c2c68512a52707140e78186a523010c0328086a51f07340ec8186a51b0424214528b8026006c0435289a4fe4a0a943c017010d4a1626a84d108d14a0e0328234a503134c26a8422a4ff155c2a986f6a0c70d9408484269ee3418c7b8842d1ee5418e21d843520c547ee38891faa4fb0d94213527b8a8601742b1807724f320bc39bc8150e6d3ce679c8f4307be3d3293bd14d22ae0f7c8b05275841e153c11852738b1a027c12352718df6185434f4279868a09e2110c20d0a6e0882937c51b0ac549b613a92698b8616fc28943558e420d52933d26724d23cbc1db8f54a4d3499c93483b51e6549ae28d8368a4d30eec933cf411e7e0f34794526587920f141d99152a4c7498c74480e11df9498e07180e51ca1498637e869ea4bf0d042fd85ff065149761de83b922d11efe40a87be8437012410d525b82fa04ba92cc52f0d7e189a92bc6c10c5149563e087458f521d12929c05123651cc62ac8730a4a3049c0d4524f8a4e153c912524d8b620cf414380bb04cd20de42a8857106d492e06480f6a49316c42ca85dca48f1c041a5524589921c2420584e0a487489438786f6a4830d8426b84d5070119ce0ff80b68cc7198c33986f68f23213c3c840fb8b2e164c5f940f581f6072407a523f841a013410f523d819603ca91dc5130c421682215c11308550b3619d82cc8e6b1cd43dd52398a5a46ca901c337240548de1b0806b01aa0e0291ac2d10e6148ce2969231809246ca917c09507491e164308784a45b072c0ed80f2a457132427081a724532064913c8570ea51f3e3e787dca44b1a1c3428512a44707f405bc0c901f102ce059800d016d08ce1078232a44302541d34731841e1cc290fd0f5076e43a290ec33f0e360c141aa517da2fa457c909914ea2fb45f41dc83b71e9545f68be83d11e75486e19f8354a43306ec074521786c207f407c806b01960e0290ac19108e9484e1df83b71e550fce26b80d507e5484604a83a8a41f483c8af83cf1e95483e1e683d31e5548367a3919307a2456a905c5270b021692904c4c903ea480c27092078f66207e410881ea40b07f407c520383ea0d3a900c047020a009a8ffc683032a0c628fec3410d2647ee2da86f6a3f3134c1a086950ded47de3048113055947d606481fd01e147ce2a4805f06ed47c610c91ef80ea1dac39ac8510e6947b62dd85eaa3d71ee441583690c36158a8f4c68b0ded479e39287b8a3cb1b0c2d351e3849608628f0c06300c2002c8ee91df8646077a8eec0ef0159476e324815305cd476627f84fb063a0aba8ebc50f09f60db28eac5e30bc21bda8e9c6070d2a0aba8e8c1e90386137c3ae8861102d473e0b38659239b1d34410884aa39716e42f551c98392071c13c86ed05d1471e2dd8278a38b0cec09e8635059e19643cc88611085470e3448488826b14b410e412f826a003c0974e57a386096412b8e56a387392c12d8e7e8ce3024c05646618cc219c437b51c186c647022f7c54f05ae01b411a45e98bd21b842f751c18b1a027c1d34105820a040c0ef51bb841a086a3b9d1bb0ee50fce2e283f2a37f0d1413b51ad842646b28b7c4d707e51de6296853722dd1cb639687788f9720543e547cf90c220d23e1c84f0f9d1c9639287c2a37b1f0c8ddc84f10551f6e41d87daa3730d7c8dc47f78292077a394c7290fed00160028001105b150c1ba47278e4e20b23e2c7270f8946e629a836c84e70d1413951b782fa04aa8dac84f0ee546ce1068220a3630424099473f903a16ae41d873e829b05340a880268b4f16ac27c85a6983b053c0a58026828705140a18026955b17ac29385ec8e6301c411a472f8f422184429434d866e0d32317c5b1080a1c2426580bb03e6138440b881d0e621cbc404873f107211d407483bf0bb918a631784fb0c512a9e55382fd05de2d92553cb7f05e62d6a551caa7155a0bfc1798aa2955b2a9c60e82f115592a9e17e82ef05f62a9a84fcef71dda097484f4ef784b2095c1258ef6a35f3b4480f82551ffd41b6836902104b63b928a2c5d90baa45128d6c1070bfe0ab210cc205043146ae8d5898d110e0a1c49f51aba3562534141889aa3570a14147887ea353012c1b651a7808e04ca724d1a71c9200ac0178eb69c93469c72d80351c91469e01680330072392a8d2c1f50695) (ReplayFast.packedGroup 6 0xa9c19453858b620a149ab932d0bb94d8e2c986fd096e064433e83990d424d8c23a53838eaa1d2c0b15381a44e1d7a9bfc6a110bb1d6c42e537d819603e29bdc25d1de94de60d5931101d14dde0ca8474a6eb051c1745373810a4b5a9b8c06504654dbe129906e871b0e3407c5309a612138290cd21903554db62a78232a6d714cc10e53698b5e0f8a9b3c1d101e54d961c580f8a6c71ea442d534783d24d1a9b0c1f30b5e4c9699285dca64319fc43485b1047620d43c287a12642099a9afc19f0d2a122a9aec37907e14d6e08f81a8a6b30c6c11c91bea6af079c9a85355a6964d4e3d9881f09c54d46385834ca69f1d043d9534d819246fa9a5c70d06994d2602191b2a68f49149a2d22903554d0e0c881aaa683032498b533f8e1a0d3499ed20709c14cee05e83e2a673063c0d55337a1be0f147845335807e4cce04a80b4a6630f0c77f532f835648a4270532d8f6a20fa995c1ff09d14ca6055859704c148e60219238a64f489c3a45325a636138a991c74d0f654c860dd831aa63f064433e931d882211ca98dc81f10794c663ee873aa62f16ec8df53158b8a46fa989c54f25054c462d58756a61f1ca43de530d8772410a41bc8370d414c2e97f93098d424c1e4198818a60b1cfc0754355867e0d52981c7b3103e4b1a967c04d24714afe412881680c7018403181dea57b00243b252b58a4e15ca955c1f924354a6e05385930dfa07943a1c0e90bba1d0c41f52978b720fd2944c015010d49b62dc85e4a4d719f4420525d808646ea927c6ff095e4bfa924c4331f25491e41c85dca47716ec13a522b86361e9e3d38822a42b044c30482aea42720cc352520f841e4a6a8f5c52323d548361a292cea413127495f51fb8a5e48ea8e8c4c923a1478600a91e08c5f124c3174277841e09da8f1c633257947261a2926ca38b083c94451a583d248aa489c4cb252d137e38284de90d31bf49244337866e4822433c2f923892196907920c90c7132c95a4861877e497242bc03124d51a1e34391fa90ab4aac489436d86c60db2428c20f249d213e19b924690931c7c2f548418996485241dc1cb239120b61ac882c90430ec49094815807e4772407c51d23c50d3e19b834e84cf0cf4133439d86b60e72270c4c909c10dc61ac837086ef0d641bb42cf86760b3a114c2070451089e103822684d30cf4134429f84160a7a3dbc33723490d2e19b834a86930cdc1a4441986ba10621b9c35906e50dd61ac8374882b0d7420a441d86ba107220bc35d082d11c6265847088eb132c23a43e3899e0f8a3b0c7b70ec11ed63db87b48f4f1edc3d3479f8f6e1e7a3a7c7b70e9d1d0e3db8742838720840e1475990421d623f1c8210fc51ea6410880e8e8320843a0474d90421d323b8c7a90ee11ce63d487388013205400447ed902a1fb241cc83b10711f8641d87e08f0320ec3c047fb90921fea3cac8490f29200e42488029067215c42a480b90ae202a3fcc8570ff11f6642b87d88f47215c3d1479390ae1e4a3bec8570ef9209643088248e572184395480990c220223ffc8610ffd1f7643087dc8f4321843d0479990c21e62409c83310251fa642087e88fa721043e9478d90821e323f3c8510fcd1e2e428878a8ecf213c3b34723909e1c8a3f8c84f0fe11b6e43386da90bf218c36d482990d21b6a413c8650db5209642f86da89eb209c27a4767904a13d23b2c82909e9070e3b281c28ec71d8c0e147618ece070a3aec76103851cae3ae81c280131cac00447238e4600223a9c1e90992138440c88570ea6063c0d488550cfe1a7c40b88610f420aec18c5301809e4bda18bc339062d0c6619c831886370ce418d4473899611ca223c4cd088d111626684448893133422443e5899e0f9220dc35d08354bfe26484de89b7132426d44dd8992137296ac35f25a94b4626992d0a58f07d496351c389a6470a1aac20106a94a0e1079282a3530d7c8d4529584224a52946c365251948d62ac92348437083410d524583e64912901c70d24054bf60fe924aa45f0d8c917442b8c1210aa908c3632421474e10991d2a3ff0ce48ff4135841a04d2910c363244147ce1ac91f2a3af012c8eb51c7868a471a3bcc5390ef14bee02691ba84eb0d1413a427b868a09ea10ec20d04390fde26b83f684830844120424584220912121c21104854be61b191a8890b134c24252f786be0db21d5c36307550e961b183a487470d8c1d143f189ae0fc21f7c4d707dd0fd626b83f485cb0d0c17242e986860ba2175c34305d5108e1b2842286530d041944235841e08d2118c20f046108de1078236848f084412342a984260aa2156c213055910961b28424845f083c117445389aa114a171c34305c50b9e1a182e68557084c15542af84260aba124c21104910e061b08380874f0d8c1d343a986c60ea2214c36508511236269848c8913134c244448789a6121a245c4d3091513a626884e8a59b0d8496652f58a6648c2940c365250149ce1089272a5e714dc91f51f7842647da8edc34323b517be10785eea5e3013c8dc52ef8b7617b2976c0f925d701a411952e982c64b9e40d874b90921d2a13bc22f046a154c13b52e584e6034406480868ebf1d7c0e152e380760da292ad25506d14b862818626900b2084402479b90921e6a96fc06903bd4b762dd85e6a5b7021496cc0c925af07dc07c421f845e)) (q (ReplayFast.packedGroup 6 0xdc2a69c477242153463618330a99f10fc1b454cd8a6a46a23cec79d29971d340b154c98bfa1892a63c5810b4153161a083452979530e2ff82aa861b19bc18654c18bfa52fe294862aa97b024c12054bb8a8652e602e8376a96f150c93754b58896418aa1ac1090261361629a8d729aef003c8d946f18de20c2a6b9c04525ed352635f832e8de31b941a186f1067e52e433c4d15a86a35cc1a1833f1a2a352415882b91aee52d46c24d15a86a35cc1a1833f296e361415d82b51a2a35dca5cc17d061152dea1a8d7306860cfc9798d15056635dca5ac66f061552ce0218220a86b0d041a182ab055250d427d85ff001e34548d98d8505863522a58c343068a52be032822ea88716c4a2154ad867219fc412534f8e1607c4147934ea95708441078274a95310441cc849923014f3e30393ce8d4319fc35054a79f6e44f416190368c5f0a1c31754a5814e07940d554a38e3a4caa9e8c0c327a1528636f86ed0bcd527e319813f089150be24a867d0dfe07a4a1793b8a87b07cc05e943d09c55276319813f0e0a07bc0b187470e9a1ffc42584490cb20dbc2ad8394a863067c34a8488831b1bfca18407f818a031c013407b80fe01ec01340a3814606340d5542184025082a4dc64705d55266249839907f245e29f5c1f308024faa9dbc23b276d525e25781aaa92b04fc3198446a92714941b45487a60e1a923cfc4e3059e1e7c41152018126084490040fba90e03ec5f7549183d2064424b9345a68a4bfaa0cc1e9283151de17c9476a457063c0f493b90cfe48aa167c2f9027a18d4167548fa91e097412d901ca91f3c2c12c8ee0a91b523477e82591da9523612e825b201d522e79182572079522683490ff04ae3d62a43c0fb0b36328aa42c63328f2212c40f880509c606cc22354838b2a1a92a40c15308a551fe97384e2a8fb19f4984547b83de059aa3cc6330ca92f0609e813f178151de09e9468a8eb499c430915307a24612088c111021a077aa39c593168951c612d9064a8df12ac25684a5163551b659680ab17e951ae53280ab14ed51a638293a783de4e9a930c00b002a02d224dc67d09364982a33c1ed0e020bec1a553f581a616e49fa545da8ba328252eca5d1942297c2008c7694bb2974205840318e5297652e83ff148d51962e280d507e950a60a09428a8c7024ca30c5830489517e1228097012603da9a5c1f526951dee11d825f0ef61e043c287b104ce1b2c1a6545d87f231daa2dd45b14ba101452f545b880e102465054598bfe18aaa2bc191093a4942926c683249950660c78683092e0c6ca0c81aaa48f12dc2c986fd03d210149dc924726114fa60f286fd014e4fa290cc1e50e821d6490c5455a7721d8e39f80e88387050431b81c30f3a0b32115c0d1045609e20afc76301d1037601f80ac81b7063c19c81e501ba069406d80df0eba1d2c0af40dd8eaa1d443a5872b01ba057aa1fd43f03320aa2a29c52f0c4d514602d8228a82f1714a0b544f84e6075c175543fa3ee50fc155544d8b16091aa25c1a90372057aa24c11d03c606a2a23c1e9080a4ee2a22c67d0d41510e14385dca7074e0c0d7544185723a3a9bfc0a726fd1d4e37f8752a87f181c244543d87c650ee3f0881ca8730a6c17551ff853a47faa1bc4a703de50c2a1ac107055150ce1468b42a8634bfca17d3070d3d4c2637f9308a85b4b2c13c542b86ca0d8c243541781aa09e2926c23b249a505c18d54298c6e0b32a13c3f324e64c52a12c0170255508e30f81271fd94c9e99381a4a8431c84274541f8dba1b84245941d83a245baa0dc127035d50663ac87a4a82f1e8c3c3537f831e19fc9bf81aaa82b4c9c0d754138e961d72923c81d0da2491aa08cf4704ae416aa07c85d0d3d1d4e2578752a81b0744245540b81be06ba98ac0d52629062e08d818aa70304fc9c05409872617b2a03c04b25a950160318086a8074c1c97f540183a203e29efc1e9023e4f7c957533f83ea4cfa90fd21f21b54ffe27c85090c554ff629b821ca7f746ec10e800d09f209129fcc0430a6646ca9fbc80310354c6698c83e2a7eb0df41fa41438286307418753f3823e069a9f8c80b10314fbe1a681ab27db1d643d953eb817a03a29cfd39f06d14fa62c993c2a7cf01cc1ca53e5832e077a3b1c5ab0ec54f8e40587dea7c3138c9efd2e702d14f7629a862aa7b70dbc1f253cb8b6202ec40b881d0f0a16ac41c924d279603a29eccf091dfe0ed478153d78fba0f8a9eac6410ded4f4e1cc93d18b660f8a9e7c6030ded4f362d98266a79709542ee53c98e4e1daa9e3d3c7079e0ef486c53c7a1be0ee487553c583121caa9e1c0bb0b621d0a9e0c70106994c6698c80e8a77f16ac40e84dca77b1cac9ddc81709b94ee625786ff09c14ede0c7867f06354ed638e84e8a767160c12153b184ae3bd23fbc4d50fed4eb638093aca75f1c7c2f653ad869a1a8441987aca75707c414480a9269d4ea611d831aa74f138c9738166a73b02949ce53a584e609e42df8246a747063c9d0c1ab244e206426e539f8ee21f029cec28d017608ec074924d27371e1439d539983ae061a9cbc683073211d29cac34b2646059a9c9c6950919062e0c581a8a72307dc078538f88160a3c99f538d828e0b9a99dc5af26754e2e76e8ef504963c129c4c047015d4d3e1a6934f01d10a9e34782a6a70f031c07c42a7832e) (q (ReplayFast.packedGroup 6 0x4a1c0984dfd8a8a016c1134df78a3a08626c1cdf7259a360a6acc583048d352e2a285431a964b346ac4de586ba10cc42b4dc583ea1c34981834e9a5337147184d1789aa135c2a285431a2e4b346944dc5a4820ef41e48e009aff135426b85450a8635fc9668de48f2f532c3cb4d7b89aa135c2a285431af64b346e24d8789aa135c6c392cd1bf94906703931b1bb2490298dc3bf1c6949061dc8dd29c8b160c2d14e3fa6361772718cd2d077a34e2714c7270ab9387629786bf2a09382e26984d7245d0dd602f854906e937ce0f7870525fe36d695886588ebb200c3ae4d53a5d24bfa69ec4f9048d341e0339240949713eca7441cd9c3a341c70583b1039910ae27b8d52839b135426981cd1c520d94215950f250236d20e6ce3f039a4f1c71841cd949639146838e0b08d610bc0e64a4b9c7e318c5258e3098c7134426995109497341c705846b039a10c421695151a7907366838e0b03ba13440e684d309ae32046318e1d07be10046f993651495376629893009a0f134c26b8dd9245e341a6eccdd92a1638fa6ecc3d12a4a376292ac0ff24aa04a26dacdb51a7a0aec722552589a6135c1d283a3001a13e497b5523880a2ada060c6cb09c102fe05f80c10e4554864238658aa3f14dc918551d89aa134c67a551b863a0cb2a8cc04f02614f3606193ccaa2f134c26884beaa2b4bc46ec45dfa636177aa89c5090b51544635e84bcaa1f1354269950ea50317f4940550f8212109267ac365085533b667a92cd19d95436299923eaa17134c26b93d98b020e8a9e3c4d109a61b0c25e53678dfe1a928f4d3c727b13a86255865525624bfa73bc1f9060e486a735c4c9094e184c26f8e67a5621952732c71123d1397e088927c9cb707149b34dc180be089a65fccbf05720aec72d4cbf9cbe0b0c73b4cbb8b0639f235dc045009e37047388045009e1aec7378045009e0f2c73346bb80a201140278e5b001e1aec027804506d6375473583c91ccd1aee284857f0b0215f473283bd1cd61aec207848d033e3a8235dc6c3197e32ec15c82bf1cbe398415682d50b4e1aec37b4ea1855e0ae472f4e7d863a091a73cc6c32a0937066e08ea100a20114161836b1cfa542473c83b31cf554262c08dd49cfb011402882c31cfa0f2473d55078d121212a82c5830b513abe2c185a49d4301146e0836b1d413aa632285129d433aa47578ea90b020ecc7504eaf8792375475755038b020e9a6e0c38f008a01446e082c31cfe0f2c73d46bb8d761c7425e4e9d8b1a0ea26e0c04500a200a475a8eb31d02097475483831d3a145c6e093c9043154060c194ff82e6077aa7ec54300ba0dd26d2c5431b4953ee1688234a8a31514a2854f98a86158aa7bc2d10559520632494808eeb089c14a878d0ee953d602394f3826653c600e80b4a9df11dc94654ed869653ae7208654a9a30d0419f94d0a9cf19bc92b53ef83ce4fbaa71c03f0169537e297862ca73f16042d453198cde18aa720c7b5109938ee3da834e8de313e4378472d8e5a1f0270cc341067e0cb26fcc00f1bbf00740574dd58d8616a26d2c05d1b4937062a18db78ba215826d9c5431b4d36ae03a92790ac1369e2ec85609b4b0f7c1ba4c0784fe0a246034d898a86158268ac5fd24f9087e68a8343068a49d410f4d6b8a5235aa6b7c0d9015d35ae33585fd29cd359e01e939f043108be01883690e6a01d210fcd15043e08ba6aec7cb0ec9354e28085a89aa3002c8d9421f841e0d0c1a2821e845f538c1178d510a3a146c6a94d519baa14946b3422fa9c608bc68a4d4f868a0cfc6a4cb2f05062cd26a1c5010b41347628485a09a1f04fca3c8ce1a39a058a66dc5812441336629786bd0c49172e23b8422845f172c1174cd58d7e18a2665c05d00ed33162d086f18a12189a2e5ccd90de2353c6658d51198a35bc15d85cb1a1d333e2fe906299970d0419f82b51a9235ba378c341067e1bc466582b7056235246a185cb1b81332e66c8dbb198b0d0419f8d488de3336430682b905860afc6d28d1d0b970d0c19f86f0845f172c66c8ccb045e359c15c8db2845f08bc6628d6a845f3364a6f8343068a0ae41178daa9997354c15c8da6998b0f0c6ae45cb998a172c6654cc780ba057403b45cba9be0d0c1a28ccf19aa33646a7822f9b6e08bc66d8501007a0d041a2801500ca09246638d890b96094c10c4cdb86860d141184cd986820d0c1a282ab0552140c00b823699ab0d041a18ddf2986369a667c341068636aca618df899970d041a18e41298636ca662ccc51baa38ec1e18e18998b4c6466294b11995331666294b119c133161db8cd529d6333c2bc94b11989333e1db8cd5199e17dc66c4cd5a962335266cc343068a08bc11894b1002a140466c83a908ee0f3466d4ccf876e0d5ca76820b09ea1f14a6f8343068a08bc11894b100aa00542808ccf19aa0e9c1ee882ca9db537c1a183450a7a150c11b8065199d4c6603994df0729172e01883c307a20edc2a1805d0ed21dbc3b587250e6e1c9c416807700ea15840f580bd0ba6172c98c54eb86820d142c6809f0491538e68a8343068a538c27b8230a9d3003c97b54e78d821892a71d4e31a29539639487c88c5f0654341862ea9c70d0c1a292f7001608baa70c3f91489537e1a183450ab201c411b54dd8b024842a6dc015015d53660239332a9af4fb40d454d58a86) (ReplayFast.packedGroup 6 0x18d45e3548f833e1232a44c28916f9520e2008bd8a8fb280c1478b34a88f0324139543d903a20e42ed4bbb85062eeaa1bcbb305162dfaa11c5d920bd4fa61e183cb1dad4f860188d3180b637f46988074a7a72d042cd8bb4a79704fc9d353c389f213dc1368233002a09128f5c35723d54a069408e5e838713340e153c183de4f823bdc27d0ef54ee614393c2a72f0a349e5538f8b0a0ea26dbc5171b6d39ae37d8e6aa70b1254a3e5359880250f29a4d48f29114c7e37e9482a63707a4a4b53198dfe50da96fc40927d14a3e3859384a50b12d4a1151c5a96247128f0cd8310ed22de0f488b68ec707cc3b1453f892e14fa732c3411cc9474606193d2a36f06549cb508583e64e3a7d5c49d263d244e24e891289bf132426f4869850221a27d2c71f243539f60178df69cef079c9e04deb83d24ee242bc35710ad1ede38687b69b7b032c94b4dad838a074407b4da78a8615148424d8781c603947254d8384fe239a6c0c8fb04fa239a6bfc04b266535f629c92309af7174c5a043778a860dda6bcc47707510186049806100ca47849d282409aeb01340994d4b808205ec0984d478a96153437b42cd8c6a0b326a0c093011e46fa694c4e128760f9268ec7090b26521ca234d1b8dda1ba430592b280d701ac0ef42278a8a089a683cd071a2f0adc16191109a0f3f9415c8fa699db33b415c82b71fa933b67d282c32219334e669911905863eaa669c2b9056e3fc2663d27f046a051496f4cc3a79e0aba65ac4d70196077a656c20f06c2156491248b7892e4bfa45ac8b5116e144a58cc4c9099a3252539ca7302462c62554ccad024e04745544cad94d6048c5814abb882212747f34ab1853a0b12525cfdf20b60b0c8ca48278b7a144a3b1c2870176102c3b19244866f1c3419b480785164d5a3aec0bd080616bc1f247458126091a377c6e10dd21b12327c71b1ced173e0ff80f68a8306240e893588a7f0644279453d83d206a2279c1e9035513c60f3933889df1c14a3c446f94961092236c5ff0c4d0d6e5c18b9507fe2e5a11bc52f24b21afc68e42058e0a52420eccc67190a1004527415b8f761c9ca5b415987f62e22094c4fb2365046629b9318817f1f2c3b74089805a331a02cc8310ee237da02bc55b0a7a15142a180571986341c02c931b040a346c08c8089017e0ae46a0835b1b0d046629e85450a86015c6618d0700b204646d68d408233341c6bc40598a8a150c02b8cc30a7a35f408c8d1b269252cc27d8d8705820aec6a080590111046615b82bd0112352c6a040bf85620acc6c040598de607746be82d1055a0aac00b831d237e08da02bc5430a8a156c05f81291b0e015c694931b040a33b468d817d008e0ae404481070255015e2a185450252361c65a8d7b006232b42a084eb09de131c21f82bb06d21ee43e087f10e8a1ce4044951d19a6015c07f805880af15142a181291b0e0aec044951d19a632d46bd803109d610fc1b487b90fe213bc08c841b02b6150c2a28cb51af604a46c3843f0586346c08c8057195a0564263854109de00c427583690f721fc415d80892a3a334c20c8449100e1d8440187bb0e4e14fc236846f1afe209ca85864f1b06173c2b2408989aa135c6a34057806213ac1b487b90a86151427884f300ae1c8c044821b19d904a62a18545017e0d6c68b866f196a35ec0188cad0a8213ac27784d109aa131c940846919a6055c21a80ff06d21ee43e087f10e8a1ce402cc419083604a40c8807900ee079402c80570eba112205fc5430a8a076426a86ef09ae156c6a08da71b0e02fc98d82051a360ac46d692cd05d246b46ba40bf8a8615146a08073022e4a3c0ae85430a8a369c6c38cb51af600c465684eb09e213cc26884d309ae4a049428cd30c9a10d407f8369157a2ac455d87b90f821eec05f87450e721c9c09480770aca064424b80590e12474265ac5430a8a0e0c65a8d411b4e361c29a8dad057a494c68d4dad8a8615142ad8d29263608146768d1b056233a46d64da7857e0b046c04cb5996a0e0c2a185451b7a361c33785350c5617fc6d682b71b4d36f61618da7a542346a65ac55b24b60812656c4d509ae32d49668cac9b034c6c68d4d799afa352e03294fa9a8f36b49668d7499a7135426b8d81259a37aa661c4d509ae334c9668cc29a83135426b8dbd259a35e2676c4d509ae33b2698d1b50e6534b6023812a9a4b142427d85a89a3f024c73e4d1b89aa135c6a54d13820e46da67ac093048933a608391a686b719bc1ad4c6399aa1b8e233812e8beb1ce43e6435b82fa4a12102cd2919d233d46a08205280e349426994dd1a5a0ed46318d38840b351c2fa84d31a5233a467a8d4129ba34b41ad81cd2636344c28e82051a2e34c468f8d250a621b8c27a87271a3634d628e8da68dc733d46a086f30dc615d42f685a49a3f134ca6e83ad1a5933d66948ce909a6135c67a83b11a6133d69178d2c8beb135426985f30bea34d467a8d1ea637545c98d550f820e04caa74c2ad06514c6e97d931aa9970bec9e3c16326474c8c1a5531ba63634a426984d719d2350469c922f077634b298dcd292a1a4bd46744c8d8c3632326c1c4d509ae15142a18d829bbb00740954d299a52542c69495172a4a4c6c71a83cf1bb94c6e1e883d31ba54c0e01a851d04ae0862920c3df06e934a6a8b8d289c5338a43dd4e318082)))) (q (q (ReplayFast.packedGroup 6 0xe54337925b24ae55c4ab655a1ab3252147fd958b0b8a0d4427b86e90de61b8437695a106d6557c058920d002a559aad0c53b072a19bc92d9257259a55c62258f71172d3feeab88a169cf713e428a8e7b20ba566c7fd87738a8a37f43b98560ab3f39fc739c24f1ce53b3e12d824f1d9d567665f8e80ab37417cacb825b04da33d476e5599a90a5222acbd05f049e401aacac1ed1cd95216176828d050255742948677140a28642e28a0d290a2794507861b024604bc7bc5529851a0a2c5054eb1aa523ac23cbd57f02461e5a613c13f027a309aac9c6350c36399c2714eb19d6214b429c827109ee0e54ac984552376562c00585c50701564e29c852d072a14dc27b9592991b18546465593a5f646ec10d958b001617141c0845b08ba563c52f89f3149e048c30d95919fe6096c765558f975a2a2c5d98b8b172e1004091861b1fc9550e0e8954304e556360cf8332ab17285c13f8b54ab130c7c15755838f2a1d52603c1ef2b0528be6038a3d04fa28baac1c635027a1c14ac15587975a54ac5be5489a912285a758ceb104e1560e271881b0f371d2c3cd88472b0534c60168d30aadb171437a86f3070248dc00a956cab070b340b182bb0ca951feac1947eab0b047455d55838bb217547f7547f9fc6174c7f04eb185020a3414582ed25f6086ca3f8eb106a2525c5028a190b8a2834ac194858e06118c22e8a151422283c1ff861b09de52144258845103e1e4c26d8431058d560e50c852d0a6e279450795818246186c7f885d31fe555fe091861b058d3ac65058eb1062551fe176846108ce55fc1a88305292e281c5028a15141e279409e85c50e1207bc0918a0d02c60ffca3f557f81ea282aabec6fb0c2a1952abcc30f2af255ee04a838b07e155e637a86ed0286009c175810f196955de040955f25f9018637a86f3007e021c03092e4aacb0e44ab255758bde077aab8cd871dba037c73d556b8e0a07bc27155618016536a138c2711681553e1fc877884e309c4aae839304e25584aa786e1243607e4948955d0ade55c4ab5903caa9f09c4ab0955d28fa551c064856f2a9e4b5c53b557385f62cd2ab8ca7705fe50caab7c6e10dda2cd417e8b430cf2188c19a556184e25584aae839306a254dcab5956e9fef0aec7fb556b8baa39ec50180df2ad555be73f905f01ca280a3e5c6f50dd21bcc3708cc70f9608d26efc0471bbd54de27c84f72a6d55b603793a523be09caab5c0b31db91f2e005955e8eef1ddc3e591f2aad30994597556785ae08d2ab2c66f0a75558e5018287165d5586a3e95610ade551c96d8312aac309c4aae555f812202d2aaed55d2847508c834555d8baa174c82e555b831e13caaacc05d045d553e5a19557207a175481b554d85ea2cd2a8ec1ff09f213dc339951caa870c8c04d93a4aa430c8c123427184e22d02736c34b2a421eba3bcc1ed2a5509c6aa1852d0a6e13ec37086ed0ef219e413892912376086ca19800f009a010c736954d140509c63bc82710baa550c296947d2ab246ec10d9547009a010c06480f103c207dc53b82ff1f7a0474573952b2a9d556629685370dda1b8433c8b42aaaf0c0459a55558dea1bcc15682ab063e042c0ef5515aa2a525a3bcc2712a861de2aa9c0cb25ad55460498272aa9f07fc5775549823a476697484e29d67138c748c12325d11de6296853725f646ec10d800f008647643bc95489cdb3acc736861505762d14748953b86560aba3bcc4fb0a6e14b410d91bb001e175429c87790c2a2d1419582af2a760f448ae47798a5a14dc3bc83d11eb5553606f8f5b2a761854157954b86562d128ecd1bb0086086ca3e8eb123b1552627d8351292e50cc18282ad2a923a4475982bb1cd950cea198a28aa9313ec156953b01be280aa9dcf5b1d8e0aec78951d9a376010c007800b04361bb4a3e83091cb6525c0e3832d2a760bac8ec94472a8f2cd41428b2eaa8b18d432a55439af609c2aa0c1f52a553ac60fb949684e309c4758553f8dea1bcca9ec10502553ac629691bb0436010c7ac8eb101be03d4501553b89ee1ba49e194fb065109c61388b40a92f525ca9cc1d701e154de911951caa6b032c2e35533a58e54c690387b6aa571c349a987b69d4f49e403a427184e249747539529843603d2948c1fd24353a9e296853704361bb437086790bb22d0ca3e835524362cfc0e381f914ee3a9c039929128ee0ba45984ea79d4e280a95fc683257d3a9e7a580df1d4d545627c84f72a2a54769be85c6aa2b511c9c1c09301692f9e5f3861517c9377e6ef812a9773078c9c14a1f97720a1c1428a1e97732ee41478a1ca30b0e648c24271843646ec021951506a254aca94853725f6086c8dd800b0086545400685d90a7213e413191f5168654b45a2832b048e09c4a8e952f8c362ce2138cacd0dea09c413b830314ee04747f1552d9686280c30a8f5d01be3ad2a94c4f70a6e086c8dd800b008654541a882ed0a720c141838235166229dc09e952b0b8a47d4a948b3714062d14267832b159a2ccc08e80daaa5713e427b85c7165e0a1c91e8a02aa53098ca8e95278c3e2ce2a8ed171211a3d7475a80df27c1545617685d70bb251f459a8285165e032407881e103fe0d2c9a98b3eaa23048c575549789f213dc37a8e5b01e232d406485c6a0ab18d432c5047a0aa411c1dd9040a0ab0edc1e69054978f) (ReplayFast.packedGroup 6 0x512e0f482630b8a0a4459b878b07fe1daca3e80390431506e1768b4101422cd4aa3870b0b8a2cdc19a8acd03ce0d2c3d9881f0eb247fc59f8a2f0c46118c1894a2f945e1bba8ffc3ff09c2345e2548b38945f123ca0d8b38836701840598a2e82d305a40d98164945f40cc7fd86e11a2e2d0412c8ef704ae4f0caa191ff24363c8c41d81f9145d47fe13786f50de60d440ef817315c22a2c08e91fe9a2f345c29482152896096412b93490bb23d2aa25cd171ff640eca25864f2a5e55b62318b3eaa5f2d0ca97832b16662ce40c79563824e4aeaa97c60d2ac62d12a25d03b140629dc08e944aaa5b343ca42c4551675512e294812f014e3b1c2e98ec8a68f07942578deb28fa206c40c80df0e96489ca255245837206a28ffd25b1d91345e81985c51ff61b8468b8355243607840fc91ff14062d0456680a7268d345e8ff8d17168147fe12c8ef704ae521418e8f5d05723c5268bd03b1ff640cc2e284fb0dd21b84501914703ca54bc1818b312a5a2d1419586c516660aac247818f1a2e06a43a892270f4220648ff9245167a12ec59f552d9ff6193c5a186152ada3f940bc85932a5955b60938b38aac712bc68e552fa07640cc2e2914714ee0474ab68b432a5e558aab6d03b14ee047481985c5166e133c8a38a031ff60bb41828b31027a036c599832b168a549cab1c12f1fc9521627d84f904b23bdc12b82471eba007415c82af1e294d1e37486e11406451c59f8a77023a51f45a2832b0d8a2ccc2479346a63f1ba437986e10dda559c9065307853a428285ec4af1bd64c1c98f4fad9f5a0b0c15b90bd1a3e446a7d6cff31f160ae43a2831d1f594d1e0c79346a8fb12bc6f59229035d508e9428b38a28f280c2018b36a07727dc1468acca0674fa4ab18b409ff7050ca3e8b409ff30e5422e8e7ba59a48dc1394acb95162e845708ba92b0a2e5a4f4c9e9051a2a922afc28b051a28e2138c24f200501862af806104e21b845658e7b06aa4a4492e839327d21714a118b8b142e2eb42008eb09cf70e4c73d4ecd9d020a2cad84e7bab3e050c92e8d872b6e4f0c064955d01ee07dc41d8e809597157c03086e11cf60e4c5654e7b807e486c94881f925122052565c27100c2157c10d81432b3e03b4077955d159655740a18b7d010a0bec5454acb84c600fc27e851509ee1bd4379903d2076093c80193c30126550c7fc81df0a8a0534ab690330ac2017c41591b5044d28d638390508abf01841388acb0abd27a651a82ff05e627a251aca3505e227d22afce7b0dc24a441aa93e90b8a157c2968ffb051a285450683ff1d61157e3708e7b25224fa41318515228e395c6c393492b6e4f0c7668dfd0a8a46d4415855f2a52194483685350ac20a342e99484aa5328641468bb28abf1b8490d81f925221454326855f025e54a28a3c6e12522486c0fc86ed0a6e19e4adc95b527861bb43709291243607e433c95b9228e4fa42e281c906aa40c48dd800d009a4e94195958f14be185453055b9ab722a2caddc2ff176556e61468a1905fe2792adad5b51e46093485351479e4a096c8a355b7a91a40f2adac25b049e3bc273dc0f502852b2e03086e11cf64a440594aa595960bfc1798aa4959730b41788acaab370a345075145942e28345b1c3ff142928be5b182f1151528ae517828b051a0a045155031a28a44ec2e991389cf7018413881432a3a39ec295852d0ade50dc0a1959f0192171427c80f903ee40c4551958b10760a2cacd95b396e60ffc5bd5031a07a40c41e19036ab632d6c1788a7e9cf709c410d81432a3a567c2e282632aba39ecad7cb8b2b4f0fe45d6558b95160c045be4ecf80da08d2740ca8b16fa0bd45b14d879d9e3a02030cd8707260182a9ac4f909ee4bf4a9a80f6a72b166c9c2505183da4e52813c2bb1ec13dae8288f6b0576409aabcc091015955de04a80b0aacb297c1448c5a9ffb412c12d8ed69d9b3ff412d8ecca8474d242e99422aa530a34804948993ca04744fb53e9ab160a341408a04828754a4a4440619b0e13f427c84f700c2569c1a881430b8e4dc406580f7007e021403e93e92af1050e1a884fd0dea1bcc06492fd007e02149f4830f2aee077c16b9565028556b601f955eab4f01846c3808527d20c4aab2c093288d4fa692e956480c309c46c3925d2aba5224ad3958b00c20e449f4406186a21bd4379803f2b5a550c030816f03be033405855ad8dd21bcc37091c500ca0c0c04355a7ab2e3ac404980dca7d34fa482583c51dc53ac682f825b1db9361e1388d872b4e3ac2ad5c4af2a65569e2b784f909ee569c2e380cb01f207f4acfd59f2b530a2c1408b4aab4f032491180f903ee0c4aad2cc5507f230eaad1c19f065156865be8bad0f6e1c340fa87b3103e138482bc4a5172d3ac67588d8704e213e427b90570b8e567c065835101f1415e91195a0a08f411c82b904b076a4192ad0c5c52a3a0bb45be8b8b175a0fe4aa0559f96fa09f45aa559980e208caab8c66f0625559e0369566a90b4f848254eb19d6255726c3ceb11b0e09c2804cf750ba63dda740d009049a3b8a6c3c4f9290a5664ab885290cee567c50b80e51b0e2ecc740832b1919567e83095a1065632345d94d879b0e03943a2959eab43417cacb825b0e8a3b72ab8d4852b163fecad0957106d602c4aa8c0cd2aa155c6ad09599290a562c1a884f70a76)) (q (ReplayFast.packedGroup 6 0x206c3fd807316fe021453f8b7b28ee2d6c1c5952b16ee04fc17f9468aa5752042078b7515aa4f7c08f84a90ca2110288bc1ef222d547617b90549457489c0d647f79ff6547451587f7044e3fec06485c500c254ac5c58bad03ea149c29792d72a620fe4ac355318dc21bb4176958b0cf250daa95c7f716814f0e0dc91a494572df43fbcffb2a3a4f0c14582270b8a2cdc3858a2b1ff60184293852f0dc21bb459f81f507fe1fdca98867905da54aa3fbc5c5288e470459b80c909f207dca4b95510e8a02842c784fb0dea1ba456680b5095a003c27088190fb20f5c1cc87f7167954c69e1828b1686089c2e28b37167e0ffca9753c39ff6547459a82271ff628aca2385c500c2149c297858f0dc21bb49008b7b0e124704aa393c30cf2116ca9855478b8a511c8e08b73019213e40fb94972aa21d14050858f09f61bd43748ad5016a07a4256800f09c220643ec83d707322de43fbc19f091a1fdc93e53c396fe1c242e28b730dd216b453f81ef222e505440d88190e961fec91387d915aa07bc05584ad07ae556c1cc8b6916f2067c246840f16ea047c8d28441037219440b14a2b844e171403085310a4e28ac9e1553185da2dec5bb8b7514fe3a46384813f094a07bc74884e0a7873feca8e8227019217149e1828b16862cdc59f83ff25ae54be53b9515aaae1de29e1cffb2a3a089c2e28061166a50dc90085ad0a4e14c42e280c92a3a2dec38193c2a897122c242819924f94f0e5b980f525ae03e41ca80a114fe07841b78ad516ea047c25493c2a64f0474993543d90662112a0dc1ef0f3d505638484e29eeb1c2426d4f6b99a63dd2676cced1ed54c9e0f1932702c54cbe256932ea8273e341258f78a78746940dd8d28977712ec2454a2b872a116c9664a1f9456287c5138bbb17a54c8e08e81ac80c313fc0305213aa86077a8ffc05d1d4e36228e6c0472a7d461631a82f90cb1445e384943d09c542ce25886a4a15f0de42e350ad823a063c850d41302c542260f6811d264605a27d6c10f03bd3df690987ac9ef70ffca3b4e93805e39f402e91ee9b83059c8e6865497b30ff45ec4d1d84ca422268bc15305d11cfe08e947c83671cfc07341518a923702030c1b302a201840fe95348f173dec15c8f7e8bb7043cac443db8f161dac10c406182a206cc03083db04b23bdc12b959f04de17142ed8b8b01ee3d2c0ff95a68bb7095c12c959f0b8a0a2c5b983fb1e950f6e5a081b32a8e03240a883db0b9e2cfa1edc3db0bb61e3e59a82fb14ed176e0fb8085292d0f6e59a81f52a8e171459b83fb0e162b34256953109c10a5e0888428844f567caa38b40842f0ffc59f415187b606cc27c84f723fe0f6c0d9806102a2092c12c84f909ee089c10b85c719ea032c14b803f216e02d404a90b307e20eb41c390ac852f07f4a9b42178dc207f494883470496096406c84f909ee1ba413185c5052e48845c5878f042e1cdc5708d17008e176c2388d1c8bb72b843a28323065613142ed4d1d9d0a3e2c08e8078844f0f6c0308151049609640d984f90502089c67a8b53080a42da113c4f708e21b840fe929101b213e468e94472a2a1d1418e8029008e3df41138e6f056e3a4a113c4f900b601d439991b5044e3eb42949079a22e0adc7f74f7d9efa0adc83c4d1d89ee4f0c98f955f0016011ca7d8f8b056e42821edc1b307b60544acf85c500c2092c12c84f91a3a2e2c91090ae8bb7122c2ed8ba8a15f547401f80b5012642dc85983ad07be42b41c390ae9a3b06cc0a8806104b2092c1ed959f0b8a0a2c5b983fb2a3a00fc05a8093216d176e250918487b701840a8959f07b617140508b7d17162eb457081f50e1a12b41fc84e12b42206491382bd03590f6e2e282590142085427c86e90b5a0a2c9008b7b15aa1c240f49221095a138440c881d244e1f6441c853f03560f6c2ed8b7903120d9c2ad848b0a7618343608d1d1701480614595b2a3ff512c2e384f708e2547268bc0b52abe024c98f9446997f063c9974a2f842a32fc73882b71d2911c637081fd252200fc05a955f010a024c98f92e48523563424541b18dc213a20a8c0a10366018427c86e1168206c49488b352a8e171459b829102a248841fd8acd03ce505468b86c1097628bc59e8b3929ea1d443ab81910732049c40487db07aa3f6c21984709a2f2b34a0a86e90dc21b14294956f167253d40938fba89e71d4440491b682a306cc0308b410dc206c4948829103fe551c2e28b37019213f427d84f909ee1bd437486f3168a2b3419892210b264d8c59e819f091a077c0888b3924fa1fdc0a8815314ee08d4598811f288e55349008fbe8523551c2e28b37166a1c2c0508b3f03ea2b3468b91ff1032208c91387b5035a0af43db41b1814206cc03084f909ee506c1a381fd159a13cc59f81b1168a0cac3a282910b8e512e065951d007e5116abd80b48523036428a84f704c6511c148931f0f16557c3b58029043150562598b3883630bb425b951d00e6061453b81e3023a50540b441ad835a06c40d744f383660284a0d806116822b3438481e9288a0cac599818f1a2e13cc9138819080a1382a22c0a1159a07f41a38b4101b213ec27c851509ee0ccc5a284af2896171c67a80cb288a2d0c30a8d1ca88b2d1425781e90e121ba418283072aaa29dc194811d031256340d6947d167a1d642ea885b2889) (q (ReplayFast.packedGroup 6 0x422e08e81eb28fa037c84553df895207ac17f87052786037c9ef53c3823a0bfc38293c323b135266a48a03140a09f45054d499a920a2413f8b4aa847047c3099412a6cf054c175508b823a37ac257881b10321d2c9138161037214f239fc0610ada1cfc2f44a33942a09fc5a9473f946601842dd859f0a6614bc2dc908b0b7216ec7b5873f26ce09fc50c846114294d9e5ab846116a51cfe39f89e5141a27dc0f783f921730474055947c8e7f09fc0f9840714f22b3c054873ea1173dac30a80b3211627944fb811d025e3af2845c27f159e2d3405283fd1e993dae5ac827f14352c0605489f6946701842cf852f14652a9685c8265211528ce2dc8a331686118409784c5168a508c5664a45a8064d9a519c0b314062d1459b8acd0c2a0ff40538f4c8fef1c1430a8f6a8f970214aa940618fee29140fc8061010a54da030ca4508c61f2c37087f7148a2eb403081f9243640cc2e283030a6614bc2c784fb14662ed419582ab02fa2c046834a338dc207e490d864f176640cc2e2830315c2185437d82ed095e3dac9b38aa510b228cc4239544948b29143e58a8aa8d729dc1408a78a88b29dc14689e4a79705042234f6b895e521c6f547cb8f9601843fb8c2727951f2e37087f71ed607f49488a4509f213dc9e5832b0f9632fa9edd551274932fe5448a6514fa1014a3584ad0e1207a465f47cb810a554c18194970b8e1f2c3a29446a797169c0304f6ba07640cc2e28a450fee018437093cb051a55bcabd89e507fe193c0fc953124363dac50d90bd8c2a42f29e5ca450fee01843708a7703f2486c2d38f6b860614cc293852f09f60cac155817d1ed5415e08e9056a68f186c0918ebca0af048c58b4ebd9ef2095c7654d31945e037c75b8ecb05723af2616c11d2a21291603085a70fee29140308c278d865082603cd3123b12916a228a452065297625692fe948b4f6c5d693db0b8a4f2ca2280610a4e14bc37086ed148a19e422d82ed184e2974580d4e1154b10045c54a5d83de2e5c09181630e96206c82b84dc948b1fdca2293cb0b8a4f6c0ab8aa5148a30b409e8a5d14be1324596811d01b64d1c619832b194929165808a4514660fe46034b01880e1c1460395a716014f6e2e293daab4f07bc2718819244e04748ec93c10372037c0d252b9a57213829edd3cb288a055c3fb86e127b6486c176830f08b65616a9a95852b4d4f6e9e5944500c2149c29786e10dda07849ed903b0cf2116c08e82ed2b4f55bcabd870907fe138c40d874b02c62d7e09e813f16bd4f2ea2293cb206556862038a26a797018429785270fee563ca2285c5279607840e293db29231ba42d68b41142e2eb45d98b8b15c202943828401023a52442719359175220641cb848b244e123c0d653db83c2511403085310a4e16b481d95310e0655bcabd811d05fe0ffc27193c11036205c039874b0fba4f6c0b1559d86de0e52ac7c6e10dda561e1828678a7971714a2287f700c214c429985270a5e16b490e95871682285c5d68bb3171654d405e87050802138c40b881d0fba16ac1f2836f072a01cc9e55589a01609347725483a906289aac3c6e124360bb490e85c50b5a54c438195352ade55ec1ff84e31036205c3a587dd2b0e341c08b93c102c601cc9edc1bf27b60e52ac3c6e124360bb437a86f30b5a0b44169954303be02e41f2836f072a01cc0b49585823a40eaabdca0d051a2cdaab7ca15051a2cfaa9ac1ef03d62852a98d529286541ae91492fea05b1c145d94f6b9a0e1764669ccd31ed640b48354d079a0e41847b782bb205151163fb81fd09f213dca9885c7019654dca9a8081288954c63fb95312445553602e94bb2a8f17d403a4a2f945e5672a98c0c90fee07f427b847101ed1a7634e86cf0ca951dea3b8ed504963bc2a3bc257049a400aa34c18f264d4c7e1268ed6a05b0aec161902c8eef18545f941518eee054288bc61b253d29ce0ab811d14e5314e0918b098c36504a3fbc7f7222e3fec584808515152c267fd80610dc22c240ff91e509d12c2658482270b8a445c3fb807300c2149c29786e10dda314c33c845b05da2e2c5d68ba10e1a04fc1fc93a698a72c243fb8157222e0184293852f168250dca988bad0e0e01cc5cb93df15c12c263fb8ffb0102055c11385c50192445c03084f909ee1b845e98c3b28d207fc58480f709d2169c2309221016a554404884bb188650dc00e931f18a6047cac5812d07323ed2a34c0730a4e14bc37086ed18aa07bca34867908b60bb46268c43027e51ec3a5881b2b4a51daa95c6ff094e4bfaa3bc4a509b951a662a8157286e562c382807318864f7c58453cb8152039a954c3010ef1445e3fb807300c2149c29786e10dda3fec11385c5222e0a2c3858b37010a29dc9548b430cf2118422d82ed167e2cec1ff93caa553445c14587f71ff6021453b870b2aae51a49548b3ea8d31fdc7fd8081222e0a2c11385c5166e032403084fb09ee1b840ff84e901ee169c22a84bb016a554404883fb16762ce459e8423263e104489a52a9810a29dcaab807316724f7c56651179ff6089c06485c50fee01cc03085270a5e1b843768b35010a29fc9548b7b2402445c384867908b60bb49e58b76a5532dcc27d84f903fe13a407b85a708aa12ec91083fb16f24aa4211839922ed445e5bf8703010a29fc2c785ad16f648040f79117282a) (ReplayFast.packedGroup 6 0x511454e4e6794ee280c9ef8acc9aeb2d04ac28a76969750cc5fa4ad1969e09f45ba4a339696565a504c6ff2ba528160838d7485331c1430d84a51ccd059626c8298814712ac99e884e80c3059403085b9014623be27b856d2b7e021422e853125ae0e540638380814701842dd80a31a9123ae17e9540814728cc0b280610b76521c32795c7290e028c0b286e103f2486c27d830315a20cac15580610b7613e4121859f29c209fc5038a0904760a74983825904b6400410d8eee8147521c2d680610b7616e40b28157169a2b3c05194e11409028e382840111d623bc0514ad195a228cea4380610b76059423194e11465575630f81270881574e25584da95a3521c0b2864f00c216ec56895c7a9c254465ab827f143153862b684f72b7e021429895c696cf021407a4ad182ca1b840fc921b00c2521c18182ed0b722d743828ad10c6a2d9c32a884b108a207c41992af29c22b925b3cb8317362b641fc859b0fed2d7630d861517352b465b38b5d15a2185405581272a21521ea43956d02c92f9e30d8be6ab931c1430a95d2a90f0184a4395be978f206c423861b0caa57245e355d389b6572640d8819108e20cc32a86cf24e1521e29885270dc205940fc921b09ee05f4a4380852b8f0e5422e9216a90f0184299852f09b2059437081f924360c0c2dc85bb09f6521c6838299880e28820b2c0612b7e0a640b280610b3e2a3aadbc097048942aea998b3e85330a640b280610b7656fc2cf873f968a2d6413e8b8085330a6423080610e7e0a640b285bb0dc24a44a5194e709f256fc299859f168a2edc552cb9b025e186cadb429985321b8439f929105da07f40b280610b7216ec27c84f72b8e15ac18285e925da14bc29985310b3e57245a28bb116ce42ac552813d173607bc252843f28f9571e14c873f02ca01842dc85bb09f213dcadf852f0a66167cae495c7168957265d883f9171d571e0fe92ed17362edc30d8aa4ab8746dc9f191d08a7b063c29e5553891a073c229543d82462b6214cc0610ada0a625a5c2592b8d0a660b280610bd2167c2dd8b5882cb01842b68299169601842dd95c500c21cfc0b28b4b0dc24a4417685e90b1e118422a8a8d150a50f45414f7d9efa554a855d0430496095cae990aaa87b1beca1e4b4b80c215b45a54f7d84b257225a5c16508c20a645a595c31ef9574e67a8f2a9efb09f403085bb2b7a1bec5ba86131dee2b525a5c16508c2018439f81652b860a642f4858f2946123c2dd95bd169e184c5a586fb03da3df498c55cf827e4142ae6c6150c3e304aae1c16508c201842b695c2ab8f42dc125905eaaa71becaa9865aab87018439f81650bd214cc2c786e12522528c14c85bb09f2539c22a95c3025e2e6430f95b6ab870bb4ae0c6fb091e04bc30a86a510b2211ca3c8b912b6f048ca098cf51d792a968308aa504ae33d47a6416582ca0184adb8a890ad617a42c785b90dfe2a0425583f909b6206441995c7150556de0b28a8900c215b403081650b7217a42c78a8d15020fe43fb8a6482cb0a6403081652b9a15ac37686e10bd214bc33c82ed0a6216e42dd85ad2b3a1bfc0f795c104fa2dcc06183f9095634a41b7845b072a2ddc03995b6ab831bfc25592ff10461ed41a585bb16955676ae18b52a6330c04427416585321cfc03086e125220bb4ae6856b060a17a42c7853126322d8409e845b173e2e5431b84b10246187cae086c70d4621643a5880302ca567422455c18c3e573aacec0732b394c6637f80610ad61b842f4858f25220c1417685b92632187cae083f91705570630f86ff2b81573614c95cd175e574637d86152b9f4f0c56f55cd80c2573414c5403a8061a82ae6c5b92173166ca9381ef171a0fe485c8ae2ab97211c419869cab9341b41278cf52015571e258861f0d494c8e05593228d3b185434e55c594f209f453f55c384fa2deaae0c1ef16ba04f48ec811d15b156f65ab827d16fd545630a95bc85330a642309515168556e667a8245012e03c2adbc13f0dfe4e9a14cc0612b7e14c4297856d2a2a16e42dd86e10b5a1bb414c870114ee56d40f68b2f166e2d0c59c8b3f018619e42588d2905da116c1b78b3b072a04fc03993a6ab630bf417f8a929ccf399c26d55278c2a56daa8ac0610e7e56fc2c7951508aa56c453b95572a4d56c6370929105da549e37d8b3b167250f630990b3287a51e2a8ac0610b7256e4ad88a772b6a545459f429980c21cfcadf80d90b722cfca938a9507f20a6430f8a96aa4f163c03085b90dfe549c1fc93190c3e2f52a93c0612a4e0a62adfc56d0bd156f637d84ab03de3a860c686cf1d4156e6ad88b34ab6f1bec98c55b5967e0fe459b52eda6e24bb2ad8ca770e7e1b84ad89290a63312ac0f78a44853314cc29785c90a2a4c648308299007a0f6aad8c2ed167e39ac59c4e8584963a12859c6fb0c2642ca77bc0ab023e54426c3cef71b0d4c66297853122c139ae0f78e6b0c261b3c98c477985f61de2ad3c11f035955560918440aaa750f43524a2194420fe4512530784764c1aa9bcce10ca94f0e055811d2a21062e18e824281cf12b49e140a383e602f405484ad1a52138440c881d244e16ac051818b01cd54462cd84b7035a217435254e18e0a166c30a84ab0d49525e38284e2a90f0ab4aaa801d002e035a0c5c05d035e062c09287230e66332aa3ed2e909b9))))) (q (q (q (ReplayFast.packedGroup 6 0x11541c980f5014206b43aa874b108e058c32d813f0c362f723adcb390166186c3ad475da4ae50823adcf8d0eb609947bf82d126e234c4501475ba28e287218cc1390402571c2db85b502a204bc616862917ce0c64a2f8f8d25da55a47bf474f827a18d4a9b431982720ccc5f38629185a571c1aa82ed0dd21bb41878acd16722d140f186fb096a343c495829f0546182c20784410ffa1d6c3a79244853f16dc2da815100c21d746c192b28273520c18c8139153a2a7c54d8a930b722a541fc952e827304e45a141658e1a0bec95b413986320594a41806102720a7c5f78bd115de24c449992b306021c1c54b4aa1881e0a6c68d4a9783da0d2c3d98759023a2f84759908928ae06e409f807317da49440d28be9083e123c0508e5b238524ae1b28361290224aa548d2312366010c07a4791895256123bbc6f50dd21bcc37692b3241e084410995dc853f1c1418c95b1053e059461681ef01b21edc3d787b30e961e54423875902c605a40dc813b00e603d405081a515d6186cabf91ef0cb50b162569532853f564c57341398632520c0308a9117de2f443838bf302722a5c5e1413985922fcc5e894670f5e211c3ca874b0eee24c449992b30be207b41808be10cb6048cabf82c502c605a473e832f02721da418a8791053d2a4618c95b115212a5e31a94ea95230c640a895150e7d053e17382e5029e08ca18cc319153e2a6c550832b14ce2a440c79563152d2a8618c8aa129062a742dc8a9515362a7c370816525220bb425583f92b910c66370816525220bb4a41815115d22ef45fa8bf1067a16e426481ef17b6030c18c8bc5027a2f945fb832b15e642b45e44be595d21b840b2929105da2fc418c8bc5027a2f9437f95e2863305445748bbd29062fd42dc8bdb018616dc370816503fa4a4417686ed2bea0cac5798bc9031e2fc40f784c9177a0cf45f292b709521b1caef92ed0ea21e843958319026e50e2aebc6ff023a575aafacae917e22fdc37f86e102ca4a441768be5256e2bcaaf9c1d701f12ba65748b3eabdb1b84af4c30f25212ba6370816525220bb4a4195e915d257b2af8c1d701ed2ba6af58ae8abdf1ba437682a32bbb57741754ae98b720fe457455ed95e24f7e37093df252157ae3829592abd305940f794971032489c56686e125220bb4256947cab8f520c5a054eb8602519c30a94ea9b07360c48b53df8e0a571a0b2c15114ee2d0c59f90330b722b340b28b3927be280aaf2c6fb2bd1520e0a894832bc9552620284e2a907520c0a8954908c651aaa41c6e129060544aa492912bda57ac1958b4316722cfc56681272576063c59955ed860e51aaaf5c2ed16862cfc5668b450e0657a60f48ea0abcf142c2e3554982a25524af2c5c9044d577e0c79250aa93552423095deabc707bc09184a71aa5578697392feabbf2cfcaa494830e121b8494882ed060a2cc409e8acd023a07bc20291d8abbb073c19455498b920544113948303fa0544aa485030b9214242e380cb02ae018407c9487025e30b41c9947eabb7047ca9b55d99fe617547f255d7895e5612ae9c57d0b45571e1769592ab7f083c10982e4ab2f161c67a52b1a562196aac9c11d2b1f12b4ac2c1e325fe206c40c874b244e491692281629d4312bc30a8ea0a8fb07bc08e81a9037251f2ab9d49508821fe44005557a95a19fc429869eaaab202c42f554982ae17240308b39168618ac091861b0a9604bc7f894e18bb23f922a5c54b0ae547be01791ef1cf9521e2be85a4a56f07bc08e8d7509524abc0dc92b6904f1704413548382a250ce2e49032a8370be482a540b85da0c041aa8bd2a78f004c01080b4a67b0bec75952e98c36451e09380a71d953ace0f68eb2a0ab048c30d95369ddf04f40f782f12a913ace08e93c69ccf1d1407a4c07a836301c82a493984260d9430485129153229c4548512926f24dc49c851282cf24c4499851282a3059c2dd815125b63fea5a5c2fd2a65059e2dd8b410b7605447fd8b4b14ee118422a8673168601cc0a895570e062cd459c8b3b03da04fc0b3874d1096186ca3c4d7583de047c97492ae969716ec0a885c5168229dc59a8b3f166e2ce438583ff16962cd40f6845b167604fcab98eb29697054459f85bb1682171459b83ff168629dc9548b3490fb084410794468f3f30b454b812714cd05460a881fd0192170c97e847101f105862fe862a82a30544ab686e103f2486c18182ed0b76193c2e2914716722d2c3828a03166207ccac9415182a211842dd816102a1196e32d86c90cad05865a5835505da3bbca428a0303d62d043818b39185a186c68741518b763bbc59f85c300c22ce40a8857303de17142dd91471682280ca0a881b10321d2c913845b167604fc566811f0952502c0b0475d90fa21ec289449b8c6619620a8c1510936116c2df85c300c2239c474875d0c42144a24dc5bb16722d2c2e285bb167e451c733415182a2116c2dd8eef167e2ce40f785c5228e16fc2e180610dd21b842d688e7168255ec50188e9168a1c24a0a93590a2620641cb88330eba183433785fd2436071424d848d16791d762dd85c50dc21bb4ac7867905da35d20a8c5bb1dde2cfc59c85c504c611a45a581ef228e525c40b87dd10361fec3828443168255ec5018b450eba129c309836f02a21e7c5989481081e5552983c0610b49451e8a394829ddf) (ReplayFast.packedGroup 6 0x2f4623885bb1ff52f3e319813f165b338432c44718b7611c45458471151a01842dd813908e2521c0978a651506186c09385970966576492b8fea9563063c30d81271562560c0d244718b760f942388bcf1942171463b813900c22cb40f18ae9023a2f445ed832b290e30cca36818f191604bc0d284b30ea220248db8c9f09763fac12c8f7297b716ec596811d00c204e4ae98ca51916187c5e54bd1a46249748fa4bcf88e216ec0308a73025e521c508c5bb0a9651fa45fc5bb175911c62e18a1108e20f942dd88bf17592b2e12c82571d91284645f83e50b7604e403086e9175a2b8410e8355023a28441958151025e186ca4380b31b0e3af4136927308aa18aca7385fd2a86122c5654a1182722b8414f86fb14212f2e09786291ef209647f94bc7823a51fa45fc6e1117e4a445e3830e9793184c77b4bc7917e0f942dd85c300c2152c5e3847188e219ca5e3c6e103fa4a4417680c9178e2b7c0f18139023a018410e87030dea1bcc0978b950c36343c5cf815303be550c1368bbf0d7e504a5e3cadf02721c0c5d88a118c2a4f0a45fc3e50b7655bc09c835505da1c0c146903b03c611545088633027e41540a847a783d2063ca0a87a7062d1e4609f8a3487cb16ec1f28a8b0b7604e43c888bf286d2f16910848c978709b441d4bc1a91a522a45fc79107ca16ec2e2958b1716553c5be47918f22170c45f847188e24bf245fd2230f210f961f28a8d027222fc1f285bb286d22fe1f285c5117e0ffc5c64bbfa0122ef612c824b1f1522fe3c883e50dc24a4417687090b8a22fc1958ae316e204740c78bbd00e64f025ded1f5014212b48d248bf827242e45db43e582720a2c1f288bf14fd0f9609c84d90b8a22fc900879104c6171406c813905160f9445f8bbc8f6f35d40dc87b6977b07bca4b881b108e1c245b98b5b255a3dec09e8c06917f0f94af6879087cb04e4145879107ca29fc2e286e125222a0417683ff177a22fc5474bbd89b20cac65f4af385a2341a45fd5c9094e2a0a1f2c3e503de04e414584d90b8a4804a4b82ff1032489c56a947d09522dd23dbc11f25750f963c888bf080a1b840fe929105da07bc38480c9292e205c40c87dd244e1edc1f2943d23b10f962e28ad700c2087409c86f50de616b40df8137027e0f940ef8adb06de550ca40826d15b204bc2fe8c528f6f07bc08e91d9278206e403981a5014247d23cdc2f903de1c143cd87b68f232bcc3c885bb151613642dd813903de050c2dd85c50dc2486c0e2949095e716ec09c9529288a0bfc579479b827a18d43cd47918b760bb45798a8b027216ec1768af302a22ba438281230f222b82579c1390b761714abd944507fe054457481ef292e2064913903b095251f2578c8af05f22542577d4970c6636d247ec911051623f2576c30f243529169458394922f08441078213289d22fe03085bb09b204e437086ed15de22fc43e929124d250dc1b2836110aa240c4528469122e114c52281370c6a1c140f79054917f018426c88bf15da291245fc5bb15d222fc17c944515152bbe03084d9061e2bb648b8468917f16ec09c806102a22ba45769445117e23049344aed8e0a04f46ba8aeba0762b82574d5311765291647988f524d1245e3768153122e52041b09269041e084c17549178b7e170c3768365127249a410782ea853f2ed41468a1a82a3566c5cb41398272119c0a88aa10271054653b95c7027215c414f85e90b1e16dc2da815100c21b8437681ef15d24a4433c8b39122e1834310873f0dfe129c5224ae9853e2ba457583088f6f1ebc3db4aeb85da2ba4ae385b502a207f4a2f81512b8e16e409c8b2f0dd22bb4575845b16752bae59c81ef0992048c0b187470f320cf459b8b3101864f145754aed8272116c5e04aeba8520a6c14e832916652ba6ae381390ae216dc2da815100c21b843768ae9252219e40a785ff122d2ba609c830516720bb422d8b3b027e07bc09181630e961ebc3db8b34853f04e414f8aa188c22cfa14fca7715d22ce459895c7053e04e437086ed0ae22a8433c8621159a2d1417895d695432cc409e81ef05da048c0b187470f321ffc17695c7053e1444287813900c219bc22d8b3b0c6e50a4550844695d30544ae3829f1a9216dc09c86e10dda0c140a785ff0ae219e2573c1e706952a5635e85a882732a542318138952b2a545a1491791d2144c6c08916952b2a5459f4a9783e610042714a95952a2ce454b8acd166a12a48554a9785fa2cd254acb4302722ce40fc86e124362b3418182ed152a0cac59f861b0e0a4abcab1881b031e211caa28bbe952b0bb459f8705255e12a45e34a93894e54ca09cc13914ed287637d86132aad04e609c8b4292670e4c07a475d899e46dc34195548633078c3ae834a827304e418c95b1185a24cc5738aeb0e0e07b430d8d0f08aa2bb2499c12f063256c450e8139126605446a481e3185a528c24784bb15262a54383885c952b16d42dc83a317962f3c30d839924ae3f6a549cbcd17be1c1c0c894d70695287618c83349267520c5e98af128162f8c383892b896621760f68eb3069606e43d9875924a11ff608f81ed096a213c3aec7af0f661d2c3ac9244853f23a414f475b83522174938431982720c6409781512b8e16d419582430b6e0d54030830f0eba2b3410e8c2d06aa0bb40f1875b2946123c36185e90ab6)) (q (ReplayFast.packedGroup 6 0x39c13e831701f62b4456a8b73034e567417f860a834f047c0f1827d294612ec2478b79015606441cc81a70ea22024489845516ed1ede0238ddd01691e563618a328f270b1409c831701f60184370929104d20bb419594a3025e1e44548848f0d8212ec3618d87014211543c9811d1772504c09f861b17211e4e56c8add0f262b6a3bcc3f916e51d6e17f9514858b0b142da8139062e03ec03086e1066a07f494882692946517c09794e70eb62c6c5488c528eb71b8494894a329ce123c2da82ed0272018454886150b5217a42ad8f7c858b0c5c3ad94a303fe03ec2da945f027201843708335252204bca7382c515222a92162d4a30dc24a44a7385b50b6e16e409c80610dd22a44a1182c7058a2e4a163c1e3023a0b1a3adc75b06691cfe10882131306568c4b144718df612ac97f40e781ce0f9407d8b5486331c1c180892a81cf0c5c07d81390b72039c18c8c0d08e20cac57f8bfb03c604740c780ab034a1d4491388091032304c0f184b3236e305c2798c190976528a279c3f909b911c618c80fb183604e4030859b0b6a16a42384319862e039c370929103fa16d407d813900c209a4a51945f091e539c18c832b097604bc54884f318a62be2279c5b902721cfc6058c0f17f213cc991473f8272047c5844319862e039c13494a301f616d42db85b90272018437481fd28be130c162c5a90666563454883291b0e24e45e240e78b720c5c07d81390e7e039c6068c09058a3064a51848f0976304c57f8c17023e02ac1cc81ad0ea2202442086c705f624aa162c5b9181a0fe43bc40e78e7e0c5c07d80e7058a0c6418081ed0e0e0d2c3d787950b6a16e409c8af715fa2be40ff94a328be12ec1d18afb0732048cabf812f04963e1a18cc2c50b720c04a99954f094a302a162caf501cf04e407382c50e0e0c040f1834b0f661d643db94a3091e12ec18c811f181e02ac9a147b786021c1c4958c10858b0c0416240e783c616e409c8bfd0156039c60294a3091e12ec5ff8c03023e06441cc81a70ea2202442086c70d9e0bfc30d81b881cf02ac2dc8bfd03c60fe4073473f81f604e439f95bc8f4b071caf8473f81f61cfc2da80610b521e9407d8af503da0c0498c87af108e03ec2f4855b2b9a196a3d2c0fb02721cfc56886fb17910c5e3db8317027209fc4f2472f895e4edc39787a504b61d64aad47b781f60c5c53c472fa76e1cbc350431781f6352407d83172a2204e218bc31704d204e407d832b01661e44030821d184e361a3c9c61b02461044ab9431782720c5c13f826901f601849f4821d0b6a3dac30a835505da11543148a0f2842048c09795c104b23de218bc0fb169e048c07d87b7169d09a6530875b13ee1b84948879314220c3c19585b902720cf42d686ed17122b7c5b684cf0186078c08e823b031e02ac0d287510f0a1e84134831705361cac111813705d5298607d875b13ee284419587910dc24a44176813900c20874af58ad3047650f456c812f0c363d84a0982590d7e3e2a4fbca1114c2284409c827f05fe1c14ac989f68f270f9407d90330f262eb251ec4c9257e22da3c9c7050dc24a44176959315c11d6e51e8b50858f19f425181910eb506e608e81e30caa54dc425884503721d643c981a504ae0b1a5a8c1392ba22ec2530c13904fe285251eca3d01f60f9453081390b7242e45724a618dc240cc94882ed2a2a2ed251eca1127be0bfc09c827f0c161c140f78ea114a5284607d8b5301f62844567424f9ec2093c7bb4a1185fe57aa47ec4af20d64c6a3dbc629025e03ec09c8061043a186c5e5941328c63af2305c7050f6d0f9647e8139050203ec14583e50b2e01842e4948718122bd45ff84b317fe047c097861b1fd61b0430548fd80c21724a4380fb07ca50cc195879103fa04e4140854b043a2b3c6c3811d177e473445fc0470f2f031405a43e581f604e414083e516ad11c607d8c1b18265734314860a87cb0f9409c80fb2b510f961f280fb286611c409c47918b0e090a305c12f02463fca238c6e105022d642cb8b4f25220bb438182812166184c42c884728f211545a843e581f604e41408b5302720a045ac85952a4d03ee2dd80fb151603ec2388139051629fa07dc0610b761e4407d83e503fe21f406484710b8604e437a86e90de61b8437684550ce603dc27488fd010202d425d9269003a0244aa8842503be4a0c16e86c10c150f9650883e5117d1e46508847107ca16ec09c95650f2204e42dd8797051207b43838a4f08aa2f4452b4797827216ec03082ff0b8a28f462181eb290e02a422a8c4d027e298412c879694c328f461d83fd100b02cc7a5479198aa0a2452d40fb88e216ec09c943708e228442dd80fb14c2201418084550ce62e840398790900b16ec2df85c50dd216b462d8c5d0df630ec26781ff0192310c22a80f72b16184c62692210c6651e44258843100a52b4a4a8c2f081e523c9534a6181f616ec50884710272559417f8bdb051229840f693190f5e211c52787070c2651e422a8a5697b716ec508847118ba04e4ab280fb18862f6c22a8c4c97b728f40f586fb17a304fc31982ff20a903ee508847107ca16ec6508ca318aa1bec18081ed06961ebc3d6883301f6211c34ec6fb0d39284603085bb17a22f6ca438139051611c40ff80c90ce62b545ba80812a7e047c5084bdb82720a2c23883e516f5) (q (ReplayFast.packedGroup 6 0x94c87f4ca19b0e04e264fc3b107864362609d09304a64042543d01304a64252535cc1314d520fe3858597107d257e384895e94d729ac5434bfd8e0e2ff41a74c838dea1bcc62dc11108493156008801f0169257e2028597264922b6456895e98a73f9c2198fca989b12b47844af19e16194478748ad915a0c045784c3b8e161772619d2491f3130be9a9920298371c249924c199c7e137260bc1e327e530560fa870d26a920fe2ee883f0f6a0d32609ca6b03da079c5374c118e1641423bac5490ee9303e202945c92bf257c4614c0d8a5e11b2605c3b9226130262a890ae97f72fec4274c0183e63002430d26728ea21841e983cf22a9301e24684bc980b4744a1d84f2980718545fe94669803029c9974bfd9c82196a5fdce412af92c96154801d16492fe678e80df1d2d2fde1cc8f3a97e74854a40422980be08a25f8c4b526b52fb62c986a0964b0aa400b8b24835f04740d74be7896e12842598c828ebb12643ae4be5aa9a33b25efc6150df607c417e884f17bb3904a3c4bdb83e6525a5e5c8330d35028e0fa870d014528ae5158818836706cc2704aef8e0a2bba592c0d7164927d6089842893d712ec36246998d3228fc17f89ea8d330bec17e89f48ca7209434c865296134fb45844bc98c6a0bdc57b4bc58dfe34a2529c6150c36294a5dfc1c509d12e1644c82851109295e3ac81ac945b2e1452b8a2c970b2e14143828318992e16600828f1829295e51d828514ad2dde008801f015d2db690d81c705d12d4637486ed2aa522b657882f71159257e4c782f512bd1dd602f8774969b12bca014b478a5e1682592c6f50de6042c7d645c78a0e14342e34b098e0e0d2a14cc36105312c1e298839495ff15441c0429986c60a6457ec0cb07e12bee1fd8b0e95ef1c1c7364af580ba00bc8f84ae78e0e565256ec2ff2bc92b6e2568493164929ae0fa81e903de29aa56bc01d055d2b4e0e39538954b071caf94a879556078c58341af95ce4fb40d744ef820e13ba542d5b32b49298624786ee89df01fc28782ac85331414af3416f8b0a0e9a073c6e10272039c14c84ef14c216ec2e1814303f2486c181816f250627dc13980cd01ba04e42dd925d00c2521c6c34a7d8c36049c75e408f8122023c0ef4a618532039c6a481f90dc213bc52ec1852435283620383f9141913be073829909de01842dd854b0272050c0fc86e1243629740b989f70b860c0c53095510b8a3fe453cc04b01592986ab0823494bb039c14c84ef0b762ba409c85bb0dc2050c0fc921b00c208740be817302a2186c4fb8d872ba61afc75e8a11824e2baa4fbc6f50de609b4137921289df0a6405984ee93072d3c13f8a0e8f231bd437987912b6e477a277c29902724fa40738d4903f20184370921b043a16d437a86e90de61bb44c191d509dd260e14c813927d217a40738d4903f2118c370921b060616d42db85b900c205f44fb8317002e08742d4832b0d7e260a4fbc6e101ce0a646a481f9243605f409c93e908c60c0c2da85b900c208742d492f706561afc00789838552341c51780e5114728341fc8a148f2b002c00680d6863f043c18f82a889df361c3c882450646025ca7f429981ce021407392d902720a6413e834701ce07dc37a86e90de61bb427782272b3a16e42db85b5169a56e445180f501f2031c3ca91d507f228ca451c06104390a660738463053113be23180e68533039c27792db0531195e7428e7e85331b8407385c90f9604e4140822716ae2d4c5a6929106060ffc1768b470c6a0a645a744ef8cae2ecc07380850cae4b645d686e1044e4a44176845d17421c145cb861b09de212c40f92af15c11de62c382448caf039c04287cb03ee04e403086f50dd21bcc37685bb0b6e16d45b395b9246203e4063879523aa28cc32b8b8d07f22eba32bc06101ce2d9c918813903ee16ec04285b52b721ba437a86f30dda1f2c2db80f9018e1e548ea8a330ab61de422e80e70dc24a4418182ed03a21ba44518b9f16c22e54319861b0cae210c3cc942905360a741948b6c91471b8494882ed1145244e14e942891471c1445186330cb2212c40f891307f22b5a489c1e914b9228e1fc8b848ef301845b39231027207dc2dd80850b6a56e437486f50de61bb43e585b701f2031c3ca91d514661de4ace47958bd2501c18bc39508ba0e0207dc09b03bd039e07d80e7062e0f96a358a8a862f039c18b80fb0272018437085b70b6a57140fe9291151a0f94a5192ed28be0c3c45288a3256657bc19984bb08aa29945428a8314fa2a1c319812724110f9609c80fb01ce57140308a89043a0f9419587912b8a0cac2dc89130f2a29e45328a7d095a08ec85a491387f22a021f2c31701ce03ec5468a890dc204e4ae2929105da2994af28a8e84d3049c53741b9838a50020d3c5852441039e0d3813901ce0f9407d80610dd21b84489822717660cac17f826915c22dbc0f1811d0476063ca4380ab034a1d443d0831b0d8e1b3c3418ba909761b1430681b892571c14ac74913834e04e41f28bb3176a185437d93c315c11e4e2da85a8834f069c2da813901ce0c5c07d8061025e29cc3c995bd15c62e6410e81fd28be0cac5b8823b1ec209647c586c309663e223c9c1a714e604bc2da8139062e03ec03086292b7a2edc5cc821d03fa187ca2f9412858b26241fc897a834f1e4c16285b90272) (ReplayFast.packedGroup 6 0x13fc27e84f90a2a131ca19944f0866390c7168029006200ec3f987c5288a0f0c1d680670a6634fc6fa8cb919c63834723810280cf13fc27e84f9098e32ac6608d111aae356c0338103812a488401381031bf5513ea05943309f2513c2998d6129a60eb46ad544f891e13e41e183ad1c6d50ce675853307863422a05ce110ab61ef410a853b078a0eb436185a7281602cc28a803d1c8613ec27c8cff19ee35e423b801d0851502e2e48515007a133c26480d9081a1f9c3f687bb105e0da430d8564a7ef10fc98753df88ee0eb47044e119c221ef2987c4cb099a132463c8455190147761618d189c8f133c266805500ce0dcc6fa4e438866391a708ce11087210cc1e183c5075a390a708c515078a0f041e183ad1c22390c723c369261e38b2721c4f91c6e149c6828e2f1c12534c7134e379c66342470694d31c5538b626584cd0be61052708c03d1c22149c2968d6c9c2300f46b48533078638f26fdc03f24220fa404a847d23ba077a6f0c0471ae30b0c69141458be632cc27f84fd0996133420e80fd01fe348c0238027015e04b40a281771969351604a80269a1b17546cb4ce58212352a3ded40b1a8a132c2668ce51bc200ec1e283c107860eb46868e371c8e38442c094d31c5a03fc21a84170e521ef41b4852525ea35c2672c38f072233947218383286637ec3e693df00ba1ce497b804b1a1a03849fb53df8a2a14e42988d7127be391aa26c5811af1511626784cd29a950e698784cb099a03fc20b5433899a0e441c18ce5297637eaa14c109004d508e02e8372a817502ca118e10a817502c6f083b12851508ea1994231a1950de3b88e7ca867502c6f083cb2851508e04a9422a85337647235423a816378402780b4a8170f141d68d0d29b23842a01c40d0fd21db2a00c52504314fde0158074a7bf1f343928771105639f42cb8d88a78b50549fb8448998b14bc66253c3897650829dbc6210c46209a9d0c3430c7e1bda904d2090ce63504a714e9d813e3a729bdc63d0cf14d8638e85b909d207241fa4aad80c22ab2812d58904ae092c77c4fa38a1613f42d44f699ed20b0c15c8fa29e233b7c15c8f10864b0c94a264f699ed20aec81253218b76471c9908274a6b74f3c1555355a6aa26e430d89e0a6ab187c30a89b6a6a755d48e3534384ea46fc0688234a65f00540668235238d4cb630286010ded3dce21c843f1ee54c96a8191c1019a46fa98dc71f26364bba990c0cd048d4c6e2dd835509a21c7c19f85690ada50842f586c31cf209d48df80d1046a0b6437b93198afe16a21edcfcf056e4422149c3db05254b7e2a782348bf717ec2fc86f6a5b319b492b4bdd83e21c1c5ee834e8357079405281aaa5a314dc31652bf8d160ca295ec71723d94aee0f88289069918e631d86390a254ade38b92d30c72188433c52ad8b5e100c2ee52a783fe1c8490d52718e3a17b2933c71b252149263849248a4a31c3c362524b86f25192924c1f30816138a769ceb705763b4a813d0272001491638886870dee1a2490852138e3e16e40658aad0bd64e7c8b752098192173a901c5550ded47c65ae91f0a40352ac01392cb00ca09e28f8cb990c3e2eda8f1c20f04f5477e0f88c3aa3b307c41a651cd828e061a87ed0db21e210ec7cb455fa1fa157c147828917c543f651c8a4f0516288a2afcbcd0abe310a7fccff921be43f421f8f9a9a8713dc6a151af8afe168a8d2c5690ada4892617c1f5185d45f62b58567244945560a38312a28f4f349e887e30f11450638b85ec98bb1c2437f8c5ca13b3c2c128909ca2570a1c96f512385024c8287cc49123c53f9e6c38fe68a3f149428f4bbb8d122eea68bc6491a2d43762ac9598a173100c9b050afa2fa3d067a083c307960ec479450ada15a42bc1e183cb1e3142be78e83d1224142b689d9129078a3c8a801c25d200542262e28363211205ba855c3b1223d427e1e783c11e3942561c985e88ef7030c055877aa1270f041d790d89fcf46bc758909f04a23c327becf7d1fce3d2c128905e9e833d041d983c522a93d0679983ad1e81422600f92689ef72cfc59b8b31168629dc7bd8b40a0d7149c2d2506980ca154a828c3b51e7540ee0f7895e842f085c5a05013886e3cb276dcedd075a3b6a71fd24b0aa530ce71f8c3321f140261e483cf21b50566ad7840502b13fe67fc8f9f08723e4a7fcc43d0876438a7f3cf7d216d3f06a259503003a49f49684f9983fe48f27cac11f1f130e647c3c4111fad3dfe06190a098331c2460c4d299a522dea7becf7d04a64dea7becedd04aa401a77bcb3516860bdc5984ebd966a29dc1808b429d6740f47918251214d3ac68d78253213d085e10b8b3698774d449968c3a9d574b44a814e5f8dea1bcc72f4ea18a62521a02fc05f25793a6e5a78b75050a2e5a74cc67707293a167d88fc108663ee228fc51f0a3641a2741c51d0a4214948b64e7f81924bb22a9c553046539a6734843f086a4502734d12b086e448a731ce7f1cc639a42198e709cff39fc21f84351d5539fe74d84371d3139b602394349c7f38fc87c4e419f2a3e6c1da8f929c7f10dc21f90dc9b6b003ca784d839d1a39d41298e829aeb43d412990989a6307a49d04d29975a0a145a945bd8b7a484457e477984da1de24fac60913e901e6017807899c33ac412c8f4b04ae3ac265fd01704ba3c12651d01d213a)))) (q (q (ReplayFast.packedGroup 6 0x3f41b1823c86db4c041c78e27086e34ea11ec37908b600a403387bd099e132c2668dd71b9e370c1c985f3199a01741b987c90e5210740808da904260b3422981d70a960fd2112c0fd06c600a403384cf09920e9c910899d18e20034204836d1486375c1c98389059a2b4c2294203841611ec07e802900ce1ef422e845b0a2a11f423d847706c61b3426684c906f25204a32929703ae114c3208645252a144c00882030426275c43788bb129225641b683290c2e183c4338d8b1b8625c411291f3047a357228ac02900ce0e9c006836d1bae32cc1b184cf098e1324910899d19e20b3428a420b88ee11541054515879647546ed42cd8a9a1904289420b88b6133c2648c6500521ef40db81c10d9a321c22e8379157a5204610918505f2212c421874d0f32058c15d82cc81fb16242c0858501fa11dc1cf820b08aa133c2648c648417082c1e5848f08aa116c01487bd099e131c0de81b703821b342648c730c2631d4587845d156a047c9f987550e96211c0b191850602307c61c83430c921c5437b44b98e2217aa105c0290f7a38f4715838f1bb6148c72180310726338a07ec455097d00a63de80290786082c25c851507620f2c6e38cf1012a10346e780fd016514b6ab08380881b112c23b8d790a12108a07ec3c30ba2036426784c901fa1fcc3f3840c81fb17cc26584cd1c5a107421b80fd234e348a28ac383041512e6105838300520f0c6e883c70051082e01483c304161454014820b00ce0d661e383cb25ee012c680420b8f7a00a41e180670416370c1e5852c841700a42e883b10f7a0f0c28c8067099e13241ac8543288a1f243e387250f8a1ca43f4882b081a15741e580d9041614b46e78dc719e2025425c420b8a3214b46e38cf108ee534c4fa930f0aea36a4307820b09e914b698091a9254214ea1cec04b2aed040e26584cd18f100a60818029073901162c085128053019c3de804525ee4a84a038dd91ae600a41c1853b0aca10dc21e852c8a7714ec673452d80ce4bdc0068dd9280e4a8429687bc8acb133465e8d2701c25532296c7bb07660b0c69b8d33289a34aa022c0670f7a14b497b800d0052012c027804500a20e0c2b28e2d0af651143e687390f760b0c6738cbd01c2017403a47bb99d635846b183b3289a356a2bdcded19e637a41d9944d1bc515963f987c5288a349c1618d568a5b019c29692f68a770b0c675452d80a2013c02587bd0a5a0f24673452d85860f24675452b879234221cec10300ce4a848d48d731ada14ac68480e119c5040e1ce83c5073a040c3de85190a5a10cc7218e2d00621fcc67187c5288a0e2c6fa452d8a5a0eb4706452d87820e5c7158e331c6e11dc284928d27ee34fa081c7bd00ce0f141e083ad0a76040c7028dd50a5a133c26486c30166169c06c85c9081914b628c87e50fce1c943f887bb288a15947168369007614b22b2c43f086614b2081c519098e0d8c2c094dd244216942d485b90e224ccc00880290092011c7218e19248a05142b294d3265a358c28985550205159626684c91c4a34cc25d843f18f514ee67b95091a0114b628485811c06378ca5a8d2a873b019c6ed839d19e20ecc1e48dc72a1237421cec0670f7a14b42d285a90e2217242ad84cf099202cc06c840d0fca1f0c97794631b1602346e393330092011c6b88d54811b133c265808d0af60e72296c4cf099613242ba85810b06371c6c5808d073a1f443f380b301b21faa1b5c455070105162d285a90b721c4434486f70c823aa203cc5010b49019e03385390f7a01e4296836b1a9a051429683b105720b0c6bf8daf19d234aa1b5c5d1099e13241c8853b198203941b5840c8a77174412c853b058632f415f925b199114ee26784c901ca500c73e452d828a14c429c84f9099e13246b68da30bb20e4467180e5280600bc15c880f1b72347c6c9452b899a0e441c18ce31bea00bcaa641458a6214e40a28d6d079633aa1b5c7e50e4a51141c18d56828b05141b582c319ce0ae4099810719dd051629888130796368a03cc0670a5601e4682852b0a620f2c71e407980ce012c29c852b1ad214c471e84f90f7a133c26584cd0992367c2ea8079015e036420687e50fe20b0c69d83c7076238bc70494d32442389c3e585f3083a03f40964079812a0ec4704406789f21ef426784c900ce01e43f78ddb07960ec46788dc7012a534c91092111b9e11f40a287f30fce14ec6eb852d1aaa1594686840c8a771ef403380790fde376c1e58cf109f20ec46e394d31b9e0254910921108fa05143f987e7099e13242ad85d10a7610340248d6e9027133c26485d92606038ca0147ef8d86169c6cb8aad0e3a13123f6c0e51b2d1fae655840c897338b405784370971159606c80951bc202ba03cc06700f2375c2938ddb0a2b0f1c6e844b9808e348a03cc0671ba21ef41e383c91bb614cc6aa8d970a2a133c26581bd038213242ec87ed0aca36cc3288dc307163334072840d0fde1fac39c881300f2186c30a932709711fb62ec84cf099220ac41787250fda51142068dc301ca0e2c6664cab8bb2365a05fc0bf2889019e3de8e1100ce32aa688c3c31c6532ae65583c3078238ca655c4fb09f2145429983c507820eb46b18e051a0200f49108e431c4a040ca5a82c31a6d040e01e8ded28ca5114a3187cd1b1e1dc44078d9a80cf0f14a058e110f7a) (ReplayFast.packedGroup 6 0x47c1b884bb09d234dc0e28ccf23850dc62668b231586183436981bd036e1b342bd8c9a82c31a2425d86f7039613a2081c10302c2115426584c908b632720b0c4c90d9a07040db84cb0db2001c081845506f208f422e80070db2132c0db81c10d9a1324563841f0c9a0584a40423d8c1a14d4294839508ba01cc3488ac6844b14bc29485e48207115411e83ed090211341f6823d09020dc41f7839f06c6191431e86490dce076c26380070bf6032c0e884c90912336422e84510a26225445d88dd044a2ddc0814451800e183436c81b703821b3426485350a5217941ca945b00e611442048a310e9a27c2228cc2b0e9a2b221b8c6e708a20dc2240c1db03ae131c37b837908a612041f743ed8dda08f40eb83ed08a6001c2fe836507d6032c22a85b909920fa43dd469185fe370211ec45b0d2208f41bf800706f20fc41fa87c909fe144431547c986c6001c3e4847d0bfa11dc41380450fa314d42a547c98d12001c0e7844f0d821222348c00708b618a22a5c54b0d211ef650a840917590e861d08363029a009c210847c8e9b0be46e046919a2237422bdc4b5281e2fc22a5c3c1078e376a11ed35d0af6001c30686d9099606dc0e086cd09920d8c22a845d08b60de42a589c7193a2b1c1fa89f5104e14d4294839500e608f46e0437f8b820dfc1fa457b800e1b6426581b703821b3426485fd0a97115422e845b06f22b1c64e9481083f506c614404586c614bc02243e9800e14bc29a83e91c1a0eb46ed43e987620f0c6e343738ae217b20ccc199004d0dc60e883e90919040e08f80a719cd001e3de84cb099a13240818371000e323c22d854a80cf0fbc1f886ed0053075c2294007800e00a43de837300ce15ec1f783f10dd20744246406786e6001c3a683ef000e0dcc3a68afd06ca040c03384c90b721a4420f87bb904e274c20488948d231334264869119251d361b880290f7a0e241c18dd708724f7c7174691899a132457e840914a91966344848c8c830fbc1f886e92819185e24284870dd25072307c19f27250dce08187bd06e2133426484cf18d6116c30d8c7286e3040c003806706e2133c26584c918ca26c464089b306f215745a8841f104d0dc61b9810388c211543de84cb099a0dc4648861b020515d6389860e86e3001c1b885750c2e371c1e08e048c2f0eb41d78dd08aeb001c01480670cb10dc62318455000e00a403387bd06e212ec30b85750c8219668d4838f1a0a0ecc7044641800e00a40338dd71b8e0e241d883ef1bb616e4ae946178f7a0dc400384cd0c820e0c30b464187de2bf42dc8a49081231f230bc0290f7a0e242bd93df1bad183e25d8bbf177515d621983c5075a10fc67b8d2b1cda380a2aec3ef22de112c1bf81d106da123228acb5107dd0db634686910a2505162dc916e800f0db422a80070052051471785150782375a28ac1450052019c28a92f91a0914560038029028a0f24717414586da019c3de84c70a2a0f041e383c90aea0e3c6598ddb0b0253742ae80952a0653742c08cb306c6131c2648dcf085e05122bac38f19e114561c7800706da0d8c03387bd1ba20f0c1e28e331a021604a6e92210a2a53742c08007196e0db403384c71c4a1576226848123aa169228accb7098e13242198145936205121b6c36d06e713342648b9e86db118c2308007284215d401480670f7a132c26683730e3a1c4c28a855d06da324464c8c9b073e12c42c985a11c650db62668613158a0db462745158db206dc2668c7f187a183c55c437388c61184003942100521b640db86cd099a4cac1b98c7f187a2ae452483010cb2145442680e51c750dce23087bd0c360dca2aec43d0aba0e3c7174575800e00a436c84cf036e13342648c6b284230dc2ba8c6d08c62acc307c30115ed15d626684c9099e1184635436d86020db22aec43f087a37421b6c6d9036e07043668b2c81fb032c1fa400781fa00a403387bd0aba001c1b684eb899a2e421b6c47706da15c426684c909d6186c64a44eb899a12ec1b9861317490dce2668ba286e3133c26684c918d6118425d8c6118da184c63740078f7a019c014855d08ee0db41c780071b9e0f0c9058e2a800f1ef4014855d08ee15ec033836d07260e3c26584cd0be60dcc1b887cd0f921ce43948e2d083a10cc0018007199a1fb403a43739b8615d46684371899e13341b8837309d6000402e8e4319990db62bd84cf099a37c4713836d0722375c29184331c8638b4000860e86db389c2bd8df1099e13341ca8cdf06da0174716860fa9ca0dca2bdc38307160e2466f8dd71c4e15d601885658a46390a2aec0fd0f7a132c26684c9191e040c230861b192103f63de80fd0996132422a845b1902152e30d8c9c8a7702741d445158db206dc0e086cd239d11f637683e708a508f6176820385f2476c61440fd88aa1ef4101847701fa10fc2198d3308ba04ba07ec23d00ce00a407e820306c6131c26489b10786145423e81451c791456a688cb888fb019c1b180fd099226c410183c3047a11dc263847d028a38aa23ec2030f7a148c721845d072600c401d812f197908f63de8067005203f4101847b08ee0d8c26784c709920e9c910801f07860f146848d05194e33fc166843323aa168425d8c648407115410142258022008c096420b801a3772101c4770406089410187bd00ce00a423b820b06da)) (q (ReplayFast.packedGroup 6 0x8547b483da87d30f141e8905e87cf140427c8572873f143427f85a086ff142c27e85a086e308448f141cd8686052c7d6863f05cd017e1b38865078a0f047aa40019c2e0004705950b1a060f2c71a40019c0e000471a83b11c2d00060008d6525ea385c1d98d0280af081c02f400180ae073428e80011c2e17646ce4057873e0e3c6e9400186fe0e7c6e98e0b1c0e0dc402b8561105620c43928771043239f40008cdd070e37bc41683df1c2d0e7e26b837f09a60e7c9178e06873f0eb470b437f9a060dfc70383b31c2d0dfea858e3507a254946e9437186e20e7c70e837f073f36441258d9c86ff38e41618d391b3a095c6818093008e02d21b8ce3504b236721acc70105fa213c3d795cb0f590d3e07f84370be6106a17cc2f91f5e10cc7d442f9887e10d4889423d8a3a39f49e494f88407415c54541c18e3e179a0c6c4af03d206320dec1c7243506de36486c70822111c239880b1001040e1a285c30ded011695985ec805307a49a24007899e001c01484cb008a133422a8c68800f07040228029000e040c389868909d2071424485fd036e152c22a8fc0836f17f429a92f7001e115493e4103808a00a4003860d0da6133c0de81b70d9a133408141c1808a00a4003860d0da6133c0de81b70d9a133425d810388aa118c6378b0d18c215ec55940458052133c26484cd18d6116c26684c9099e00a46358b0f008a001c36c81b703821b346398c65040618342ff845d156a040caed4199833a0662112c03f1a89080e26684c9099e31ac0a4c45b0c55040e17682f923b6307a033c6bf0b5101161f480070a5e14d427c802924420114003852f0a6a1d32022cd09078633c2014c007008a199c03380290e22189429785290bd100a600380450cce00a43598628805300a40228007283e040c2a5852f0d62531a081c0450052507c03380070a6a4be41ac86250d6214aa014c04500521c840a4810308aa1f92014c0450206052426584c9099a323c17686e10dbe0de422e8029158e27d410141498206193403380450dc2001c30686d9099606dc0e086cd099a13240a48c8f06f211741fa8ac7019619546e08a59047a213407286250f6a0d3c38a8c508293040c02287130bc9040e0228103099613342648c8f0e323242081c455008a001c26584c90cce3272033c0450dc21b7c003860d0bfe17f408181490e321c8403386df0db2132c0db86cd099a312464894ed099a132c62482ed0f920bdc9c68c228293132408184cb008a1b7c37080070bfa13340338c8e8207052402286dd0dc2001c2fe8103286212240e281d107ea06dc36684cd09920e0c2a5858f0d620de49b28c7b192e2c7c6188a5509664dfa0a4c045000e1c6438986288207011400386b30cce18a2033c379005300a41fa4045800e08941bf85fd008a0de40334045800e0dfc2fe8045044a0dc4081860d036e1b34264839f07ce11f4a40814918422af422d8c8705f21d3c1d0c11d16290e7e2ff84c7099217ec1a1821f195e308416594e719610dfe1128371020613241f5845113620e84413855d073e144c322848106fd0e8626483710206001c4d883eb044a14d4297852924da32141f48409149a032c1bc839507ea01f404083a088a30d941b183610a290fae1b8810309961324640404589960dc4264804502063202022c225008a185c2258640808b089402281d107d61204373844d0911011611280450dd20de41fa4045898e001c112845106fe0e7c1b1804509d61f4428944eb86e2040c26489b0808b131c003822508a20dfc1b88103099226c402244518bfa12240e781d308fa17ea1b8c455044b040c2754161aa261892081c00709961334081837108a21a442aa8b1d09764f0c274932b160a07ec4fe8a6d08120c0459085b9044a05822aac10306e21144003860d0aaa1ba43dd84e9284207140fd87e7285612242fe927d0046209c29a85f88fcf1b6426581b703821b3426687c92bb62afa2aac691000e1b042aa47e588c61f222aac55502060dc42288691000e131c2749421038a07240e581fb22de0fd42fd836306f60e0c2fc87c90d120e7c2448513004649f23e4c4cb099a31241808abe8bf3001c297854a8aab1a4422880070aaa14d429785f90976152a2fcc45106e2040c36c84cb036e070436684cd08c6415455f45558d22114400381610d8250820b0c69108a2040c00384cb098e13343e48c49130225fc25d857502c20e7c27485f90a2607242aa83f48f931b641b886cd000e183408184510caa21343da84c7036e13341a787bb09d24cac0e481cb22de0fd41bd83890bda28b42fd929526291eee34884510206132c26684bb17391d361e583c51bb51146228869186e217963268629000d114608184cb099213346478689000e1b0435f84510a9614d497c83590a5714ac7194451a89617f430b43ed898a50c21b8c3710992040c26683ed1582119c58c43ed82060dc458c84c9099a001c58f84cd09920fb4625833f023e055c30686d3037a06dc366812f08a215ec64b4451899a13244de89bf0996323c2638689276e4e8437b8c250cbe0bc469043ed823e055c26684c9137a26fc2658c8f0da6131c0de81b70d9a0fb464b8689276e04bc17d8ca91a42197c37b437182060dc400341af85f606ba20fd40f29490fb6306857a86e3118c26584cd08c232445618b230966) (q (ReplayFast.packedGroup 6 0x419c81582b520711d067888f568d37008428586e90d16091c8df41dd984213f42858fa30c7a169438a86ad0656009400d80210a1614149908247034208d498b81c903ba075c90d82d9241918f61b183652a0d15062d78c1a818303042dd874087c34da49f18840818330c44bd888706c60d941fe80c112ca183c4c2839918021f3c1b18f3a818303044c48887186225ec1fe83e117ee264a1f0c3e1110e30c44bd802100260d8c33f88d1015e079405384b718d23cfc3a883990f421504a15898487c303044c48887186225ec1f1899318a20f821f1c88707fa2fda1f0c48f067230c44bd80bd099e0d841b183650cfe23440c78c690ea21e84404872b236e04dc4c28541091a1b9c2298981027e313a060c887186225ec1fe850f09fa0d7c1b0836306ca07cc61b848f01822614307896507c618f44c986ff0cfe138440c883318920f844a8898f12fa1894309869b076e4532634c0a7267125463a085710e8230c44bd8c37091e221c1fe81f30c7a264c37f84e1103220cc1b2836301822614307895112c9312661b848f110e30c44bd83fd03e618f44c986ff09c22064419881706ca0d8c06089850c1e25943a084cf295a1f6c4c7857112a31c5c350858f25b91f6e1b083650c6a18cc4a89481130118f61b283630182261430789650672134c61b848f110e07cc618897b07fa1d0405e84cf068a1c4434488d10dee063c31e898f0e0a2d4448f463da74218f44a8898102824ef21f1cc37091e221c0f98c3112f60ff405e87db0d960f8c3ee93ba8fb7221c618897b07fa30dc24781f30fae03044c284e11032489c1b283630c1e2594247933911a11f5e3e788868df310cc8bb40c1986e123c44381f3186225ec1fe80bd07321be42c780c10f9e0f5a060c7d70fb61f7440e80c107c51be6618897b073230dc247888703e60ff43a080bd0df2138440b87dd10120f8c368884111a11be637c870525ba15c44c74c37910e1d040108013016230c44bd83fd06c630dc4c2849307321f3c79f4c3786c60d94307942b090a259446881d10d124c5c4c9823924551d064c688870e820a3448f4bf7910e008400983630aea23440578985014e2fda3a0cc37186225ec4c6888718921d04443802106be004c46880af014e3bfa3e7c0a711a11d0620180bd0e821f3c0748c5183d6313e23188ae8f9f100c05e83b907a24da43e792ac8e8316bc39d87410fba20f49b483b70bb931263818c3988c2263a61bc887186225ec4c6840306be0d8c4c487092172163c90f4c318b8a0d841b180d507ed30ae2b88394985310dc7e54c258b720fba611c887123e09fc49f4c2186be0d8c4304c1fa7d64e6c9e64c0b86c20d9409e813f12a930060108013016125564aa948113592fce182863f05ce071c90e46058c0a108a5f6c4050b2630625ddc731282d2c365868a14974b07e438f830324352e7e35b86ab0ded2e760fe921c97271c143484b8ba65a10a25adc71108552d460c784ad015600a25a3c1e9092e4ae2596c97f215d2c8e24984ad094a2c4a590c0cb01ed2c7e25781e92611022e7b4808a963b2434476828511f52c6617d82f116b52c3e2be857f0ded2b1e5638226961b0a245bd4b05970652645c94ad38656213a564c5251acd2b1e7fd80e7102522ee2dd88ba958b09ac9f28d5895871b7c90d4ac1a4d2144c2c191be957f0a245bf4ab98afa160c9a64ab585162eb252ed41702de2972559c32506a61bda549cb8b08022eb2536c3b7226129768e0827494b30bec5494a5593ca29fc1478a8a8a3f3a0c28f904b0a2e4122521c6210c46144a518d03704b244ea516cd4101b927f6a0b91c093e3099477a447388e63d642398f4908e60f0c79849d78082275a0bcc179025d275e0bc813093a71c5c02249bd80c2574a427c583109d26c61fe8b8892ff032c06283a692b344e41e28f20929317a407385a911771c442f6486f9a8202d2433c6df0dda17b2427cd590486025c13c484d9a824802421c6bd168d20b62dc8afe9027032413c414581960512407d43b249120060f4849709c11d962a783da89eb160c3a244138e2e15c497743db828e3b3a1aec64926cd082686382b71f3d022e1ed904c805707e48e6400980ba150c1ae802b0a2e0824045857909ea1d943e28009082652ea23dc58908f60ea23fcc23524ea01a48df47ef8e4a53f23f6c47708511fae0f280a727711fa65f991da8fcf07e452e44d589aa4f523f2c12f1ff11f4625995de8f9314bc2d247bb81564fba0dac3990d0606548db8475101a06d43f083e28ec30c4c8ed474f808250a23a6c33b027a1d8238cc71915920fec55a471987f2548a36cc7f910311b4e249839908eb13849f884748d9b09fc05d80e88d23101c6004617857640822fccd432569179637e8bec84c302ac2cd82608bbf1c7c948422f8a3608ba2d0c0c9288e46fc0ef85c31d9d15ee27b85030c590a5e06a932d052d03ee120809701f5157614385b10e12492420585de8aab1c24924840b272d152e0f2939c8a5739a47424515a1c63c3c1e290f689d70c4c17444c786be0dfc857448187920f1c799447d88fa4c34829447d87660f14820447388e60f141e8919688e745b41e5915c88a31bb483482e8888f16041d4441b8a1a13fc2d443eb87d63c6478e83ad1e350fae1f591210766447a1f5c3c51815017e1e1805e87b7) (ReplayFast.packedGroup 6 0x230c42989a7004a004c1b1836511c204b408f899318e23e244e64993931a118c46188e103c6264ca51836306ca2784261860f12ea063c4ef4a3588b204b24efc98d10a6269c63a894f01860cf426789b708c6115446189c327022fc24c9c98d10a6269c44e83fd0042004c1b1836513be264c8bb83b9015e3d124efc98d10a6269c44e83fd00420d7c00988e1015e029c7954993936e143c01284fd002610cc21a846308aa270c20889cd18e218940968fe4931b26dc287802106be004c1b1836513be26344708993113a02bc20480a7215e3d147958cd9143b10cc7a649939326278463889cd13be26dc1b0836306ca2bf44d383fb073245dc20884551385264e4ef89b70a1e13f41af836106c60d9434b85930c4a0dfc4c98afd134e0fec8cd915f086646324c9c6971802131a4c6c9df136e008400989850e2631c499589cd11c202bc44e8499014e10247a349858a1e13f4312898493130d8c1b294a8930b277c4db835f06ca27841bf84b10b2646748b48433234121061b08363108122de38288b693030c0451a491f8e2a4a42438c91f10e11f5e1b083650c661f5a4becf611f060ae47c64965a8ee25924bdd091201e094c86a455583e615524b2d091201e094477e447183de11c24b0c6ff2576481c54b495f86c20d943198635189d255e38e85ea92a713f4285835f06c616a449fd3c7215d24f61b0836512a652044cc488186c20d94440491f858a22c23ebc6350fad23461b08365127a52044a248af937652044ab488797962062420c0cb07ed20362d785b1133e30c44a54801851e0a1c06081a11156193c4a747eb81720fc23f0c4090fd51f7e1cc926a8fb7079c0c881a882bf029c0af4549851202949f741d583aa1bda165c2ed0536088c16588f505cb18fc172441d899a132c20e42298a9208a23ebc961290227123e7c25b014213862c78eb088d70a044af43e38926570a0d0c3e303420b161b0836315f9068623589890342264c1b18365058a13844c2860f0c7a2594468848f12fa07a426e8819244e1f42270c46b058a25ec4c480c1127e124c1cc91d10fbe1f74405881711a22104363880088d70f8c0d08993004a004c1b0836306ca31c44c2846308aa25f457e88af025a26044bd8f9511a10f8e60088870f9e06844c984e1131231c44c280c107c646ac1b183650fae3c0c2358f068faf13844c487d701820f8c8d58f088faf06844c98c71130a03041f191ab131a24fc44380bb091e234420481e503224de2270c3e3131a221c060893f09c2123c3eb876289c3221c3ed81f3018224fc1f1898d0b6246ac610858f18350f8e1f184e08cb30d8c1b2865887c7221c1f189890fb607cc3f0848f018224fc4068c05130920363ed81f3091e0d8c1b2860f12ca234405393a287c706844c9885307c625ea3f0cc0101820d7c1b18c2323d11f6e2058401131a1386429897a8343068446844c1895e07a437f8fab27e24bfa0d0c4c11872130434b81a106fe214c4bd87e112fa0d941b1860f12ca030449f85b3099e12dc3ed8a1c89831a5c0d0837f06c20d8c61284e083430d840d084c109c220346de898c89c326240f486ff096e030449f836306ca25ec16284e1102e20643ee9227106647449e889850c1e259499c83bf0d4113060d0898903d21bfc25b869700420d7c009836306ca221c057840710c2138426088190c1e489c6348964901b030449f836106c644ac57e88868fc3261425b8697018224fc1cc926b101a1f848e883fd07f6221c4c684c32945068634b802106be004c1b181a1131a1c7485780af294617a42f5802100260d8c1af90af015e130c374836306ca12341c981b890a70d841b18c248343030449f836106c644ac44381a115fa25ea0d0c0c1127e16c437e84b706c60d942679363130a183c4b285e510a631f4a5640c1986203040d0869b12f623444c984cf123e26342d786fd18f2259433f84b70b2617941fd8853163e52b44c48c7d8fb630e263cc1a101821a6c4c9891f131a30c44bd88d106c60d9430793631309247e06081a10d36234463a898903d24d0411c899306c60d9463c922b12ca183c4c29395123d31e6060869b18ea30c41624c758b764822379c31d15851a6e9e392fc83430304064802509fa0084285835f00260d8c1b28c7523661a6c1958247269a31e40d0863d091a1b04099955f1fce3284619892683430cac010850b048e4d3437980c9274a1c5494881fd068a009428281a12ace077a63cc32b0042142c123934109fa169263acc75130a18f4637c6c318dd31d663786c318ea2624618897b06c6526263acc3112f631c44c2839911a20094009836306ca25f42318455115e04b44c0811f1f0d31c625d863c98df00841af801306c631b605a90ae898f0d8c263453f815a3f9a060c0c1118d077616c8234818303040ee8c6d0a7d2b0e0fc8303028e2b0c173453f91d221e46188c6f2636242c24788ff014a0794200836306ca24546f58819244e4ce429f88f90c1e241a637c8790042004c05684fd0a16168c0528911051a3c342ca891498db07740108013015a0d7c1b18c6b8d8642ba628d3110a7d313e4ad9481137d31261af8363215d30de1cc899691032204a40888e97ef12a443a498f931e276438489de931f1c0c38289d492a30d8c4d589d1293227720eec0c10042004c05781dc8f43)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x183c4d7849f0042004c261834b07c602bca51837f26aa46820d4c00912da1a5c1b283630c1e12f428784fd0d2e18941b28363001225b430789af093e4d540d442998b36249a147c4ab075a0edc4438a08835313f4285835f06c606a2004c009118d06a68c3916b076e16a48d04009866e19fc004829909860c5428784fd0c4a1f7c0108013067226bc0d4834b07c602bc14794a30eb226d442d85e487c70d8c2638f3f10a630da1a5c0a1014e131ca51888c83530cdc3ef86fb031e26cc0f48b4d11fa163c05081a886731bec1af836306ca184c8c3919f22d61a7c1dc843514ae216a19bc0090532130c18a83390fbe1f5c4e886830696277438288b7147a205c2d68809236e26ac4208336869726e44e8802500260d94231812d118a047c55d845513890c5625b84b313710a6618a802100260d8c1b283e305321b9c2468485069602d46d643e386c60d9436e84e509090a661b18365053250ac24686e9069600240108013016a0f8a147c7df0df6002427881ad03424a9c9aa82ed0d3e21644238655024e0a3a1f1c4c7281203d21a5c50f09fa002431287df00420d7c009836106c602bc263885306962234450888b0c263ce493b83b9078a45fa1a5c009098e214c053848f031e143c27e80090c4a1f7c1af8363215e163ca52875910b60d2c4dc86fb0d410d2e1b1835f215e163c1b08365216626ac1fe8f391e8a10cc7954299862a0714274802100260a6405781d309a6143c27e80090c4a0d7c23f86f726aa039c28a4299801213f428585a903a60c54269834b08fe1bdc24780090fbe118c1f184c701420a64060869b03ce13c442a8b0887c742540dc434b838a13a418ac009098a2fc4a1586e70cf60cdc1b081cf06ca114c18a8468866f008400980af0352163c0c780090fbe0cdc4d989dd112e12cc37d8613083d0cde0c7870503d21a445a688a0835300242628c2080134f1c0d480091b5a196218ac1d126e506a646381a90042002400980af0cb2062463887df0a1e009427e862b02664ba4ab188968353002432c818918e21f7c4d98b931119059e1af836306ca454c8c084351fb100260b380090e260084009836106c631bc274932b039207ec05783f10352235c46a887509320e641fe91788353508425081a9111a265c05383fd1e8d06a60d084a10fbe143c27e850b0a0a06a418a88b5131222c218ac707060221720d4c1a103ce1f7c383819506c20d94a408459115a0d2c3d987590f5206a48db811f11610a3e3ef836106ca0a3a124cf2b143a3d120b3c02106be004c1b18c6d02ce13f428585a482cf26bc3ef892f10a6266c1af836106c6236c9e380ab215e1afc30d8f3880131f7c00489c9125e1c145a888da80131f7c287802509fa0d7c009836500121c142498167097e06d63158133222d059e4938b5111ad002600482490fbe1c1c4d98499062a143c27e80210a161414429899f236e06d440885b30f6a252c0b3824725764d0444b42499366126418a850f09fa0084285850506c60304124894b10a6267c1cc8167097e08ec85842f788224f2a147c6330c6a2552133c5af0b6224f461888d0801317343ef836106ca0a3c17b8c31001226d44ea89cb129a226c87c84c9032a02ec20381f313822f6ca40882312ba1d3422e88c080130a3c17b8c31131e0ce43ef800909961a0c133895f1366252c40688970db6217c24c80bb050e10242d58839101617749bb8863077e26fc074845d03d622f2133c1950d06132c618898f06721f7c1b083630926101426d8823103e099c41485ad0b620fdc4a1887f017243e40f988d1128a1d3422e88aa84cf18cc31a88d10c5e2202004c3390fbe0d7c1b0836306ca26bc4e489470da6224c25284c9080a136c05d82870aba16c40f98763102e207460c8785104a16ac1df83d104ce1a04075914900124542147c98f06be0a3c06083e30b5e0fec0da89af1392251c44984a5050e07cc9ac876318320284410428f931e0cdc0da89af1392272c44984a507f2136c0fa828f26b2207460c85ab179517364c782c505ee1d740608337036a26bc4e489cb11b6173494c475d931e0f8c2d781b51392236c5a8892e87c727544e5894d07f20f8a369c36106ca18cc31a88ae8b9b0a2c49741b58b9a124c1fc81b48b9b0ce43ef895f0eba26ca19bc6d10b5e27544e581f507f2065436942f7931e0ce43ef8997133e268c4cd84c921f210142488683127a136c31a881b103e20a442385b11282030417b951d0b9a0cda3efc89d118627641b083630fbe12fc4e688e11b7a52644d348e191c21f7c4e68191126e230c4ec89b7094a25d23efc9370fbe238446189d9136e12941b183650c1e19640c4894f12eb263c014494f92ea24dc46189d911c207a444e89b7094a0d846de89a707f24e8a49bc8e10a1e13f42858505015624da3efc8c313b223840f4889d136e12941b0836306ca2784262952b130a205c40c8dbd1012489c4d387df139a183ca158975038a074499c80a101ed227644e850b09fa143c28289371186276420389b7094a07cc26e881d0b5602a4366894f186203044d3828927d53006073884897e30d8c1b284c509092f2e1df93ea963f46f4a7c49df86be0d948ac843f231d270e7f284331f8d264e1af83611faa10cc7e1498d86c20d8c1b28fd71fba0f7c7e848c3931a26dc22a89c308c6) (ReplayFast.packedGroup 6 0x123c00d8307036a4b9c7ba42c58012119c28784fd0a16141445441b580260024147829908ce0094098848f00420d7c1b0830728f60c549f340eb801211841478021001200941af801306c20d9407589bf1392119c4d98131117a048c208898d1f72267c33b82c5148903ae14c848f051e006c01080090a1e009427e850b06be1414009836106ca119c0988307062a0e5403981b501d622cc45a88b910e210444c691350cde277a18ac021001213f4009866b0cee46cca53430780360d841b183ff081621c418a8307111a2bf44cb431593320b14447430780361c2401081ef027e048c6a94299851e0a6417bc36506c6121436e942b038a13a431e83610c82183c00d850f004a13f400981330c5a0bdc18383ff132e235494289aa860f143c27e862d0026009409989b313ba4a1446f42f78a1e13f43168013004a04cc15791b31a0d0a66004850f004a13f4285850500260a64230846702620c1c17b89bf135a22d44dd849102463f7a183c01b0812101444b42f780260094004846702621184010835f06c20bdc4d988b3135e124c0da913700e63a6217bc01b00420bdc20889c91d2222e217bc35f06ca45648c4843b1fb90a66004846706c20d8c57e8314837b0084004835f06c60d947eb8fc51f6a10cc3378fda836b006c3848021274e4f040918c0a8353004c0128131004200241af8365117a26cc61981230cde3e4200dc00908ce006c0d48505046a0a6448888f5036a4a2c0de41b58676008400483611b7a4b1447f88f1099e030c14781b508c22414452890b027e18dca3d81ef12061d1c3a587ff0e56206c17b81892a56241c32c891485971c5c1839290853301cc0dec00906be0d846158910835306a4004829900e619dc0de4299801206a433781b505324a2c162836106ca5204287802506c60b2c157860f062b004c0128131114a241447f8903120e048c208898c85970a6400981b5004a0024098928b08c20b1427e91b311fe242c1fc8d06853300240d481b50cde00941af801306ca04c47318902839f1c3461741a9922223a40d48009082615c423092c9025a073c004871700420d8c1b285ed0dd223c4481890b091a09f46e28491120d06f61af8361072906a600481a10e36030496481bd025903ae0f980090c9a0d841b1870924922004205881d035216ac45887eb01d5008601088a5036b119c004402180420bb4004926703690a3e22d8008836b0bec0d041a9817a10049828a96815f029411d8eec8043002423080af0042142c123887911d2240c48581a901820a2494c88c6835323e4004850f004a4b24478823b04fe41bc16582af211d02be17d80ae82cf1184004412d8c7e0ba2057c29912a500a637f92fe801300243ef850f004a13f41af801306c20d8c1b28029035206d442981670c4a0a3c057860f12ee25a43099277075a107c2318435025a3f6a057c029035206d428784fd02ce189418a828f098600841af801306c6499419b94a3075a02bc797428f8052059c18a850f09fa18940d481b510a600243ef835f06c60d9419c860f097a254419b8613075a45aa0b3c1a9036a214c004836306ca059c14783390c1e12fa19cc97307f225a2147c167036a00a4287835f06c60d941478339078a4f1c7a08f3d19b210cc7a14339851e06a4388835f06c60ce486c80e70bd50ce61b1835f051e0d948a881670052143c012801319b2455c21b834b1f890a3e0da8c7102ce06a442980290a1e00941af801306c20d8c1b283ad07664f1c7a08f271e5a33641ef8f35133610dc2088ec1146a26620b3c28f036a06a4010835f00260d8c9328167294602bc79f83ad1e5d059e0da835f06c649941478167075a4f1c79741678c7a06a40da885306fe0fe44cd828f00520094009836306ca46040b38411067226621bfc1a910a618f41478029004a004c4e4899f08fe26240b389bf06731174096433786be0d8c1b29153230210cc8c341b5836a00a428784fd067218ac19b433986be0d8c1b286f9229d0cde1b1917e836b00a400487df0a1e009427e835f00260d8c1b281b5066e183c638862512ee184c8b0918f086a0d2c7f24337836a06a442980290fbe143c27e83370c4a0ce4309837f0042004c26194a3015d0dfe1af83f707c50ce64e8839913550cde0da80290a1e0cdc9e38c4906fe33641cc88db067224ba1bfc1a910a62354014850f18923364491833981560f8a19bc1a929460a3c014802500420d7c0098363015e0dfca3a86bf0266131c2198c28851f00a4247849909660c5431e88da836b00a40da848f066e18f418a41b580120d8c1b281b50c1e25cc147836506c60ce2147c7df00120d941b181b50c1e25cc38280290a1e13f41af862517e225dc33d8613051e4582263d16b07723d5a0dac4bf00521f7c287802509fa0d7c0098365036911fe4e48399133d107e1b1836523060eb48c743f7877245821f1c35f06ca092218ac315096223921bfc35f06c60d948c0916307723d3a1a5c46302590ce630786590312002446680292ac61f7a19bc4a5093227220d4c4fd0a160d7c1b185a5127d00a63ef81a90e0e0d941b1800912da183c4d7892711ae064425080ab066e1524014827d01ce22344d9920912850cde0c884a10f7506a60d489b9001225b414cc32b034106a646b81a9001225b428784fd0d2e189414c836506c6)) (q (ReplayFast.packedGroup 6 0xcf4439888910d6225444181e9099e030c2d980eb1122064424b887b026e0cac44f8deb0dfe4e1433e8bc5285e205c23a8b470b32164441280578c221a941cd81250236151c02b413784fa4cfc44240af8c7a02bc099827310e6222444a887b03d2063c11d93cd0f121e1c40f87a327521b1c27140af826609cc057899d1262237411d81e5014a4f349cd86cc815f007c00880ad026e09cc10888d3015e248209bc8e704e608ec0548c1e826724340998211041a007c00880ad026e3df4464887b10fe029c7824137803e0044056887f0e3a084c28682110b1e1ab436183a709d250842ba81e1038a0ca409b827302be21cc44488830ef622120afc273042202a477a823b12ce258c1cc896e826f09cc19e887b1192247449680bb026e057a43fc01f002202b438e8273041a08443a6887b02720a0c2f58c271239067e768819f1df504ce28884ff0c5a084c10681331a0d21e620d90ae90eb13fc00892f680df14a4316406b80de01aa365c0a72431027e04f858d04890e6605e828903e202a49d5839901d21b2c9eb873a907f16bc145883e90e3034c013426b8652077c13592ea88eb06440f4847490c7100c5b1485f8a3a00bc02e80e51d4e36ca307d2210c1d217637686e10cf1216e2558bec90b3013ca1a48558aa2480a429c2fd17f5002600489d290a30024560484d8012290a420c00928591d3e004874e844b0024112436d80120db2166c009059906660048198808b0024022482980124802413c00922f9208600492b68c73002431c481180124eda406c0092349202e00488268eef00243bb48018012346a03dc00900f501fe004807e8fff002493447eb80124b4a3efc00925651f5e004920e8f7700248e447a9801221423ccc00924851e4600491fa8f170024912475d801230720a6c0090299009e00480268a270024289474d8e9a092c9d8474da00e093476e46d38da641b23a3ceb905863be2397ced31dc91cae0048081109a03da37cc26d19411b6e12b82591e651b4e12b82591eb9185e30b900c8d4b084c106820f05863fda351c78b1ebd1a861888aa312c91a7e37485ec83ab074c0ea447f83d211fa34dc9f707ed0f7e0f783de8543065c1504681807a500233fc71f23d900ae181802a8cb31c3462e463da3c209ca31bcd8104e518be04983248c4b001c69745e5800e36622e6c0071b9516f60038cd68b5b001c70d455d800e38522a4c0071b6114fe0038dbe8a1f001c6c6450b800e357a282c00719f513f60038e1e89e7001c6ff44f1800e384a277c0071c45136e0038de6898f002413182732595124e1798ab0892307a495c447f8dfe2d32235c03d23d5107e2de80fc835f07b40d743f78b0e1e421f1c30115cd0f8610984ee87bf1294279439f8dfe1cba1bfc5fd2501070e19d81c286e31f2c477435fa62a39ea1a5cd75202d06560ca924c85c709cc1718283050e262a171cb8504e50506065916e8267008c0088132826f084c10781370282246417182ed06921ecc3ac94571249050609e8141114e116449441fb83f613a213ec27304fa09fc4424339869612bc19c434b91b2125446e43398946271a19bc4a328910a76106801f0422004429f427391da0cdc139887d06be0d2c2008371113109ce476827310fa21da139c8ed0426083c10894ab247609cc37686e903a2245c194890d11ee23cc14e833921850d2e1a5820f042248ec4d04337866e24221b8c20f042248ea1b2d2bf06590d7e19b88ed06960d941af889486cb0cdc476834b0816100c4ce4363a05240dc1598f6e86c3421499f835f87fe22221a5c0d50b8a0dc219cc28d02710cde476887d041e084491d94ab0dc209cc0e4851109fe42242748b77017216b4106801125ee0cdc25d839f1fce3d0449a88c910f604e494d893a866f004427f92f711da21f4107821129561b8413981c90a2242242748b7718d6130a18ac39907c1057e265819103ca057a183cf9d203e0adc86241a5841a08447f3419f856e0692075c19f01d50bde35286c70d450a861508328858b17140b742998cba199c37b428f812a4e22133c43b086a44fa0dec5450a3a158a0dac5250a3640720d9d0f71f2e06a61619016834300ec92a416782ce424c87583ad21bd059e87490f1076a436a075c21304221a5419440c183d212b420380a70365009624684870d121312010cb9515b22dd4ad58b9a803710241fd89ec8027148c1b440098012119c452816701d6006c00980c1004207bc0da813d027e099c23588d08043059c00980c101d6006c4a582810351004e00980eb00360084145954103da203441f40138012119c0048461004a004c075801b112e0a340d440258026006c205828f111a2fdc18340138036059c01283ff002622f2012c16706c20d8c57e899f051e0c1c4cb848f09220bdc4cd401380360084004802500260d841ff81311366048c0de898d07be3ecc337899281d700240128013051e0a64247846108ce04c416280eb137e26b41838123066d03ae162801300120a640758467004a04c4230836506c6183c010835f06c204fc18a89731366048c19b83390a5619dc1ca8073069605a40d08747060a1e64489895a8697006c0108c108673006c01080090a1e13f4337866b0c5a1af47de85d11f7d0cde010800906be0d947ee8fb70cde270a18ac2c5036b0024147829908ce) (q (ReplayFast.packedGroup 6 0x1d369c580a10e9a405c12890988fa3164415644838b120eaa0eac48303a91f3e1b6848a8337066c013477b867e1c7c2d1417582ea0af41588fa682eb3edc15b910482d705ac0ba877a8f57149ca6347a39dfe436c1d990d88f33487c3c4cc9f21da0eb4870478783924e620a3c343028e077a0cec01d033a474c246478583ee03240ef477b811e4e22036c06d00d2077a3b1c519299d17ce2f980ae864f0c9c0ef45238a464b8a0a4cccf0bfa052239fc0410d4910b639f842d1fd210e47e4442d885a10bc7e7473f98a63fb239ec0d5252d1cee35685a88e6b0cfc16c82d70cc6026c0ef46fd8c7e561a1d2c3a7074a1624244426b970e12545c74001800209aa035c00100d50a0e00082828def000442a429980020a62366c00126b51a96000953c8d0f0004562468380022c3a33ec001171519b60008b9e8cc7000455946618002198231ec0012a0103ee00080fa8b4300042d041038002040a0e6c001039918ce0008c5a8c3b0004661461180024d4a047c001011d17ee000932c8bbb00042fd45c780024e822d9c001198d168e0008d468b330004732459180024f3a088c0010221018e00080628aef0004906457580021a1a2a5c0010fad151e000927e89c700048e244e18002198a26bc0010f31134e00091d489a300048fe41058002041225cc0010ded077e00081de894701949b6447588162e22236c4fb0ae5106602892d48387140c31541938326070a201c02f29261cd41df43998a5e0e621dfc02f00b601da18dc00b2849000618d951700010eee00a94608737010409543998b061afc2d14285850a31920c4c1ed03110e360fa863310a50d8621582348673142427d85a4866f1afc2d3431b86360cdc1d783b51b9a0ce418d8337077a0ebca038cfc8637542c18d433786c20cdc70083c9280e33e21b9c5310b490d866e483c11c010ce618d8337866e0f1c1dd8e00866f383c1d78e208637134c26b922f06360f1c1e98cfc8637342c1e48e2085c7032c1c683f4852f171426b8345052d0a7617f8c02850f12ec99542858802100c6424283807e501213ec4d9181d08ee9308232841b0bb42ef8aa2835714e491f4133820e34b2092cb1f297502be07f8435083102b6294866d08d9008e05294548033008c00c801f002206ac043863d026602bc43b80e1015a04920d5c63d08c624240118877080e04ca0d2d15505d5067e1e990e0832b0b0c7d04189827e532a09bc191066d04ce109820d0263430c87b82b9202d0496109820d02373b4477d82b91e1d035e27f850d0b4902be109820d01ad015e86b900f057242fa011c023015e1afc02b40af89fe14342d18057853a239a011c0230b72015c38b837280af144427f92590972189a011c05710ee008c05740d79cea510474340238a1a007c1d385110426008c10684ff0022118c1fe846125ee035c098862b134a022c30d83ad042608347ed910f056e416206bc3fd132902be1fe84071339015e1398057015e0494143880f182a049402b811b02664cec05782730e12035c41e944307760efc3b1413384e626a44bc832b1242234c2a58966824b046c02b80af04e6222444f8125110a0cac439887b110607a4140823b279a1e2440f9414824b2224057827300ae16c41428361269607d461d87b30fc60eec9e8411b80ae02bc08d827310e637ac40e883910d221ea08dc057015e09cc14385b103e6216a06bc81f249102be057801f0a1a0e9c5bb887510f102be13980d700ae0a1c05782630b92171c288802302360cfc195871511ba234c46488cb09a2065411d88d9228e1a2425d83970dee1214226927c823709cc06b80bb00ae0a1c2d8820d0422046c4bc91df269e1f3c490411b84e6035c05d8057050e02bc2d888cf0e16477c9a791d90f661f8c1df933a81af21cc057c27304c6015c2e485c7003e006406b80af0236222444a888310f6063c26882730b620a04891823b113e451c9e68713072e1e1c3c287a30f5620d418d93570d8e19ec34188850bba224419f82010b1e12ec24286f70d8a11341bf411b80ae02bc00f8011015a079413980bb050e029c074873d244e172427f850d0b4a069448d87d1124903ae7cf8f8f05723d8a057c27300ae02bc08d80bb01d624ec195891d014e4d3a075c057015e046c0f28273050e03ac05286cd0e761cf43ee9227024a26a48e889ce824b007c00880ad0426083410892bf0312067a08dc5c904e6083400f82110022227c19580ad10f60b8c44284e1251d02be02b80eb04e644ac37e8273112221ec33e84a30b2a20dc434405784e6046c05d80af0266015c0d581251192233c38693aa824b07cc1398125026e09fc05286cd0b5620743d88deb269626444b1868b0e7d04961398497024a2474141933e835726744988971130e03ac1cc89c680af046c057813304e6015c498897111ba0294075832b03ca1b344e389db0e7a064419c815fa44e06aa02bc01f002202b4139811b015e083410881f300ae2324465827f01d60cac46c88e309c24e1202bc1f304e6015c09b80a50d9a1cf42d59227103a37ac0af84ad035a049c4b5415f81d60cac4e74137923603ac496405783e6132413980bb067a064424b812512362484436832b0b6624ec6f586ff270a19f45e2942f102e11d45a38577104a187402b412583e609cc0528c510d99046e057813304e6) (ReplayFast.packedGroup 6 0xd1418e823f06461d740004017802a005a379c14724ba1bcc03d80550ec223043b086f300aa241c03d47618de64bf403d46f3828e024ca71425ba07e408c15d8f66828f01ec3b081f9028e1bcc18188db2435051e03d87610c9e015407381c1028e47d457487852542242c14f91bb043a185400584f70a6e08d412d476180f601543b088fd01ce070403d8761122223f638d8bf30dfa23f418e86a90665244603d814723ea0154574878512162bac14f828d25f6087430a811d0a6e56423c2c07b028e47d402a878492170cac8dd821d001a34f2460c71b25ba2302483c0e7038227a41878bc08ec301ec0a391f500aa17a43c292a1072a1cc4a0b87610e36116c4838279019a0c9446c4907a54201846a8828a8ec31cc40738ae904f20724066874f064a1d8414688ed053e2b7457547858bd24d2472b878519c123f638d921d060a2f0c2e348f98dbe0d4c1744147828e02ca47bc3510e691e162ec80e5142d1d86390845511b11d3e38a8aec85170a2c1ca4147a44601ee03d80550bd101ee7fd80c9028e01ec042939080f73fec0a3826304e6024c6da807b1ff6032496b81468d273b34518431b8b2e4f4a0a3c31b00aa051c1c5874e86371a4c0a3c3351ff6024c31780b524c2012c01f831b028e18fc170826d065a0c7455282ea828f498404980b5009600fc18d8ffb0ce6051c18e876108d1051e7fd8093016a00fc339804b072a06e4563862f014208e49398147284e122c01292cc8e9f3fec06485cf28ca05648e08ce1254242ba349c0f51ff50c6e7fd80c9072a1cc4a0b8279158e0a2e22d8afe828f051c1458b6915aa2de4a0c88f8828f051c47c42e18e1e171a115c5c30d25051e5d48ae1040a2eca02ac3450b06241c35c86ad00aa0cac6ac8015003a23f419c8eaf2a76018425c884f11e207745f98ac30c920d542344055920e227c02a88bb068a3abc7fd84f700c203240fb878504f2051c7674055920e22ec1968ffb01923abc0308279120e1ab435c834509720364298853309ee0ce435f86c3113e0c7411f822b0c9a18fc271873111e20154930831b19a6022c7248a2f19da01d493c94b684573fec0648279068a12e406c890b04560b840ef81ff0e9d1d0605584ad0e811d3e47c8ffb04c609cc48887b701ea0e2c3a794652386056447b94109223022c68383c1080a2df454595bb2a65242e271873111e2192c930831b0886334c7248be5145d24261318273068a12e413c88c50aae08d2483c3350b4e24162dd93ae851b27941468a8a92072dfca938a7e91ff16ec1318273068a1c5c31c84b88f370a244f28a190f36281a47ec26304e60d142dd859f11d24c8247ccab516f523de56d84ad05162b5247ac0bd0181182e5858aaf18be31643058c4691e3151c11a48ef97020a2450d48ed942a0a345d648e98972151c462823491cb4c7c80248e3856e0b0c85147d78fae3ada21dc43b08592386216843f253d237e07180e51c96092c72648dd81163dc421682b705f1235e2bf868f8d1e144a00bc00b002d191626a86450a25092673180e501be0922464c9f9147229f451f48a99ee210b412b88cf11523cd2426d34d0dc24a42349c26304e6039c2df82a7909a2172092c651024909fe15383290d26144a12dc8c904fe096c46b91a284ff3cd47ad827f1cb1236e38a833291b30d1437b923691af42348b8827f1d69235652083ff1499234e024867091a310b4731815d0a55233e21a843f1ea12336088927c91973b0476584331d852326846825b1dd5231e19683350d721f4495f48c58c8e190c28948c39136093a30fc6290c3e1b4a460c89b025e19a2127cbbd049d22f619281da9173162425c46db8db63ff2334cacb1d6e096c7bb465f8cbe19a425c48b79e3a095c81b48b58d5a076a459c84f04e922c62c18512915f4c941f548ad803a0552455cf2504ae40fa454c43d1e5d229e81f824b21511d1e12582570e8d229625c83290b22192a30fc61f114a29441468c8a8c3f187c30d8a63051a3292452ca53051a3232450c345237e18f444fc3230136356244ec32303bd226ea44828d0405226635686b90971076e33286750971072e0e581db01f11a162d486850a25225e31c8678873f2dbc5aa8ae1175a0e7c5da4895872a112c234487ba38242ba13fc87b050209fa449c09d2a052246aaf8e5a911f554406e41dd8aae0772446c7110bce018407387df0c422172445c39508b60d7a16fc223043e164416f86830a2500962258025097d005e00b882891131b9c36e8678910f012c2dd886e910b3d8480582bb2001220e53c8ab906e522061c4946490ff112c966458d901e3dba1d5c0930b1a49cc30783aa90f709fc14693e090f305540ef48778a5e2a5243ac5310b51135e31c84d690e72ae4983934c90db13dc28085030012252213fc05b0a8a00c428d87730ac209fc753486b83fa03da434c05b0a8a36aa0c0c5271d5d05c60b8818103bd02c604780b08c2f3b843288ee48413082430b45218a423b8c28b8ee08a4314742908f5890b7347487a46c58f161b1242ac2bd05824082429c2bd202d20f66708cbf21e920e676f9471203506660cc8488906f1ab42d148358d72350a412c36d0909207636f86ed0bd5203e15e82c120c11bae375848a84130b0c10447e3950e439a3eed01b2136094c87d47d784963ae21a5ca330695)))) (q (q (ReplayFast.packedGroup 6 0x4ebc2d3414780aa0214189405580aa17a402a879b0b3a00ac0a38d490656090c2cf821d01661ab435f871f067e0064439863908c212e42dc888b8e9a237c45148738056352410e832b04864094a88861b130520a650382f113c91e6e02a802b028e1bf46a44793802a22b23c2c06b0701095e472824b04ae3bca3b0c5fb24f91d06a03828a8d5f1abc2f6414780aa17a407a8055028e1d042cf859d18aa49846da805503fa4df49d780f9129201fc025828a8e8301540a386fd8e3e4ebc357caad0f25051e015946300aa0cd419686370e22167c2ce81b910da17b4022894904761bb4af78467028d166619a832d118e167446285988d3f1c4419a41c18dba1a7a02ac02b27d2015407a40cd819a0a045d6874115c10336567874116a5015601593e9043601540fe833f154a023c0e0802b016a012c1ca90dd11f243746da8aa503fa0cfc0dc8cb524c22e7412484550702140ca4d86f7019a0aba124cdb5154a07f419f81b9196a039c0ac819b0656187412446998406093a23fcb4916b22b3c23f8b52838300ac0e093e88caf0d2caae85d50bb2092c85d41c180aa07f40e0422b80560a04115947e838307040258c551b6a01fc07c41c1838200ac9f44483823a2be20e0c0550382012414fc1fd067e2a94120c08f0169070601593e9005601540e0832b1b6a0aa412082499b6a315419581fd067e2a940dc80f901f632d403f8159008e08b4519424183fa1184231874e845b1b0c35f942102b2341a115c11d159d066e0cd8ae117662ed45d693d30fed07062d3805503fa0cfc0158aa50372023c65a81c1048208aa0e0caa500aa07f419f81b9196a169c0e0822b869605641aa846108c60c3a0e0c05503fa0cfc552808f016a011c0158395037232d493085a7013e33d418e8501242e0c5c22a845b061e1314823815902e9066e1408b57159e2d4c85e8b58819b1b9c19082ea80c3195c12c8e7280ab567c015c02b00aa01842dd923b033607049d780cc83831c4430f86ad09c5066e2f48060819b01842dd927100aa4d045869317019a075c01593f90336070419791410456020c41482a1030a0d82115c58f11de0c4c4b286990512240a0e0c02b00aa018491d842b2505066e02a8061262e0334015934101b90186015805500c201a40cd81c101ce170c115864f060a4a0c44788c0838300ac92e805500d228b46c381c10e75066e02a802b00c201a40cd80e7137a193c92e8d87007e021c03292e48337015401580610b4e49748df80cd00d203746c34069a69a511c0fe80e70b8648749414061805601541318273068a3fec064934d288e01f404086e90b8609dc19a822b29f60cb495f82a1033500ae030890500c201a4015822d01ce0c14115422d80d2018401581c10e2a015498a934d04ea46fc57581d10392075c066921b06060b641468577023a1abc3448483045a086c9508860845b361c9c4824e83831c5402a83450d5a1afc37e80e704ea46fc25c81c905b2486a015c06100d201542d381c11586193c01580e7020e46fc263804d008e361a0e0c5a700c201a402a81c10e362e745f986fd0bfe04bc96888c283830154073934d0b4e0a7c0348275045a2ba414681c104364a8410e91bb009a14dc17f8055072a0d7c225845502a256041248e6b14b507060738055237e4d3406685a71b0e4e243cd406180c207042f4461f8b76098c13983450b431674388859f0d5a152e46284b8838301842dd927100aa4d0458681c126d6015498a8a0d0e990d86373832105cd070602a8061268202ca030c0551ff64d3403081c1043a361c8d480551ff64d342e1888b01cd070602a88731ff501a602a861f06c2193c0738275237e01a42d0871f0382152c3b045a18c3e01541b0864f01ce46fc13a8069046a13dc10e80cd0b421cec6c39389049e28440a8473b911a1c542a5c6ad114d0d8630f84670c3e01542d08143262e48ec034823509ee08742ab8503068a1cec6c3854b00aa187c2d0814324764c5c03483608e77187c02a85a102864c5c06681d703924e2418581868b430d14064944703ee168230fc0550c3e1bcc3c2871b0e76226c6c388c10b7648ec98b88a700d21ab41b048c180aa226c6c3828d111a1afc575811d025e1f5c3a3824d1ec1229e1a28275237e01a4478489b843a46ec27b8061001608d413a488d9a8626f49a147e780d208d23cdc24f024605423c2c0550c3e039c13a91bf039201a43a7823509ee1d846a1873b043a361a3b0c36103811cee02a861f01661bce1a280c9288e07f42d0c2770b42002c448461f80aa187c0a1923b262e01a411a84f70a021bcc38b88ff0e764b72379c0550c3e050c91d931700d208d42ab850309ee0c44379832f00aa48ec1318273068a22342a5c6ad0a951bce551831100aa187c0a1923b262e01a411a84f70de608744b246f38c3e050c2dd805524764c5c03482350aae16644778aa30622140c27b927124622c34313879b114e18545bf461f80aa098c139834501924d34a2382770dda1b8403080e700161ffc1968891028f497c03dc3090cf101560a3925d028e1bcc042807b0c9e039c51680550382187c19987150fcd187e042864f0656187a379c14700f6015437988fd01ce005c11f80e70382021c01f80410086226c334423f81ce03240fe808104f223dc94886dd0e2a0ccc116826304e6) (ReplayFast.packedGroup 6 0xac1418353045a4fa40c3839308c60a220c3c02b045a0a0c00081430c9e2ba407381f927d2156c6a093890726118c23f81510e0a061c176861b0cb6212c40f92af15d5061e24581870eca09e2127c1d70bde09e2116c283049e08b22ccc6151ed5026e04d95208ae7000455f8a1889170e4c3c34483868a198c0068015003a4b7c42042899cae0e24670946501ca4512141c289028e0004015835309060e3c36d848b050650840a8812f29ce19a421f86d28507051c1a9800100560e4c72b848319c20394141838928ca4512245c14706a6000401583931cae120c67080e505060e24a32828906aa4512241c2890cfe0a0a23fc00111d90fde12393210a9e4cba144c00100563fec2b8814706a6000401583931cae0a0c7fd85bb04920e242f58ce10e7a1c74072828886a704d4015428980022c3450c8a0b141a4aa2141c001005640cc2b88001206630046a44271a62e48ec06892de82ab20540aa424984920a2453f4249800227920a3c0010165018629385f9254a1ae4563833f04e10006015839301ea00ac030814703ee000419f864f0606039c12480c904f217bc96f800b048109c614185f88493051c03080010056193c13883532466118c042824884e3051c96d8271028e1f2c66d802b010a2a940dc856908c6149c03080010606193c0738353067e07dc91983f70d7e1b0c195824118aa36d43e786cd008e012c33e847f11ba2e5223fc8dd16090fde1388147005602140dc94630a4e0184000830306660c8e2d48db50a1215fca744271828e0004127c64f180100060a381f700c200ac127959f0cee0d1407383e7158e4d343a2854f0bde18bc191831d0001093e0a392db045a518c01585e10a4e18dc6da83f6845b00ac2b880e70501051e0158061045a032413881470656093c9ed8b9d08fe09b498986f288ff0d149a6862f09c109c6116806100560cd433b824f81ce3504064834501ce0c3c13c934d05b2198a116c061005619dc116802b07ce41ac015822d24660f9c67a87b704e2093a141c837256908fe03e9386845b00ac2b8802b047e17842f194630a4e0184141833f061e0aac62a856907c20ccc356822c87c3235c12682d506510a0e1898060847f01840158147109219dc073414780c20c4c0308677005501860158283067e07f42ef929124ce1b841f38061028e032442682791a82091c2a783db1139051e015828300c202142ef926707ce247c94886dd0dbe33d496b81b9018e1e1c9b6804726ea0ccc1f0832880c300ac14185df24ce0f9c94886e103fa0cfc03080c9109a09e46a082470a9e0c8c0ef8ecf047e488a030c02b072600ac14192670bbe247c2fc83e719ea4a4436e835503720f9403081330652051a141c28325b600ac23f85270506120c9a69341290d120e141847f157200ac29385a508fe18bc1418ab90056149c06485bb0bc64984484447f80560e4c23f8283005648cc3398483262a05645194483a4c20a0c339847f005648cc3178093016a011c241854f0ef208d424582e10669122e015857307ce14a4123831d1a0e22040ac44838506032407c8673005648cca0b883b02b21a4a23fc2830d3e47b2141c283010a4dcca7a8786850704bcacf8637005636d414185e10a4e518c1fbc2ab073f0cb41a08598855756b40dc4283ab8a0a0c030c02b24660e4c0304283ab3e565c140c69f0bd509c6101828104e2120c54142718246049c53442598a52095e2ee8626811733b40459559145d04ae34185a480c30184095815d049d09361a084b909a21a3a116c59d118a134a07dc89d01f508ae1d68f3e81031a54ad14055a04a1d1c397824d204d00ae015808100aa17a4819412b8256429c125903c82570964138405581020154015812b0d861afc6a493f9065602cc9d990250456193c1c882571c62223c4c1422b805604ac04090330b3a167c4a4412b8b4e1abc0954155807e55e4141412b8b4e039c040802b019b4ebc6a4408180aa03342f4812b0056567c040808500aa497419581fd067e00ac0aa8fe70f4a03ea0aac05524ba0552095c0cd00aa0e2c0408085005604ac230925d02aa3f9c04f8ce103372bf40ac415580560f9405a87b70456024c34c412b80aa00acacf812b10d6033492e8fe719c24d24adb85d909f214243138bb316ba1b4a095c0e700aa00acacf80cd0716020404280fd02560d540158159033504ae02a80ed03fa0cfcaaf81df111a4974187875d0296024c095824f0cae080a0a3c39f08fe0a042ca8b58819b0154040807d010a00ac9fc814710e61ae436186bf0d5a03342cf859d08b617b497b885d02aa1e9411681fd10d60fdc097897f204a1d3412b83c50fae0b0c76d422d80aa00ac2f690690b6e1bb431b8ad1061201141758939054a275c45441558dea0e2c6de80ef01da4884aaf81df0916320c1168b9d1b6a0552116c63706120b4c40040cd90e61afc361814708c201549fc838b01020214015959f06562e7419c82ab019a4fe407693330f6e0fc4116488f8e8e3dca439c1470b4e1abe38b86ae828f039c0a386b910e64ebc073814700aa1ae4439832b00fa4a44356833f09720774427808503fa1d3c16d86c327f20e2c040824101fa4cac0ac874c911b09cc140890c90e700ac2f6959e828f051c19a85df0b4d1e6e0cb81df02160ca223fc39f050211fa0a3c0e7028e)) (q (ReplayFast.packedGroup 6 0xe049098334802f08341468283002e00ae1258531068603d443381b9154a221c025926100560bac27582130e3e07f402281df054a01fa015c24b0aa608ec5ad85ec802f08341a1828d0506092c00080170e3e07f49be8395038203d40dc823f0dee336c1a98142802f08341468283002d00a600a8380802f0e541b7824b0b1e000443380f5154a028427590dd11764d04535833104720c7412f82e70efe1e0c3c082ed1006207c3d883490c16005c66d924b005612ac014420d841a1c7caf443db83fe396c7cc8784841b0c44106828d050600042e480d91d12434c807851d005e09c443490cb0e6241c21cfd27d09190ca623e8eda864b427c89b83c51e3d0b8e09f8980851b0b8c07682ab051a0c9417180ed05560a3414185ed0dca05c2192c6f502e10a361c882e305560a0c0e080ed01de092c19286e10dea16ec2dc959703be336c146839f066a4a44169832906650e7e125800106a71b0c0b3428d84960c9417185b919b61b84af48001041a0c4414642e396ce0e4419287a50b7641a42da86ed00020b8c27582eb10d6062c197c97f00aa1d32171c3250dc257a41c582e2864f3bf486483c5219d0c9614193af0d3e17b2191d0f71f2e0aec86142e39b7a0834350831123820faa141c57105050b3e80890e305724302141c24b12660b3c14183932446518c0dc85e325221784293841b08560ccc1f08322859f0cd4141c933049617842f180010d7e167436186ad05060cfc0fe832b0ef60b8c6da8c552442187408a874f26e601fc025804704123902146d0cf219a0eb4864428392660a0c12585e10556149c62a8db5073d0a0e12594630c3e4b1493092de8497092c2f4428180024dbc7fa427f9b0a19e2138c51d005e47fa127c4f725c1092e1c48dbd071e00041258933103a36843cc8095244205bc2ba88490669092e12585691266093c9a0823a849f092c49980930ef22124140424b871e24cc919824b049e0f0c041424f849e092c499923300020f0c808424f849624cc04992c5297a027c1e183b1063a02d48838047056e3f12125c93324660d2c962809f00021e62041c001010509261a18513118a16440a7422d8b1612e20c3cbb1182a2e020a9c34302a5060653f82fd1519054e0a9832723b505fe759817f04aa400a0bfced504a63bc2041c08321c105460008d82828f15343254143872a059c1c0844b180d04562ce859f0f16152a04bc6ad2631020e0008c1280c300044bd40558f460f141d68f0280572aac62b949f1895005e00084c502cd00060158001030e149c00b93e90286018402a8083060a521c39d408380aa000400b802b030e01840a1864f051a4fa409a871b0a4e00641aa921b08fe07248df8aeb0ffe26f435f86c307260e3c08e8151025e504c04188d109520afc30487a08117163440782bf1fc9020e7c2824b1ecd01560c3802b0302005e01583930106005c015808b174a09c4045802b0ad2020c0a38187002e04d42f181f92436193c19f85e1012e16442ee817d00a9022e0418017067e061c01585e30a4e022c08a9317247603440ee92df0d06187c2d44115811600ac2b48571061e0004a88802b026a020c00b833f028e061c2f085e3012e1774321902509a618543568f6a812f0004a888083028e061c00c87eb24b21664812408b8106005c0a3802b030e178c0008355243607241c4929706a6222a041c1870056005c293833f022a022c44f83510c22025c0418d58822b022c0c38583002e0cfc01585e10bc6149c00080191f4a071c0e491c70a9e144c2c88115118a0b9a08ac017011600ac0c385270b06020c1fb408b830e005c01585272766020e1959504802f061c01585e10bc6149c0008019045a15c42b48083002e4c5c91d81d103ae034496f861f05be0b9c3738329065d020e185861f0669005e01581870bc608b41a285e10002006429385690b06144c2c8889f002e022c9978325045a00ac2b4932f0ae2020c1a28147030e178c1c781770b662a9c52e83ea811723149c640178056020c11681870bc2000404580172545022e0c38583113e00ac1168527022a122c111802b049215c42b981870106543408b822d068a051c55192df116e498c036808b03c204f43ce82ce822b00ac041838f0492061c2f1822d068a178400080190a4e15a428985dd0ae215cca868117028e156c45991c711ae09340e484d50c6223141f18aa3115622dc9318a3b293a2c342748a390d86184c477408b8002281a041c22d030e00ac2f085e30a4e000400c808b0ad20a0c0158569011608b41a28147030e17842f185270002006444f85830a2616442fd827f26d6093c08a8083071e228402984c681070d14041817f098e184213fc02b030e178c11683450bc2000400c85270ad2160c28985dd0b22227c2b885730116051c2ad81351a0e0e4c3c38a2f238e03941ed81df03c20cb419a824d0c3e18c44648aa715ed022e015838f045a051c0c3802b0bc2178c2938001003215a404593172476074406892df05be187c1a9839300a6131c13f8330811700ac2b88573049215a41168345030e17842f18527000200642c185130b2217741a983930712022c188848b8c3e5412045c147268e341c17f92631156186404542898a4e16a2141d3172476074424580d125be187c1f0832e845b00046a44155807e4a240aa41878002) (q (ReplayFast.packedGroup 6 0x44ec89083cd226d0d6688e835920f90d26192834907923c621d7d143224a0f0c89b410f821e077a1c6c8f305de23ea1b8d0c9078a3bf21a4c32522490bf625984b719110b2e5d88a89172a2dec3fe8ade847f4fb40d6422b8bf620920e9d29f11c24b042164145822219f2090c1d324ca08aa004c009028a177c59a8121047e050e17e8b42824308fc0048b430286156c0908463167e2b341a48b38828704840a1800905961c7459f8009168a08fc5a181450bbe2cd41c68120859717b42da85e902420dc42d4423f88ce04860a285df00120b2c75e8009075e2cc453b82cb168605142ef8b3503da239c090855b047e15a42b6835d152204e48078bfd0c360e3c56490c8875f002453b82cb168605142ef8b3503da04842ad8bc882430b2c0a285df00123af4165823f001229dc5a18009028a177c59a87110b9203642f681390b72433c59b83f9167e0484a4242cb8ae20514165823e853b0a742f442cb8e2217a42f6829d8d7e217211fc009047e05142ef82cb0ab62cd453b8b45053a2d0a1acc2650ee90b36752815d1fbd0b2e16585e8808b349402242cb8b1e08fc0a285df00122cd453b8b4506b22d0a146cd25054908fe0a285df0012118411dcb3514ee2d1459c8a59167d07d632284b8828b05140fa83db028a07d42f483af028610aa0fac1f503fa08fc0fe871f028a083c11d81dd268216ec06492ef0e6a120a11dc223043e4bb49b681c10a8d07d60a283130e2e15c420985ed0b6e41a411d80f4828b0a341f0814500122b341958b3305962d0c0c7800908c62cfcab18b38828b0a341f081430ad20214552837108c60f7c176800911ce0c2c59a8b43167e07d41ae881d02721f7c1758dc50bfe29820a1c085039607dc11f8b67028a1c442f481c1280e050a0a2c14516424cd49be41f58012156c2ce852711ce021423187cb101a072c59f8b3709a607d41fc82cd15de2cea1f0c28d00120f845a2800905962d0c56682ed0012118caf28b3e87c30a341ef8009168a2cd45a1800908c62cfc1c6c38d08ba2cea1efc46705190d761a18711022a17aa104c11704110a3614692c505da00245978a77067a0f7c1f087110cee0c4c23e91cb06562b3459b8b3303c604740c784cf0186428409f8b3b06ba48541c4948087c3002453b855b05da2d1433b8b430c2a196c4258845103e20cc2388b3f2946123c31482f70b1e255c09c841a87bf19dc187428d87be0f8438880f50bd217b4146847c87c3002453b83df07c22b3408e8b4501ea2a942f4886705d60fdc1898b43181a4ebc30a813302723e7a1fbc3e1060a0cd21f0c3df258a0f840048acd001229dc0f18b31027a2cbc19e82ed061207f408e832b26fa2ccc59b818f099e3dfa1f0c3e103fa0cd21f0c3df01f2031c9be85e901ea0c3c38b87410bd90f7e1ef85e907ee0f8423ec2ed001229dc5a186c3159a528c08e892b167d0d660f68358883704bc6168f9e87c30f7c2f4841b1a4a0fdc00485c927f22d0c5a2831328a6185438f86fd20ee440481080450a8a1474298856107c2438a1fbc2ed00121c5c18285ed166a04e42dc8b3715420fe40e743e38ac20f869e4868087bf0c3c0048a77166204f403982ed00121c5c1ef85ed0b722cda1efc00908c22cfc59c947b0e96206c1ef43db8a9e0ebe0fb8e7f26e50e0625f816686f701b411943658ada144a1a9c6c31a490d26382861b25624aba197d0dd07290ca634484b8831336d41cf41218e0e0bec0f683490f5e211c401818928f2527c24d95cf024218648ff42f586ca0cd2155cb3514ee0bd45984291a862109c0404231844608c4141c21f0a8d092e28085090c961342004c24b0012090e2998a9083a7456c9328f2e81ef1c4408a823081e707fc079407b83a61baa031c3430eba009c0ef810f05d5005e23e83291dad00260048c5501ea01ec0048c550a1a08440fe80f68013005c03d81fd0e2e4a4419f82830496002445a85b90522005c03d81fd243a092c004859d0d5a167c47f833f0656090c165845b01ee03b41558db500c503de1c88001065e03da148c0f901ea031c3a040098496005c03d81fd1a4a484c14193af0382002429885b504963494000846108b613141a9958d05210d4e9ec816685231224148897f1cbd0b9e37f930a854b1c5c43380090a5e19e2151ca8916f60bd45b0420d87920ebc1e08f2880c7018c43c407b866a083403d824b002e1c5c14185ed051b49842dc8740841b01ec12586c3002e1c5c14180010bda0e442dc8cdb02cd01ee5b380f50496167c00b86ad0b3a23fc38b807b0c7e171c834832d0f4a0bac151877680f7092c00b86bf05061c5c433807a802f0a0c14680170496083421580f50f9607dc1259407072a0c5c0639364841b005c0fb828d0506092c38886ad041a0cfc9be80f5154a090402582a4841b092c3568711002e0a34141820d068603d4a0387cb054908361258017051a08341858aa51bb24112106c20d06160b9a198c4ad094a2b62173c28d05060e54388824b0d5a1b0c2cf859d002e0b9c0a285b906f65364a6e8c551c324a4c8e185130c0212e2173ce19054b0e540fb814300162244035420d85061c4412586ad002e07dc146922d01e648f40638143872a1bdc18b402b974e128456f4017841a0a34141802b051a08341a180170496528c361842b050611541ca83db24c2) (ReplayFast.packedGroup 6 0x5a41b8838b002e160424583130cde496c24d82d123320b0c7f042d18626193418480010d021dac683872705a2369c937448b8002448481b832510862b2489e843f08663edc672913488a3116c718855e86e349740b4901706e23c1400b80dd07c240242c090f1108615da1b8d25d02d2405c86783130cde04bc3724169872205a2175d26707ce1a7a0b4c39305d605a437b816906e20e2c34c87a505d6037432b822928ca03f46948451080a3a020b4c3710d320bac00b80dd00e60d24856848f0b0225fc2e7886b091617645458b7d175a080c386816886e31a643d282eb002e03741b883e10b0225fc2e7886b02b206041c5838da8ca03f42e0845110ba0e343c8469981ba1a6437c838b06ed1be617580dd06e21d0437bc35508c20602375c2bd28fd128e03284a30df21baa30cd00f0c323e42175c39105d60cfc1c986f70e8e36b43d281fd19691d1e17580dd07261bdc1c5946520660bac06e8483002e0f84223874108c250849e1925723e2145239ec33f00ca07749b890691a860ca638a83288def005c06e869910d60314a8183e108e600042ec8b408d33005c06e84832a060f8423980010bb22f6451342eb86120c4c332866f01ba0e2c230845b0d32519437b87a501fa41a492d82eb084e089c6198b95080a2e5a37bc31308c203743a046998626118432bc0dd02b118b61c59465143d175e19f8139113113462c288b887372c5c4fd840b16290ddea3290328453032c43540c181823fe210ccb95172e102c507419b82724d3411341798d1618b2060c4771865022e23b8424802f03740cd8391011642bc00b891f0b4d005e06e819b07260e443a38699215e4fe400b851d0dee0e2c045807d00020304268837708c25084187925702f21b0c164865b04321da48da91f1045245d21bbc4d1002e42bc43580c525fa00041cd8b3f165e5184361837704ca42d21cdc5a7215d03060fe92fd067e077471f93711132350a045c3910e8e030404593f9215d022e32590af0bae1afc1cd808a8baf195c85740c187220fac3a383910336030423094211c62539c92e9421215e005c36191f1093645fc1dc8f4c8183497437b838b0e7a1d1c1c880dd07261bdc00086991682030459f4377894a2b2409dcf2b077a453a060c5d70722005c28e864b071600040398d4b0cb608643b487250276279454080bd0182299209dd3c1274e048c09f813b15920ddc8a5474b861e18a457947478722037485791e502411d063de8407080a285a39ec13907dd1cee15e8e311f2d1cd642a8f63057e3e7a397c2b72185066e1c9819b0dee00043c7419b872242bc1c883eb025e066a0b4c16903de57820cdc3130cde4fe437b819b0e5d19b609c866c8e5f0c4c32683090002341c168801709a21a6432d805903791a668ae869922f5157e2af8a550246341c4e184271fb9066e189846101ba1bdc1c5819b143e0fcc23a470590a63e5a37fd0f705823e5a37ecc33084e03aa37bc39100a915de15f90f68207040cab385768303060417d82ff16fd1bce17083088dd7171c47846e78e3618fc30e46e59f2e0b0c87b46db87ce41aa104c3430c7e1a0a075c20901d5198e331809e8cb700f432d46d38da24eb2357c70f112d152e1a1854a8d4304e4113934d28ca21ea34fcb2d10d51a661dc8f488d2b216c85b469392fe21aa347cbbb28c913462688ee90772421a33fc7030fc119a623d84b88aab283c59c8b97172a15545a74663a8ca470232dc03500723b02171cbd317ea2a741718bea88db140c23645478a8e2c7223ad145152645144318474825714bc358812a8caf03742d3407989ee01e213bd4b100ca52bc06482768c97003c9434559a1ba15641af46458a3638a41b4461f97c2288c2008bd48c3b0c145b640cd801204e40664619856e42fa283c50710d9184600087dc8c1700043f145f987f620fa25ac4b52ba9068621a81a08bdf151c42845df8002328a2ccc00126510bf625682fc807700ec3b145918002353a2c6c001253115d62a387ba84bf000412f429580020a522b9c1e9249d0a1e38982868ac31c14957454790fa0062214c47709f20ea400e84fb0851143618e84fb09f22b5c12344d58b3e167400480190a250a0e111828285270004149426180020982263cf91201e0b0c86b428d9ec63e041288eba81bb002424180dd07220e4c0048483051a4ebc2dc816f00aa04e60008138851b00242418393051a1c5c28685ec851b0c4c1c8839310ce4254004848300e6006426a833f0e3e0d549d786830b7216dc0b784c7054e0a3226ac00909061354286c5b90b7605bc6a4805489ab42541c985ed0e2210ac38b800909060e2c26a950309551356433800927ea4a5c39e81d7046635241748aa3064d1346841908107663b9a263c05500022d0c5018b3f166e2b3438288f489570fac02a80011d79126e7e382c322c11236a3782fd1629015602a87a321d20ee4782448b92b2449a241c00d251111fe0008f631f3a097475d447d807e536c04343db87b60f0c53643dba2660eb489d43af87b60eba238c71f255510ee04594a688632dec17d8a8888370f34878420d824245e47a383b922b504861068120882710c421d916687c30f8478693311e090f861f090db07ef0f4487a43e187960f1487043db87b60f041e3912887bf2e645ba830115050d661ac90a487b7))))) (q (q (q (ReplayFast.packedGroup 6 0x33600480cd219e09ec1bc8468821f025c16d80090b92518c131941704f60b7204bc19d021e48ec00480971a920c9a04bc2db0a4e043c0ce8097071207542ad80090b920cfc2698631064e00041ac8a2913ce289484f8df2821f0b6c293819d1cf2043a140c2811b110b6e0ce90ac845b5314116874484d702641d441df8132077a0c3c26b05c60b6c0c342e3892a284c4b08b7885bb44e4890907f1d2e146c3b942db8802286a16bcb3917362dd45ca8a0f12c22e0a169cb751b8a2e52155c1f303d2278a140d437106109ee50689b1142909de1ed91292156448212fd4731681093605580a913f50896141837a8297052c8824219a3f20cca0a2c14503bd08361fa80d326d907569318bf9219d07360558b0081ab171406a419f918a09320cec0090165035606a827a832f153c3fc417980020d320aac5f918e5054e0a98a8d05e629ea0a9c2ff033d05361b793c4829744f415c90368283202c0a0413b80da4db2095c5b11835048615a900c822329dc1788b308217042c157410f86920c94890410592fa238c44240efa4e60fca02fc86500be12048b483cb1e5d018e090820d00c604ea048c3fb0812290203ec3ff0a8101a635886a70a95018e1e79050804f02ac12f40178726005a00fc28120e9005e0ea801f00c60cfc01386e708b6005c077803f00d1018e0ea8063004e01ce00482270272204a031c39100c6007c0ea8461002e03bc013803f08b6386405a8069012a0b94213819d0701018e00b81d501da03bc18483430e7e007c184863f0686075400b80ed01de01f4013803f08b619bc03980630122024c04782d305e9021e1b6848880e7144448088cd186501a605a8793048101965ba8219039e2e52013c01f002e00fc032808701de009c38d921d00e5009e00b803f00ca021c07680ef001252c400f80270002089c09c872b1a8246fc0828111072201a40e69283055613dc2ab8179021e14ac8188be280d3005c01f8065010e03b4a588009044e04e48df8d411179009e00f8017007e019404380ed01de0024a58839108b60e2c01394af04ee4a0ca3284f70a0623341d58068821f226472240699d5e1e62013c069002e00fc032808701da03bca58820f039a009c0488093011e0b7417a4069802e00fc032808701da03bca58867500d201ce13b862f09c501a610782d7011e077c01381970659007e1c8801703aa007c03e8069021e0e2c076830f25221b841fa800106aa00240398f7a821f0c3c94886e10dba005c10d891f067e03b4077873f066604ac11486f1049e4a0c409837519ea1e6a034c1d5001201a42a38181002e03b4077801f061e00fc5638227027252c413b92830e5635042ab8111021e2b1c941800100e618bc17184e3106a40c2034c017003e0c3c0c08d9503aa03b4077803f0e7e0cd405a809500d21e62095c4ff0426144431380ea803f0d0c00b803f003e055409c812b001203bc076814b123e0dc439f886f044a0f920a5c017025603b4077800902720e2c000834300e606041138ac7269a1cac6a0815302961a1c0a6412b868604aa0aac01f002e075403e81552522247c36f95bf06e236d417741558686005c07680ef0e7e0cd41a28069802e086c35f8228803f0d0c00b8313003e04ac07680ef0e7e002409c806907ca0554112c001159a2f1c5a04155807e03bc05a80090686023c16d88990b4d04ae0aa8016803f0d0c00b81d501de03b439f80170256007ca71412b802e36d40ea807d002e00fc1a180ef0012086c0138225011e0b4c16d87990b4e04ac0754375802e002411285a70f31053681882e2821f05341c584528217042c08743718012169a1a2c0171b6a3154177c2250f31075623e801683a7074c216843d082501a609c806911ee204a0bcc1d5068a199c09c85dd10260a64941858b09ee05e412342eb963229ec1778a7e82a7054c3f4429380022b2211bcd790a121fb20eac277288d05160ea814484531cd426341db89a20ea20cfc2f116c905a67c890d7057642fa0adc3d11f39037606e8eff033e437a06ec0dd079a0f3c78640dda1f60f44784403b863a3f9a00bc39102d2005c06e803b067e056c11b81db25fa08a434f887b0a024dc41b8829305d50dc6000847316822cbc2e98694858b2d0c17f8a7683b708dc0ad838b00760cfc0b4801701ba120c0ed92392066519443283a714ba11ec1f3871b09450a4e2c2858909c20f9a0edc64b046e056c01d816901ba352c0ed925d215a147c1b8865b20660d1c13186eb0525076e92e815b0c96352c24180dd2066005c11b816910ca11ec1c5803b067e519452e82c5074e01940ee81db09a21c543a54371a0860fa476e42378076005c2c086930906005c0ad838b01ba0ddca81415b8076005c0ad886b04520314a8183e082b70f840b4815b219e4fe439d901682b70f840b480dd00760e4c879838b21ca150c86d93f9202e149400b858109060e9c1d483dd28ca1cf483983750e4a20ac23585630a2a193411b403ba4ba00ec1b8838b01ba1a847fd403b8726005c2c0803b03020bb406e8371071605a40ad87a5071a0e9c00e8d4b0f9210ea168c70f0cf100ee1c9803a82b7120c3169502807703741b8838b02d200ec85683130cde1a84228403b86e20e2c0b4801701ba160424583130c9a19bc168904320ba4184827925b1ede056c01d42d181ba) (ReplayFast.packedGroup 6 0x19940408309028e04ac36188991bbe04e416e414785da051c9b58183084e07cc075813905c1060e619866d03a5051e5078b9516ea101caa0408180a60c14332845b00ca04ac176832b0d86226409c87e515062ce45078ad916d62d7c052946880cb005c097805308c2116c0a383950cea08ec000936b05da060c7fc82d700ca0df40404183891e1bf41694147825e014c23084c526d6169c9d785b902723fe45078b95170610040d9412b867e0bc2085d3170fce09d2029c0530d7e042a029c37500a6042c09586e10dd21bd409c8205072a15440a3846302fa11740c181730d861a6c7fc835f0aa9051e029812b0dea1b843748205072a04e4085936b06261b0ca1087e5028e0de409781d90365051e189942108d104ae02986db00a604ac0c1845d02fa118c08583950d721b0c3568147033240cc7fc85548333236413c4147a1ba01c42ac81dd113e040a095c10b00a64dac189830f0d721b0c356833f284212e4102864705b219241ca80b305ea1d04095410b8b4e014e66a805280d714bc0b0405386ea4dac03586c300a616e42dd81390bc20e5486e810b04f643dc86d90171d1641cc878843908061b940ab8ddf0549042e231942105c9014e035871100321ab42cf859d0a960c2c2f6833f03ea22640a38601061e0d4405986c326d605cc0be80530332043c0314081905a17b2035c375066a0204035845d0606178c125833280d702041ca817d08ba060c9b582ed10ce0aac03581a50516109c0008c3323e2042a035c33f275e0c0c09c882d00d60c7c07542ab8e620c0c19a428b9676280c59a8b4517be2d0a125c24b05110206145830f0bc60a241bf82890a4e54142c083330166020426180628517496c189871f067e0c3c1ca828b284211a4324844b0d06074c059848d0b522ab42168b3885170c4c19f8395098a130c100958d00d60f9212bc52f04ad04ae819830f0b1e0b54145811b059e0aac1dc81cd079e04ac501442d849a3c22209c4670c510fa61c98028833312240cc8485013a4fd41d343e5a4e211544164343872a4374014423da2e63a9482d823d23210a36000828c822b0d0c08a43e3800240ea011c00100450f7633594be86530cfc19441798e0205e20efc58703bd084610888b087b70064004893486830064004890c85bf1bec329420f8682229207bc20f01ed009622a8024822b1c4408a428584260b7a0ecc1d9050a23521ebcc3518861504620428588160a121dfc0a7144509be4fe809e83bf09bcadb410f821e077c22343bb87761014ad043bb944a10245f7412b89ba20643ec812b07ad0eae0e7848c871b3cdc7a98edf047a3952192cfdb07663b2a155d535055504ae053832502562b821c0ce530d763a8a115c1e50812029c3a1407b8a0601ec115437f86860b5434140d387e64374069437b86f610241fe8c7686f7297c1fd8a4686ef155c44c4145889e11340a242a986820aa21bac185002d0d66042801686931c4c99543458122293c1fe8c66864f2edc5d784af15c50c960538ace85eb48dc13c42f186860c22177c4e50cd10b96230831281a70fc41f780d30aa50b8e225842685bb0a9499b90f0854b402477f83c11e090a76396945081330264a8140cf819e21c2145c28b15bd00ae591802a851728545d68b530cfe2eba0d2c1a5061509de75593d88413443c1dc8f16840b168c95a41f38d1218120ebc6dd177d073e25984b115c906f625884b309322c9a0cfcb95039e2dd2087c5810a750356a32873101a903362c49220805300a423380cc81f7232c46790131e6903360cf810f037a00a40048019019a167c2ce80fb154d06d600a8d58819b03340cf810f036a00a2087c19d021d06f601484710669008e0f98022836b52849ba8aa6833f11c4014414382862cd207dc8c526e903360148471001206740668aa726ea190c2a6881d09aa0cd2034c705219d00eeadb80fa805300ec2308069005104b68648efd079e4342014c12d00761c740cf83eb0bda16dc2dc816f08aa00a41ca419f825a00ec38e80090bda16dc2dc84550a5a0e52096c571036a00ec09683550a4e178438e819d0ad2067a0dac03b025a0d542f08009033a0c9c6a49417115d04b62b8812d00d301a40c04187878a463421a8fe2825b42b4034818100761c742f591cb0b6a488413b410b9732283c5ba8bdd1721025e09c85ea80d30d5401dc2050076025c38b81390bd900ee1028097036a0b9438b863f0cf217fc09681d7238e071c68b861d0012006401d82090a5e1f7c2898069085500ee38b863f0cf217fc1a1837f0012179c2da85b9053a042c9fe823b007633d43078061097a10c40c38610836b081404b864d0012172416e936b05160bac86990c91d1241c40da900f0a3a00c40de854510d220bc32280a90e6e3bf41df81231bbe3e42145c2dd040a025c0048019067e0a2c14e88210c762262145c20505ba025c38b921b0392471c0e283330e2e002400c88670bda0a9433c85b924be0eec14542dd840a17a216dc6a90531092659f81cf166908162b8809683ab00040ea415395362a7c53382051531025e04b81531a2e11a20cfc00900322a8c0cf923b04921604255419f801200642c1819f109d07567ce8f8104aa3aea04bc097021f0024066c1d5064e00045014097812e043c91d80cd072906d6864907121a6403c0da854507c5)) (q (ReplayFast.packedGroup 6 0x240364015a6d61c7c00486c30d5a167419580b301364ecc00a81390b7207ec13d874d01aa3c1200ac32b0d5a1c7c00480b30d7e11c49b5833f03e6005408d810f839a035656680a71405026e38f8ba503f20cfc2dd88a72642026c2d9407b8a4e16042d180d5241600242f0807b0032014c2a581f507260e249498029036a198c107407b8a4e160400485e10032005c029854b005201ec74e819681ab149c2c080d5241600242f080190a96014c00b85e105f20e24331819681ab149c2c0808502f605f40b68177021e169403dc5a30a4e006428985e1005217ec2a5807b24ea50c406a4183830610141fc8b10804b00940ff82d9031500961ac818b004a488c0008b35167e021453b8acd02ca2ce2012ceaf0732092c2d3818b09ea024c4418359244606e404284fb0a4e0e549308db50f6e067c137802502cd067e27b868b04da08d4170889508d20604619924b033d0c9687b9017048b0afc867418b8b4e160c122808504160e649d9832b0b064fec113818a804b1aac25f8025073d0c6e039830b8cee1b6a02cc531273d00f60008b38800b3f940028ff3007a0f0c7e740059fca016401e8fcf000a0c2a02ccff11f3e000400294e1168100f61c7803d072239c201ecf9f007a3fc402c8ecb009600041c18fd51d263de429c92f680b3028418d80591fe60014140405987963f92002c0051ce200247cf8001140600f60728fe4800b0164418877110561c941c98ff1007a3f3c1c38fd51fca0d6492e8f791f3e00046fb8a0307fa001202cc3931fe200f47e783871faa150c7f2925d1ef234d47cf403d87263fc492e8f79007a0e2c7f28fd50a86016218dc3251fc900fe01f957680b301647cf4317856200d2185c3ad24163f6a17cc38f005101ee346807b0bf6224c24442f5810a02ca178c00110723c2412e90fa85cb160443b42d98192092216bc71d25dd0b4651083fd080e2f5a0efc3ef03be0fc214ad16522e210dc7e64293810a0c4a03ec085001201f453f427d825e08a20a0c00902810556542945d04fa0552140c58106e5091e08e943c80fb2df45bd8b7303de01f2032c6df05aa0192111c6bd10ee3494215857d19b214bc14c821f8afe1a120dad2df036a065a104c08502ee05b4058416b887e148a01cc52f235e574c32f8cc4806b0824817821f20f6444412391190a8a00d474a802f050100d61118209205e36ec1498039006a3ebc0b58f168527087c83d824722321514104902f05024442111c35904450a0686380598002016469a4223841240bc06c821f20f6091c88c8e9500b6088c8f7421f843e0364104902f218e0a5488d8281221244440718f1705260f041d69115221e0a3c2c094d305f10a0610f90c7222203941404295843e036486382952222038c78b83b1073a443a14ac2d12211087e104902f218e091c88c8001043e4424340876d0f1a0b5c74a8e93221a437413182950bb2444216bd0c700020d6450142d18786444210fc21f05030e4474a421f841240bc863824722320004749821e848f431c1c98e95048e082481780010a4a0e24888910d01ca2bd20b5c16b002d09d628e828084cb18fc1684247871e4422104d2a12212082478b804925ea446c1db9333221d082605092a122120f441e78209223644542999508846302cc361837084470004863421f87064432082c0011af503de38a87111ff501ce004838f00a501b643a8052802b01cc036832b002901b6039813915a601b2039c32b00e501b60008a03159a04e413a80a701662cbc6138b3f080e27c477440158002280c2c8813900da0b9400a91bf06ee03da00ac59f0b3a1c5409c93b3048e005448487a9038101b60e881c900da2262039c1390002021453b821f1166213c0398b2f067e247c38a936b0d7e1ab40e58acd023a07cc08282650d45087e042801702720bd41788223043e175c0fe87150d5a0b6403682d704610bd60428017123e0bc606385831ccd0b960008b41166604e45018ffb206616444598acd031e0b9459f87090d210b9638a835504021ab444c806d05b20b5e44f88a6819f033c9ae42cf8a0213e49ff86c4855700d40178e4e855319bca2c42a5a3ee50c4a1f428b83224c7213cc5bb2ba5099e47b830e84bf16043e4424b810a005c07a4249810a005c07c423b84761c24816423b975a1c0c5d7418b831603aa10bceb91d92094c75b420582ce336c16e41f786b24df20f9c4b905aa1b32036c06d03b9076618d825e83970214097419b83fe4df20ccc49f17ce2c4a0a0c5a50b0205020adc13901d503be0ad8f92816f3ecc89784372259021604280b681ab03bc06a40c78012066a05bc467016e07dc07c80f5117e1e1a05bc0f503ee05cc0e580b70092090205bc0b70606031c176800916862ce45668b4116621c0c30d86350caa212c40f85612ad902de06381f701f2032c00480b705da118c10b8248818f07dc0e5817302fa03d4120804b03b2118c00081f701f2032c063800902b20c5c80b81990dc9076600081f701f2032c062800907ce1b6c0e1c3a70f31067e1ad819e834b44941338fba813b02741d3419989ee070a0c1cafb165105d60ba8362816f002405b8226828f0f04870412ba13a4072051d0170262344c372406585521f42029c0530cee014c337805308ce0192040cb35168a028c59f406580a60194095845b08c2) (q (ReplayFast.packedGroup 6 0x10fc312810d808e46c2067c4ef2542142c16186250082141401b804b09de02fc27882091cd902fe21984370b9a1894045c04b29e500de020850509de00dc2e6804b011613c471687f50fa64e0c287808d1afe13ca045c08b0082141401b85cd0096133c26584cd099205b497b84ff017e31946408c7b0842033a05fc0370b9a022c0208505099e133405f845518c102fe8eb845503ba49f419f8479021a07fc170403789de00dc27e80410a0a02fc28583b7058613cc31282b9012a4e242a48085026502fe0208505006e02fc27e4145876e4cd427940bf80920edc99984f2811700dc27e855d01160f342e6408b89de0df42ae80bf09de0e3c2d68145011613c20a2c4cd1c5a1fcc1c887c50b7a0e0ca5d84da817f13bc2178439087a13c42e6862501174c0427d906308ba2162020c03709fa0f442e6838f07224a842d685bd0a160e0c02080bf09b5010612e8e7c806f13bc020837f0b9a141401b856509e20ee4279858102d616b40a28625033a10e42ae847729de022c1d1826b252e0ce20b5d06b051215a438884d50bc20bca0a2c0370aca13c41dc84f302d610fc3dc8725033a16b41c983890289067601b819d09b6022c1e7855c86ff13bc6ec837d8c4a0b0c950850a869714142ae83cf0b99067600991e72889051626d80a386c616f2020c5e506fe06742c080b312fe537466d84ef0146169ca0384c900024c542e6828717c234a40fe83390b4e010421f843306fa346469986b7027205141a5437fa80e13cc2e680b3010a13bc1bf8433087e13c4736862486ff028c287808d0f861ee43ea872909de02cc0428e2d09e239b40b5862486fb10e421f8d36814713bc1be80250146234c6a6804723b90df6012809314f20004029837d08c20d542318ebd0a7d0df6a318001099e13342648bd724962fa21b1c4cf099a508a19fcdf924f90776237842282070774081413b87120e3c09d83e883f30e8455e4027804e07e45ca8085150607b40048b970e1600f49a887b3103e55220fcc1f9169d0a3607a80090b4e03e600f80f8829b0a9c19f4027804e2d3a020c08506c6010402380f0804f009c0fe82d8804f2ffc0a68bcd000202141ef800918862a0c581812f15520cd41be8597050e30fc25093230eae1e040138599047208541468f9d04623e6a1bec08515062c0c0048c43188a1c0cac78c40829b05342308c40829b2f3422d80091886165c2028085150607bc26c8001187a04fc1f183d70dae0534a32405da9fa0174aa3425ba19643548678e8921a6403c2e8827484ab085c12a825d1ec1065612d8195000a0adc01a4195857206521bbcfbb1d7e0ef47da43738e9a32ec41e42578d7e095a03dce1900f5067e70c819e86c7386435242099c320822111ce190445095e70c825686bf38642d041459c320512177ce1905dd0b6e70c82da844b386411243519c321d820edce1903b50d2e70c88cc8683386444c42599c320962120ce19048105c670c8170867f386426b42999c320a6218fce190d050c5670c867c85f3386431942f39c3217ea170ce1919690a2e70c85a284db3864269424d9c3212e211bce1911d108d60f28492841f0afc002420d9c3219820fcc1ff05b1038e08e84af211615cc0718a2a8073386401c41f588c6005a0efc5fd023105460be9434813f519404f81de827716e4a32820c82130d640cd40ed95c202945a040d5849a0efc56640c589420c52041c6ff219d01fe879854321c9007e10d801e80eb38640fa401f803e032404f80010f32012c3cb401f800203b406580c9039203641a581510276177c00f80d521ba1404305805d00fe00bc13880750ba21ccc3928da5244243b203fc01f03920354280834b0002032c062901f07620e9c80a401f81da05441a5813b0bbe0004042800901b2007c103854503f2407c7ff83c30ba2145c6db85790106243c1a088691056012c3b3807f005a3d8c0998109201a17dc80c41f980b6151404280d9005e147403a87330e7246d441894510ac60b2432682f3061e018209dce1901da05441a580010196032406281c903a2002406c813b003e016c10783850c1607e411a802f00ea1ccc3929241212e094c8764235a03e0ec480a401f8002007a107c00101960314004879903f3386406683a702de07d633083e683e72a0c0938a6483871b0c3d541b58bfa52d20cfc52f0fbe0a620cbc44b1a29062e32894f881cb3c3407090f481bf037c0728f4a830f00240428a8a8117112c045801d081905de1ff956a82e70cac5668b33023a12b429e415b82b64a84770416d88524bdc006800f046d056e0ad8ec71e920f1c7a9816d1eb60af4a738f2082db056c1618ec682b7013c9788f5b0572543c789411b823e2b3206ac2d925d902c624e828a80771c4c01d40658dda0192051c671004b0024012409b86ce1e62047c3d1030d01b653b8085140500ee34489ea802b00542f4847102fa1c7c00a85eb0b6a025c8e5803b071e070a01dc06d067e00ec00a81f90d8211c40b9838f011e017a036c03b026a0cac00a871f174a07e400485eb23da472c04b8b2501d500ee2b6821d08260e3c00a871f0bd611c401d817d02b500ee231845d174a0c7c00a871f0bd616d48e591ed08e207e419f800902e605f431e8795012e00ec37e80a30c3e02c47f34015802a11c438f80730bd9005623880150b6a) (ReplayFast.packedGroup 6 0x2cc411a803c80f700040198acd06aa00545a18703027229dc18781e3023a01ec50181cb1672186c5e8800502022cea03dc00100662b3453b811d06562ccc1aa82ed0272036405f80b3027e2cec3248089167204bc9744015806602041aa800100f62d0400a830f08c202060008081168a2cfc0198b41002a29dc0048a0301c62b32040c001159a00cc5a0801514ee047403d8111166204f40048a03065602fc599407b80022b340008033168201ec5a2871f07b604e41af85ea80f71a5c019800116821c7c09c807b243a171c18281c706c20cca03dc00100662d0400a8a77023a1a5c0048a0303d61c7c09c8b43058a1bec30a82c71a1e2cf459d8649043101ce0428017244600ce0398009044e098c0138081011a000403d803302ca2b32046c001166902060398085000229da03dc073010a005c0048673044d01ce7fd800100e601ec04b871d05a23fec03d85e91102352203dcffb1a9218dc03d808101ee22ec406828a810310ac03dc0731ff6352431b8139000201ec08a8081071e016416b83f305a10206029808c80f73fec03d805301a2178c040407b9a923fec09c810b0b0601ec1c78531129103467fd80731a920b5c000868f05a102367fd80810e3a178c07b80731a9200042838d252b6a06741f940819ff6352409c80010bda02cc1c7813b264a02341f5407b9ff6352431b8139228215ac2b3807b257901ce7fd8073012e1c746a492bd00022cd45a188eb167d01ce7fd8d490272000400c8081117602cc0b88073071e04ec2b4932506ba3bdc1f5408181a23fec6a482d70002023404040d19a4a10ac7fd8d490272000400c85270bc608442f7821f0aea042c0e881c901a2040c2e38175026a023412c814a833f12dc11f8e76833b13540204181a206194487f417f8a3249ea022c71d0012006402285e882eb153c2938284827701cc09d4037904216742cf8503006e1aba0b8c827041905b62df85c304c609cc42e82a70a5e09e20b5c1fb02a7508418940e5848e07ca063c31506a2113406340df81be0392073c2bd041d031e1b6824c8147489c051401d8d521afc35a86c1003a031c0a994cd010a039c2e3808905aa4a440c083ae81cf1ad436080c726561afc00e8153299a021409780090bfe176c1ac80e709f214a43118395112a11a460491c304c6488c0138313030200ac0d240e78bfe084c3ff816b0cde039a0b5c359154a1bb4174832f0cd6039e073809c80c3018412d4153818e054c6c280f482a71b0435f805e828f1b0435f80dc818f1afc0a3401d8d7e051c0b594c30656021418685ff055a003c11080c70d7e0c740a9817f0d6a1b0400e82a5235a084c167879f07520dda0b5d4c30656021418685ff055a003c11080c70d7e0c740a9817f003a1b0415291ad0d520a643cf938f06ed054ea61832b010a0baa063c5ff055a003ca61822106560c7436082a5235a1ad435f86a9014202cc042932b05d602141868061018e0a643cf81391f21031e0308acd010a054c08e80c71f21051e36081470166017a0a3c5ff028e05ac1574147828e05ae00791b8828f4a8418e80b30d82051c09c8fe702d6119ca8c879f1f3a3aec1e98f9a82d717fc9ee41478bfe0ab429a86c10d6a1aa410985c7059e152a0a2c1a31f2d050e14182328267002400c87de8207040c11241018c920222001c00305bd036e00190a0817f000c06d40a380061d7a044c6b50d52093203fd0cf1f2e01fc74590e5297217d4044409d813a43d40a390fa813b027486d83c721bd02761e1841a8133438c1e190f6811b1e3c233814280f7087c10640418b020a2402093af066900fe0e6803e8083160400485b90b7617840b7809d0132016402085a900a614cc1a1800900a604e40b8820b0451019e2c0859f0d86019c09c85b902de488400692f705b9019e2cf8009003216041a086390d5a1b0c2f6838f00f501062978066807f029c566403380022cfa003c0090032001c0198621006f1a9c0cf4033800e14bc38b865d063e16a2003d407000e00248a0805310b9001e2f0820d001200642b38527043d000e00383890006136a003c00309b616b402083830b9a00cc285808d0a7e001c01b803f09e2112c0da842702e900fe01f86250562028a046c08d07061732046c0410066142c2d6925b0c4a00fc278844b084e0adc2a440418b7a000c1c584da807f10d4a1c8856806700dca8f8032800702fc0018033006e1734278803f09f214bc27e83b709e60f34a69855c807f02fc2e6804106b200cc01b803f0aba02340a284fc811b0064111403f86b200cc1da803f09e5010601b800309e217f405f85cd06de00cc2de839506c619ac3e394c90fa6023427e83b709e60f3404a855d08ee01042e5408d806e19ac66c86b10d4e0a2c03d821109e602342874003817e000c2e640bf806e53340194003800610d40998101017d04ce31280a3806633a42a4400380061ee439280a28007132c2668101082e105400184ed06d104063f987c50147511405183930b5900ce2828033006e0f4427e810107720b94279410180660d9c1a540cf81522b32019c1010b9a14143128033006e133c6c285bd25420e0c285838f09b616b406787cd00ba1dc40548e7c820300dc97885cc819f51141b18cde817f17dc080841c8083113435981da806f01042778505006e02fc27880cf0b9a)))) (q (q (ReplayFast.packedGroup 6 0x433c80b80b50aed00c6009925b1f2d004e018813500423a2c009815d219e02b4018c02121e6036c80b8031007a045c03b86e4807b00841ca40318062430c15b901680630b8c02d40138026405c08b86e5006214bc29a90f521b60f4454182f51e0900c6034801380b6004c2fe81df0a6e4a84315866b015d004e0108e8b005a43dc95080130f721c9401890f300b60e2415d90e52186044c304803d29ee41cc8f98443084d004e00990da8127014c1fb405b80b603fc80b86e500423a2c07f9017005e016c87b810121e6040c0be8093057237dc8618107041634b41b94093820243cc02d90f721de0084745876f0f7e024c6f290da8127040c0be805b01fe024c098410380b603fc192410181fe016c09890ef00b603fc080854f0206084c1c783e105ba015429385810a26180c303826d0385040e80b810321ed040687b838f21b610cc80b81010207011c689824482030e3c86d901700aa2b24137874c81ff0084080803121e603fc2c7923307c103fe07f8f972a1a43d2080c0ff03563e5a07fc05b01b30364071c02121e6036e950803080b7016c7cb92f1016b496c057925b219e0f742ff90c305624bcc80b40af804243cc018804280b7016c3358529071e52fc03485ff21860acc867951f25b20b7202dc117004243cc03b803100b6010a03bc535254201a608b90170e0a0adc86782a9218500861ba802080b719bca7390db202e3e5c87882b7218617fc92c83cd21e9008602d8f970042010a02dc17b002d010e02180850166043c7824043825e01a2018d0db1d16156c1ca804310ae038c3dc87f102023e5c057860d0646215c3e087390f721fc48da82ed00620d5c14d9235016a41cc877820701b6016c6fe80ff069e17cc117872300ee02ec0f58192816b47dc91a82c928a241ca057d0db21ee077c877851b023217c4057844329ce077c877810302ae0684a8f80b4820719bc23494212ae1040692d80e28087156c1ca90db00863e5c02692f321ee10cc877815101ef0b8c86190f701e30ad486740438ab60e5486d843f086a43dc87781df032e433c089804281c7433c0718f9700860b0487b85ff003a4b42071d0cf01c64bcc87b40e3856a281486140db853a215a05ac117016a539c87840ad81b2405c15b90c3003a02b206cd0f7026a06a2021c2b321850086867804304420082067c0a7019d03460ae817e814706440518c1681930d640a08379160d02fe097879f1d7a00ca05ac1451e09025e12a82171eee09447c54093820e5462046c3cb02b5022e1408ea107dd018624381d70909012e36e84e8803f0e4400f80b2807b433c010c2c121ed007e6be9407003e008402591b9071e0e0c004804b000602d46bf809315fa01840ac8577202d00860598021003f066c0ff803d04920024a03801f00e500f605981cb009646e495080030365008601084c5016606e4552804b23ae022c0428689011a0c4c22d93330311008604580b3009646e40108689280e4a74377925106520a4a010c08b009646e405992a1010a0bb4050838306ce2a940dc80bf286a00241d5809707560214004864105c20e5c0f081fd0596008432c92ff1032489c3ec83d507b2101401e95a715c102fe24484870dd2025407e83a4811702cc042808b08c20c4c025829e8117012c8dc80b325420e0c04584bf0056107c004809782b2292a046c1fd048102067ef91370582465203dc27b184a1d02039cb3707f62d02036c6f3062500fe15f83168037006c55b83fd13e500f65478593151500ce7db803d1f620e3c7c8803d00663ec201ec03d07863efa01ec3c51d7e0f041188fba806700cc1c88e60806700047de8fb70bb20e0c7d9827525423d9a00ac62923e204bc0024003800204e401980030c9e1c6c53b8015167e08041aa921d05da2cc409e803d06562b345a281e3023a058c3a49227026e2cf433291f8807b000401980031666193c53b8015167e080490e8b31027a0cec1aa82ed002e2b340f1818f264e047405080db021e02e407840158066000c38d80150b9204e4000803d16622e7490e8bf30b8e40cc50181c905360c848df840b159a2ccc11c87a6807b00cc001864f00020b2453b8111007a2cf400a8709159a047424b9584807b005438480010066000c3278a77007a18fc3328b3124ce280c566840b1ddd00f6000803300061c6c09c824d23f20ca433d8b33168a00f42538b38807b000401980030c9e29dc0f7801505ce17543a98acc800700cc000806d1666552c000803f007a2cfc00a85c915d21854001818d1599000e000806d166600542e4803f007a2cfc501840b15d200cc001832b168a1fdc56640038daa1b44367800100da2ccc00a803f140600f459f92491036211c40b85c915d200cc08280032a9501b600a803f0002280c01e8b3f0b922ba43818acd031e1a4201fc033007e247c0008b45007a2cfc5a18085002a01cc3ad946a807f021400a8139006600fca35803d00022d0c01981fd03ee000459f82ed002a17240198b3702ee206c40c8847244e20cc0b98b4503b21a7201fc813010a4d340648266807b00cc1aa82ed002a00045a18703007a2d142318a771672184c01f8a0303d6048ca96403f80022d0c01e8b451672184c2318a7700660d540e5942129ce046c002403d80022d0c019835506562b34599807b02ae0214181806d007e) (ReplayFast.packedGroup 6 0x2ed4260806d1752103c1f6406f80a62e5c2328bad06562df42c68b4080a72e5c2328bad09522dbc09380530c9e2df2035c459175a01ac22f801480db15cc36c84b480d72e5c09384a9007a285c0f284df1032489c05381ac80ab2e5c230803d142e03b404d846308aa2a2c5d0811f027e56ec5dc403d968200f45be81fd010a005c0128068807b2e5c0c3803d175a118400a831915c100f60c382fb09b20d1c04d803c80a74b0c91492c68073013c036838f00720e4c02a819b071203f43768aa50026014c3c483e1083e11dc229806b08d219dc2b7923104f901ae335846880ab0e3c035804f871e013c102809c809f013c004839301ea004c1c780250f1248840d380cd00e9013e1c7806f23ca0d4c00c804f0b0208c402a406f80260e3c3c483e124420a3c917850900fa11d425d806f01820d1203ec013071e1e241f081a7012a2074177827a80db0e3c042806b8072014c05983e080a704ec8f24039813a059c09d920a804f014c012c009066e009c012800901ae00e444483390b4e1b0c387937b00d61604a2584f9028209941a4858f123e00ac0428009000601f40ac90d1182a0a8a035c3590012169c03c80d70072009c012814d0a6603d4001806b045100e601280090b4e247c19c86c3069202142348027019201b41ad80390e3101b601280090b4e247c04280bf025e00040414039950a07b4ada818306320552012c24b06e20094004833900724dac0018db500d654ec0754025810a04bc1b886c30d5a00941898309065a01b4150845b0522109401c83710692000c17680091d4200ac0e982d280ef2f9c03b40398d7e002401c4027804e0024185402784960dc4051832b0d861afc0e5824306b20094004920b280e4d7c0dc92bf13ea074c01382631d3608a2051c32d123e0dc2033c15b1eb100d60ca8035057e019a035c0850f6d001e2d3800700d5026e04d81cf15b212dc5cd409b8662026c2598b95013612cc2478463150611542308b91002a04fca108b750e0e4cf204dc33115be11841988adf091e1c4c2318a65002a091c09782ff02d600ca049c519031501fe000812a80b70dd49fc800300b6005c0bd8228804f074c0134067856a0b047b24035800a00d4159819480b7005c297846700cd008e5788efc802b01fc0118baf00b600545ab931b0b4e024c50c8bb308122d0c0548bb70b2a201203fc023175e016c9e18023175e016c00a8b5726362ecc0498a19081202cc5a1859715c602ac5cc800304021c845d5809b171a0a5c22a807f1e89026e20485af017a0314363822a8127080416c40159686008c5d7805b067a005450c808528420d6422a8a8d091e2e645d1813f01362edc9e18ae3175602ac0f181910822024c60b80b901861d540798b8d1006107c1b7844481372d0c0118baf00b6005450c869706b208041464015867a2d0c0118baf017611542318ba317322a3409f81eb0152024c5718a8d1732047c00a409380b6008c5d79421091e4f0c57180a31755016e0018b7f00462ebc02d80a508c62a340f68bb3176e024c04d8b98814b2dfc57181e70126016c5d9870b069a1ecc3ac80a514321b2c2598b98814b008c5d78ae3010a2a345cc8287023e12cc3ed8baa8137164c25886d31875024e0118baf00b62ecc20483fb143204245c6407f88222e8a02dcae31686002450c8b7f00462ebc00080a500fe2edc0598b990966118c54695a70eaa1d44913880310121eb48ec86c70d92024c1fe8b8d08aa2e8c09f80b108922eac1b7805a812700040f884b3014a569c91387ad23b21d5c2d58023175e3d1c07484bb037606fc22a8bab036e2e8a03fc009143207c40bc87ad10661df405280010b36067c25b826105860bda011cb4309b201fc1938bb715c6026c5d980091432024c0118deb0376057c40c409b80fe2edc5718003248d01fe5a18ae3095a01fc26c809b04762ecc57181e9015a208c97f40ad8f6a201c1958b7e80ff2dc4571818f09b2026c11d8bb3015a28640428405095a01fc24840ad89b2026c11d869115c5026e0048a19080e2d0c57184ad014a000c0f4809b277e03a204dcae3037634c2049c093080e2862049c009080a2eca03fca73151901de0de8199163501a607c80f480cf1afc0b0405b89764d8202bc535055100fe02b803f02424082027c56906c9013629a85ff0265011e2029192808716042d485a50d72019a01ecbad2a662df2010c0030027016c0098031071e436c01090f10872010c87b4021807a016c0868031007a011c96790170042016c1c7804321ee03d40298244808f016c018804321ee011c30490c3009a19dc078404d808e00c4236805b006200f4021856d008e182491f8130808f00c402d838f007a436ca77809a808719aca60403d80620e3c86d801300b63e5c87e843f1ad643da018c031007a038c80b8f9700b6112c213872e807b00c4009803d008603647cb4043802600c401e802100b6077c29b807f088635dc68a403d9f2e405c15e90cf0dca3e5c03b94e721f900c60188043004202b4023804f1e0a03d404990da8063016c026815125e6433c01880f700b500c697990f721e6008428c804d00b63a2c8728125088604a4831401380263e5c01e80692542004c7cb803d00d2016c80b8031219e0afc87b8535029102b60a8805a80d3496c057403d8062004c7cb838f259e)) (q (ReplayFast.packedGroup 6 0xb62e880148057002c9b58228802f00ac00b936b002900ae114800b002a005e04c838f00524a84114800b002a005c8804023802a008c012c3cb0025008e014801500723c2c00bc03d0ba2004a00ac0151d1a0e440114015802a005c0d58022802f008c00f8023203e00bc01c90ff0706004c06f90e700ba0fec138401580464a8480f80151f3a0b0c18380572205005603690d5004600541c790fe802b01447ce80151d1a0574016838321ce332c39c8831012646e48814015802e3e740c2839308ce435400a818129660af480f402380320f8200dc50d0439003616d800d0dc619bc09c8467003a039401980119ec60ac47c7400d8c4646cc32e86c100921afc0288011001a02240b788608013309c003c02700d2000c00c86c30036001c00484a901563c22004c01900060024626400780361b0c00c80070006008c02d80128047001c2528f09019e010c20280128037000c003801b004a2ca4204801280371b0c00c8007067201a4001800b01563c2401586890036119c22e944b04be482c011804480371b0c00c80030d7e006c3f2812f00c6002475d40698006001c034801280cf42bc2e5805e801f019c1e592a100d6003c00e92f107060e3c01f807100de41e2038c067001e1b0429a8d73007e0f24756406f80de442c15b8fd280df217c1834067a54201ac007801d25e2007c01f80671d920adc78a4067807e4a8400f838f0a42003c36092f10a6a35cc7248383078e019c0208f37006e3952035c00f0d82007c01f806b1dbe0f1c771406b879600fc00786c107924192022cb2b190d004600880448013002406a406980120eea030c00906f5016e004839a80b30024a44405580121d02029c00913dd013e0048a02809b00244fd404b80122942023c0091491010e0048a00804b00244ff4019801202ca008c0190013026c0128009007a092c0508011004202142028b7b15122b7c38581ae804b004401083590012009490240418ba2023201ac7450b0e08b2012c0cb02b1004601281ff00420d64004819b00d201ca007c00f098a1184314400f80c2007c01c85351ae6003c314846108ce19bc008804d008d0046030801f0a6a35cc9788041001f46e4008800f001a0e0c29a83ab00ee118401a94c90de2093c1d3804b010e0fd40e281b08083010402182cd07963fac0ae8eac808f011c53780090042101c4f1404d85fa4a8426282f125e21314021804d0c9a0e0c11e83cb0719011e53a8a7114de164c023404d9fd60af48324043808644da020cec51e3e057472a403f800e009401f40298072001c2f440278b4e001e01380290bc2014c9508007009a006a014c02900420024020927104f501060148003009d00a601385b9184a04ec2f687110081009e02c80270012002c02d8003070610ac014807106d60152030cd2529bd01661c5802700160e0c014804101a5009e00480190016167c388859d0706009c2dc838b005201c46568236804f0e0c0058027071600a2013c383001221fc05986c3004d014e02d8394807f169c01f84750706022a01fc5310e261184a438257003500d603094c908ae3452003c00b1bb200d419b838f0042001c0058c63000600fa003c00b006a1afc003800b006a219c00486bf0c5215ec38b914100b209fc09c814f00a6186403580e108ce20a2031c06303f101b67ce901f057a435202cc00b02d9010e02183cb0792450a021cf23078e3c7a018c16905820ad47c7401b8016007c1c8801b25aa10641c780310702016402183b30d763a7a02cce591c960afc728401b8a62494c005801f070637641c8801b071e016403a806d00dd01d67248ee11db23adc772861701a101b600f801b00b237641d9806d008714c4021405980163b5481b83c9076640e481a86c300b101be830903705823dba00dc21500360e3c018401b803637641c18531071e01d4021806e80eb085400d838f0a624bdc006801f00fe14c4a828eaf11765182037c0251672280c037840907fa2d046128b3680df46648c584371fc1006e10a855b013600c40178dd90706002c03785c90116006c03a840907f6017203acdd900164794040401b842a002c21d80250b92169c005809108ea02dc2308463184e006a037c51d005e01bc01b80e700660b0c897406f842a10ea01bcd8923fe20ac1fe87ee80630e0c29892f7001e009401b80591a4a49f422a800300f600c201bc06f0a624bdc0088dd90016167401b8949045101be29892f70022003c2d380791d421ae4063406da0b20b047b6406b9df60acc75d4063824609a2025c1d10392012c2444039800600e200dc37b00360fec2048301146d01164088088804f09dc031400b80da01bc005802728420e3c2988044801701bc0368027071e14c400580458d860112005c06f00da009c9da81c708c61184188871d071e219c0e092ef09d6050c005806a80df01b4230846323ca054a036c021063600943a0802500da16e413d406d90ce4ebc1a0833480d74b54013405584f6004a029c0031cba3a1c15d82b71d1e4ff473a403d80a62a2c5cb8ae1023e00f450b812f000603b40598eba80a72b8401e8a1700a601545b7818f08c62eb411d869080ab01540298015172e186c093806b174200f450b81e5175a12a426f8b4b10362df43fd84410656103c20883ed1751014e0298b9700d62e842328bad00de) (q (ReplayFast.packedGroup 4 0x16003800908c20034231802100164a8400f800f07060e3c002812f1c920fec204804100b239bc7e9805d1fdd00160978039007e001404b809f0c3600da005c009001a118c09780110076006422a800a80231b04004801900bd00362308009004200a4204804b009a118c22a870300b2014c02381e305fe00345e7400b80be42bc273800b00ce0be4284826a801703ec047802107960a52004c00b0012118c2308001017d0036000803f0bb200b2003c02103ea00ba000c001001a009c00c8014800300040088463000d00560008022802300542cb8028801b00040068117002200ac00680390002165c00a401180020044950951f028d004600c800d00021b0401282b3057a0074806400d825e00d40008033002e004400b800d19aa005c000951f1d764a840774017806a00cc0008229002e00c401e802b0036075201ac001001604bc00a8043008a36d410d8f6301d6094c0328f812a360c7438a8034808b000400580151d7611fc95083d11f25010e00082ed0d820064012403d85da000410d827d025e004600e8010804b009406e800b025900a6014803c807f00a45a040398052080a01bc02900c100be0148054804b009400a803f00250096012838f003e00bc28b92a107060e4476880131e02393c1558041006d00be1c7808d0025) (ReplayFast.packedGroup 1 0xa000402780290006001c2058012800f000459f4005800a006401380030045)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35505 : (runProg 6 (evenMask 217) (s35505,get4 s35505 0) p35505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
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
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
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
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h38 h78 h84 h86 h88 h90 h94 h100 h102 h104 h106 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35505 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,Z7189,(R u1 Z3 1)⟩,⟨(R u79 Z794 79),(R Z4765 u78 78),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2039,Z5458,Z2039,Z2039⟩,⟨(R u113 Z2952 113),(R Z6604 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u100 Z180 100),Z4000,Z7354,(R u100 Z180 100)⟩,⟨Z1186,(R (R Z4929 u20 20) u84 84),Z1186,Z1186⟩,⟨Z2338,(R Z5843 u106 106),Z2338,Z2338⟩,⟨(R u63 Z3137 63),Z6763,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4226 u20 20) u84 84) u106 106),(R Z7565 u88 88),(R u1 Z426 1)⟩,⟨Z1413,(R Z5124 u78 78),Z1413,Z1413⟩,⟨(R u113 Z2530 113),Z6087,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3268 63),(R Z6950 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u108 Z609 108),Z4532,Z7804,(R u108 Z609 108)⟩,⟨Z1817,(R (R Z5267 u20 20) u84 84),Z1817,Z1817⟩,⟨(R u113 Z2732 113),Z6272,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3531,(R Z7068 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R Z7214 u88 88),(R u65 Z30 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4791 u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2122,(R Z5634 u106 106),Z2122,Z2122⟩,⟨Z2992,(R Z6648 u104 104),Z2992,Z2992⟩⟩,⟨⟨Z247,Z4048,Z7421,Z247⟩,⟨Z1273,(R Z4951 u86 86),Z1273,Z1273⟩,⟨(R u38 Z2357 38),Z5869,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R Z3201 u30 30),Z6862,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4282 u86 86),(R Z7645 u104 104),(R u26 Z473 26)⟩,⟨(R u94 Z1480 94),(R Z5180 u78 78),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2548 49),Z6123,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3300 127),Z6979,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z669 u78 78),Z4638,Z7851,(R Z669 u78 78)⟩,⟨Z1912,(R (R Z5300 u20 20) u84 84),Z1912,Z1912⟩,⟨(R Z2800 u102 102),(R Z6394 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3589,Z7095,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,Z7249,(R u65 Z63 65)⟩,⟨(R Z1070 u86 86),(R Z4876 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2159 u44 44),(R Z5734 u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3056 127),Z6706,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4112,(R Z7491 u88 88),(R u15 Z318 15)⟩,⟨(R u26 Z1304 26),Z5043,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R (R Z2398 u78 78) u102 102),Z5963,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u94 Z3222 94),Z6891,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z531 15),Z4340,Z7677,(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5205 u20 20) u84 84) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2596 49),Z6164,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3397,Z7014,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z737 15),Z4684,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u38 Z1935 38),(R Z5346 u86 86),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u127 Z2849 127),Z6490,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3641,Z7117,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R Z7277 u104 104),(R u65 Z115 65)⟩,⟨(R Z1102 u30 30),Z4902,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z5817 u106 106),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u108 Z3105 108),Z6736,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z366,(R Z4184 u78 78),(R Z7529 u88 88),Z366⟩,⟨Z1387,(R (R (R Z5070 u20 20) u78 78) u84 84),Z1387,Z1387⟩,⟨Z2478,Z6022,Z2478,Z2478⟩,⟨(R u127 Z3250 127),Z6914,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4468,(R Z7753 u104 104),(R Z587 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5243 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6211,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3463,Z7038,Z3463,Z3463⟩⟩,⟨⟨Z758,Z4732,Z758,Z758⟩,⟨Z1989,(R (R Z5399 u86 86) u106 106),Z1989,Z1989⟩,⟨Z2886,Z6567,Z2886,Z2886⟩,⟨Z3684,(R Z7155 u104 104),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,Z7200,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4772 u20 20) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z2046 38),Z5462,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2958 113),Z6619,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4018,(R Z7381 u104 104),(R u1 Z195 1)⟩,⟨Z1196,(R (R Z4933 u20 20) u84 84),Z1196,Z1196⟩,⟨Z2344,(R Z5849 u106 106),Z2344,Z2344⟩,⟨(R u127 Z3153 127),(R Z6794 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4238 u20 20) u84 84),Z7596,(R u65 Z441 65)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5145 u78 78),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u113 Z2534 113),Z6095,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3272 63),(R Z6955 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z618,Z4540,(R Z7819 u104 104),Z618⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5288 u20 20) u84 84),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2743 113),Z6298,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3542,Z7078,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z35,Z3773,(R Z7220 u104 104),Z35⟩,⟨(R Z941 u20 20),(R Z4797 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2134 u106 106),Z5643,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6664,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4060 u86 86),Z7433,(R u38 Z263 38)⟩,⟨(R Z1282 u90 90),(R Z5005 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2361,Z5883,Z2361,Z2361⟩,⟨(R u94 Z3210 94),(R Z6868 u104 104),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z481,(R Z4290 u86 86),Z7650,Z481⟩,⟨Z1499,(R Z5187 u78 78),Z1499,Z1499⟩,⟨(R u113 Z2569 113),Z6136,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3324,Z6993,Z3324,Z3324⟩⟩,⟨⟨(R Z694 u30 30),Z4646,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1922 u102 102),(R (R Z5304 u20 20) u84 84),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6411,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3613,Z7101,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,Z7254,(R u65 Z67 65)⟩,⟨Z1075,(R Z4883 u106 106),Z1075,Z1075⟩,⟨(R Z2214 u44 44),Z5738,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3063 127),Z6713,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4126 u78 78) u86 86),(R Z7502 u88 88),(R u79 Z334 79)⟩,⟨Z1341,Z5051,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5983,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3233 63),Z6899,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4354,Z7733,(R u79 Z545 79)⟩,⟨(R Z1627 u30 30),(R (R Z5210 u20 20) u84 84),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u49 Z2610 49),Z6170,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3433,(R Z7019 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z744 79),Z4696,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1939 38),(R Z5361 u86 86),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2859,Z6540,Z2859,Z2859⟩,⟨Z3647,Z7131,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,Z7290,(R u65 Z126 65)⟩,⟨Z1155,(R Z4906 u78 78),Z1155,Z1155⟩,⟨(R u108 (R Z2291 u106 106) 108),Z5823,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3110,Z6742,Z3110,Z3110⟩⟩,⟨⟨Z377,(R (R (R Z4192 u20 20) u84 84) u86 86),(R (R Z7539 u88 88) u104 104),Z377⟩,⟨Z1392,(R (R Z5080 u78 78) u86 86),Z1392,Z1392⟩,⟨(R Z2504 u104 104),Z6032,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3254 127),(R Z6925 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4484,Z7764,(R Z591 u44 44)⟩,⟨(R Z1736 u36 36),(R (R Z5247 u20 20) u84 84),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2679 100),Z6223,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3488,Z7043,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z762 15),Z4738,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2016,(R Z5404 u86 86),Z2016,Z2016⟩,⟨(R (R Z2908 u88 88) u104 104),Z6579,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,⟨Z3691,Z7162,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R Z7205 u88 88),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4778 u20 20) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2084,(R Z5490 u106 106),Z2084,Z2084⟩,⟨(R u26 Z2972 26),Z6627,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u65 Z225 65),Z4030,(R Z7399 u88 88),(R u65 Z225 65)⟩,⟨(R Z1203 u20 20),(R Z4940 u86 86),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2349,Z5855,Z2349,Z2349⟩,⟨(R u127 Z3164 127),Z6815,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4244 u20 20) u84 84),(R Z7617 u104 104),(R u65 Z450 65)⟩,⟨(R Z1445 u84 84),(R Z5169 u78 78),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2538 113),Z6103,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3292 127),Z6967,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4550,(R Z7827 u104 104),(R u15 Z622 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R (R Z5292 u20 20) u84 84) u106 106),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2762,Z6336,Z2762,Z2762⟩,⟨Z3553,(R Z7083 u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,Z7228,(R u1 Z39 1)⟩,⟨(R Z965 u84 84),Z4834,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2143,Z5694,Z2143,Z2143⟩,⟨Z3018,Z6692,Z3018,Z3018⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4092,Z7464,(R (R Z296 u86 86) u102 102)⟩,⟨(R u26 Z1290 26),(R Z5029 u106 106),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u38 Z2365 38),Z5907,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3214,Z6881,Z3214,Z3214⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4298 u86 86),(R Z7660 u104 104),(R (R Z509 u90 90) u106 106)⟩,⟨(R u94 (R (R Z1550 u78 78) u86 86) 94),(R (R (R Z5195 u20 20) u84 84) u86 86),(R u94 (R (R Z1550 u78 78) u86 86) 94),(R u94 (R (R Z1550 u78 78) u86 86) 94)⟩,⟨(R u113 Z2573 113),(R Z6144 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3341,Z6998,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z726 15),(R Z4658 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1927 38),(R (R Z5309 u20 20) u84 84),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u63 Z2815 63),(R Z6423 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3617,Z7108,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,Z7264,(R u65 Z71 65)⟩,⟨Z1082,(R Z4887 u106 106),Z1082,Z1082⟩,⟨Z2229,Z5743,Z2229,Z2229⟩,⟨Z3086,Z6719,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z343 79),(R Z4148 u78 78),(R Z7508 u88 88),(R u79 Z343 79)⟩,⟨Z1369,(R (R (R Z5060 u20 20) u78 78) u84 84),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5995,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3238 63),(R Z6903 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4428,Z7742,(R u79 Z556 79)⟩,⟨(R u94 Z1644 94),(R (R Z5216 u20 20) u84 84),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2632 113),Z6186,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3451,Z7026,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z748 79),Z4708,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1943 38),(R Z5369 u86 86),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2871,Z6555,Z2871,Z2871⟩,⟨Z3663,Z7139,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3976,(R Z7308 u88 88),(R u65 Z130 65)⟩,⟨Z1174,(R Z4918 u78 78),Z1174,Z1174⟩,⟨Z2317,Z5832,Z2317,Z2317⟩,⟨(R u108 Z3114 108),Z6747,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4196 u20 20) u84 84),(R (R Z7548 u88 88) u104 104),(R Z400 u88 88)⟩,⟨(R u26 Z1397 26),(R (R Z5085 u78 78) u86 86),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2516 49),Z6063,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3259 127),Z6934,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4498,Z7768,(R u108 Z600 108)⟩,⟨(R Z1786 u36 36),(R (R Z5256 u20 20) u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2690 100),Z6231,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3496,Z7047,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z766 15),Z4747,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2025 u104 104),(R Z5413 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2912,Z6591,Z2912,Z2912⟩,⟨Z3697,Z7171,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,(R Z7209 u88 88),(R u65 Z26 65)⟩,⟨(R Z887 u20 20),(R (R Z4782 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2107,Z5504,Z2107,Z2107⟩,⟨(R u26 Z2980 26),(R Z6642 u104 104),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u65 Z233 65),Z4038,(R (R Z7404 u88 88) u104 104),(R u65 Z233 65)⟩,⟨(R Z1208 u20 20),(R Z4947 u86 86),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u38 Z2353 38),Z5860,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3182,Z6842,Z3182,Z3182⟩⟩,⟨⟨(R u26 Z462 26),(R Z4262 u86 86),Z7631,(R u26 Z462 26)⟩,⟨(R Z1470 u30 30),(R (R Z5176 u78 78) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2543 49),(R Z6115 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3296 127),Z6972,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4628,(R Z7831 u104 104),(R u79 Z657 79)⟩,⟨(R u38 Z1873 38),(R (R (R Z5296 u20 20) u84 84) u106 106),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2771,(R (R Z6375 u88 88) u104 104),Z2771,Z2771⟩,⟨Z3572,(R Z7089 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,Z7234,(R u1 Z43 1)⟩,⟨Z1023,(R Z4852 u106 106),Z1023,Z1023⟩,⟨Z2153,Z5728,Z2153,Z2153⟩,⟨(R u127 Z3045 127),Z6700,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z300,Z4104,(R Z7473 u104 104),Z300⟩,⟨(R u26 Z1297 26),(R Z5036 u106 106),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2371,Z5947,Z2371,Z2371⟩,⟨(R u94 Z3218 94),Z6886,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4308 u86 86),(R Z7670 u104 104),(R u15 Z513 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R (R Z5201 u20 20) u84 84) u86 86) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2577 113),Z6156,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3359,Z7008,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z731 15),(R Z4672 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1931 38),(R Z5316 u86 86),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2840 127),Z6443,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3632,Z7112,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3876,Z7271,(R u1 Z90 1)⟩,⟨Z1089,Z4894,Z1089,Z1089⟩,⟨(R u108 Z2275 108),Z5749,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3096 u44 44),Z6730,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z353,(R Z4170 u78 78),(R Z7523 u88 88),Z353⟩,⟨Z1376,(R (R (R (R Z5066 u20 20) u78 78) u84 84) u106 106),Z1376,Z1376⟩,⟨Z2454,Z6006,Z2454,Z2454⟩,⟨(R u63 Z3242 63),Z6908,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z567,Z4454,(R Z7748 u104 104),Z567⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5221 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),Z6200,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3456,Z7034,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z753 79),Z4716,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1949 38),(R Z5394 u86 86),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨Z2878,Z6560,Z2878,Z2878⟩,⟨Z3672,Z7148,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z3984 u20 20) u84 84),Z7330,(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1180 u88 88),(R (R Z4922 u20 20) u84 84),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2328,(R Z5838 u106 106),Z2328,Z2328⟩,⟨Z3119,Z6756,Z3119,Z3119⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4208 u20 20) u84 84),(R Z7556 u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨Z1404,(R (R Z5095 u78 78) u106 106),Z1404,Z1404⟩,⟨(R u113 Z2526 113),Z6072,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3264,Z6945,Z3264,Z3264⟩⟩,⟨⟨Z605,Z4522,(R Z7799 u104 104),Z605⟩,⟨(R u100 Z1796 100),(R (R Z5263 u20 20) u84 84),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2707 49),Z6248,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3506,Z7052,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z790 79),(R Z4757 u78 78),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u38 Z2032 38),(R Z5447 u106 106),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2940 113),Z6598,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3708,Z7176,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,Z7190,(R u1 Z5 1)⟩,⟨Z811,(R (R (R Z4768 u20 20) u84 84) u86 86),Z811,Z811⟩,⟨Z2040,Z5459,Z2040,Z2040⟩,⟨(R u113 Z2953 113),Z6607,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u100 Z182 100),Z4002,(R Z7355 u104 104),(R u100 Z182 100)⟩,⟨Z1190,(R (R (R Z4930 u20 20) u84 84) u106 106),Z1190,Z1190⟩,⟨Z2340,(R Z5846 u106 106),Z2340,Z2340⟩,⟨(R u63 Z3140 63),(R Z6779 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4228 u20 20) u84 84) u106 106),(R Z7566 u88 88),(R u65 Z434 65)⟩,⟨Z1426,(R (R Z5141 u78 78) u106 106),Z1426,Z1426⟩,⟨(R u113 Z2531 113),Z6088,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3269 63),(R Z6951 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u108 Z610 108),Z4534,Z7807,(R u108 Z610 108)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R (R Z5285 u20 20) u84 84) u106 106),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2733 113),Z6288,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3533,Z7069,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3764,Z7215,(R u65 Z31 65)⟩,⟨Z917,(R (R Z4792 u86 86) u106 106),Z917,Z917⟩,⟨(R Z2130 u106 106),Z5638,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3002,(R Z6651 u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4054 u20 20) u84 84),Z7422,(R u38 Z256 38)⟩,⟨Z1274,Z4980,Z1274,Z1274⟩,⟨Z2358,Z5870,Z2358,Z2358⟩,⟨(R Z3202 u30 30),(R Z6863 u104 104),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4284 u86 86),Z7646,(R u26 Z475 26)⟩,⟨(R u94 Z1481 94),(R Z5181 u78 78),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2549 49),Z6131,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3317,Z6980,Z3317,Z3317⟩⟩,⟨⟨Z689,Z4640,Z7852,Z689⟩,⟨(R Z1918 u102 102),(R (R Z5301 u20 20) u84 84),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2801 u86 86),(R Z6395 u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3591,Z7097,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R Z7250 u104 104),(R u65 Z64 65)⟩,⟨(R Z1071 u86 86),Z4879,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2189,(R Z5735 u106 106),Z2189,Z2189⟩,⟨(R u127 Z3057 127),Z6707,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4116,(R (R Z7494 u88 88) u104 104),(R u15 Z320 15)⟩,⟨(R u26 Z1308 26),Z5045,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u106 106),Z5968,(R (R (R Z2399 u78 78) u102 102) u106 106),(R (R (R Z2399 u78 78) u102 102) u106 106)⟩,⟨(R u94 Z3223 94),Z6895,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4344 u106 106),Z7683,(R u79 Z539 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5206 u20 20) u84 84) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),Z6166,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3399,Z7015,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z741 15),Z4688,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1936 38),(R Z5348 u86 86),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u127 Z2850 127),Z6535,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3642,Z7128,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,Z7279,(R u65 Z116 65)⟩,⟨Z1129,Z4903,Z1129,Z1129⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z5818 u106 106),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3106,Z6738,Z3106,Z3106⟩⟩,⟨⟨Z369,(R Z4186 u78 78),(R Z7530 u88 88),Z369⟩,⟨Z1388,(R (R (R Z5071 u20 20) u78 78) u84 84),Z1388,Z1388⟩,⟨(R Z2479 u44 44),Z6023,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3251 127),Z6915,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4470,Z7755,(R Z588 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5244 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6219,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3464,(R Z7039 u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z759 15),(R Z4733 u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2001,(R (R Z5400 u86 86) u106 106),Z2001,Z2001⟩,⟨Z2896,Z6571,Z2896,Z2896⟩,⟨Z3686,(R Z7156 u104 104),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,Z7201,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4773 u20 20) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2050,(R Z5481 u106 106),Z2050,Z2050⟩,⟨Z2961,Z6620,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z200 1),Z4020,(R Z7382 u104 104),(R u1 Z200 1)⟩,⟨Z1197,(R (R Z4934 u20 20) u84 84),Z1197,Z1197⟩,⟨Z2345,(R Z5850 u106 106),Z2345,Z2345⟩,⟨(R u127 Z3154 127),(R (R Z6799 u88 88) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4240 u20 20) u84 84),Z7603,(R u65 Z446 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5147 u78 78),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u113 Z2535 113),Z6096,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3273 63),(R Z6956 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4542,(R Z7820 u104 104),(R u15 Z619 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5289 u20 20) u84 84),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2744 113),Z6311,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3546,Z7080,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,Z7223,(R u1 Z36 1)⟩,⟨Z960,Z4802,Z960,Z960⟩,⟨Z2135,Z5647,Z2135,Z2135⟩,⟨(R (R Z3015 u90 90) u106 106),Z6667,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u38 Z267 38),Z4064,(R Z7446 u104 104),(R u38 Z267 38)⟩,⟨(R Z1283 u90 90),Z5008,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u38 Z2362 38),Z5887,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3211,Z6873,Z3211,Z3211⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4292 u86 86),Z7651,(R (R Z506 u78 78) u90 90)⟩,⟨(R u94 Z1530 94),(R Z5188 u78 78),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2570 113),Z6139,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3325,(R Z6994 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R Z695 u30 30),Z4648,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1923,(R (R Z5305 u20 20) u84 84),Z1923,Z1923⟩,⟨(R (R Z2805 u86 86) u102 102),Z6414,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3614,Z7104,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,Z7255,(R u65 Z68 65)⟩,⟨Z1077,(R Z4884 u106 106),Z1077,Z1077⟩,⟨(R u108 Z2217 108),Z5739,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3068,Z6714,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z335 79),(R Z4142 u78 78),(R Z7503 u88 88),(R u79 Z335 79)⟩,⟨Z1343,Z5054,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5990,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3234 63),Z6900,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4356,(R Z7734 u104 104),(R u79 Z550 79)⟩,⟨(R Z1629 u30 30),(R (R Z5211 u20 20) u84 84),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2621 113),Z6172,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3434,(R Z7020 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z745 79),Z4700,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1940 38),(R Z5365 u86 86),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2860,(R Z6543 u104 104),Z2860,Z2860⟩,⟨Z3649,Z7133,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3895,Z7291,(R u65 Z127 65)⟩,⟨Z1167,(R Z4910 u78 78),Z1167,Z1167⟩,⟨Z2300,Z5824,Z2300,Z2300⟩,⟨(R u108 Z3111 108),Z6744,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z378,(R (R Z4193 u20 20) u84 84),(R Z7542 u88 88),Z378⟩,⟨Z1393,(R (R (R Z5081 u78 78) u86 86) u106 106),Z1393,Z1393⟩,⟨(R u49 Z2509 49),Z6035,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),Z6931,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z593,(R Z4486 u106 106),Z7765,Z593⟩,⟨(R u100 Z1754 100),(R (R (R Z5251 u20 20) u84 84) u106 106),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2684,Z6226,Z2684,Z2684⟩,⟨Z3489,Z7044,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z763 15),Z4740,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2019,(R Z5405 u86 86),Z2019,Z2019⟩,⟨(R (R Z2909 u88 88) u104 104),Z6580,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3692,Z7168,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3746,(R Z7206 u88 88),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4779 u20 20) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2087,(R Z5492 u106 106),Z2087,Z2087⟩,⟨Z2977,(R Z6631 u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z226 65),Z4032,(R Z7401 u88 88),(R u65 Z226 65)⟩,⟨(R Z1204 u20 20),(R Z4941 u86 86),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u38 Z2350 38),Z5857,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3165 127),Z6816,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4248 u20 20) u84 84),Z7622,(R u65 Z452 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5173 u78 78) u106 106),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u113 Z2540 113),Z6104,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3293 127),Z6968,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4552,(R Z7828 u104 104),(R u15 Z633 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R (R Z5293 u20 20) u84 84) u106 106),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u38 Z2767 38),Z6343,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3564,(R Z7085 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,Z7229,(R u1 Z40 1)⟩,⟨(R Z966 u84 84),Z4835,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2144,Z5705,Z2144,Z2144⟩,⟨(R u63 Z3024 63),Z6695,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),(R Z4096 u106 106),Z7466,(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨(R u26 Z1291 26),Z5030,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u38 Z2366 38),Z5915,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3215,Z6882,Z3215,Z3215⟩⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),(R Z4300 u86 86),Z7665,(R (R (R Z510 u78 78) u90 90) u106 106)⟩,⟨(R u94 (R (R (R Z1551 u78 78) u86 86) u90 90) 94),(R (R (R Z5196 u20 20) u84 84) u86 86),(R u94 (R (R (R Z1551 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1551 u78 78) u86 86) u90 90) 94)⟩,⟨(R u113 Z2574 113),Z6147,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3351,Z6999,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z727 15),(R Z4660 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1928 38),(R (R Z5310 u20 20) u84 84),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u63 Z2826 63),Z6438,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3618,Z7109,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z87,Z3873,(R Z7265 u104 104),Z87⟩,⟨Z1083,(R Z4888 u106 106),Z1083,Z1083⟩,⟨Z2241,Z5744,Z2241,Z2241⟩,⟨(R Z3092 u44 44),(R Z6724 u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4158 u78 78),(R Z7509 u88 88),(R u79 Z344 79)⟩,⟨Z1370,(R (R (R Z5061 u20 20) u78 78) u84 84),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5996,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3239 63),Z6904,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4440,Z7744,(R u79 Z557 79)⟩,⟨(R u94 Z1645 94),(R (R Z5218 u20 20) u84 84),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2633 113),Z6194,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3452,Z7031,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z749 79),Z4710,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1944 38),(R Z5370 u86 86),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2872,Z6556,Z2872,Z2872⟩,⟨Z3665,Z7143,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,(R Z3978 u78 78),(R (R Z7313 u88 88) u104 104),Z141⟩,⟨(R Z1176 u88 88),(R Z4919 u78 78),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2318,Z5833,Z2318,Z2318⟩,⟨Z3115,Z6749,Z3115,Z3115⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4202 u20 20) u84 84),(R (R Z7549 u88 88) u104 104),(R Z401 u104 104)⟩,⟨(R u26 Z1398 26),(R (R Z5086 u78 78) u86 86),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2517 49),Z6067,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3260 127),Z6936,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4500,(R Z7778 u104 104),(R u108 Z601 108)⟩,⟨(R Z1787 u36 36),(R (R Z5260 u20 20) u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2695 u84 84),Z6242,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3498,Z7049,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z767 15),Z4748,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2027 u104 104),(R Z5414 u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2920 49),Z6592,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3699,Z7172,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3760,(R Z7211 u88 88),(R u65 Z27 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z4783 u20 20) u84 84),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z2108,Z5508,Z2108,Z2108⟩,⟨(R u26 Z2981 26),(R Z6643 u104 104),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u65 Z237 65),Z4040,(R Z7407 u88 88),(R u65 Z237 65)⟩,⟨Z1235,(R Z4948 u86 86),Z1235,Z1235⟩,⟨Z2354,Z5862,Z2354,Z2354⟩,⟨Z3198,Z6847,Z3198,Z3198⟩⟩,⟨⟨(R u26 Z465 26),(R Z4266 u86 86),Z7632,(R u26 Z465 26)⟩,⟨(R Z1471 u30 30),(R (R Z5177 u78 78) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2544 49),(R Z6116 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3297 127),Z6974,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4632,(R Z7832 u104 104),(R u79 Z658 79)⟩,⟨Z1886,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1886,Z1886⟩,⟨(R u38 Z2773 38),(R Z6387 u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3575,(R Z7091 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,Z7235,(R u1 Z44 1)⟩,⟨Z1025,Z4853,Z1025,Z1025⟩,⟨Z2154,Z5729,Z2154,Z2154⟩,⟨(R u127 Z3049 127),Z6702,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4106,Z7486,(R u15 Z308 15)⟩,⟨(R u26 Z1298 26),(R Z5037 u106 106),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2377,Z5958,Z2377,Z2377⟩,⟨(R u94 Z3219 94),(R Z6887 u88 88),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4310 u86 86),(R Z7671 u104 104),(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5202 u20 20) u84 84) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2593,Z6159,Z2593,Z2593⟩,⟨Z3392,(R Z7009 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z732 15),Z4676,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1932 38),(R Z5324 u86 86),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2841 127),Z6446,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3633,Z7114,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R Z7274 u104 104),(R u1 Z91 1)⟩,⟨Z1092,Z4898,Z1092,Z1092⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5750,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R Z3097 u44 44),Z6731,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z356,(R Z4172 u78 78),(R (R Z7524 u88 88) u104 104),Z356⟩,⟨Z1377,(R (R (R Z5067 u20 20) u78 78) u84 84),Z1377,Z1377⟩,⟨(R Z2475 u44 44),Z6014,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3247 63),Z6909,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z576,Z4456,(R Z7750 u104 104),Z576⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5236 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,Z6203,Z2647,Z2647⟩,⟨Z3458,Z7035,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z754 79),Z4718,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1950 38),(R Z5395 u86 86),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2880,Z6563,Z2880,Z2880⟩,⟨Z3675,Z7151,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z172,(R Z3986 u86 86),Z7331,Z172⟩,⟨Z1181,(R (R Z4924 u20 20) u84 84),Z1181,Z1181⟩,⟨Z2329,(R Z5839 u106 106),Z2329,Z2329⟩,⟨Z3124,(R Z6757 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4210 u20 20) u84 84),(R Z7562 u88 88),(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1406 26),(R Z5097 u78 78),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2527 113),(R Z6075 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3265 63),(R Z6946 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u108 Z606 108),Z4524,(R Z7800 u104 104),(R u108 Z606 108)⟩,⟨(R u100 Z1797 100),(R (R Z5264 u20 20) u84 84),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2719 49),Z6256,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3527,Z7055,Z3527,Z3527⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4761 u78 78) u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z2033 38),Z5452,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2943 113),Z6599,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3710,(R Z7181 u104 104),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3722,Z7192,(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4769 u20 20) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z2044 38),Z5460,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2955 113),Z6615,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u100 Z185 100),Z4006,(R Z7363 u104 104),(R u100 Z185 100)⟩,⟨Z1191,(R (R Z4931 u20 20) u84 84),Z1191,Z1191⟩,⟨Z2342,(R Z5847 u106 106),Z2342,Z2342⟩,⟨(R u127 Z3151 127),Z6791,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4232 u20 20) u84 84),(R Z7571 u104 104),(R u65 Z437 65)⟩,⟨Z1427,(R Z5142 u78 78),Z1427,Z1427⟩,⟨(R u113 Z2532 113),Z6091,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3270 63),(R (R Z6952 u88 88) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u108 Z611 108),Z4536,Z7813,(R u108 Z611 108)⟩,⟨(R u100 Z1847 100),(R (R Z5286 u20 20) u84 84),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2738 113),Z6290,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3536,Z7070,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3765,Z7217,(R u65 Z32 65)⟩,⟨Z935,(R Z4795 u86 86),Z935,Z935⟩,⟨(R Z2131 u106 106),Z5639,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3012 u106 106),Z6659,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z261,(R (R Z4056 u20 20) u84 84),Z7424,Z261⟩,⟨Z1277,Z4988,Z1277,Z1277⟩,⟨(R u38 Z2359 38),Z5872,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R Z3203 u30 30),(R Z6865 u104 104),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u26 Z476 26),(R (R Z4286 u86 86) u106 106),Z7648,(R u26 Z476 26)⟩,⟨(R u94 Z1482 94),(R Z5184 u78 78),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2551 49),Z6132,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3318,Z6981,Z3318,Z3318⟩⟩,⟨⟨(R Z692 u30 30),Z4642,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1919 u102 102),(R (R Z5302 u20 20) u84 84),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6402,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3595,Z7098,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,Z7251,(R u65 Z65 65)⟩,⟨(R Z1072 u86 86),Z4880,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2211 u44 44),(R Z5736 u106 106),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3061 127),Z6708,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4120,(R Z7499 u88 88),(R u79 Z328 79)⟩,⟨(R (R u26 Z1311 26) u30 30),Z5046,(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),Z5970,(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,⟨Z3224,Z6897,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z543 79),Z4348,Z7685,(R u79 Z543 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5207 u20 20) u84 84) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2598 49),Z6167,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3420,(R Z7016 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z742 79),Z4692,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1937 38),(R Z5350 u86 86),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z2852 127),Z6536,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3644,Z7129,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,Z7288,(R u65 Z117 65)⟩,⟨Z1130,(R (R (R Z4904 u20 20) u78 78) u84 84),Z1130,Z1130⟩,⟨(R u108 Z2287 108),(R Z5819 u106 106),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u108 Z3107 108),Z6740,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z372,(R Z4188 u78 78),(R (R Z7532 u88 88) u104 104),Z372⟩,⟨Z1389,(R (R (R Z5072 u20 20) u78 78) u84 84),Z1389,Z1389⟩,⟨(R u108 Z2492 108),Z6027,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3252 127),Z6916,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4472,Z7757,(R Z589 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5245 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6220,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3465,Z7040,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4734 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2002,(R (R Z5401 u86 86) u106 106),Z2002,Z2002⟩,⟨(R Z2906 u104 104),Z6572,(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3689,(R Z7157 u104 104),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,(R Z7202 u88 88),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4776 u20 20) u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2055 u36 36),Z5486,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2965,Z6623,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z213 1),(R Z4024 u106 106),Z7397,(R u1 Z213 1)⟩,⟨Z1198,(R (R Z4935 u20 20) u84 84),Z1198,Z1198⟩,⟨Z2347,(R Z5851 u106 106),Z2347,Z2347⟩,⟨(R u127 Z3162 127),(R Z6804 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4242 u20 20) u84 84),Z7604,(R u65 Z447 65)⟩,⟨(R Z1443 u90 90),(R Z5166 u78 78),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2536 113),Z6099,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3274 63),(R Z6957 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4544,(R Z7821 u104 104),(R u15 Z620 15)⟩,⟨(R u100 Z1854 100),(R (R Z5290 u20 20) u84 84),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2745 113),(R Z6323 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3547,Z7081,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3794,Z7224,(R u1 Z37 1)⟩,⟨Z961,Z4807,Z961,Z961⟩,⟨Z2141,Z5650,Z2141,Z2141⟩,⟨(R (R Z3016 u90 90) u106 106),Z6671,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4072,Z7451,(R (R Z294 u78 78) u86 86)⟩,⟨(R Z1285 u90 90),Z5010,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u38 Z2363 38),Z5890,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u94 Z3212 94),Z6879,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z4294 u86 86),Z7654,(R (R Z507 u78 78) u106 106)⟩,⟨(R u94 (R (R (R Z1547 u78 78) u86 86) u90 90) 94),(R Z5190 u78 78),(R u94 (R (R (R Z1547 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1547 u78 78) u86 86) u90 90) 94)⟩,⟨(R u113 Z2571 113),Z6140,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3328,Z6995,Z3328,Z3328⟩⟩,⟨⟨(R Z696 u30 30),(R Z4652 u106 106),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u38 Z1925 38),(R (R Z5307 u20 20) u84 84),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2806,Z6416,Z2806,Z2806⟩,⟨Z3615,Z7105,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,Z7256,(R u65 Z69 65)⟩,⟨Z1079,(R Z4885 u106 106),Z1079,Z1079⟩,⟨(R u108 Z2218 108),Z5740,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3071,Z6716,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z340 79),(R Z4144 u78 78),(R Z7504 u88 88),(R u79 Z340 79)⟩,⟨Z1364,(R (R (R (R Z5057 u20 20) u78 78) u84 84) u86 86),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5991,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3235 63),Z6901,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4360,Z7740,(R u79 Z551 79)⟩,⟨(R Z1630 u30 30),(R (R Z5214 u20 20) u84 84),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2622 113),(R Z6179 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3437,(R Z7021 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z746 79),Z4704,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1941 38),(R (R Z5366 u86 86) u106 106),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2866,(R Z6544 u104 104),Z2866,Z2866⟩,⟨Z3651,Z7135,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3911 u86 86),Z7292,(R u65 Z128 65)⟩,⟨Z1168,(R Z4915 u78 78),Z1168,Z1168⟩,⟨Z2313,Z5826,Z2313,Z2313⟩,⟨Z3112,Z6745,Z3112,Z3112⟩⟩,⟨⟨Z380,(R (R Z4194 u20 20) u84 84),(R Z7544 u88 88),Z380⟩,⟨Z1394,(R (R Z5082 u78 78) u86 86),Z1394,Z1394⟩,⟨(R u49 Z2511 49),Z6040,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),(R Z6932 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4488 u106 106),Z7766,(R u108 Z595 108)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5254 u20 20) u84 84),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u100 Z2685 100),Z6227,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3491,Z7045,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z764 15),Z4743,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2022,(R Z5408 u86 86),Z2022,Z2022⟩,⟨(R (R Z2910 u88 88) u104 104),Z6587,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,⟨Z3694,Z7169,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R Z7207 u88 88),(R u65 Z24 65)⟩,⟨Z864,(R (R Z4780 u20 20) u84 84),Z864,Z864⟩,⟨Z2104,Z5496,Z2104,Z2104⟩,⟨(R u26 Z2978 26),(R Z6639 u104 104),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z227 65),Z4034,(R Z7402 u88 88),(R u65 Z227 65)⟩,⟨(R Z1205 u20 20),(R Z4944 u86 86),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2351,Z5858,Z2351,Z2351⟩,⟨(R u127 Z3166 127),Z6817,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z455,(R (R Z4252 u20 20) u84 84),Z7629,Z455⟩,⟨Z1447,(R (R Z5174 u78 78) u106 106),Z1447,Z1447⟩,⟨Z2541,Z6106,Z2541,Z2541⟩,⟨(R u127 Z3294 127),Z6969,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4622 u106 106),(R Z7829 u104 104),(R u15 Z634 15)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R (R Z5294 u20 20) u84 84) u106 106),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2768,(R Z6354 u88 88),Z2768,Z2768⟩,⟨Z3566,(R Z7087 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,Z7230,(R u1 Z41 1)⟩,⟨(R Z967 u84 84),Z4836,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2145,(R Z5725 u106 106),Z2145,Z2145⟩,⟨(R u63 Z3025 63),Z6696,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z4098,(R Z7470 u104 104),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R u26 Z1292 26),Z5032,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2367,Z5918,Z2367,Z2367⟩,⟨(R u94 Z3216 94),Z6883,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R (R (R Z511 u78 78) u90 90) u106 106),(R Z4302 u86 86),(R Z7667 u104 104),(R (R (R Z511 u78 78) u90 90) u106 106)⟩,⟨(R u94 (R (R (R Z1552 u78 78) u86 86) u90 90) 94),(R (R (R Z5197 u20 20) u84 84) u86 86),(R u94 (R (R (R Z1552 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1552 u78 78) u86 86) u90 90) 94)⟩,⟨(R u113 Z2575 113),Z6148,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3352,Z7000,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z728 15),(R Z4664 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1929 38),(R (R Z5311 u20 20) u84 84),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2834 127),Z6440,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3619,Z7110,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,Z3874,Z7268,Z88⟩,⟨Z1086,Z4890,Z1086,Z1086⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5747,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R Z3094 u44 44),Z6727,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4160 u78 78),(R Z7510 u88 88),(R u79 Z346 79)⟩,⟨Z1371,(R (R (R Z5062 u20 20) u78 78) u84 84),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5998,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3240 63),Z6905,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z562,(R Z4444 u106 106),Z7746,Z562⟩,⟨(R Z1657 u88 88),(R (R Z5219 u20 20) u84 84),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2634 113),Z6195,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3454,Z7032,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z750 79),Z4712,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1946 38),(R (R Z5390 u86 86) u106 106),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2875,Z6558,Z2875,Z2875⟩,⟨Z3666,Z7144,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z3980 u78 78),(R Z7318 u88 88),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1177 u88 88),(R Z4920 u78 78),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2319,Z5834,Z2319,Z2319⟩,⟨(R u108 Z3116 108),(R Z6750 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4204 u20 20) u84 84),(R (R Z7550 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1400,(R Z5091 u78 78),Z1400,Z1400⟩,⟨(R u49 Z2524 49),Z6068,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3261 127),(R Z6939 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z602,Z4508,(R Z7781 u104 104),Z602⟩,⟨(R Z1788 u36 36),(R (R (R Z5261 u20 20) u84 84) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2700,Z6244,Z2700,Z2700⟩,⟨Z3501,Z7050,Z3501,Z3501⟩⟩,⟨⟨(R u15 Z768 15),Z4749,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2028 u104 104),(R Z5415 u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2921 49),Z6595,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3701,(R Z7174 u88 88),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3761,(R Z7212 u88 88),(R u65 Z28 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z4784 u86 86),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z2109,Z5606,Z2109,Z2109⟩,⟨(R u26 Z2983 26),(R Z6644 u104 104),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u65 Z238 65),Z4044,(R Z7408 u88 88),(R u65 Z238 65)⟩,⟨(R u26 Z1236 26),(R Z4949 u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2355,Z5864,Z2355,Z2355⟩,⟨(R Z3199 u30 30),Z6855,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4270 u86 86),Z7643,(R u26 Z471 26)⟩,⟨(R u94 Z1478 94),(R Z5178 u78 78),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2545 49),Z6118,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3298 127),(R Z6975 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4634,Z7838,(R u79 Z659 79)⟩,⟨Z1897,(R (R Z5298 u20 20) u84 84),Z1897,Z1897⟩,⟨Z2781,(R Z6388 u88 88),Z2781,Z2781⟩,⟨Z3578,(R Z7093 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3831,Z7236,(R u1 Z45 1)⟩,⟨Z1038,Z4856,Z1038,Z1038⟩,⟨Z2155,(R Z5732 u106 106),Z2155,Z2155⟩,⟨(R u127 Z3050 127),Z6703,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4108,Z7488,(R u15 Z309 15)⟩,⟨(R u26 Z1302 26),(R Z5038 u106 106),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R (R Z2395 u102 102) u106 106),Z5959,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3220,Z6888,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z518 15),Z4320,(R Z7672 u104 104),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5203 u20 20) u84 84) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,Z6160,Z2594,Z2594⟩,⟨Z3393,Z7010,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z734 15),Z4678,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z1933 38),(R Z5325 u86 86),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2846 127),Z6460,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3637,Z7115,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R Z7275 u104 104),(R u1 Z92 1)⟩,⟨Z1095,Z4899,Z1095,Z1095⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5751,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u108 Z3100 108),(R Z6734 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z359,(R Z4174 u78 78),(R Z7525 u88 88),Z359⟩,⟨Z1381,(R (R (R Z5068 u20 20) u78 78) u84 84),Z1381,Z1381⟩,⟨(R Z2476 u44 44),Z6016,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3248 127),(R Z6910 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z579,Z4460,(R Z7751 u104 104),Z579⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5240 u20 20) u84 84) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2668 u36 36),(R Z6206 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3460,Z7036,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z755 79),Z4720,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1977,(R (R Z5397 u86 86) u106 106),Z1977,Z1977⟩,⟨Z2883,Z6564,Z2883,Z2883⟩,⟨Z3680,(R Z7152 u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z3988 u86 86),Z7333,(R u100 Z174 100)⟩,⟨Z1184,(R (R Z4925 u20 20) u84 84),Z1184,Z1184⟩,⟨Z2330,(R Z5840 u106 106),Z2330,Z2330⟩,⟨(R u63 Z3127 63),Z6760,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z406,(R (R Z4212 u20 20) u84 84),(R Z7563 u88 88),Z406⟩,⟨(R u26 Z1407 26),(R Z5098 u78 78),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2528 113),(R Z6076 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3266 63),(R Z6947 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4528 u106 106),(R Z7801 u104 104),(R u108 Z607 108)⟩,⟨(R u100 Z1798 100),(R (R Z5265 u20 20) u84 84),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2727 113),Z6260,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3528,Z7066,Z3528,Z3528⟩⟩,⟨⟨(R u79 Z792 79),(R Z4762 u78 78),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z2034 38),Z5456,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2946 113),Z6600,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3715,Z7186,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3724,(R Z7195 u104 104),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4771 u20 20) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z2045 38),Z5461,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2956 113),Z6616,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z188 u84 84),Z4008,(R Z7370 u104 104),(R Z188 u84 84)⟩,⟨Z1192,(R (R Z4932 u20 20) u84 84),Z1192,Z1192⟩,⟨Z2343,(R Z5848 u106 106),Z2343,Z2343⟩,⟨(R u127 Z3152 127),(R Z6793 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4236 u20 20) u84 84),Z7589,(R u65 Z440 65)⟩,⟨Z1439,(R Z5144 u78 78),Z1439,Z1439⟩,⟨(R u113 Z2533 113),Z6092,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3271 63),(R Z6953 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z612,Z4538,Z7814,Z612⟩,⟨(R u100 Z1848 100),(R (R Z5287 u20 20) u84 84),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2739 113),Z6292,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3538,Z7074,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3767,Z7218,(R u65 Z34 65)⟩,⟨(R Z940 u20 20),(R Z4796 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2133 u106 106),Z5640,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3013 u90 90),Z6663,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4058 u86 86),Z7432,(R u38 Z262 38)⟩,⟨Z1280,Z4989,Z1280,Z1280⟩,⟨Z2360,Z5879,Z2360,Z2360⟩,⟨Z3208,(R Z6867 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4288 u86 86) u106 106),Z7649,(R u26 Z478 26)⟩,⟨Z1490,(R Z5186 u78 78),Z1490,Z1490⟩,⟨(R u113 Z2568 113),Z6135,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3320,Z6992,Z3320,Z3320⟩⟩,⟨⟨Z693,Z4644,Z693,Z693⟩,⟨(R Z1920 u102 102),(R (R Z5303 u20 20) u84 84),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6410,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3596,(R Z7100 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,Z7253,(R u65 Z66 65)⟩,⟨(R Z1074 u86 86),Z4881,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2212 u44 44),(R Z5737 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3062 127),Z6711,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4124 u20 20) u78 78) u84 84),(R Z7500 u88 88),(R u79 Z331 79)⟩,⟨(R (R u26 Z1314 26) u30 30),Z5047,(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨Z2401,Z5978,Z2401,Z2401⟩,⟨(R u63 Z3232 63),Z6898,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4352,Z7687,(R u79 Z544 79)⟩,⟨Z1606,(R (R Z5209 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u49 Z2608 49),Z6168,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3432,(R Z7018 u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z743 79),Z4694,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1938 38),(R Z5351 u86 86),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2855,Z6539,Z2855,Z2855⟩,⟨Z3645,(R Z7130 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,Z7289,(R u65 Z118 65)⟩,⟨Z1153,(R (R Z4905 u78 78) u86 86),Z1153,Z1153⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z5820 u106 106),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u108 Z3109 108),(R Z6741 u104 104),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z375,(R (R (R Z4190 u20 20) u84 84) u86 86),(R Z7537 u88 88),Z375⟩,⟨Z1390,(R (R Z5077 u78 78) u86 86),Z1390,Z1390⟩,⟨(R u108 Z2493 108),Z6031,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3253 127),Z6922,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4482,Z7758,(R Z590 u44 44)⟩,⟨Z1712,(R (R Z5246 u20 20) u84 84),Z1712,Z1712⟩,⟨Z2678,Z6222,Z2678,Z2678⟩,⟨Z3467,Z7041,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z761 15),(R Z4735 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2015,(R (R Z5402 u86 86) u106 106),Z2015,Z2015⟩,⟨(R Z2907 u88 88),(R Z6575 u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3690,Z7159,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R Z7203 u88 88),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4777 u20 20) u84 84) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2083,(R Z5489 u106 106),Z2083,Z2083⟩,⟨Z2968,Z6624,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z221 65),Z4028,(R Z7398 u88 88),(R u65 Z221 65)⟩,⟨Z1202,(R (R Z4936 u20 20) u84 84),Z1202,Z1202⟩,⟨Z2348,Z5853,Z2348,Z2348⟩,⟨(R u127 Z3163 127),(R Z6805 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4243 u20 20) u84 84),Z7611,(R u65 Z449 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5168 u78 78),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u113 Z2537 113),Z6102,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3291 127),(R Z6958 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4548,(R Z7822 u104 104),(R u15 Z621 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5291 u20 20) u84 84),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2753,Z6335,Z2753,Z2753⟩,⟨Z3550,(R Z7082 u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,Z7226,(R u1 Z38 1)⟩,⟨(R Z964 u84 84),Z4810,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2142,Z5660,Z2142,Z2142⟩,⟨(R (R Z3017 u90 90) u106 106),Z6691,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4080,Z7459,(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1286 u90 90),Z5011,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2364,Z5903,Z2364,Z2364⟩,⟨(R u94 Z3213 94),Z6880,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R (R (R Z508 u78 78) u90 90) u106 106),(R Z4296 u86 86),Z7659,(R (R (R Z508 u78 78) u90 90) u106 106)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R (R (R Z5193 u20 20) u84 84) u86 86),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u113 Z2572 113),(R Z6143 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3335,Z6997,Z3335,Z3335⟩⟩,⟨⟨(R Z697 u30 30),(R Z4656 u106 106),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u38 Z1926 38),(R (R Z5308 u20 20) u84 84),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u63 Z2814 63),Z6419,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3616,Z7106,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R Z7258 u104 104),(R u65 Z70 65)⟩,⟨Z1080,(R Z4886 u106 106),Z1080,Z1080⟩,⟨(R u108 Z2219 108),Z5742,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3082,(R Z6717 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z341 79),(R Z4146 u78 78),(R (R Z7505 u88 88) u104 104),(R u79 Z341 79)⟩,⟨Z1366,(R (R (R Z5058 u20 20) u78 78) u84 84),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5994,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3237 63),Z6902,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4364,(R Z7741 u104 104),(R u79 Z555 79)⟩,⟨Z1631,(R (R (R Z5215 u20 20) u84 84) u106 106),Z1631,Z1631⟩,⟨(R u113 Z2624 113),Z6182,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3439,Z7023,Z3439,Z3439⟩⟩,⟨⟨(R u79 Z747 79),Z4706,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1942 38),(R Z5368 u86 86),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2870,Z6547,Z2870,Z2870⟩,⟨Z3661,Z7136,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3959,(R Z7293 u88 88),(R u65 Z129 65)⟩,⟨Z1171,(R Z4917 u78 78),Z1171,Z1171⟩,⟨Z2314,Z5827,Z2314,Z2314⟩,⟨(R u108 Z3113 108),Z6746,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z390,(R (R Z4195 u20 20) u84 84),(R (R Z7546 u88 88) u104 104),Z390⟩,⟨(R u26 Z1395 26),(R (R Z5084 u78 78) u86 86),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2515 49),Z6051,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3258 127),Z6933,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z599,Z4494,Z7767,Z599⟩,⟨Z1765,(R (R Z5255 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u100 Z2687 100),Z6230,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3495,(R Z7046 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z765 15),(R Z4744 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2024 u104 104),(R Z5412 u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2911 u88 88) u104 104),Z6588,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,⟨Z3696,Z7170,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R (R Z7208 u88 88) u104 104),(R u65 Z25 65)⟩,⟨(R u26 Z881 26),(R (R Z4781 u20 20) u84 84),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z2105,Z5501,Z2105,Z2105⟩,⟨Z2979,(R Z6640 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z232 65),Z4036,(R Z7403 u88 88),(R u65 Z232 65)⟩,⟨(R Z1207 u20 20),(R (R Z4945 u86 86) u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2352,Z5859,Z2352,Z2352⟩,⟨Z3177,(R Z6822 u104 104),Z3177,Z3177⟩⟩,⟨⟨Z459,(R Z4254 u86 86),Z7630,Z459⟩,⟨(R Z1468 u30 30),(R (R Z5175 u78 78) u106 106),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2542 49),Z6108,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3295 127),Z6970,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4624 u106 106),(R Z7830 u104 104),(R u79 Z656 79)⟩,⟨Z1871,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1871,Z1871⟩,⟨(R u38 Z2769 38),(R Z6363 u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3569,(R (R Z7088 u88 88) u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3827,(R Z7231 u104 104),(R u1 Z42 1)⟩,⟨Z969,Z4851,Z969,Z969⟩,⟨Z2146,Z5726,Z2146,Z2146⟩,⟨(R u63 Z3037 63),Z6699,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),Z4100,(R Z7472 u104 104),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨(R u26 Z1296 26),Z5033,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u38 Z2368 38),Z5939,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3217,Z6884,Z3217,Z3217⟩⟩,⟨⟨Z512,(R Z4306 u86 86),(R Z7669 u104 104),Z512⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5200 u20 20) u84 84) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2576 113),Z6155,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3357,Z7005,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z730 15),(R Z4668 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1930 38),(R (R Z5312 u20 20) u84 84),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2837 127),Z6442,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3620,(R Z7111 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,Z7270,(R u1 Z89 1)⟩,⟨Z1088,Z4891,Z1088,Z1088⟩,⟨(R u108 Z2274 108),Z5748,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3095 u44 44),Z6729,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z349,(R (R Z4164 u78 78) u106 106),(R Z7511 u88 88),Z349⟩,⟨Z1375,(R (R (R Z5065 u20 20) u78 78) u84 84),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6003 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3241 63),Z6907,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z565,Z4452,Z7747,Z565⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5220 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),Z6199,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3455,Z7033,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z751 79),Z4714,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1948 38),(R Z5393 u86 86),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2877,Z6559,Z2877,Z2877⟩,⟨Z3671,Z7146,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z3982 u20 20) u84 84),(R Z7319 u88 88),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1179 u88 88),(R (R (R Z4921 u20 20) u84 84) u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2326,Z5835,Z2326,Z2326⟩,⟨(R u108 Z3117 108),Z6751,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4206 u20 20) u84 84),(R (R Z7551 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1401,(R Z5094 u78 78),Z1401,Z1401⟩,⟨(R u113 Z2525 113),Z6071,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3263 127),Z6944,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4512,(R Z7797 u104 104),(R u108 Z604 108)⟩,⟨(R Z1789 u36 36),(R (R Z5262 u20 20) u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2706 49),Z6246,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3505,Z7051,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z789 79),(R (R (R Z4751 u20 20) u78 78) u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2029,(R Z5417 u86 86),Z2029,Z2029⟩,⟨(R u49 Z2932 49),Z6596,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3703,Z7175,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3762,(R Z7213 u88 88),(R u65 Z29 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4788 u86 86),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2121,Z5628,Z2121,Z2121⟩,⟨(R u26 Z2984 26),(R Z6647 u104 104),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z239 65),Z4046,(R Z7409 u88 88),(R u65 Z239 65)⟩,⟨Z1261,(R Z4950 u86 86),Z1261,Z1261⟩,⟨(R u38 Z2356 38),Z5866,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3200 u30 30),Z6857,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z472,(R Z4272 u86 86),Z7644,Z472⟩,⟨(R u94 Z1479 94),(R Z5179 u78 78),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2547 49),Z6120,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3299 127),Z6978,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4636,Z7839,(R u79 Z660 79)⟩,⟨Z1911,(R (R Z5299 u20 20) u84 84),Z1911,Z1911⟩,⟨Z2790,(R Z6391 u88 88),Z2790,Z2790⟩,⟨Z3579,(R Z7094 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3832,Z7237,(R u65 Z62 65)⟩,⟨Z1063,Z4857,Z1063,Z1063⟩,⟨Z2156,(R Z5733 u106 106),Z2156,Z2156⟩,⟨(R u127 Z3051 127),Z6704,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4110,(R Z7489 u88 88),(R u15 Z315 15)⟩,⟨(R u26 Z1303 26),Z5042,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R (R (R Z2396 u78 78) u102 102) u106 106),Z5960,(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106)⟩,⟨(R u94 Z3221 94),Z6889,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z519 15),Z4328,Z7674,(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5204 u20 20) u84 84) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2595 49),Z6163,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3395,Z7012,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z735 15),Z4680,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1934 38),(R Z5340 u86 86),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2847 127),(R Z6467 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3639,Z7116,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R Z7276 u104 104),(R u1 Z104 1)⟩,⟨(R Z1100 u30 30),Z4901,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u108 Z2278 108),Z5752,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3101,Z6735,Z3101,Z3101⟩⟩,⟨⟨Z365,(R Z4176 u78 78),(R Z7527 u88 88),Z365⟩,⟨Z1382,(R (R (R Z5069 u20 20) u78 78) u84 84),Z1382,Z1382⟩,⟨(R Z2477 u44 44),Z6019,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3249 127),Z6913,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z586,Z4464,(R Z7752 u104 104),Z586⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5241 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2669 u20 20),(R Z6207 u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3462,Z7037,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z757 79),Z4724,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1978,(R (R Z5398 u86 86) u106 106),Z1978,Z1978⟩,⟨Z2884,Z6566,Z2884,Z2884⟩,⟨Z3682,(R Z7154 u104 104),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z178,Z3992,(R Z7336 u104 104),Z178⟩,⟨Z1185,(R (R Z4926 u20 20) u84 84),Z1185,Z1185⟩,⟨Z2331,(R Z5841 u106 106),Z2331,Z2331⟩,⟨(R u63 Z3128 63),Z6762,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4224 u20 20) u84 84),(R Z7564 u88 88),(R u1 Z415 1)⟩,⟨(R u26 Z1410 26),(R Z5100 u78 78),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2529 113),Z6079,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3267 63),(R Z6949 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z608,Z4530,(R Z7802 u104 104),Z608⟩,⟨Z1808,(R (R Z5266 u20 20) u84 84),Z1808,Z1808⟩,⟨(R u113 Z2731 113),Z6264,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3530,Z7067,Z3530,Z3530⟩⟩,⟨⟨(R u79 Z793 79),(R Z4764 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2038,(R Z5457 u106 106),Z2038,Z2038⟩,⟨(R u113 Z2947 113),(R Z6603 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3716,(R Z7188 u88 88),Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35505 ok35505)
