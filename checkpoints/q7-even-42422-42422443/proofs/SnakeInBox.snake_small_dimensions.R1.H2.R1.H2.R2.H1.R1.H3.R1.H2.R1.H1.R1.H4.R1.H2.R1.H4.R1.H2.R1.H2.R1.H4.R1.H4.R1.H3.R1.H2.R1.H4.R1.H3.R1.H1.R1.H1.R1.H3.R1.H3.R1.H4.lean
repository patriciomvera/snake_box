import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s26275 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359103) (lf 57349) (lf 57349)) (node (lf 1400973) (lf 9150548930943806783542) (lf 1400973) (lf 1400973)) (node (lf 103367511432038939215052822) (lf 8560027917512914272268) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528306077785) (lf 120959433146436) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13490069641) (lf 963877535526600768) (lf 13490069641) (lf 13490069641)) (node (lf 16711622839) (lf 9150593972437638709312) (lf 16711622839) (lf 16711622839)) (node (lf 1843297) (lf 990883183660941332) (lf 1843297) (lf 1843297)) (lf 2056431)) (node (node (lf 12013723795) (lf 9150422809263519252496) (lf 12013723795) (lf 12013723795)) (node (lf 98531217821735768226848834) (lf 9127583752) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9076870068535266164902) (lf 9002893903664964468772) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227941)) (node (node (lf 794657) (lf 1008918473160097832) (lf 794657) (lf 794657)) (node (lf 51132458688581) (lf 1564780) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974385) (lf 828755795830571050) (lf 1974385) (lf 1974385)) (lf 3359063))) (node (node (node (lf 1204363) (lf 105557411561507) (lf 1204363) (lf 1204363)) (node (lf 1581231) (lf 7527172404258653405242) (lf 1581231) (lf 1581231)) (node (lf 51133398278219) (lf 97865930522636) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812360888) (lf 909835983628353606) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1155085) (lf 1117002671837872200) (lf 1155085) (lf 1155085)) (node (lf 855786745484361882) (lf 8265123239698251857992) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 942115) (lf 13288128532) (lf 942115) (lf 942115)) (lf 8657969217)) (node (node (lf 12282159239) (lf 9150503874056812068880) (lf 12282159239) (lf 12282159239)) (node (lf 1646665) (lf 882810541331480612) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 945846088949710884) (lf 136904835915977) (lf 136904835915977)) (lf 3506479)) (node (node (lf 1400995) (lf 1117015860944044072) (lf 1400995) (lf 1400995)) (node (lf 112713499443340) (lf 747672307484491784) (lf 112713499443340) (lf 112713499443340)) (node (lf 16443662547) (lf 1044928579018358826) (lf 16443662547) (lf 16443662547)) (lf 3293533))) (node (node (node (lf 9463472261) (lf 918841538044854318) (lf 9463472261) (lf 9463472261)) (node (lf 102816619585683) (lf 9298239979323086733370) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029609626) (lf 108861046964236) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315707) (lf 127556905664586) (lf 16846315707) (lf 16846315707))) (node (node (lf 3154255887) (lf 1135024766928781398) (lf 3154255887) (lf 3154255887)) (node (lf 1564847) (lf 8265123241897275113548) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 127550597431316) (lf 1876069) (lf 1876069)) (lf 3219847)) (node (node (lf 14698111123) (lf 1116988373152940072) (lf 14698111123) (lf 14698111123)) (node (lf 128106595147913) (lf 990896933328093234) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 9002776811174164250662) (lf 16040943787) (lf 16040943787)) (lf 3178821)) (node (node (lf 127005338427527) (lf 9150485876150976970798) (lf 127005338427527) (lf 127005338427527)) (node (lf 63228026216531) (lf 101164197019656) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712114419) (lf 120958225186866) (lf 16712114419) (lf 16712114419)) (lf 3211625))) (node (node (node (lf 13355835527) (lf 963872585778118714) (lf 13355835527) (lf 13355835527)) (node (lf 101717107957911) (lf 9298077853035035983936) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853197) (lf 1044912086343942156) (lf 14832853197) (lf 14832853197)) (node (lf 1153060609606975708) (lf 16375513176) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1224988445433233416) (lf 1116971880478474256) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1613893) (lf 9150593984532266614870) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 7453286336677250744356) (lf 15369543845) (lf 15369543845)) (lf 3522833)) (node (node (lf 1319063) (lf 918839882200645672) (lf 1319063) (lf 1319063)) (node (lf 120410416455883) (lf 1044943978019749958) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211051) (lf 108862791794726) (lf 7584211051) (lf 7584211051)) (lf 3244363)) (node (node (lf 10920940888539839889416) (lf 7896071254737473241142) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 16443482323) (lf 74774039166984) (lf 16443482323) (lf 16443482323)) (node (lf 8121147479) (lf 120958627840056) (lf 8121147479) (lf 8121147479)) (lf 3539313)))) (node (node (node (node (lf 155659) (lf 105564055560256) (lf 155659) (lf 155659)) (node (lf 1433647) (lf 9298167919530025418806) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951382) (lf 91268860657676) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955258445950943320) (lf 945863679793578052) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5033271307) (lf 1008913531800387648) (lf 5033271307) (lf 5033271307)) (node (lf 1581241) (lf 9298276011418640646208) (lf 1581241) (lf 1581241)) (node (lf 12987084341976450662432) (lf 945849385739436052) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 2023615)) (node (node (lf 14161436819) (lf 7600923328666862616592) (lf 14161436819) (lf 14161436819)) (node (lf 98531217821735768159698950) (lf 12818939916) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642341) (lf 891802893421166628) (lf 66528037642341) (lf 66528037642341)) (lf 3227943)) (node (node (lf 1319057) (lf 963883575726948392) (lf 1319057) (lf 1319057)) (node (lf 59928551710733) (lf 16375513183) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657395039200706664) (lf 882798992701292586) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3277145))) (node (node (node (lf 7158066364012550996100) (lf 109955994943523) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1974465) (lf 9298059835337991585850) (lf 1974465) (lf 1974465)) (node (lf 121510733439179) (lf 101164465455116) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410180968632) (lf 120959567364166) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5167521805) (lf 927853686511222860) (lf 5167521805) (lf 5167521805)) (node (lf 9224227823600260169882) (lf 8855446071655795523656) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990885) (lf 945866977925742612) (lf 1990885) (lf 1990885)) (lf 17249050849)) (node (node (lf 12416458889) (lf 8855446040869469945872) (lf 12416458889) (lf 12416458889)) (node (lf 57730333745223) (lf 990896932388569124) (lf 57730333745223) (lf 57730333745223)) (node (lf 136905372803273) (lf 90167201955876) (lf 136905372803273) (lf 136905372803273)) (lf 3309875)) (node (node (lf 1315106069458231330) (lf 1135043453861691432) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1695823) (lf 7305649318299359805448) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 101167015591986) (lf 16846315731) (lf 16846315731)) (lf 3440993))) (node (node (node (lf 13221798021) (lf 837769597188259894) (lf 13221798021) (lf 13221798021)) (node (lf 16443138213) (lf 7896107289032050409536) (lf 16443138213) (lf 16443138213)) (node (lf 68725987057755) (lf 891789699281633292) (lf 68725987057755) (lf 68725987057755)) (node (lf 9298289549712696230074) (lf 9002956974950468698186) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731956871) (lf 1135030262339436640) (lf 9731956871) (lf 9731956871)) (node (lf 17248559289) (lf 9298167931624653324364) (lf 17248559289) (lf 17248559289)) (node (lf 7047258149) (lf 7453232293481722200100) (lf 7047258149) (lf 7047258149)) (lf 3318163)) (node (node (lf 981886983751221386) (lf 918834384642424872) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1044945627757707400) (lf 14966784056) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1126030764498567338) (lf 8117369124431514189862) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3293509)) (node (node (lf 1035927981061849222) (lf 9150512897748741242926) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12470512453668972421186) (lf 882780301003620360) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2007283) (lf 945853785531105330) (lf 2007283) (lf 2007283)) (lf 3195245))) (node (node (node (lf 7305658333200028598407) (lf 1080966176089964602) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7010591510958326464662) (lf 8855365002464456196160) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980386013) (lf 990868891083964428) (lf 16980386013) (lf 16980386013)) (node (lf 1056891) (lf 15570141288) (lf 1056891) (lf 1056891))) (node (node (lf 9731956873) (lf 7084369458605781860368) (lf 9731956873) (lf 9731956873)) (node (lf 11953940559313576148996) (lf 9150593986731289870426) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047274535) (lf 8117369123332002562084) (lf 7047274535) (lf 7047274535)) (lf 3326229)) (node (node (lf 1269911) (lf 1008911876090232872) (lf 1269911) (lf 1269911)) (node (lf 120410282221707) (lf 14094426194) (lf 120410282221707) (lf 120410282221707)) (node (lf 7449960495) (lf 11140792358) (lf 7449960495) (lf 7449960495)) (lf 3490125)) (node (node (lf 10994736881380318601250) (lf 7896107283534492270646) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14765670596) (lf 738667307118788620) (lf 14765670596) (lf 14765670596)) (node (lf 16712130803) (lf 945857082723811384) (lf 16712130803) (lf 16712130803)) (lf 3309941)))) (node (node (node (node (lf 1138821) (lf 837759150552727568) (lf 1138821) (lf 1138821)) (node (lf 11142328850567594819598) (lf 7379562422871689527354) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 66526963769431) (lf 6789167508031340363788) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445145505848) (lf 107759388000324) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11476770955) (lf 1116999922857476160) (lf 11476770955) (lf 11476770955)) (node (lf 1531963) (lf 8855355999663247949896) (lf 1531963) (lf 1531963)) (node (lf 1153045214564941984) (lf 11945787412) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 8658067577)) (node (node (lf 3691175955) (lf 8855301925681393827856) (lf 3691175955) (lf 3691175955)) (node (lf 127008023060679) (lf 105012756578316) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500509225) (lf 909817291930681380) (lf 66527500509225) (lf 66527500509225)) (lf 3162411)) (node (node (lf 15101075617) (lf 1080981565829988392) (lf 15101075617) (lf 15101075617)) (node (lf 59929625468941) (lf 1044956072647655516) (lf 59929625468941) (lf 59929625468941)) (node (lf 1990771) (lf 9002902914162754109482) (lf 1990771) (lf 1990771)) (lf 3391835))) (node (node (node (lf 2483101701) (lf 119857706909736) (lf 2483101701) (lf 2483101701)) (node (lf 63225878470707) (lf 8855355991966666555450) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510733373595) (lf 8560117989505461846028) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255332443) (lf 945864780647383110) (lf 8255332443) (lf 8255332443))) (node (node (lf 13758472331) (lf 1080976073842098252) (lf 13758472331) (lf 13758472331)) (node (lf 1024065) (lf 9298239987019668127816) (lf 1024065) (lf 1024065)) (node (lf 1990887) (lf 720916) (lf 1990887) (lf 1990887)) (lf 17249018049)) (node (node (lf 12349259912) (lf 9298239956233342550032) (lf 12349259912) (lf 12349259912)) (node (lf 48933166948361) (lf 12819152934) (lf 48933166948361) (lf 48933166948361)) (node (lf 1117020816129425608) (lf 1098968476817391652) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359035)) (node (node (lf 1351813) (lf 7896071250339426730030) (lf 1351813) (lf 1351813)) (node (lf 12322920488879339913230) (lf 738665112927502344) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2007157) (lf 108863597101106) (lf 2007157) (lf 2007157)) (lf 3539297))) (node (node (node (lf 2617319431) (lf 1080963977066709046) (lf 2617319431) (lf 2617319431)) (node (lf 16376070322) (lf 9150485886046581620800) (lf 16376070322) (lf 16376070322)) (node (lf 8389369947) (lf 115458116829196) (lf 8389369947) (lf 8389369947)) (node (lf 8389566573) (lf 14093582418) (lf 8389566573) (lf 8389566573))) (node (node (lf 13892706443) (lf 1135043458626453624) (lf 13892706443) (lf 13892706443)) (node (lf 565315) (lf 9150548944137946316878) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 8117315080136474017828) (lf 7852564549) (lf 7852564549)) (lf 3227913)) (node (node (lf 761877) (lf 864793387331960872) (lf 761877) (lf 761877)) (node (lf 1663051) (lf 14966882372) (lf 1663051) (lf 1663051)) (node (lf 62129722662989) (lf 101166210285606) (lf 62129722662989) (lf 62129722662989)) (lf 3260743)) (node (node (lf 31338833174537) (lf 9298167915131978907694) (lf 31338833174537) (lf 31338833174537)) (node (lf 14698602707) (lf 115457848393736) (lf 14698602707) (lf 14698602707)) (node (lf 16712114405) (lf 882806687940509752) (lf 16712114405) (lf 16712114405)) (lf 3342701))) (node (node (node (lf 9740061023700435124228) (lf 900827140743299136) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 9076653868811560468630) (lf 8855401031261475225664) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 747687700647411732) (lf 794719) (lf 794719)) (node (lf 974959) (lf 1098993765584830546) (lf 974959) (lf 974959))) (node (node (lf 720655664502898824) (lf 7896026197850478526480) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 13490495621) (lf 9298276025712291807322) (lf 13490495621) (lf 13490495621)) (node (lf 16577798375) (lf 828752497295687716) (lf 16577798375) (lf 16577798375)) (lf 3359007)) (node (node (lf 1237135) (lf 918844280247222312) (lf 1237135) (lf 1237135)) (node (lf 129206509461643) (lf 778328) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194343) (lf 134151559610406) (lf 16175194343) (lf 16175194343)) (lf 3457359)) (node (node (lf 11745452171) (lf 9298059833138968330294) (lf 11745452171) (lf 11745452171)) (node (lf 16376365252) (lf 9395404812) (lf 16376365252) (lf 16376365252)) (node (lf 16577880279) (lf 7453376426261984362564) (lf 16577880279) (lf 16577880279)) (lf 3424633)))) (node (node (node (node (lf 1138823) (lf 963877532305375248) (lf 1138823) (lf 1138823)) (node (lf 11745419407) (lf 8265006138411358617658) (lf 11745419407) (lf 11745419407)) (node (lf 1549291054346977352) (lf 765688909715030028) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 141303956283625) (lf 9003056050843736145988) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 11476885643) (lf 963880284506996808) (lf 11476885643) (lf 11476885643)) (node (lf 102816351084699) (lf 9298086864632337252424) (lf 102816351084699) (lf 102816351084699)) (node (lf 942181) (lf 13153894420) (lf 942181) (lf 942181)) (lf 8658034801)) (node (node (lf 1499287) (lf 9150485859658302554128) (lf 1499287) (lf 1499287)) (node (lf 7896134315035445444742) (lf 1564692) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108807751488355205487591464) (lf 127554355527716) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3326251)) (node (node (lf 352291) (lf 1080983764853276712) (lf 352291) (lf 352291)) (node (lf 112713566560397) (lf 6272523563778688778248) (lf 112713566560397) (lf 112713566560397)) (node (lf 7852679219) (lf 120957688315946) (lf 7852679219) (lf 7852679219)) (lf 3539291))) (node (node (node (lf 4630618117) (lf 136347495456808) (lf 4630618117) (lf 4630618117)) (node (lf 12282388627) (lf 9150566947541339553850) (lf 12282388627) (lf 12282388627)) (node (lf 138003407855771) (lf 882782498684698636) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599019) (lf 1098987168515063878) (lf 16980599019) (lf 16980599019))) (node (node (lf 918813498284261508) (lf 1117005970372755534) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 516143) (lf 9150512914241415659596) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 16375513108) (lf 1925283) (lf 1925283)) (lf 9482761497348356702400)) (node (node (lf 483355) (lf 900815587817930792) (lf 483355) (lf 483355)) (node (lf 12101532535098123534344) (lf 882810542271004722) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7315742795) (lf 93469628776486) (lf 7315742795) (lf 7315742795)) (lf 3473729)) (node (node (lf 30239321546759) (lf 9150449847353957941294) (lf 30239321546759) (lf 30239321546759)) (node (lf 1071978770998050958) (lf 9002758780282980319240) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1675405039932162148) (lf 909824987169898546) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 3260771))) (node (node (node (lf 10134560903) (lf 900822190994817082) (lf 10134560903) (lf 10134560903)) (node (lf 31339772796967) (lf 8043699256020504772672) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839492374438441861196) (lf 9396125708) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 139105067245789) (lf 134154512400466) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 7600842263877932630150) (lf 918813493921382416) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1614019) (lf 9298276019115222040654) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 6789167521225479897124) (lf 15638241477) (lf 15638241477)) (lf 3375377)) (node (node (lf 221199) (lf 1080966172666970152) (lf 221199) (lf 221199)) (node (lf 50033081278475) (lf 1098986074036666436) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788193594314408012) (lf 882796792335859750) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3424585)) (node (node (lf 57728185999397) (lf 8264979114614571089974) (lf 57728185999397) (lf 57728185999397)) (node (lf 14698569875) (lf 9127690248) (lf 14698569875) (lf 14698569875)) (node (lf 16980549861) (lf 891813887195267128) (lf 16980549861) (lf 16980549861)) (lf 3441009))) (node (node (node (lf 9731907719) (lf 918841539252813888) (lf 9731907719) (lf 9731907719)) (node (lf 66524279136297) (lf 8855419045659984740416) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843423) (lf 990882084149297172) (lf 1843423) (lf 1843423)) (node (lf 2105583) (lf 1044956067077619804) (lf 2105583) (lf 2105583))) (node (node (lf 3422724115) (lf 7084387473004291375120) (lf 3422724115) (lf 3422724115)) (node (lf 47834058006599) (lf 9298276037806919712880) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 107763145932836) (lf 16040911015) (lf 16040911015)) (lf 3490079)) (node (node (lf 8191210140627507527822) (lf 1080973869248479272) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634004080183119200394) (lf 14967079004) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943791) (lf 1044926380263669798) (lf 16040943791) (lf 16040943791)) (lf 3227987)) (node (node (lf 15771984011) (lf 9150503894947532996662) (lf 15771984011) (lf 15771984011)) (node (lf 48934106587159) (lf 7231862344203410636812) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577650871) (lf 7748542345840383574084) (lf 16577650871) (lf 16577650871)) (lf 3187075))))) (node (node (node (node (node (lf 90117) (lf 3383707) (lf 90117) (lf 90117)) (node (lf 11476967565) (lf 9150566945342316298294) (lf 11476967565) (lf 11476967565)) (node (lf 135804116164807) (lf 738667311950757900) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077753) (lf 127556503011396) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 900799099506311300) (lf 981890282822516800) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12953526455) (lf 9298167925027583557696) (lf 12953526455) (lf 12953526455)) (node (lf 12986944728738600517664) (lf 1044926379994693652) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 2056383)) (node (node (lf 14161207443) (lf 9297996761853464100880) (lf 14161207443) (lf 14161207443)) (node (lf 98530627489893313900199942) (lf 945860934235734024) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 108862657576996) (lf 1908841) (lf 1908841)) (lf 3260709)) (node (node (lf 4362346513) (lf 1080976068271767592) (lf 4362346513) (lf 4362346513)) (node (lf 59928551710789) (lf 884831) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657386792662171752) (lf 107763548586026) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3424599))) (node (node (node (lf 1335435) (lf 105564055535656) (lf 1335435) (lf 1335435)) (node (lf 1433745) (lf 8265042167208377647162) (lf 1433745) (lf 1433745)) (node (lf 104575551798932480008470554) (lf 801717705391882252) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153058410315284664) (lf 9002920943954426413126) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1140957195) (lf 1135017065582231587) (lf 1140957195) (lf 1140957195)) (node (lf 1126004372998078634) (lf 8855419050058031251528) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 106994141370981130044981282) (lf 945864778902454292) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8657838145)) (node (node (lf 14429642887) (lf 8265069165716397735952) (lf 14429642887) (lf 14429642887)) (node (lf 48933166964805) (lf 12819136548) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905372803301) (lf 9002956954059747770404) (lf 136905372803301) (lf 136905372803301)) (lf 3162419)) (node (node (lf 1466531) (lf 1135030259721961512) (lf 1466531) (lf 1466531)) (node (lf 120960038027404) (lf 9126969352) (lf 120960038027404) (lf 120960038027404)) (node (lf 16443662515) (lf 93465736839210) (lf 16443662515) (lf 16443662515)) (lf 3318163))) (node (node (node (lf 11074084997) (lf 963877534318641198) (lf 11074084997) (lf 11074084997)) (node (lf 8929061901273685835922) (lf 9298276008120105762874) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956382669815962) (lf 891789697939456012) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250203) (lf 13556875338) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301739535) (lf 1008926176385433690) (lf 5301739535) (lf 5301739535)) (node (lf 1581121) (lf 9298140910026889052236) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 6272640672762163413028) (lf 7315726437) (lf 7315726437)) (lf 3260675)) (node (node (lf 12550627467) (lf 1135002771930857512) (lf 12550627467) (lf 12550627467)) (node (lf 128106595131529) (lf 882810542673657912) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250187) (lf 7231925408891845099558) (lf 16846250187) (lf 16846250187)) (lf 3195205)) (node (node (lf 819750800901554310) (lf 9298059828740921819182) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50033618214931) (lf 828737104132898824) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712114419) (lf 127555295051826) (lf 16712114419) (lf 16712114419)) (lf 3260777))) (node (node (node (lf 11208417415) (lf 963877535123947578) (lf 11208417415) (lf 11208417415)) (node (lf 135802102669491) (lf 7896134310629814681664) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353243) (lf 76973062422540) (lf 16980353243) (lf 16980353243)) (node (lf 140754468946140) (lf 127558113624156) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1224996691971784716) (lf 1134986279256391696) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11953940561512800755778) (lf 9298167937122211463254) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1099005867796758692) (lf 97867541135396) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3178773)) (node (node (lf 1319055) (lf 927847081589604392) (lf 1319055) (lf 1319055)) (node (lf 129206509478091) (lf 13557555274) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584211047) (lf 111061815083046) (lf 7584211047) (lf 7584211047)) (lf 3260747)) (node (node (lf 10920940896786378440712) (lf 8265006136212335362102) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16443400389) (lf 8560280116893024223240) (lf 16443400389) (lf 16443400389)) (node (lf 8121147447) (lf 127555697705016) (lf 8121147447) (lf 8121147447)) (lf 3178869)))) (node (node (node (node (lf 286739) (lf 109964249595939) (lf 286739) (lf 286739)) (node (lf 11142112669538808283150) (lf 9150666024534118629430) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1108007568553853078) (lf 8117315066942334484492) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445950943288) (lf 945863681135755332) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5033517067) (lf 1080969474624847936) (lf 5033517067) (lf 5033517067)) (node (lf 16711688377) (lf 7600977402648716738632) (lf 16711688377) (lf 16711688377)) (node (lf 140752589668572) (lf 1044928579017981972) (lf 140752589668572) (lf 140752589668572)) (lf 1958079)) (node (node (lf 945853788618670227) (lf 7896071233846752313360) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 118211393167559) (lf 9396019212) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642313) (lf 111061680865316) (lf 66528037642313) (lf 66528037642313)) (lf 3424553)) (node (node (lf 1581217) (lf 1008919572671741992) (lf 1581217) (lf 1581217)) (node (lf 59929625468997) (lf 16376389748) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194345) (lf 108863060230186) (lf 16175194345) (lf 16175194345)) (lf 3293529))) (node (node (node (lf 1089541) (lf 109955995164712) (lf 1089541) (lf 1089541)) (node (lf 1974417) (lf 7600977394952135344186) (lf 1974417) (lf 1974417)) (node (lf 138003542139091) (lf 7748461250260765179916) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056315) (lf 127556637229126) (lf 2056315) (lf 2056315))) (node (node (lf 9887797105876965343236) (lf 963882483530252364) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 532539) (lf 9150593976835685220424) (lf 532539) (lf 532539)) (node (lf 1876163) (lf 111056580591636) (lf 1876163) (lf 1876163)) (lf 17249050817)) (node (node (lf 101165808402568) (lf 9150593946049359642640) (lf 101165808402568) (lf 101165808402568)) (node (lf 48933166964745) (lf 105014367191076) (lf 48933166964745) (lf 48933166964745)) (node (lf 9150666052579048063176) (lf 8560280132286187012132) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3326259)) (node (node (lf 10773348921001831055364) (lf 7600896323561772761134) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 61028197556295) (lf 90169080578056) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315699) (lf 107764085456946) (lf 16846315699) (lf 16846315699)) (lf 3473761))) (node (node (node (lf 882795696314450053) (lf 864791194952532022) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 16443187365) (lf 8043681241621995257920) (lf 16443187365) (lf 16443187365)) (node (lf 6510321755) (lf 111060070252556) (lf 6510321755) (lf 6510321755)) (node (lf 2072701) (lf 1044946171204403274) (lf 2072701) (lf 2072701))) (node (node (lf 11745239183) (lf 1135030264486920288) (lf 11745239183) (lf 11745239183)) (node (lf 17248559265) (lf 9150666036628746534988) (lf 17248559265) (lf 17248559265)) (node (lf 7852630117) (lf 91270471270436) (lf 7852630117) (lf 7852630117)) (lf 3326211)) (node (node (lf 761889) (lf 1008906378532012072) (lf 761889) (lf 761889)) (node (lf 1044945627757707400) (lf 909834889686761540) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930667) (lf 801732000385220646) (lf 68727060930667) (lf 68727060930667)) (lf 3342661)) (node (node (lf 31338833174565) (lf 9150548926545760272430) (lf 31338833174565) (lf 31338833174565)) (node (lf 12470404365078690807826) (lf 108860778528776) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 139104933028069) (lf 990889780731117618) (lf 139104933028069) (lf 139104933028069)) (lf 3244397))) (node (node (node (lf 1122313) (lf 1116994973108994106) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651925158) (lf 9150512907644345892928) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218701) (lf 9003001976861882023948) (lf 139103322218701) (lf 139103322218701)) (node (lf 1056887) (lf 134155988795496) (lf 1056887) (lf 1056887))) (node (node (lf 9731940489) (lf 7379517363785671557136) (lf 9731940489) (lf 9731940489)) (node (lf 11953940561512599404548) (lf 9298167939321234718810) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449927719) (lf 8560090981101837107236) (lf 7449927719) (lf 7449927719)) (lf 3391773)) (node (node (lf 1269903) (lf 1080969471201902632) (lf 1269903) (lf 1269903)) (node (lf 129206375243915) (lf 14093639762) (lf 129206375243915) (lf 129206375243915)) (node (lf 7449927727) (lf 120957419880486) (lf 7449927727) (lf 7449927727)) (lf 3359055)) (node (node (lf 10994736874783047434250) (lf 8265042165009354391606) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16376365266) (lf 828739301008375820) (lf 16376365266) (lf 16376365266)) (node (lf 16712130791) (lf 1044936275599753272) (lf 16712130791) (lf 16712130791)) (lf 3342709)))) (node (node (node (node (lf 1204357) (lf 864780748316999696) (lf 1204357) (lf 1204357)) (node (lf 11745452199) (lf 7527136375461634375738) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882121) (lf 7231889365801174908940) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955257345633878072) (lf 8560280149878373056580) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 13624254603) (lf 1135012670153392192) (lf 13624254603) (lf 13624254603)) (node (lf 3959840811) (lf 9150503904843137646664) (lf 3959840811) (lf 3959840811)) (node (lf 140752589668512) (lf 12348489748) (lf 140752589668512) (lf 140752589668512)) (lf 8658067569)) (node (node (lf 5838921751) (lf 9150449830861283524624) (lf 5838921751) (lf 5838921751)) (node (lf 118210990497927) (lf 1098983321835044876) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807751488355205487820872) (lf 115459727441956) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3244331)) (node (node (lf 1335331) (lf 1117010363385823272) (lf 1335331) (lf 1335331)) (node (lf 12249052438445024641036) (lf 630578715964833800) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7986913395) (lf 111062083518506) (lf 7986913395) (lf 7986913395)) (lf 3440987))) (node (node (node (lf 4630585349) (lf 123156241842216) (lf 4630585349) (lf 4630585349)) (node (lf 11289920813158002606098) (lf 9150503897146556252218) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 138003542139035) (lf 7305793435686459179020) (lf 138003542139035) (lf 138003542139035)) (node (lf 8255266907) (lf 1044943972181147718) (lf 8255266907) (lf 8255266907))) (node (node (lf 9731940485) (lf 1117004870861127756) (lf 9731940485) (lf 9731940485)) (node (lf 532543) (lf 9298276015816687157320) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 14764703764) (lf 1892547) (lf 1892547)) (lf 17248952545)) (node (node (lf 101165808402568) (lf 9298275985030361579536) (lf 101165808402568) (lf 101165808402568)) (node (lf 57729259970569) (lf 14966636582) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117024664621465800) (lf 6567806593440074252326) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3350935)) (node (node (lf 1876133) (lf 8043645202929371578414) (lf 1876133) (lf 1876133)) (node (lf 113813078204559) (lf 9002749773083725561864) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867109) (lf 891810590002561074) (lf 68727597867109) (lf 68727597867109)) (lf 3162467))) (node (node (node (lf 4764803079) (lf 1135007172595253302) (lf 4764803079) (lf 4764803079)) (node (lf 16376021156) (lf 9298059838636526469184) (lf 16376021156) (lf 16376021156)) (node (lf 6510321741) (lf 9395961868) (lf 6510321741) (lf 6510321741)) (node (lf 8389566557) (lf 120960372670546) (lf 8389566557) (lf 8389566557))) (node (node (lf 11745222791) (lf 819734300642836496) (lf 11745222791) (lf 11745222791)) (node (lf 581699) (lf 9150593980134220103758) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 747687705345048612) (lf 7852564517) (lf 7852564517)) (lf 3293449)) (node (node (lf 761869) (lf 900822184887795752) (lf 761869) (lf 761869)) (node (lf 50033081294923) (lf 945863686705791044) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930637) (lf 828753596807315494) (lf 68727060930637) (lf 68727060930637)) (lf 3293511)) (node (node (lf 57728185999399) (lf 9150666020136072118318) (lf 57728185999399) (lf 57728185999399)) (node (lf 16309215443) (lf 9127526408) (lf 16309215443) (lf 16309215443)) (node (lf 16712114405) (lf 8560172056890246201400) (lf 16712114405) (lf 16712114405)) (lf 3285391))) (node (node (node (lf 9740205138888510980100) (lf 918839882200645667) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1515577) (lf 9150548936441364922432) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 882795691481792532) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 1044956066809086040) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1204243) (lf 8264961079325340647440) (lf 1204243) (lf 1204243)) (node (lf 13758931077) (lf 9150666047623862812768) (lf 13758931077) (lf 13758931077)) (node (lf 15638257863) (lf 8560118002699601379364) (lf 15638257863) (lf 15638257863)) (lf 3408159)) (node (node (lf 1564823) (lf 927851479636181032) (lf 1564823) (lf 1564823)) (node (lf 129207314768011) (lf 1826904) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194319) (lf 990883183661350950) (lf 16175194319) (lf 16175194319)) (lf 3490127)) (node (node (lf 15772016811) (lf 7600977392753112088630) (lf 15772016811) (lf 15772016811)) (node (lf 1761367) (lf 76971719688204) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 108864805060676) (lf 16577880247) (lf 16577880247)) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 1008913528579162128) (lf 1204359) (lf 1204359)) (node (lf 16040452263) (lf 8855301948771138011194) (lf 16040452263) (lf 16040452263)) (node (lf 1549304248486510664) (lf 6789203536828359393292) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 136905641238713) (lf 1098986069003436100) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13624369291) (lf 1008916280780783688) (lf 13624369291) (lf 13624369291)) (node (lf 138001260109995) (lf 8043744296414825070664) (lf 138001260109995) (lf 138001260109995)) (node (lf 876647) (lf 107758045659156) (lf 876647) (lf 876647)) (lf 8658034785)) (node (node (lf 1761431) (lf 9298059812248247402512) (lf 1761431) (lf 1761431)) (node (lf 8486430125394151096454) (lf 778260) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205353373736) (lf 11006738468) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3359023)) (node (node (lf 417827) (lf 1117012562409111592) (lf 417827) (lf 417827)) (node (lf 121509793849485) (lf 76974940848136) (lf 121509793849485) (lf 121509793849485)) (node (lf 7718199347) (lf 127554758180906) (lf 7718199347) (lf 7718199347)) (lf 3178845))) (node (node (node (lf 2483200005) (lf 138549404860456) (lf 2483200005) (lf 2483200005)) (node (lf 16308953267) (lf 9150593969139103825978) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956933029675210) (lf 8560172032700990390284) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599003) (lf 115462277578826) (lf 16980599003) (lf 16980599003))) (node (node (lf 1171471) (lf 1008923977362178134) (lf 1171471) (lf 1171471)) (node (lf 1581247) (lf 8265105227498765598796) (lf 1581247) (lf 1581247)) (node (lf 1990819) (lf 120952453791764) (lf 1990819) (lf 1990819)) (lf 3162371)) (node (node (lf 745499) (lf 927837185984806952) (lf 745499) (lf 745499)) (node (lf 12101532535098123517960) (lf 12819251250) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7315742763) (lf 8117333095634495160358) (lf 7315742763) (lf 7315742763)) (lf 3506497)) (node (node (lf 88859811120682653817520134) (lf 9298023799943902789678) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1071978770998018190) (lf 93467615510536) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1675407238955417700) (lf 9002920932959310135346) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 3309923))) (node (node (node (lf 11208302727) (lf 918836589504331834) (lf 11208302727) (lf 11208302727)) (node (lf 93696104730989123407855638) (lf 8265060184905422045248) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305051) (lf 134149814779916) (lf 15101305051) (lf 15101305051)) (node (lf 141304224719069) (lf 14764703832) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1187857) (lf 981863889644093456) (lf 1187857) (lf 1187857)) (node (lf 1630403) (lf 8265123247394833252438) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 93469494558756) (lf 15638241445) (lf 15638241445)) (lf 3440913)) (node (node (lf 188431) (lf 1116994970222805032) (lf 188431) (lf 188431)) (node (lf 99740291233317385855918146) (lf 13289119814) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13429788191944845590604) (lf 8117450189224807006246) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3457353)) (node (node (lf 57727112224777) (lf 9150422830154240180278) (lf 57727112224777) (lf 57727112224777)) (node (lf 16309182611) (lf 134149546344456) (lf 16309182611) (lf 16309182611)) (node (lf 2072821) (lf 111063023042616) (lf 2072821) (lf 2072821)) (lf 3457393))) (node (node (node (lf 13490004103) (lf 927847087293972544) (lf 13490004103) (lf 13490004103)) (node (lf 66524816023593) (lf 9150566950839874437184) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827035) (lf 1044925280483049492) (lf 1827035) (lf 1827035)) (node (lf 2105567) (lf 1099005860212736104) (lf 2105567) (lf 2105567))) (node (node (lf 5570207763) (lf 7379535378184181071888) (lf 5570207763) (lf 5570207763)) (node (lf 56630687948871) (lf 738665112055087112) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781959) (lf 8117450188125295378468) (lf 16577781959) (lf 16577781959)) (lf 3522847)) (node (node (lf 1318945) (lf 1117002666804314152) (lf 1318945) (lf 1318945)) (node (lf 8634058123378647646346) (lf 15570821224) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911055) (lf 9003056034351061729318) (lf 16040911055) (lf 16040911055)) (lf 3277139)) (node (node (lf 129205167022219) (lf 8265069186607118663734) (lf 129205167022219) (lf 129205167022219)) (node (lf 48934106488855) (lf 7453223273088327909388) (lf 48934106488855) (lf 48934106488855)) (node (lf 9150697582724241866934) (lf 909834884116725828) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 3473791) (lf 155653) (lf 155653)) (node (lf 1351821) (lf 8855446061760190873654) (lf 1351821) (lf 1351821)) (node (lf 1108007568553951430) (lf 6789149493632830849036) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528305946681) (lf 13154222148) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1138699) (lf 981891934036115520) (lf 1138699) (lf 1138699)) (node (lf 136902151184567) (lf 9150666030031676768320) (lf 136902151184567) (lf 136902151184567)) (node (lf 106390194929471084095537184) (lf 91266713174036) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 2023663)) (node (node (lf 12013756563) (lf 7379562399781945344016) (lf 12013756563) (lf 12013756563)) (node (lf 98531217785703672605851654) (lf 105012755857420) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642343) (lf 7748524313849688014884) (lf 66528037642343) (lf 66528037642343)) (lf 3309861)) (node (node (lf 6509830161) (lf 1117004865827602472) (lf 6509830161) (lf 6509830161)) (node (lf 42336231399437) (lf 1826924) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657395039200723052) (lf 882798991359115306) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3178841))) (node (node (node (lf 1597579) (lf 105557613084712) (lf 1597579) (lf 1597579)) (node (lf 1974447) (lf 8855337977568157040698) (lf 1974447) (lf 1974447)) (node (lf 104576584825608357357961242) (lf 8560090967907697573900) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1121531563521933496) (lf 115462009143366) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5167489035) (lf 1135017065582231619) (lf 5167489035) (lf 5167489035)) (node (lf 1126004372998078618) (lf 9150566955237920948296) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892581) (lf 108858899480596) (lf 1892581) (lf 1892581)) (lf 17249050873)) (node (node (lf 14429905047) (lf 9298086833846011674640) (lf 14429905047) (lf 14429905047)) (node (lf 57729259987013) (lf 11006631972) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789388489) (lf 990882084149723172) (lf 132506789388489) (lf 132506789388489)) (lf 3227955)) (node (node (lf 1351717) (lf 1117024657037197352) (lf 1351717) (lf 1351717)) (node (lf 990904631520952460) (lf 1044909887320129544) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577880275) (lf 1098971775352111146) (lf 16577880275) (lf 16577880275)) (lf 3375457))) (node (node (node (lf 13221568645) (lf 1008913530592428078) (lf 13221568645) (lf 13221568645)) (node (lf 12416606373) (lf 7527172407557188288576) (lf 12416606373) (lf 12416606373)) (node (lf 1810525) (lf 8117459182130410602508) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 134153975529546) (lf 16846250171) (lf 16846250171))) (node (node (lf 5301985295) (lf 1135026963804553306) (lf 5301985295) (lf 5301985295)) (node (lf 11806492703664705568800) (lf 8855446073854818779212) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852597349) (lf 6567788577942053109796) (lf 7852597349) (lf 7852597349)) (lf 3285391)) (node (node (lf 14698111115) (lf 864791188308672552) (lf 14698111115) (lf 14698111115)) (node (lf 127556839325892) (lf 12819300408) (lf 127556839325892) (lf 127556839325892)) (node (lf 16846250155) (lf 7453286337776762372134) (lf 16846250155) (lf 16846250155)) (lf 3227973)) (node (node (lf 1035927981531652258) (lf 9150503890549486485550) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 63227757748243) (lf 107761266884616) (lf 63227757748243) (lf 63227757748243)) (node (lf 16980549875) (lf 11946262578) (lf 16980549875) (lf 16980549875)) (lf 3309929))) (node (node (node (lf 13355901063) (lf 981886984287633466) (lf 13355901063) (lf 13355901063)) (node (lf 101717107859607) (lf 8043708263219759530048) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053766861) (lf 1098955282677694476) (lf 139103053766861) (lf 139103053766861)) (node (lf 139105000128732) (lf 14764834908) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1224996691971784712) (lf 7084333429808762830864) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11953832472922519257092) (lf 9150666042126304673878) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892455) (lf 7748434241857140441124) (lf 1892455) (lf 1892455)) (lf 3277077)) (node (node (lf 1564833) (lf 963875879145439272) (lf 1564833) (lf 1564833)) (node (lf 113813212455051) (lf 13556768842) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584211023) (lf 909818391442309158) (lf 7584211023) (lf 7584211023)) (lf 3293515)) (node (node (lf 10920940896786378424328) (lf 8855301946572114755638) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 16443482309) (lf 1044909887589253128) (lf 16443482309) (lf 16443482309)) (node (lf 7986896951) (lf 12348915768) (lf 7986896951) (lf 7986896951)) (lf 3195253)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112163272884259) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328850567594852390) (lf 9298239977124063477814) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9076798001593970114710) (lf 8560036924712169029644) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950812216) (lf 990899676335767620) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 9597722763) (lf 1080971125838446656) (lf 9597722763) (lf 9597722763)) (node (lf 2039993) (lf 7896125307828606435400) (lf 2039993) (lf 2039993)) (node (lf 123709958095008) (lf 891810587452260372) (lf 123709958095008) (lf 123709958095008)) (lf 9445859000902036996286)) (node (node (lf 151734014066692) (lf 8043645186436697161744) (lf 151734014066692) (lf 151734014066692)) (node (lf 127007486189767) (lf 14966423564) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642281) (lf 7748542328248197529636) (lf 66528037642281) (lf 66528037642281)) (lf 3506473)) (node (node (lf 1843361) (lf 1135020364117164072) (lf 1843361) (lf 1843361)) (node (lf 51132458639373) (lf 115461539594322) (lf 51132458639373) (lf 51132458639373)) (node (lf 17248952553) (lf 7748524317148222898218) (lf 17248952553) (lf 17248952553)) (lf 3342681))) (node (node (node (lf 872488965) (lf 109964249595944) (lf 872488965) (lf 872488965)) (node (lf 131954281660560) (lf 7896125300132025040954) (lf 131954281660560) (lf 131954281660560)) (node (lf 121510733439131) (lf 828739303156154380) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615707) (lf 13288439878) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731940491) (lf 981896882039767116) (lf 9731940491) (lf 9731940491)) (node (lf 8389140539) (lf 9298167929425630068808) (lf 8389140539) (lf 8389140539)) (node (lf 1876131) (lf 111057922768916) (lf 1876131) (lf 1876131)) (lf 17249018097)) (node (node (lf 10738647176) (lf 9298167898639304491024) (lf 10738647176) (lf 10738647176)) (node (lf 57729259986953) (lf 90167202013220) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117024664621465828) (lf 1044925280752042020) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3424567)) (node (node (lf 10773348921001831055364) (lf 7379562416274619760686) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 43435743043599) (lf 738665111585325064) (lf 43435743043599) (lf 43435743043599)) (node (lf 16309182643) (lf 882803389405626418) (lf 16309182643) (lf 16309182643)) (lf 3490145))) (node (node (node (lf 1105927) (lf 878307492667850806) (lf 1105927) (lf 1105927)) (node (lf 12349489316) (lf 8265042170506912530496) (lf 12349489316) (lf 12349489316)) (node (lf 68725718605901) (lf 7748542315054057996300) (lf 68725718605901) (lf 68725718605901)) (node (lf 70926889558125) (lf 111057922883658) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 13892722831) (lf 1117024662070427760) (lf 13892722831) (lf 13892722831)) (node (lf 1153027620231119008) (lf 9298239989218691383372) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315693637) (lf 7748380198661611896868) (lf 7315693637) (lf 7315693637)) (lf 3178761)) (node (node (lf 172045) (lf 1080963973643681832) (lf 172045) (lf 172045)) (node (lf 127556839325832) (lf 13154902084) (lf 127556839325832) (lf 127556839325832)) (node (lf 68726792478797) (lf 9002812839971183280166) (lf 68726792478797) (lf 68726792478797)) (lf 3162439)) (node (node (lf 22542605918217) (lf 9150566940944269787182) (lf 22542605918217) (lf 22542605918217)) (node (lf 12470512451469747699730) (lf 891787500258377736) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980582645) (lf 1044932977333436466) (lf 16980582645) (lf 16980582645)) (lf 3260781))) (node (node (node (lf 22541129293829) (lf 1135009371618508858) (lf 22541129293829) (lf 22541129293829)) (node (lf 9076653869361651925142) (lf 9298086860234290741312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353229) (lf 1044912086612508684) (lf 16980353229) (lf 16980353229)) (node (lf 1056879) (lf 16375513196) (lf 1056879) (lf 1056879))) (node (node (lf 10805715085) (lf 7527091316375616405520) (lf 10805715085) (lf 10805715085)) (node (lf 13758963909) (lf 9150666044325327929434) (lf 13758963909) (lf 13758963909)) (node (lf 6912794663) (lf 7231952429390097743908) (lf 6912794663) (lf 6912794663)) (lf 3490077)) (node (node (lf 1564827) (lf 1116998268757737512) (lf 1564827) (lf 1564827)) (node (lf 129207314800843) (lf 14966997074) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 127554489745446) (lf 7449731119) (lf 7449731119)) (lf 3408207)) (node (node (lf 10994736881380117200906) (lf 8855337975369133785142) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16376283332) (lf 882782497342128140) (lf 16376283332) (lf 16376283332)) (node (lf 16712130775) (lf 101162318233656) (lf 16712130775) (lf 16712130775)) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 878307490117713936) (lf 1335429) (lf 1335429)) (node (lf 11745452175) (lf 7600923351756606799930) (lf 11745452175) (lf 11745452175)) (node (lf 66526963769417) (lf 93467883945996) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775554793) (lf 990899677409542212) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11476787339) (lf 1135014321366990912) (lf 11476787339) (lf 11476787339)) (node (lf 8254873651) (lf 9298077857433082495048) (lf 8254873651) (lf 8254873651)) (node (lf 843877) (lf 990893079265738772) (lf 843877) (lf 843877)) (lf 8658067553)) (node (node (lf 1237139) (lf 9298023783451228373008) (lf 1237139) (lf 1237139)) (node (lf 127008023109831) (lf 105015306240020) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807456308923179341512744) (lf 11006574628) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3260715)) (node (node (lf 303139) (lf 1135024762163740712) (lf 303139) (lf 303139)) (node (lf 12249124504285601103884) (lf 6051162634893771505672) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8255348851) (lf 7748542331546732412970) (lf 8255348851) (lf 8255348851)) (lf 3473755))) (node (node (node (lf 1409392645) (lf 131952334995496) (lf 1409392645) (lf 1409392645)) (node (lf 11289920815357025861650) (lf 9298077849736501100602) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003407855819) (lf 107761535320076) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255135803) (lf 108858899628102) (lf 8255135803) (lf 8255135803))) (node (node (lf 13758505101) (lf 1135019269370642508) (lf 13758505101) (lf 13758505101)) (node (lf 516155) (lf 7896134317226884448332) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 15570108436) (lf 1892515) (lf 1892515)) (lf 17248952513)) (node (node (lf 12349341832) (lf 819750793317302312) (lf 12349341832) (lf 12349341832)) (node (lf 57730333745161) (lf 882810541734133802) (lf 57730333745161) (lf 57730333745161)) (node (lf 1117024664621449416) (lf 7231889380094826070054) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3375425)) (node (node (lf 1368103) (lf 8265006131814288850990) (lf 1368103) (lf 1368103)) (node (lf 1071978770998051014) (lf 91268592222216) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13724936103172250681444) (lf 111062620389426) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3195235))) (node (node (node (lf 4765048839) (lf 864793393975787578) (lf 4765048839) (lf 4765048839)) (node (lf 16376070308) (lf 7600977398250670227520) (lf 16376070308) (lf 16376070308)) (node (lf 8389402717) (lf 120955675049996) (lf 8389402717) (lf 8389402717)) (node (lf 8389501021) (lf 127557442535506) (lf 8389501021) (lf 8389501021))) (node (node (lf 13892706439) (lf 864770297587630096) (lf 13892706439) (lf 13892706439)) (node (lf 614467) (lf 9298167932724164952142) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 9002758795676143108132) (lf 6778560549) (lf 6778560549)) (lf 3326217)) (node (node (lf 10478164982626674442252) (lf 918836583665713192) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 50032947060747) (lf 990899682979577924) (lf 50032947060747) (lf 50032947060747)) (node (lf 13429788193594314408036) (lf 828753598149492774) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342663)) (node (node (lf 57727112241161) (lf 9298276001523035996206) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430134419) (lf 120955406614536) (lf 14430134419) (lf 14430134419)) (node (lf 2040053) (lf 882806689282687032) (lf 2040053) (lf 2040053)) (lf 3375473))) (node (node (node (lf 9740205152082650513412) (lf 918839888039215168) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 35737953558569) (lf 9298122889031309770816) (lf 35737953558569) (lf 35737953558569)) (node (lf 778327) (lf 11006148628) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 127550597431384) (lf 2105595) (lf 2105595))) (node (node (lf 1543675923) (lf 8855256889685120040976) (lf 1543675923) (lf 1543675923)) (node (lf 8412634141899923931268) (lf 9298240000213807661152) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 828752498637864996) (lf 15638257831) (lf 15638257831)) (lf 3440927)) (node (node (lf 1826967) (lf 963880277192015912) (lf 1826967) (lf 1826967)) (node (lf 8634058124478226456770) (lf 14765514844) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194287) (lf 1044926379995103270) (lf 16175194287) (lf 16175194287)) (lf 3162451)) (node (node (lf 12550758539) (lf 8265060179407863906358) (lf 12550758539) (lf 12550758539)) (node (lf 48934106587207) (lf 6125057699778824273932) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781975) (lf 891820485607211076) (lf 16577781975) (lf 16577781975)) (lf 3473785)))) (node (node (node (node (lf 1335431) (lf 1116999919636250640) (lf 1335431) (lf 1335431)) (node (lf 96218744414351) (lf 9150449853951027707962) (lf 96218744414351) (lf 96218744414351)) (node (lf 1549304248956297288) (lf 7305712370893166362636) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 141303956185273) (lf 111063962566726) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 13624500363) (lf 1080973869248479267) (lf 13624500363) (lf 13624500363)) (node (lf 138001260109979) (lf 8855401035659521736776) (lf 138001260109979) (lf 138001260109979)) (node (lf 942183) (lf 1044942872669356052) (lf 942183) (lf 942183)) (lf 8658034753)) (node (node (lf 12282159251) (lf 7896125277042280857616) (lf 12282159251) (lf 12282159251)) (node (lf 8486466154191170060422) (lf 1826836) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803303) (lf 134151425392676) (lf 136905372803303) (lf 136905372803303)) (lf 3440943)) (node (node (lf 1351843) (lf 1135026961187029032) (lf 1351843) (lf 1351843)) (node (lf 121509793800333) (lf 8559919828922833928200) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577896691) (lf 11409391658) (lf 16577896691) (lf 16577896691)) (lf 3244381))) (node (node (node (lf 4630683653) (lf 864786796906020910) (lf 4630683653) (lf 4630683653)) (node (lf 12550824083) (lf 9298167921729048674362) (lf 12550824083) (lf 12550824083)) (node (lf 8191345281055680184474) (lf 882782500026875916) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980598971) (lf 13556711498) (lf 16980598971) (lf 16980598971))) (node (node (lf 1140973579) (lf 1080981571400237142) (lf 1140973579) (lf 1140973579)) (node (lf 1564859) (lf 8855401037858544992332) (lf 1564859) (lf 1564859)) (node (lf 1597603) (lf 7248478228) (lf 1597603) (lf 1597603)) (lf 3187075)) (node (node (lf 6107389979) (lf 1008901980485435432) (lf 6107389979) (lf 6107389979)) (node (lf 128106595147973) (lf 14966734898) (lf 128106595147973) (lf 128106595147973)) (node (lf 7181262891) (lf 8560054953404329705510) (lf 7181262891) (lf 7181262891)) (lf 3522881)) (node (node (lf 100617059360903) (lf 7896107279136445759534) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092016033906830) (lf 8560054936911655288840) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1675407239156768868) (lf 115460666966066) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 3342691))) (node (node (node (lf 13355786375) (lf 918841538850160698) (lf 13355786375) (lf 13355786375)) (node (lf 93696104730989123407757334) (lf 8855355995265201438784) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709890977997) (lf 945832894810177548) (lf 123709890977997) (lf 123709890977997)) (node (lf 1153060609606975708) (lf 15570108504) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10035172900632860393480) (lf 1008885487810969616) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1663171) (lf 9150566962934502342742) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 765702102512386084) (lf 16443547845) (lf 16443547845)) (lf 3457297)) (node (node (lf 86441664369572614215221262) (lf 1135009369000722472) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291179273090748661770) (lf 13288333382) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429788193594314358860) (lf 8560172046994641551398) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3539273)) (node (node (lf 57728185999369) (lf 7379562420672666271798) (lf 57728185999369) (lf 57728185999369)) (node (lf 8929206034056095482002) (lf 990866690986934280) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007269) (lf 115461069619256) (lf 2007269) (lf 2007269)) (lf 3482023))) (node (node (node (lf 9731907717) (lf 927848738507571264) (lf 9731907717) (lf 9731907717)) (node (lf 12953526455) (lf 9298140903429819285568) (lf 12953526455) (lf 12953526455)) (node (lf 1827031) (lf 882796790993436692) (lf 1827031) (lf 1827031)) (lf 2105535)) (node (node (lf 5570224147) (lf 7527109330774125920272) (lf 5570224147) (lf 5570224147)) (node (lf 47834057990151) (lf 882810539452432392) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781927) (lf 8560172045895129923620) (lf 16577781927) (lf 16577781927)) (lf 3178789)) (node (node (lf 270353) (lf 1135017065582231592) (lf 270353) (lf 270353)) (node (lf 8634058124478159274122) (lf 15570108511) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 97867943788586) (lf 16040911023) (lf 16040911023)) (lf 3293523)) (node (node (lf 8633913991695749628042) (lf 8855364996966898057270) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 65426915254295) (lf 90169349013516) (lf 65426915254295) (lf 65426915254295)) (node (lf 2039929) (lf 115461874925636) (lf 2039929) (lf 2039929)) (lf 3391869))))) (node (node (node (node (node (lf 155655) (lf 3506559) (lf 155655) (lf 155655)) (node (lf 11409850508) (lf 9150593966940080570422) (lf 11409850508) (lf 11409850508)) (node (lf 999917328870719638) (lf 7231871351402665394188) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66527500640313) (lf 134153572876356) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2885787659) (lf 1008911880586788928) (lf 2885787659) (lf 2885787659)) (node (lf 16711622839) (lf 9298239982621621616704) (lf 16711622839) (lf 16711622839)) (node (lf 12987084341976450695200) (lf 11408850964) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2023647)) (node (node (lf 14161240211) (lf 7527136352371890192400) (lf 14161240211) (lf 14161240211)) (node (lf 98531217821732469624815622) (lf 882810539720867852) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243881) (lf 891802892078989348) (lf 62129454243881) (lf 62129454243881)) (lf 3326245)) (node (node (lf 6510092321) (lf 1135019264605519912) (lf 6510092321) (lf 6510092321)) (node (lf 59929625469003) (lf 16376127604) (lf 59929625469003) (lf 59929625469003)) (node (lf 1657395039200723048) (lf 8560172049193664806954) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3211609))) (node (node (node (lf 1597587) (lf 107215269134376) (lf 1597587) (lf 1597587)) (node (lf 1581201) (lf 9150485882748046737466) (lf 1581201) (lf 1581201)) (node (lf 104576584825608357357895706) (lf 801717706734059532) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315186360) (lf 13288276038) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1140957189) (lf 1135017070347386952) (lf 1140957189) (lf 1140957189)) (node (lf 1126004372998013082) (lf 9298140907827865796680) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925349) (lf 13556596756) (lf 1925349) (lf 1925349)) (lf 17249050865)) (node (node (lf 12416376969) (lf 9298122862643030704144) (lf 12416376969) (lf 12416376969)) (node (lf 40136939708425) (lf 14966620196) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899593) (lf 1044925280483475492) (lf 136904835899593) (lf 136904835899593)) (lf 3277107)) (node (node (lf 1315073083908046852) (lf 1135039055815114792) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 120960037978252) (lf 6567779555349635563528) (lf 120960037978252) (lf 120960037978252)) (node (lf 16577880243) (lf 1044928579286925354) (lf 16577880243) (lf 16577880243)) (lf 3408225))) (node (node (node (lf 13221601413) (lf 1135002774548742190) (lf 13221601413) (lf 13221601413)) (node (lf 16443187379) (lf 7600959383852160712768) (lf 16443187379) (lf 16443187379)) (node (lf 53332555817037) (lf 8560181039900245147660) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846119099) (lf 945866979670638666) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731956875) (lf 1117015865977405536) (lf 9731956875) (lf 9731956875)) (node (lf 12953526433) (lf 9150593979034708475980) (lf 12953526433) (lf 12953526433)) (node (lf 7047258181) (lf 7231871364596804927524) (lf 7047258181) (lf 7047258181)) (lf 3293443)) (node (node (lf 14698373275) (lf 900819985864507432) (lf 14698373275) (lf 14698373275)) (node (lf 110514207752328) (lf 12348809272) (lf 110514207752328) (lf 110514207752328)) (node (lf 15772246187) (lf 97867675353126) (lf 15772246187) (lf 15772246187)) (lf 3260741)) (node (node (lf 1035923583015338118) (lf 7896134300734210031662) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 63228026183699) (lf 882780299661443080) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980549875) (lf 134152364916786) (lf 16980549875) (lf 16980549875)) (lf 3178861))) (node (node (node (lf 13356032135) (lf 1008908582051905594) (lf 13356032135) (lf 13356032135)) (node (lf 135802102669479) (lf 8265069192104676802624) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305037) (lf 8560280119092047478796) (lf 15101305037) (lf 15101305037)) (node (lf 140754468896988) (lf 134155183489116) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 1224996691971768328) (lf 9150368766067990708240) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 97926681079912863791333380) (lf 9298276023513268551766) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274567) (lf 801730899531415588) (lf 7047274567) (lf 7047274567)) (lf 3293461)) (node (node (lf 1826977) (lf 981890277923356712) (lf 1826977) (lf 1826977)) (node (lf 129207314784459) (lf 14093533247) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584210991) (lf 115459861659686) (lf 7584210991) (lf 7584210991)) (lf 3391821)) (node (node (lf 1400875) (lf 9298023804341949300790) (lf 1400875) (lf 1400875)) (node (lf 134155184259268) (lf 9003056017858387312648) (lf 134155184259268) (lf 134155184259268)) (node (lf 7986667575) (lf 134152767569976) (lf 7986667575) (lf 7986667575)) (lf 3277173)))) (node (node (node (node (lf 1106053) (lf 89619861667856) (lf 1106053) (lf 1106053)) (node (lf 11142328850567594852366) (lf 9298276005921082507318) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53332287348809) (lf 6567806579146423091212) (lf 53332287348809) (lf 53332287348809)) (node (lf 113643491687329514818043960) (lf 1044942872669519940) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10403029131) (lf 1116998271643877440) (lf 10403029131) (lf 10403029131)) (node (lf 16711688377) (lf 8265060189303468556360) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564941984) (lf 909824986230177812) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 2105473)) (node (node (lf 1237015) (lf 8265006115321614434320) (lf 1237015) (lf 1237015)) (node (lf 113812943986823) (lf 945860934504169484) (lf 113812943986823) (lf 113812943986823)) (node (lf 62129453998121) (lf 909817290588504100) (lf 62129453998121) (lf 62129453998121)) (lf 3522857)) (node (node (lf 15100813457) (lf 1008923970718318632) (lf 15100813457) (lf 15100813457)) (node (lf 59928551661581) (lf 1098993770618060882) (lf 59928551661581) (lf 59928551661581)) (node (lf 140753663541480) (lf 891806191956049962) (lf 140753663541480) (lf 140753663541480)) (lf 3359067))) (node (node (node (lf 1409359877) (lf 117660831105064) (lf 1409359877) (lf 1409359877)) (node (lf 1466419) (lf 8265060181606887161914) (lf 1466419) (lf 1466419)) (node (lf 138003542139083) (lf 8117396131735627300876) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615675) (lf 134153707094086) (lf 8389615675) (lf 8389615675))) (node (node (lf 112709673787531) (lf 1008918479804039244) (lf 112709673787531) (lf 112709673787531)) (node (lf 1024059) (lf 9150666034429723279432) (lf 1024059) (lf 1024059)) (node (lf 1925351) (lf 14093533204) (lf 1925351) (lf 1925351)) (lf 17249018081)) (node (node (lf 12349341846) (lf 9150666003643397701648) (lf 12349341846) (lf 12349341846)) (node (lf 57730333745221) (lf 1098983323445657636) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080992019110461640) (lf 9003056033251550101540) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3506487)) (node (node (lf 1315106069256880132) (lf 7527136368864564609070) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12322920488879339945998) (lf 8560027915313891016712) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9224480056519836713138) (lf 8560172053591711318066) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3514795))) (node (node (node (lf 1543577607) (lf 1008906383028650038) (lf 1543577607) (lf 1543577607)) (node (lf 134152768077988) (lf 8855337980866691924032) (lf 134152768077988) (lf 134152768077988)) (node (lf 6241869901) (lf 909804096448970764) (lf 6241869901) (lf 6241869901)) (node (lf 68727329366109) (lf 1098989367538155594) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11745222795) (lf 1135039058432458864) (lf 11745222795) (lf 11745222795)) (node (lf 1597507) (lf 9298276018015710412876) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 747687704002871332) (lf 7315693605) (lf 7315693605)) (lf 3211529)) (node (node (lf 6241296397) (lf 1135007169977434152) (lf 6241296397) (lf 6241296397)) (node (lf 127556839309448) (lf 13154115652) (lf 127556839309448) (lf 127556839309448)) (node (lf 68727060930661) (lf 7231952430489609371686) (lf 68727060930661) (lf 68727060930661)) (lf 3211591)) (node (node (lf 57727112241189) (lf 9150593962542034059310) (lf 57727112241189) (lf 57727112241189)) (node (lf 12470512453668770955282) (lf 111059801817096) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980582645) (lf 107764488110136) (lf 16980582645) (lf 16980582645)) (lf 3309933))) (node (node (node (lf 40134926016521) (lf 900825489529700416) (lf 40134926016521) (lf 40134926016521)) (node (lf 9076653869361651826838) (lf 8265105220901695832128) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135030266232520908) (lf 9003056020057410568204) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1007727) (lf 115455969394770) (lf 1007727) (lf 1007727))) (node (node (lf 10805715081) (lf 7600878292670588829712) (lf 10805715081) (lf 10805715081)) (node (lf 15369576645) (lf 9298239996915272777818) (lf 15369576645) (lf 15369576645)) (node (lf 16040927463) (lf 101166076067876) (lf 16040927463) (lf 16040927463)) (lf 3522845)) (node (node (lf 1826971) (lf 1135012667535654952) (lf 1826971) (lf 1826971)) (node (lf 120410416439435) (lf 1564760) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194347) (lf 11140956198) (lf 16175194347) (lf 16175194347)) (lf 3440975)) (node (node (lf 12550791339) (lf 9150485880549023481910) (lf 12550791339) (lf 12550791339)) (node (lf 134155184259268) (lf 909804095509004300) (lf 134155184259268) (lf 134155184259268)) (node (lf 16712130743) (lf 1044936275868319800) (lf 16712130743) (lf 16712130743)) (lf 3375481)))) (node (node (node (node (lf 1597573) (lf 918841536031588368) (lf 1597573) (lf 1597573)) (node (lf 16040452267) (lf 7896071256936496496698) (lf 16040452267) (lf 16040452267)) (node (lf 12691900407449987498056) (lf 8560054939110678544396) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 136905775456441) (lf 1044942872938086468) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13624270987) (lf 918844288233209928) (lf 13624270987) (lf 13624270987)) (node (lf 94905178124557991190806554) (lf 8855365006862502707272) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 876645) (lf 1044936275599491092) (lf 876645) (lf 876645)) (lf 8658067521)) (node (node (lf 1237127) (lf 8855337954478412857360) (lf 1237127) (lf 1237127)) (node (lf 8486466157489772093634) (lf 107764957872148) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 108807751456828358694338600) (lf 120957285662756) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309867)) (node (node (lf 319523) (lf 1008926169741606952) (lf 319523) (lf 319523)) (node (lf 121509793849541) (lf 6124949611188743929864) (lf 121509793849541) (lf 121509793849541)) (node (lf 7852679251) (lf 11409227818) (lf 7852679251) (lf 7852679251)) (lf 3490139))) (node (node (node (lf 2483134469) (lf 136347495235619) (lf 2483134469) (lf 2483134469)) (node (lf 12550856883) (lf 8855419042361449857082) (lf 12550856883) (lf 12550856883)) (node (lf 120410684874907) (lf 7748515293456293724172) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599027) (lf 1044943972449714246) (lf 16980599027) (lf 16980599027))) (node (node (lf 13758472325) (lf 1008919579315667022) (lf 13758472325) (lf 13758472325)) (node (lf 516151) (lf 8265069198701746569292) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 884756) (lf 1990891) (lf 1990891)) (lf 17248821441)) (node (node (lf 1269787) (lf 864786790262095912) (lf 1269787) (lf 1269787)) (node (lf 12101532526851584983048) (lf 12819185706) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1925227) (lf 7453250308979743342630) (lf 1925227) (lf 1925227)) (lf 3440961)) (node (node (lf 30239724216359) (lf 8855301942174068244526) (lf 30239724216359) (lf 30239724216359)) (node (lf 999912930287337614) (lf 747672312182259720) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1675407239156768882) (lf 7748542335944778924082) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 3228003))) (node (node (node (lf 9597689991) (lf 878307492936286266) (lf 9597689991) (lf 9597689991)) (node (lf 1499191) (lf 7896125303430559924288) (lf 1499191) (lf 1499191)) (node (lf 8389369933) (lf 127552744914956) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792889672658419804) (lf 14093746258) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 13892968591) (lf 900799095143464976) (lf 13892968591) (lf 13892968591)) (node (lf 680003) (lf 9298239990318203011150) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 6567806592340562624548) (lf 16443580645) (lf 16443580645)) (lf 3326221)) (node (node (lf 270351) (lf 1008908577555300392) (lf 270351) (lf 270351)) (node (lf 58829979639883) (lf 107764958199876) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429734148749317144652) (lf 107763280150566) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3375433)) (node (node (lf 31338833158153) (lf 7527109351664846848054) (lf 31338833158153) (lf 31338833158153)) (node (lf 16309248211) (lf 127552476479496) (lf 16309248211) (lf 16309248211)) (node (lf 16980549861) (lf 108863999754296) (lf 16980549861) (lf 16980549861)) (lf 3408241))) (node (node (node (lf 9740205152083120300036) (lf 918839882200670272) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 66524816023607) (lf 8265123235300205346880) (lf 66524816023607) (lf 66524816023607)) (node (lf 778319) (lf 90165859352596) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 134148204101720) (lf 2105591) (lf 2105591))) (node (node (lf 1812111379) (lf 9150404794865009737744) (lf 1812111379) (lf 1812111379)) (node (lf 1630279) (lf 9298276029010826690656) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 7453367401470543560740) (lf 16040911047) (lf 16040911047)) (lf 3473695)) (node (node (lf 1564815) (lf 1008916274136809512) (lf 1564815) (lf 1564815)) (node (lf 8043708269824413548682) (lf 14764728412) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943823) (lf 990883184735125542) (lf 16040943823) (lf 16040943823)) (lf 3195219)) (node (node (lf 15772115115) (lf 8855355989767643299894) (lf 15772115115) (lf 15772115115)) (node (lf 65426915254355) (lf 6789140486433576091660) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577781943) (lf 111063828348996) (lf 16577781943) (lf 16577781943)) (lf 3539321)))) (node (node (node (node (lf 1597575) (lf 102265520603176) (lf 1597575) (lf 1597575)) (node (lf 8781505959233624260750) (lf 9298023806540972556346) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1794139) (lf 7453286323483111211020) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284712) (lf 7748542346939895201862) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 7453250302387237781643) (lf 1080973869248479299) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 138001260044443) (lf 9298122893429356281928) (lf 138001260044443) (lf 138001260044443)) (node (lf 942187) (lf 107759387836436) (lf 942187) (lf 942187)) (lf 8657969249)) (node (node (lf 14429642899) (lf 8265060158517142978576) (lf 14429642899) (lf 14429642899)) (node (lf 8486466157489704943750) (lf 12818677780) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404873) (lf 945846087607533604) (lf 132506789404873) (lf 132506789404873)) (lf 3457327)) (node (node (lf 1368227) (lf 1080987063388209192) (lf 1368227) (lf 1368227)) (node (lf 120960038027460) (lf 738665108095533064) (lf 120960038027460) (lf 120960038027460)) (node (lf 16846332147) (lf 134151828045866) (lf 16846332147) (lf 16846332147)) (lf 3277149))) (node (node (node (lf 4630814725) (lf 878307492130979886) (lf 4630814725) (lf 4630814725)) (node (lf 16308986035) (lf 9150666026733141884986) (lf 16308986035) (lf 16308986035)) (node (lf 9224371956933029675162) (lf 7453376395475658784780) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315739) (lf 120959835799626) (lf 16846315739) (lf 16846315739))) (node (node (lf 1140973575) (lf 1117010368419266646) (lf 1140973575) (lf 1140973575)) (node (lf 1564855) (lf 9150548943038434689100) (lf 1564855) (lf 1564855)) (node (lf 8929278100447367282850) (lf 1044956066809085972) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195139)) (node (node (lf 12550627475) (lf 1080959575597105192) (lf 12550627475) (lf 12550627475)) (node (lf 110514274869385) (lf 945860937054306354) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 765703203366191142) (lf 16040943819) (lf 16040943819)) (lf 3547567)) (node (node (lf 127005875364007) (lf 8855337970971087274030) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728595) (lf 97865662087176) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 11946098738) (lf 139104933028083) (lf 139104933028083)) (lf 3178857))) (node (node (node (lf 11208351879) (lf 927843788759089210) (lf 11208351879) (lf 11208351879)) (node (lf 101717107957927) (lf 9150503900445091135552) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103322218715) (lf 990868890010189836) (lf 139103322218715) (lf 139103322218715)) (node (lf 140754468946164) (lf 884824) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10035172900632860393480) (lf 1080943082922639376) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1728707) (lf 8855446079352376918102) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 8560054952304818077732) (lf 16443547813) (lf 16443547813)) (lf 3490065)) (node (node (lf 1319067) (lf 900825483422728232) (lf 1319067) (lf 1319067)) (node (lf 99740291233316286277107722) (lf 14966898758) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1957999) (lf 882796793678037030) (lf 1957999) (lf 1957999)) (lf 3162443)) (node (node (lf 10920724715757726105608) (lf 7527136373262611120182) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14832787653) (lf 1044909887320686600) (lf 14832787653) (lf 14832787653)) (node (lf 2023543) (lf 12348751928) (lf 2023543) (lf 2023543)) (lf 3506545))) (node (node (node (lf 13490004101) (lf 963875884313002048) (lf 13490004101) (lf 13490004101)) (node (lf 1515703) (lf 8855446067257749012544) (lf 1515703) (lf 1515703)) (node (lf 1827023) (lf 11140382740) (lf 1827023) (lf 1827023)) (lf 2056439)) (node (node (lf 5570453523) (lf 8264979093723850162192) (lf 5570453523) (lf 5570453523)) (node (lf 56630687883271) (lf 12818907144) (lf 56630687883271) (lf 56630687883271)) (node (lf 15503777959) (lf 882795694166409252) (lf 15503777959) (lf 15503777959)) (lf 3195173)) (node (node (lf 532513) (lf 927853678659469352) (lf 532513) (lf 532513)) (node (lf 1679437) (lf 15571083368) (lf 1679437) (lf 1679437)) (node (lf 16040714415) (lf 101166478721066) (lf 16040714415) (lf 16040714415)) (lf 3342675)) (node (node (lf 1400997) (lf 8855401025763917086774) (lf 1400997) (lf 1400997)) (node (lf 103367511432038939215151126) (lf 738667310608580620) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440164409) (lf 13154058308) (lf 66528440164409) (lf 66528440164409)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p26275 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdd616e8374876f11fc1db43b588fe0ed21ddc47f077509ae15f826a84df0afc1374271857e09c2154c2bd05510a8e15e82a285430af415041c9833e07220e2c19f038939f60d08e7c87bb0b7c1ee41c3833e070a18ec2db0639103623e840c881711f4205440988fa1022134c2bf04d109b615f826c8487068c12141fd834207f218fc2db063d0c6e16d831a862f0b6c18b431985b60c621bcc2dd06f10dee16e837a880b11f4202440788fa101a221c47b088510fe23d843e887b11ec21e444188f61102246c4790919122e23c848a892311e42484f7985b63dfa7adc2871ef112f625e8f5a9d6311f47584eb7857e3ada2acc19f0ab13e3e01e82e89f1b03ec3db470b8fe61c2a396c7f30e593e2e0f782a09f1316e47c3c2e91f0b1d243f44f8381f21eda7c0c6e70fd13dfe03384ff063d18de0d1863d0c6e090a7bec0d3019e00a2174c2d105d13dee259801f038d3de615f85ef023209b2247c469091d2e7e0a18b9e9eef046c1884f75828a031c0bc46ef8e7e1bba7b9c63d0545122623884889ee313d42984f6f8ae215bc25f4f6d857e04641344f6b8f521fc63f987f09ed32e740a68ba49ecf13d429647b785a200f408687b705d13d9616f82d907d93d8e353865e862311f42fa831108153d8623e86f11eae17d42054f5f831a04ba7aec2dd0a8e12fa605cc81029a302a7adc4b3003e0722152c2bd05491c6639987189eb3050c1534f5780b6072227ec4fd09f21a32119c19b04653d5631e82a49467297c1558a329dc31a9c77042cd8d560b327a9c0751ea31f14369c7a30da53d3e0c481329e9b04641374f4b833e13d40e24f498576062c166475f81820adc2b3869f1de6161c38dc75f0e353d1e0608210854f0af41534f45857a18f41534dfb8a7614f46fd4f438afa15e425f4f4187ea106a79fc199010e07b2249c6b309253cf619984c705d13cee33f86750c4d3ce608d84088d930b5429e86c91e653cde01c82ea9e6b057c0b4812c9e67066404581ec85d7133417547498f461d22798c15f02d204ca797c0fb00763acc796ceab02191b9e3d186e69cff16342c5868c8f6f1d2c374c7330dd11c4e25784b10c911c2625384a90c911bc627f8e7e8dbb1a0c34081c1043d179615d86b703220b320ddc6ab0cc504460c2869f08e2159c15c80c105221e943d588030fba1bc438d88010dba1f6c795821101c603942c2858703ce13a40288087005a14ec26181ed0e2e1c4c3d187ed0d8e1edc384800d094606ec08885e502ba19cc09b862b054d3cae2b382b90182083a794c4710d3e121a768c4cb1da13c9e267853b0332021c76681eb1e4b3a5c37e4f238b3203e408682331e431c8c3714f1f9e0a1a943464e1b8d6e386a78ec6170c3a1a3278dc21f012e035c1bc4f19811607aa391c7f90e45386e23c81910925340668084d3099e386a680ccff0996340209ac1351c0a134473641358996133470341318262058409a4f1782120f7212dc2b704b53b961598ee49e2b00cc1734f138332066c6be4f1184be39fa787cdff071e314a786c8030e353c2e238848702aa1e9c375c7ff0dd53c2634f84710aca0ec4783c5870ebe1daa782c6390c6e12fa0e3c19f038d3c0e04983789cff067c73f4ef79e02381477b8df69e033c041c2838318b13c06721838f18953bfe0e68d1a9dfb0aec1664efb89ae186c2964ef98276109a77bc389070630d277ac5670b0d3bce2b381b704210ee623f80d707713bc6049837a9ddf2f145ec838f17353bb67768e05071a3162776c38b072230d2775cc551cca0e3c7004ee988e2061c77284870e761eb63d787ac9dcf0adc13a8ee5830e0b12771c2bd0c8a3b862b7868c9dbf11ec15e86470d1919862e686609d9f128c767855a835b13240d64edd89da01541834edb813212d425984af03fa04fc0144ed98dfe1b3e3fd86ce8c5318f434646258c5219dc3124ed78f961c0276ac1db03553b4e32783910ab50b8e16882e29da319442ad4ecf8f8e1fe43d941a9832a06a2766c195006e06ba765c5390aad3b260ca81ae9d8f0b441754ec58a76155a761c651092d3b061738ebf8ab63af63a287cb8fda1f2a75dc6510b753ae63e385568d8b1b143f385ba9d6f17e4092826c9d6b134401e82ea9d67134c0d74eb18bf204942044eaf8302057424286f110061e92756c2d70b2e03ec1e74eab8e061b963e986e48de705743c887ff0de53aa630a86190d193a9e02382f49d4b18ec21f4ea188f2124a2aec2dd1d41156627a826500c6072224bc55d092e1562751c539070e156a750c547013a0de261ec20518793a7e32282a29d3b126c28a43b98afe0ee2333c47f0afe0ef2332c6650cea199a74dc11904fe04aa747c47f07711d4e3d187528e233a3c3884e998ce6161c400875f90061f523a6c7f90ebd1af635e874c9d2f1fe438847c1823605e23bdc6c50ef51b0636087c09d2b145c24e85b48e4f1b14393474f8d821d3a749c20119b53a463b087ed0ef11b261ae86c90e2d3a3e3fc87c68ecb00c40168bfc8d931b243b24e8d8e4a3a2e3f687129d13039c743c7ab1d0b1f7436e4123823e048c0144e83824204740144e81822e04540144e7f80ce072273ec095042a07f20d5c19503552e7e33e867503ea0a9a172c2d105c92e4e73e8b93005a00c45f44b939cfa2e7c01b8b929cfb00bc01a803b1729) (q (ReplayFast.packedGroup 6 0x41a620a840f15ba11245735067824a1032306c5e10c19040e083810302f141962878338946f18bc3168a36a0c715fc830c0d707753eee0688fbaa08f044c8234fd38c6a3f4a82fc2ed08da3cde1b0839e8a6b05f434980a91e6d14ce29984a50a693fce0548ff2a0bb030c7f9c17d1fe6416e74380e2a0b307bc153472f8226179c0ae872f04b51bde37b80e2a0af0f44204505583023fca829c45508ae2b1a828c11d04d10ebe1d787718ee21eaa827c1250815413608d840aa097030c06089c89fdb3fb41e8867f087d412616f82dd0879411e2f3825a9fdb0f4421e840906d2048a3b7cfed0edd41160a08178a0873e6c0724a398c5e18b451c504188c23eda81fc11b1e3140f61e88eb0a07706d40f1503981561b5e36b874aa06f1b043a150358c8a07dc153500b857a402a0c7c18f092540ce1b0848d0916057c33a844087f31ccc09d862d02ba0fe4212420d9e1a0832818c119025d11e63548478a05f054c0a88bf0a05b2f5c5d581cf176940ae3c887a6a05311a424550278186038a812c46d074d408e359848aa0433f9c1744f378aa63cda80fc4db0a6140760f78f448def3a1437b501b8f221db280cc6b70921405e287806f1f29405633b867f0cc5404e354863d0cc540462f8868ca01f0d4c806c56d075d402e32082a50b4f169c34650098ada083a803c5170d821bfa802c73b0f5a1222801c54503f9400632282a69fff0f4421f867f08113ff631d845f0cc53fee35d8ff98dfa3b2279bc0c10ace3cda7fbc0c101c53fd623584909fe7115434a84869fe31eac3ed8e850f4a3c3406085671dea1fe40ea80e48f8311f43e04fef8eb61eaa7f6c78308013fae1e88f389fd31b043e44fe78e0e1d2a7f2ce8709113f8e78686d89fc318d41a984269fbf07cc2a44ea59d0609ba221c3d91d4902ce3238442815b02cc05680289fbb0f442214fdb85f23f662f3811308013f5e08c826c9f5b15947d64fd58b8a19727e9c13d084d3f460b1817102593f3e02d81c69f9b13d40e34fcb88d6122a7e4c565075d3f1e03780e49f8b13fc18e4fc388ce063c2464fc18276114431684269f7f076c5ec4fbd899e3dfc76b855a9f770d9404f4fb985ee0d1a7dbc3610cdb051c32384408b13119c24545838b1219b42c14fb5831e3a827d9c2ed074d3ec636f873a9f5f1eb43904fad81860eba7d5c7db0b0d3ea62b282f907611f8639e87e09f4f1aec3a04479831e11e27d2c6f901053e8e2b285869f43121c7cfc7ad0fbd3e7679780e49f371dac36c4f998a1e3bd27cbc4f51ead3e560728f939e5e161a7c5c77b0e8d3e2631684249eeb05c40994f619e663d3674380e49e8f063475047198e321bea37cc05700b205e2363c6c70df13a267448f329e7b05743dd4f3781c61614797c6e10fc13c8e2b983ba9e3713447c44f198616102a78ac62d0fb93c2e06180e49df31a5422a848482230af40884eaf88e23aba760c2d11d813a562628e949ddb0afc7a64eeb83363c8a774c1811e153b9e16e8f1a9dc3067c7b04ed3805e0432759c4d31d75201e2658ed2900b0acc77448039dda3baa247c2bd1f1511e623c848e900311ec7ba47ff871e3cda3fec0331e791fee31c8ee08d93022c36447f985723d1a3f9c1951e5d0bae16882ea8fdb0b4478a47e78a7a3c623eec4731df11ebe01d8eb28f47134c76441ad832a06b23cbc6a31dcd19863528660834f06540d342c585660b12107c2b9041d07a60cc81e883db06640f641eb833207aa243c471090d0c061698300860f0b4c183425d856e0972108c2b90421082e15c820a86bb0b541ae420d8572083211ac19b04690b9e16882e68e7f00f417243cd85ae0f32181c2d306050c16169830486130b4c18443c985ae0f221e5c2d70795108e2398422884f11cc21343af88ee0eba37ac73f0de91cf639f873c8e1f1cfc38746e18e7e1b820aec7af02b91bb63d786ec8ed31ebc3b447738f5e1dca399c7af0f2d1b7e3d786de801b1ccc00647078e661c1a36bc7330dad1b5639986d48e571ccc39546c78f461b1a3d0c7a30f411e2e3d1878a8efb1e8c3be47db8fba1f6a3b8c7dd0ee11d6e3ee875a8e3f1f7438f47838fe61e0a3acc7f30eb11f4e3ff87fc8f231ffc3c847678ffe1d9a3dcc8030f711e3e401878e8f03200c3c0476b90061daa398c8030e611ef63e987e68f3f1f4c3cf47898fa61e223cec7ed0f391d863f687608f0f1fec3c347b38ff21eca35dc7f90d751dd63fc87748ce7201433947bb900e19ca3dcc8010ce5128e3dc84a28f6b1ed425147b38f66128a37dc7bd09451be63dd84a282bb1be40ae46f78dee057237ac6fb02b91b2e37a815c801b1b2c00646c78d8e0032361c6c300191afe35f800c8d771aec00641af832a132c0d74297856a0a5a212c47308490ffe23a83fe880311d420043b188ee0ec21afc2d506bd0d6e16a835a879f0b5c1e7448588e21212241c47109053dce15e8f729d4b11ec752449388f2124a166c2bb05993d5e0cf8f569e7311f479c4f5d83423d727aac2bd1ea93e461448f489e2313fc7884f33830a3ca2772c6a31dc91b7629e8f3281a7034c36e4f178b5a3c5a778c2dd1de13ad61688eb49eff133c7664f0385ba3c0a76ec2d31db93a9e16c8ea69d3f0af474f421f8582087a1dec47f07790bd616c82f4887711ec21d437d85ba0df21bbc2dd06ed) (ReplayFast.packedGroup 6 0xa0c09745a18b420f723f7c7810fdd453600082e8a11342241e64f25832a1ebc79287e69ef31d4c3824ed580623b52599cb5f08fa11fc7bc8b32a29701040758082a2930f741f6514780760432841c05121053a260c28e88a1ab066426190d4a28b03fc2cd86fa8a97152c2895143a06e0b9a8a0c25f03852bbe577844b15e944fe0d2913d8142081a89dc0ff046944e681b82e8a26f0ccc3f64ed589923b521e3c6bb078e1eca89ac3c305fa1aea899c0c3030a3f967f280e49d9b132476651318d7a1dd41e683cb093a0d4c18046c38ef61b0a897cf6b0c211b2e3c186caa25b14e41c3842106b544ae23e847f00ba0cfc18c5129870a3b1a893c4b707b93cb6796874aa24b02742a3837ca24711f423d8f16a12300fc8488ec69f0304347c085baa013031480451218302447e8408486a23b10640bac7870e85059e0ba81670259446e350856503063eae7d582c4a2331a7c79990819f3e161a7d5cfab0e7101de8408076a22f104c20a898e9e2f0b7c78b511580ba0c62889c647028e0a9a59ac4cd16693f160338fc4a2231ab431346298d4e18a2790c0f90b3204347908234a21f40dc28a510d865e131c30381d30a2d442e27a90f8a213084c0e3510789e60c6a882c77d0e51440e356861f22031a142c750ff8c7610ea87ec5b50aa6144a87dc54706f543d6044853921e90d7629c835ca1f3097c0e450f78c7a197a87ac38906b9419e3bf8f2d8dd204325c7cf2d1efd2d661c782e696af19fc33b8b558bb2197a5a1c09b013a0a9a5a0c5f920cd2c5e18b831f00ba0d3a58ac1f502860a82393c0ff046a2c4c764471580760a4c07c81ed0e2a3a5c39386fd046a12647644071964601c458b8b1504a52cfe5b7832f16f52c5601f84d51d921c143738b15163203e40864b1589aa00fc58a8ec90e0a1b9c0a88b4107c243bc59f4b3981f2428a597c4d5007e3b2258bcb2300e22c5c01d8b2f1d92133c5ab4b2f96722c5c595c0f9164300ec7964b138e461bf2588c0ff0b360f3a587c3830a72156a583c00904691fde39e87f6960b1ef43e646fb846a1cac37d4afd8d3a0b124ebc9df0556275a038c07115fa2c8a581c6bb0dc52bf65888b0715fa42ec5818b0f040a2c12587cb0f01f600f475d90b30fd12c3e1028b0e962309245894b07840a2c4257ec07115fa13445908b03840a2c1a57ec07115fa2c0c5978b13840a2c4a581c4cd04922caa57ecb2104922d62038cb3100e213542698b59048e2d0c58b81cb00762d5479681a680e32bf40388b0316312e360d2825496a712c425485309697004c01080b8966b3b1c75e8556960700fc5818b5521452c0e85d82bd057e2cd42c885970486004c079801b007e2cc43db810d06421b940418703160607340d54b35807e42ec3f98b8d1d6642940d7407196322cc459a81cb01b62bf401f81ab0e0a1b9c369807116a62d2a5aac0f3171d2d4e85d80eb21de2c0a5a5cb31007e072c0d587050dce42ec8778b0e966b2d1485d824707d92bf685d8b31160e2d4c58b803b166a2d2c0d581cd15f92d2e07d8f2c95fb03ac57e407180a201c259acb57007642ec5a982bd057e3b2437e87030e023a5c3de87cb1d762d642d18243002600840a880b916aa0dfc1cd8b4b21e6080459a50f38a76156c15786dc9d77165c75d50f1845614ba877c0fb0219201e29d8806a1db1c1c0d450eb83523b5e76b8556a1d302d411640038526000a873c4e70a29439632a8ea2a1c712dc0fe4b8f81f60af415f90bb0486168c5c750e18d7a1d0417447198a7a1c6436e40a5814a1aea84bc17302ca04aa598cb31212e426a2a6c54d0f653c0e15e82bf0582070c00d8243096207121d4c05300e90c1625784e51e060ea418240ab810e02aa86fc6c10a29437601f90210355436e19680530062420a86cc2bd0582435e2a3809d03f9435629d87b2a1a72dd40a78b18a1a33e0476950bd898a42f2867c3cd219b1dec3a850078992401c0d64eab81f23aaa85ec5992179432e3be8704a1931a0c0b683e307ca10fa751c4cf1d923b5c75150c7803202e2862cec7213a1d2a861c4e70601430602e831ca17f022c29e835ea17b18042dc50bb857a0afc85cc1090b5a090a85bc343216b011417a4f3d8f961552001c003000a07b474682348c9b193479e50b38dce0432858c10d1f0216e279fc53b1e7d42be19882e89d57043475581aca15b0cb42738053060d42ae01d810d1d5606aa837c03f20dd42a62cd80ff0799429e2dc90a58f7a1c0a851c10d0dca1c0c76450a18b3216e284fc4d30b321fae2dc87eb213b1c1c764509b82e605940965099851a04ba84bc2bf0582425602d81c28f73159c2c2462f856a18bc3dc5093807e0b8c848cfe70355169e2d585a6834f00ec0d3508f89ba3a9a846c18d0236124433b840aa1171acc7a3500d818a4032844c77b0945421e08d812ca10b025c04683a0875f061406183af0911420e03a90819db206aa1a4c503069103260a38647087d031e06380c9005141fe03e807900513fd63548ff4a0fb3ec4162446b88d641f280cc191203141f63548662a0f71a542248486a0f3111c1a98e3ea0ef1abc7505075830a409a839c185091141c62f3811304b941be26a82e8a0db3a0c014823904d941ae285899e97e705440a98bf29f4714347d15069a0d241ac2088aa508922aca835c455153d))) (q (q (ReplayFast.packedGroup 6 0x9e44f1526392d2252c13b89a0973b30040e68c0c80ab01543634b97972e073c5ce5261980207545fa5021965e135401f9020a2f7334c0ea8d2c9fcf2cbc7f3917aa4bf095412f82529db300c40398ed91d91497632f83e50cc5496e2648e7aa4b313342638d2ca4af132426784d51c2d495627c81c6a4a7346c1c18d0aa4a316642dd524f8b2e16ea926c2ab12b1492e13d8a44a4932f4c0ed8d14a48f46544d2524392d20aac4ab511f8d3e447a88bcbd31a2a07346b4497592f625dc20889749327445c4c94d3d9a7a490a922d24503ba07446b652459bc607546a84d3da48a34f45d5524583a2075c66552439aa233bc0e68bc0a483378c6a881d5178140b6920902c9a7b072c5da4acb8a22143c5654cdf99be07540ed8cc299bf337c0e68d3ca48349040ea81db1995490668c81cd1ad948fe26184cd1c1d3a8e01d8ea2a47b1334680523b80a601446b045d98bb2138a91cc69f210148de3b8900ca43b1a7490e82c4a46b46b42859080a467142c2c352318d420b12849c4d521253e7e7cf8582a45f4014772522d8b9e1882915c16102e203c2914c2db05b20d1a51ec2b1055628f2913c10907d94896316813b08a21092911c24304a5290e15882ab1485472e1e991caa443486448a521f82d205c404f8e808cbb118c32e521d8fee183a90dc3531895486615882af11f1406622d9018a42f010405c51d9a3b2298290acde30c02379a909cddf16ab39843018e5c81bf037c24348a18d0222845aa8f6ea25f1a6c2f08411225d478611b91e10549466e8cd8ea0a42306148c4520f82be1242906c6810cf2197a8a4c4612291482e00a80230171431e00790c6a277166489d4fd58d0219e47ea466b806e19aa904c2371629093e2e3823b049d481e0fa809ea40b37bc618838f1ba53fbe7f78338993700fc01d8c9aa40728641578a82a403112c52c51ff85620aac51a431f89ee0c7a8fec0cd076d47ee34d869d14fd47e62258a7aa3ef0f5420451f597a6389c1968e5ca3e73c5c1f551f197a637fc1938e26a3df2f4c6ff83331cb947b627b8316a3d72a1c1578a1aa3bb112c53e48a18b8e3d8a091c4050245226e2d191dc80ef133c03b48999142226c8f584111131228645088c6a3d7105444d49bd882a10444de48a1917e103c450489b9176104c44d51e9854a07f2524c41508222922560c45708a22b02822c5d72089479e29f837895cb023c0468178932726842078992953b2a74572840f155d2a7620a841115394796208811323b5478e11b8f5523c305a413651df85be0b641f351dd8b5a0fb28edc44b02763aba8ecc45114b1475e230843e962f2c5c1a251d58ee61cea8e9c4ef0a5d471e13f91c6824309b41358121038d45160cd9144a3a3067c0d1826aa39f13bc29645778af615da8e6c23f0549472e20284bea39337b46e8838f1859101616f82db080916b60d182df0b5a12fa8e3c23b1fad04f631a813d084919ae26781aa8c2716b41f641238246102a1e9c3d31e71183e309866b0c1d47161e98404a38739746ff83251c4d3f867f091c1a036403a3b7c0c502260be42f3876ea37f144419d51bd8d3612228ddc2371d6d09c6092827087ff044c1ff51b98cf21a1430f51b78d3626928dacc570c06316a8d9cb9b18ae0ccc61a51b182be10fa3b7c76f076146be0b482708d7f1b3c35f51ad8d3e12228d5c45f088146a6396825ca34f2eac67c83331a3146962739006a34700fc7634077806201da8d0c3291be9467e3ad833aa33b04941374f3d807e06aa743cf3d0e01037e74380dea33705842055199865638aa5f0ce7518c20e3c7074bcd8ba2187a5e4d19917c22f341918bc8a33346646fa832b1c21466619383311c692d56340867916a9465e13c89e4a32b25ac13b894c9a23018c0e44c0399fe300c1c28d10a3131a6c8c451939a2a33e41988baa957b2b2c2088abca323019c0e347ed87061fb28c7cebd05d546361918d029fdf3fbc244475b8eb61fd28c5ce970fcd462620a912fa25e12228c3c5e30c21441e1a0805d220d33de7b5848897f72fec67b838917f12fee1c7838317f5461602e831aa307166407c8234a21f443c17351818952129412f90f90036090a8a2c2d7228943ae26790ea8e4f166c3934b8f806e2e3a38cc2d50e311cbe23a872e9d8313347604eab80763aaa773c2c11dcd45760c2915ca2ff00dc0d5517d807606aa894c039225118a615e8628a21b13a48864b0f899a2c3a807c0c5201d3f8609e8fe09fef060c7fb4ef385723bca8bdc4d522f511ae31e846a8fff119c24642d185a21ffa3fec2d10ff91f9e0cc87e68f5f06543d74f918d563e428bdc03f05cd45e627384e91ac121b68bc82b1055621b28bcc855055e224a89bc4c7226d431626a90c4a2ef021c8bac53b03d545ce26890aea2e310a41bd504f8bf2413a8b7c4ef09e21a32884c4f5221142de26c90b6a2db1364753516b8bc6096a8b4c1ef2225459e2438771076114ae25984ab0a5501960328318a2cb0a040e25163864a340a8b0cbbb17362f647938baa8c1b1044306479d8f3a1de28afc9cf018224aa2bbc577097d40ce22e9032a2bb030482d8f32900b1a8c402515b818615941d85159813610c41bd50c5807e4312822c6790d02197223dc47b2089455e2ea8624a2ab159488c460d8d3618328a9c3e516f145461fa90a8a29f) (ReplayFast.packedGroup 6 0x35f478984cb0b2e021c5c78ce3263e4d3c6d8833d1b864d463008656a69f0b5c02983f5269700343bf83cca1134d14253853707120e441bf8dc107ca0f7c5df8db51b7e36f46e390b7216a0cfc2a382d701f6132c2cb8dc31b623c4c1fa84e721114d161c4839106fe4d2c9a2534d81523b629a5c3911b820f9407d803507120dfc6da8dc706f6107c1e7d067079d4d2607d8b8e814b03ec16b8035032a1ebc05286fca68f1b540548072a68b37046da91711b794d0e0b8816300fe04b29a0c5ef25853ec67d880e08e23156c38886dca6171ac4985502b8302112c794902b08494cfe1f28252a02311f480852b58b4e090a858c3f122e20fb232bc59701f642c2073c219038d0386070815701cd16ce34c87370e721fc43ed92b50c21153e2d9854f0cad410e061904322b54cf6243902b084d40de0618f088ffb40dc3fe51e58d3647928e6c64123993e7e7cf8f32a67709ec77253398ace420634f908125794cd699a8c5aa66f21e443a8028846703fc11941a9899206a299ace07071e39b2999ce03071e39a2998c1a1033a081a997c38f1a354cb6360910ca657397c71e838918a54ca625784a70a594c9e25984ab0a5916860d085a0a64b413c8599134a64708e4134532189b213cc19e8530a63f012427082f49d57073c755531d899e3b5c335531b855e284a98cc4e90a294c5e13f8eec8edf15b43b753158a76156a02ac19700a90f3e2cb83cea6270e6402380b88283050408553119d2e07aa2e8c5d10b8212fa2bec2c10afa1a3218bc4f3062d4c060a29300a5df0104977530f88ce3182595cb2b034d4c360a3864705494c2e1478f48a61313cc86053078fee182a982c39b1de14afe33c8677257d4c0e147822ca07f0c2c81f868507694c060a08028a5670a34098520f8ae6474a8d5d2b3097d40a635490288af70c342bd83ba8167051c05946438d52117c90791aa8c7f18fc32184bea5ff03341dd45f189e217c425f52fd89e614c297dc21321651e8e01b87a28f371dec979435b86b61e6c22c52f98d5a163a97bc45b18c14bd6022833f25413ae629c8eb8a5e7165c239847507911e7623984750b2e11643ce83c888b311cc2388458a5e31dfc38387aea5df024c0144f8b88e611d42cb8f8b05d5116632784589f173e2c1e452ed8832014c3c286bd06054bae23a847108324b843ba8784a5d31e243a852e7811a024c747435b88ee11cc29c835aa18711dc23a90c2a5cb1e2420c52e383b245f2748ce9125c311cc23a80fb07951e6e3a6879aa5bf17b479c52dd80a60c0a119c59b04654b6e29c835ea5b319442658554a01b031480652d78086016c04142bf857e17bc34650fb813a43ea630c18d0919310e291851d097d30e661c8c43064a318296ac5f508154b4e25784a70a611fae26987ea8b3f16a42d2868c8b3b167c2ce868ca5a314a42c74fc783063f1a967c56d036e1fe2917c6a3030e48ba966c5eb0bd212fa965c2f720c54b262b28584a0fb060c83e52c78306030c35085651f294b161468532a5870a1c77652c1888a201295fc30b1e3205c41dd507da0fa039295dc52125754af634f9072a577149c78252b98616418a38dc50d0d32030477a871b1de54ade34c90730f521eac3f887db0c124ad63388586a567008c1bd52b18bda102a957c6af09154ab62b380c1202d4a4e27d868c8b43067c10f431987e216841f4406180c20c62919c699246540362b6900d25260842955d07d01c54aa62d18242a54f020c02b805d07754a9618b92a3863a018474752a180ba020a94fc54306e94a7633a867f0c454a6e28f85251e0948d634c9234859b062c16652998bb6199294bc5cf0cc9401634e81871dca105480252958a46147478252938ee61c8283bc18d20ed448634f9120a523254c155895e942b28541578a6ca51f25bc1578950a40728f4901528d9506114453b528b88a2268a943caad0562293292cc50f0b0542be01790ae9d77132c75d4f5983ea3d628fdc4d524b1471e34c91faa35718ec8d551c58be247128b9c03322e546763578fb4a32317cc8e343d38be20f4a89ac5f9233942ce27f9190878f0b5c1e343f988e60fe237dc2d32269066e0cd86faa09303ec8594feda0923fb24fcc5db04a925264a489f9250e297a4fcc27504f627e2943c27913bd48e691c91ac928f251c943827904f62772944c46d0bb60fc24bac99312e94a1e4f7827514a14a1694281d903a6333a942cd27039635d2941cde31aa2073c67752819bca30a41c78dcea4ff3af4171527d89de1364297527b83c61c2c39b4a3194ba0aac518495592aa0aac4b05279839e315a938d2711be60ca4701527785263c8293ac099053204140a45273824e05e2938c323065e38aa937c30b209d42960d490a50b7931f602d925498e705a421f4437813610dc0a447538ea61fa25fccbf9029a31cc63e81cf193949b601e803f18e9301e6ab81cf1c052fe66038bf9039e30ea7c3c4d1007a3e1c2de5265a4ca49ae13a827b140d49a6537841315013e860c4922b025928be1558a2e89f313e40e249d9855627624bdc69f1f4216124a3c95f12f609dc4a35267846e3dca926d24d12d545ee4af880512ed25264c2896104ee2522760c38f1d813bfe6b78eff17b12ede4b0880513012ec65d88d791a5a07345f24bb1a2f62ec40e78bb6a2f7076c8bd52659502)) (q (ReplayFast.packedGroup 6 0x2f4c91486f3059e09fc1e2d2291bbe20b40eb8d14859f00cc416880b059e0b6416d82df040a07fc321876d0f221fb46f48dd9185a47246f68d8109ce021c89b8741078a43523f6c24b1ec91e4616c82df1bd6092c1f6476d85b20b740ee81d11b42392c73a8d75247e1fb47bd87410412462a379d229003e0b642598bc7105a1bcc6e881dd03a2383c6ac864303911bce41684ab05b212cc13f828d097a14c46ac81d51c1d190e25584b30a5e14c411292c2888f159c2b2840590824d6c45443278cfe197a062c3271881009e20280c5112a009c00f802505b2005c16e86f3088e190c99b46f385b60b748fe4447818a2254223888508c643fa223c6f310fa22241a4883f088e0d4c807876d0ed61e443d287dd0cd2335a379c405018a11e444a4405869208b40628895003e005c0138025080a4cdc16c82dd0c8711b41cf44058de620543218889030a101422280c5112a1a9c1a4883f10e222148078fe10ed6215c3d2863d090e197c34d85cd112121c606291de8c8710140628469112910161bf80c5112a43fc4429365080a21f43218888909b03040c280e28de74d9443e462f8142038a202c2dd26ca41e443e43fd8a520d121f3c18520b6121a062c879018a4c3c44440c587fa0314448869116820d2441f82b905ba0b7c238818108aa0f9c24287a50f5a1eec317935e87fb0d2441f82db05ba157c2b683b510f90f9e2088827110103160628349107e0ae48e0888908e21a540c08455080a22041f38885027618b44268ff507f221c43ef888d10fa15b41fbc7bb07ee0ff43798424911b0b6416d82dd068a0ed428185290abe161c446484d880a22041a4883f0572476c089884d258717bc7bd92c2818b0d2441f82db05ba0304062935d10290f9e43c82d905be11842ea83e6a38321e4357858890f321e41a4883f05b60b7416f82af10ae02cc8e0887d26ca223429a91fd10294706442887908ae0d2441f835323823c529b2c2db05ba4d629aed1fd10f90d2611183489f2b1a647ca52619d0a1eac2434f95818615942868f9492f706144bd4b9da4c2076c5ce523582be3bf290dc3831c7d0d2611083489f3b49640378f9ca1ff0b7416f90fea0373f2480d87dc96830b6c16f85e30bc221345a08880a3bf118c44a4349844a0d227fac2df082a103c44892df1101190e43c8815004a005c16e864301722214054921a9f37105491a482785b60b7c2f6c11b080d0d261a48826880b17b42024349a6b621f44468565102a030c16c82db1fea3e6c44a869323be05f407290170dbe21c43ef83490b0d477e7fa91df10293e6e7fa888d102a3e6c442936523bf01bc91488709f373fd4446881526b621f416c82db1f3601bc438902911120d2c281932722aa11148ef4f9b911a4d6c43e856501863e6a7fac88d102a4d6c43e85650186007c00b806b01064d7444a9365110a3e6e9b38889031a3fd443c817d06a603947cd8fc8a6cf061434f80e51d0a1b7c3d587df1e66161c222850d1122477e2e691dea6cb0b7416f863b08761114232845f10f222249b1c0a91d114d769ae936185b20b6c9938344a6bb4d6c9ae887ca6b715fc9ad535d80d64d7483b8888a6bf215c31680b311094d76061818501ca3a143d59054a6b70b6c16e80d707794d662b983b49fc741d47f190088ccf035c3334c03850e40c25fdcbfb18054d5e1bf90c4a6ab00240865353a18a373a3adc75b06712e9e09c8ba6a6a313ec2fc90c085070a0c7b652078286481a7f7c69f0a1610547f75347882a14447f7534581360df21f7c43507dd3fb62308feca3d747ac520c2ab0562290292bc3d507d147de2f691f699ff1a1433c86268b97495c8fd8cff098633f22dfc5bf0b9612fa86fc6ff0936437a972c2c1019e026c0bc524f823e10228dec6ab21ed43f63609318a1bb4ccc62b503985a200e481c50ad885211ba844c46f08520fb2832ca5b0822295a7d4cfa91c79234e46a827711a540ae4b4827712953ea61c28c52960f0a4c58381ec9b63135486e4d1183de087a675c13b20553386061840f1f521dc495e4cd78302112c2434ba78c6a40aa5c7d1ad0f521d648324755830a46f23a8c1191a2109c62fc82708a9b01442a643c580a60b5c35e86bb078a42b22dac1ff043d15360e8807480e70e3c0398daa8a97006400880828947150c217837a8943148c966449da5ca1d42052c42f253d002e1fa84e705a618042cb84a30016001c18387510d7a1d3c3de87bf0f6a152c2da407399220dfc250801100e6029424e82f509b2370a24ecdc3067a36c2052c4c30722029401a8dc107ca371c9a88dbe85ff0f7c6de40a5893a36f2039c37f0eaa0f7c5c780a505fe4c7c0398dbd064203ec6df84a38b2e139c26583f50c020f343bb87750d821f8c87e407386fe36f46df80731b8642dc5df42ff971e132c3aa83df05a612841c4837f19ca339c67080fb0b2e0fd4039809d079a2e9c66b877b216e066429d84a309ce33aa052cb8f0eaa0f7c16981950f5e1bf438187750f7a36f407d8597014a153417f83cc8a9b132c2cb854d249d2e3e3aa83e51b8d1d561c88dc089430e445c7849d87be3702039c0fb05ae00d4029832b07ea4224250849d060e1d5436a800d014601ca844c0fb006a014c1fa83cd268e1dfa5c7d089268a00d41c4839106fe37046da8dbd07ca151c07d8dc71b7e) (ReplayFast.packedGroup 6 0x34dc1c190c4884b06740cf8425199512e600b84bb095a12e425a86ee884b005c29d819d0342081c05082a9052212ec0d184ad0972067c25a84cf084a35246a683e51a862cbc37e8e970dba3514377c39b2355109615488791106068c0d082a1026e0a8c3158291116a10943cc86ef02aa00ec59c48b58b36000c39348b38562212a458c2b1104522be2d88252915b068c0cf81a105460a8433f91ae8507068c0cf828291574c2c29648a98a1a161a453c46d2531226613f81a3033e3db241ec11b2561168634f85651f2641d21fcc5a107f220f411088228b430aac41e83f90b42207a1fcc83d044a0fe244acc0924f22ff2442c3870722312a440c1a3033a067c6a38ce3039e370a43fc0c320f92176229880487f320f411083f887f70bb41a243f9907a0fe444585a1055621a21fcc89507f220f444285a12662028444b83fb110e1bde155886687f721b4238818510ba21ec42a80c320ea04e415a86d91d0a1bdc3b587ab021e456c79992bd05ee0fec222887f202a102a42ec2ab0346067c42f90751d0a1ce4772888110b9225e40982ab10212256111883c911b35546f781cf19e91ffe0c1923087f322340d0819f107a19e410f81630ffe0fe2448c27b0a1a0f0a446c58907f116860d181a105420a8c0b586810b410fe61fc883c91132e745cb8b9490bb09d442e43f984460fe2442c0d70afe1682423c353203520f60d1819d04a621e441e85db0562211a440c2731ed909ae13582690cee21f60b08efc90f30a240d1819d04990aa60a382a890c7068c0d08f7290bb0aac42448598af2087a42bc69d20f921062868840854b19fc33b92350549211634d9186908715fc8f34841830e20be2b283c2904f2ab42288aa0903b3f1440dd3511dd918be02280828a5747c4317852b06462f2a40bc0b90082421a3c8c0170c82191462146f388da1992363c81f102201bc42c405589da015235fcbd5065638a2317cbc50a570cac1988df2890b06040bf817d121d0aa60d181a10c8e0aa2202c3d125bd0ff60bf817d10250fe6905933087871a847d543498d4a48b217dc69509090b7631e8f6285b71afc03a42d98a123b3a159c2771dc9063e17d83c30d8d02ce28882792421009e31783a4804b06147a6401f846e093200bc01f0f22063c41380171122226200bc01705b20b6c1a28891264d005e16c82db07fa005c42b8827004e02cc050802505ba0d241598411116611b4468936520ba22e2159c18f104e009c23a8445115e0acc46388450bc203049b288b708da11842b688cb11861a44316817d07f21eea16ec18f05ba22bc23682b111950b764138027082222cc2368404804b063c41382dd004d005e42b80b3004a005c16fc37f01710b7640d84111039063e05982dd031e009400b846701710b76413802705b60b7416f86f30a5611a440b8413119a23442a988bd115620661918e36902f1bcc23488a705622202379c2df26c10b7616e82df88ce02cc0128017233a02e216ec2dd08ce22ca16ec827004e02cc2098467004a005c05c8857112d009e40b802705ba02cc012801708da20ba16ec84101661bcc05a88c105ba0b7c43146f3902e009c42088bb0692210c05980a1088a20648ae86f29083205c440482f844e02e240bc81708d2225240bc8bb112222fc417827b258120562cd84aa888f05a40974405856223420bac17505c90e162868e98816721f41c280b285670acc15c834910890fde0f38206816722141fb887d05b20b7c45784111166205445a846f05ba0b7c05982af10b90fde43e8885070a2104234887d111222148458385116a215c40b88b1088e1a4c22d88ad0c5a101423a844502fa04ec1fc83f6880b030c0608404870b0b6416d82df070a22a443c8389168230da1c2c2db05be22f4446838518ba0fd4624488990fa22245e3841308ce41dc4594bc788ce225a5a0c3f5186521e616c82db05ba0b7c43c48a9871e0e0c45448bd85b20b6c16f8e0b07ea37d2455c2d905b60cbc8d0484185660ae41a4884091530b6c16e82df187e0fd4626487d904e21f244ac2b1118122462ea8f64911b0b6c16e82df1c8e0fd4710488985b20b7477b48819c36009a43ec87d110222ac442c2d905ba0e82440c2dd05be0dfc44088c110c711bc05982af10c522062ed8f6490fb0b6416e84671dee22aa43ccdf907ea37c2438c6a521ed215e0409228907f02a48ae48158b9a0fb2406c3531e291bee2f786228de708a445e416f82de1a32321c4d51e790b3e2f7826a803f190c16782dd003e12ce0a68caa895703fc1afc293046a3a3436e42cf859e133472f42cf803e028416c82dd07420b3c72f801f06be43d43a6874122510d7e16d8e270a72007c1c284ab05b212cc16f835f0642470c17c88ab25be14c21afc385101a022401c82e70e821d341af86fb104e22aa167c2df1ca1007e00f820518a5007e37982d905b6470c3798321059e007c25584b3002e2052416c195006e02247fd4815a1e2020a405c4d521211fb634a91da8f230b6416f83e88edb3fc408846f38c86408468a464385b237fa25ec031099e3b5c0d543c58a720e0c2ab42cf85b20b6c8f886f324520b6416e82cf097a2f4c32183c5040a0e847d48896878b12ac91484b30a622f4c14683c48c87190c4168d7503a207343c88d268c8720b40ed81dd03aa354c3f68cce859f)))) (q (q (q (ReplayFast.packedGroup 6 0x448c5c588c716792c3e37f86c121cd2b0e07d90669543166c11a48d1868e13cc29648cf8426081a466c4a90a59232e1ce916c9193225c1ef8b78918f13447c148c584f6290a461cfcd044a3d9a460cf1707d922fe01881cd210522f61978db09177225c8a948b9866236c245bc05b221522ce19488b28e7f00f4796873e916b1dd48a848b387ea228486690a8916313d429748af852622d2456c22b0c5d22ae10f822c91430fd476e489b89a6494244cc41508222a7a44bc1511639224e2dd849f1da1223e75a803d1e590e162f086990709222e225845515850fbe21783ee90fb174431143ff8bce0ffa152c27d054a4784136867510f9221e04c812924e5220e1768aac9103166426586510a7616ec3f18e970e462c1a43dd113048521e634985530f7121d634f858690df01ac098486d8182213a435c1631d4120fe229883e90d30f442034867831a04b2432c323188d2186377812c90bf149c29084be90b70354014485584fe40c2429c1f716ae12fa428c13b03024cf2427c1851ec1000600080070219212e11290d6909312d427a84f300d200a2310c6850cf2188228dc45b0922058482b45198a36125428c45bf805e01d227bc4f72525005e00b85be8943005c25045d1802e1742420c01725dd18fe00b863e8be3005c2f8483b802e4c0241ac017257520ce00b92949063005c9664823802e3a9240fc0172535204e00b8c429023005c90f480f802e22822bbc0170aed203600b907e818f005c0634809802e41b23cbc0171e8502b600b80ac8e5f005c7b7471f802e3c7a38cc0171e091bde00b8e828ddf005c7404029802e00a225fc017097d16a62d4842b07b91b2600b8ea90a8a1742363c03b21451aa60e78e688ce714342d9465d81f216640cd462b810242d22b5c03905c915a660281cf186105be0b6816e850712a414144bb83060b1225cc27b10811136226880c8167178c05944ad8c76197223cc0c31f8d109e207876e884b132497143fd81264c4a08ec11d26450ace00b820907f23df2154d14907e1037e0c280de850712c444d423183321c62106c2b70e5d082e69c81cd177503360668e8e802b082c15484790029082e15480150d5206740d082071f96482a0c9c6a91ff9005643c8193034606841548f73110e005444583f9033a081c050820b016a225c167915c841706740d0820707f2159c0cf820b241644840758503205a208a0c9c1a1033a081c0d181a105523dcc37b801504620fe405082ab10d2064c44b842522ba0acc222929710d5064e0d181a105523dcc05a885b103e114c06ec275100900561188015034606841548f73033a08a41158207112e028490582830dee060c1bf83f901820aac40f81b704ea1e5c39b873b0e6a1cb436f87331e1a41c406e90750ff22184363885f0d9219bc81f819304190a0e115819d03420aa4103920b06fe08a42c08231002a068c7b9864b07f2008c0cf888710aa208c14981b71a96331424b87c70fa21d343838b2f1a864c4c1ce8d451a92112c85f423184620a0c1fe82291132212a141c231109e0a0c44343fd84620ff4428828311150ff61188015034606841548f7307f2159c43c88550526208c1fe820b2242140c44042cf888a4a62118c1a10552068c7b982ab11322122106c36110c9082e22988748327112c3ee4015802a08a400a82a907f2064c4198835044e1a7c4078f2b0e421eb47998cd7088a20c40e8c63b0375064e00a819d095a067c25a81a119b634e40e788ab1b3500561fc8209033a067c0d081d1041a208c4438015045a0ff444588750ace114c890850319be081c0758bba802b208c15483f9033a068400a86a70456204c10380a11fc621ec2b98193111e4b44953886f00de2eea0c9c22b033a0684154820724160dfc1fc88130182160423888091046192c15c81a30326067c34d8899109606dc2f18d331a7e330c10582950462125c267871f0ce61f1c2b4856b0f65083615581d1834606841548f7310ce068c0d082a91ee6083442a83f9041208b40d181a105523dcc40f83f9102203040c0819d0d4e081c0508fe310be15cc213820b036e2124167873b0dbe03740e681d104fe3362167c1a3033e3b9499d8273059e21aa213c81f07f2204406087211e1a1b7c39a80dd26761b1c968886a841b068c0d082a91ee621541fc822b10d2207c10683fd10b508362b3818108a63ca489088050f4a074c10644258e761b7c1fc819d034244f47fb42a9855221e443643fd87f208240ce81a121d2081a154c8790346068415482a3054222b43158675026e057c1fe88931076214c462827502fe109425c86ef084d12e63cc873d1dca48c44648493119d10961fc83fd107622b442981b710f2068c0d082a1055223140af82a30cea0a440ce819f06a2081c37784250976334425c8e970f8e2c3c99f8cc6897710940d18291033a220c45784ba9107133c1fc8209033e1b7429e8e970dfa1f1c2aa8ec90b0200c411680eb17691bbe222844b0922232225cc19d033e068466186dd19910ff61fc8879034222c445688b3036e0aa40ce82b1110611441fe8207084b0aa40d1819d033e06846698d4b1a7e35dc25c8d650a7a022c38a8c8487fb0aa443c82b1110611440d0819d0ca2081c25d842507fa08ac05a888b0aa621d225dc2a9033a067c0d08cc31a7635041f284b91a6a) (ReplayFast.packedGroup 6 0x15c00d804d06fe1b2c5b38b6b1ace32bc6ee8e571c4a31443028539099613b40448035110608b42c085570f8e1f343a687b30d761ef487a85930b2a03d407b85bd075a0eac3264883853e089410f81ef0a5e07fc2588cd88e2b3bb49a084f10a611b2e2cb8343216e022c1ce84d9096a016c026837f032e1b2c29c84cb087213945bc852f0bfa16042ab87cd0f7a16e2365c2d5196e316430fc0fb011200d458190ee8873065c2cb82d50a72132c5a087b30b021f8c29985fd0b71065e0ca81970332332c0ff8d3886cf441c25a808b216e0e5c1ef83e506fe0aec1608b31032e01e41168581170e2d6c5c08b6916c613b45a0408b896a01e4045429f8b16474a147c54306f9022e045828d06cd022e26c8343096a016c147858d0b160d9c094861f01160fac8838059180a006c00c80450a622d4c27883dd044a3b7c14f824308722c345c38b811676220459b4439887205ba30fd3410a6213c498b408b896a0d0c1b38129051e163400c90b709b2011430d824b044a0a7c26c861b0a6213941f1808a853f4b4c66281fd0d060a7c586408b848e16041bf808b0732081a045c61f0d96022c6ce8d931b3214f464346cb9b6a32446e08dc50a7b00ec872408b8526022c7218e3b099e30b2045c2930a7a022c36e87151d2e32dc65987c70d87195424b461f99b6344c67188151a150d9e3618343096a016c02284d906ce14c42788eed25a60a3c2c5858d18c2016400c9107216e0dfc1128ad11586187c14886470c520df41d1820504022d1414e8b0d02f630145738b7511322bac5048ad515c6220c496813b01861b2a5bace5f1a2a365c71e84cf0e2314ec3884ae795662b9c56c8a0f15ee109c4ea4b458542057c097461f896a00641a1836725a60a3c11281fd16a6016c26c853109e23bb400d82430b1a1b0c5688ac318c201640269107216e09441f18c05049a176c10286490746107c1a88d330c3e2264559840f15cd2b461a184b500b6136429884f11dda2d4c2c0801b216e0dfc15e8b3117022d14121849716761f1c12c872304662da41f182508d871b0c5c0865516e91b0e1478229044a0a3c2c6834309b20d9c2988ac3096a4b4c00c90b70d862b441d18b9d840a0952568c37d086a0faa361d107096a0164602834300b613641b3853109e23bb49698b53051e162c2c68c610036006402690b707c604bc0af8cdf083e3b7c21e824303fa0d441cc8f1319ea34cc5688dd7192630a46d48ddd1afe0b4c01a808701f21b0c8a84ad1928e22b4207841515a22e744e54d339e2639446298cb11b7e365c16b80fb1622021c01a86c299eb25d45f9cbf31cb5337e325837d074608142f48cdf128e33d44ba8e5b0caa397a67ac1cb1ad235ac83488ac99bf378432a8de48bd3346c32a8d1686cf0a3c25a801b003a441c85b84d9107a33d42c5867f0c2a17a441883eb19be0f741b3854899eb16342ea862293a349ec162461f93462744504861f15a9337e2a3820107450a3e1a184b500b6016402b801b220e136402285330a5e49f441e934109620a3c667822d043e07bc0ff8cd984860932668c14d192515f60a68c7e851f13c425885330c360a3c094861d07d608b42be83dd058210e45864ccf831604ba664c29f03f92d0629c82d50996165c5a04cc58a624b4c56182bd03f91e4615e879108fd330e3368f1680ab03ec16a85391a3a2ff46658089006a165c2658054990b0fd407d8597219e2282626c0c700520f74057836990760da404f4c4981d205e2623c369087912d61a1862f096a17541158532985b14ec8a248ada4d649a225ac3430c5e011461684b509ea12c40c488ad0a664b149a09099253a1bbc08a8f5904860942456c3431159310e0818028987f050c61bc13f005130b61a1862f09b243c25c5c4d90686483c0228b8a980b4b549588b78978f49c48e14b9da46e41525cbc1631ee92e5634d818500de4d1a065c189019605e25c5d2ff254d0a9611b82a4970b3d741d04b7f87a211840644b7989b20d0c29846cb88ee0adc20981130d963f6a5b9d19504f6465a5b6c18d16bf046c0974b5189aa468a5a4c797167b0acc10f4b3980c6017c0bc4b3389aa3e0a27bc4d11f1d0c6e0618565202d033634284fb019a0c6a0b3c16709ed221e0b388868d93059c3644b2782ce4b9258ec167256915f60b3857c95cb059c572459f82ce167a2cec1670b392c360b38fa4857f059c15f4ac382ce45ba464c1671cfd18a60b386288b4f059c2d3410382ce040a45dc16720151be60b386f88ff7059c3fd44fd82ce13f244bc1671e391c7e0b3871e8d1b059c754468782ce3b8a23fc1670d1905e60b3817888fb131c174416796e61a1c44b816716fe2ccc23e832f161a11fc1028b26912f059c5bf8b3308fa131c197803905d21d1c3a187bd0d82443423f8b49164e092c1228b8b217a2cf223fc47d039e36c20b3c16708fe441c5af468788fa0c8c58e8b39099a2e1233dc05b1f99187e0db900c88fb2d4423e8b730c3e23245b6461f91762d445c58597112e2de41ce8b0d02ce44ac5af83f5163a03ec01a8ac3079911f65a88167225622ec33d847d0d0e42dc5bf861f16e62e2c5af8b85172a2db4005c3290c0213141fa800b157d2e564648b5096831ecc75c49e9896212a429749bd882226f40db89e8917722ec5a84b39912e2de47c68b6d07c2)) (q (ReplayFast.packedGroup 6 0xadc8f24d2188a64482404d1d1101134364d78961036e277a30fc37f0c3d34267878e5e8b5b42e40fb85ac960700545814d05a1720fb267ad06514bd221e04a888697df2fbc1d04cf187420df45a2c461074d2c465a28d1484672c44882823299db1154530437786ea0ddc2578019038d10b6237842d07d9208e8e8882299cb3af42aa4cdf820a05e243ec23f0545128628e86ad094221f2657d1ff195d257694782b10556257266cc23d054110ce219846e999b12dc2a28b2108fd331e1588a29855628a2581c72f160533164af89ad036e2772661c8331ec526f620a89bc93df27040db89ee997b02640fe4caf94260abc530442792ca258c4a28427126d32b61f48103063116a62d483f0885710ac1f6471f8e3e11fa655c833112d32a604d8376994b1a1c1214ca38a4a12fa647c17f058932360a187c099131a0433148838cfe220a632c13f101915be2c7856f0ae21742631c4cd24fe155a62ec407238a00a41b584be978733c46f581db1785313e7438ec88c4315bc2b885d10c412d9e8228b66989706d40e284fd966213f25b3cfd50e5d1e466588d151cbe396c7518e3c8b3f1ab42c586170f210fbe23f859f07de2d9a413c6750d02163a0b6c82708aa112c55340f782da03da37bc169013e1bda14ec29d020a090a611c4c72286144a500c2370e5522b64568415081e280413a8a72951b2a346118a9297d300f45f44407823e101a619cd4f19da073c6e94bf783a6076466345698ad22fda616cd35039e361a611c411151d20c64188790802f005400b865e983f1a9c2c7868124b9307633e868b0b1d301633b910097df0df421883a6970f026c41d837c8caf00bc32b4b79873245b25bac59701f64d3a5b3c5430c912d6e377812e968b463467c4b41802a00a259dca93249625c259cc5991a3917e65ec81d71a3509c64af922f12ed04962fc812504de09141384b379a4e07745d6494f929e25bc13b89a88b5316a41f64b2189e217ea589c59d0b4e094a0b1c17102c604ba581c549097d101e1ea840695eb0f5c23746458c8a190442f4aef85da0fb2573cac31df5184634c861095ab1a6c3488af495a3134426a923d1a6124b62ce859f07d91c9622a8aee8c471a1433c86228d0f0af423f86870e4922d634481730815220e2a485f090cb397c5ec83311c0920b633f85490d750d961b28e8e8ffb2ce40e147cd82c63a6a3d9c95f0eff0ac44be477d8d4a0afa395c27f1fad1ca627e81c88e4b190425f471fa02217d425f46dd8dba30cc1948c3a8dbb0cbc43246cb9cda180c73443a588da0e9235dc5f70be612fa32ec54308fd194e04a80d88c9b46d4614461f8aba3bda1a4c5950cfe0d222cdc0150d4e207c32f45958b9e164e352865e89db25b42088964896b08f401444b390621c7a255c4c90ffa439a21cc4c7221d1086094812715c90f36094812702f10eb60b5817102150eae1b5809e86cf0af411e8ae5005107ee12081fb00510b5659081a6846b330c85c4231895e07f20cac6550ca639b207bc683088103d6269917c81df0fd4210874d0eea4b6c00483ca8117165c8534055a5d2105a026c5392639007625a805b00b2006c00e8019009a441c85b837f0686136404583e507be0e74230839701de057c0a4805503fe0224122812e81130a441518e9f0c8212fc27280891cae39646de84cb0b3203d416980f71952365429d865c81ef166426585390462197464440f59c3e08c46c64089811203d407b859b01fe08d439187e3032a3aec71141958b3614e48a284cb0956364207bcc1d029a323207ac0f501ee371c2658597046235f207bc5390b3603fc8a2823509961ca4392877d1d16454436e8da481eb03d42cd80ff046a1cac3bf91510966313a07acc8f029a307a044c0891c8637142cd80ff046a1ca4392877d1d16454436e8da28113388471c8db31b1e165c25540558522441c07a80f7032a015416a8e350112388216acca1099e03ec36341959a0a38c40ca8ca281ef0a4416980f705aa31d46908ccd1a46343467284ed099614e432e42d5995e06547238e7118ba372426980f91059065601d84cf1d921bf438187010e461ef43e581951c92460c6db4195899e3b2c2c085330bfa39648508dbc81ef03dc6588055032a0b4c1488089192232e463f8539099e166407f84ed033506566558cad17de323c7bf90cb22a103de02a80fb007603dc0ca83f51c86133c76486fd0eea45441e685971b7506561488db91c9e44ec58987ae81ef015401d80fb05a60a440ca80f7099e3b2441686fd18ca308c391913a832b015401d80fb05a602242678ec9105a1bf445a8c2080ab31d46858055011234a207ac299040d022662c82d7011238e46528d0909a603ec416408981120b5c1fa80f5196e39b40ca803701f6165c9a540f7997a39dc6318e4d1cde34a407d82d509a620b2077d107096a022c85b839707be0f941a1805b01de03da0cbccb11ca2314c72f93491a2903de1bf8e611ca2389c71e8e5f1ad213b421c40ef896a0d9c37c8129011642dc1cb839d07be0f940778c4b1c86391471d8ddb194e132c30280350cad03be25a836701de1be207acd1b18ea015602a8d0281df0b5425a805b216e022c1ce83df07ca01340cb80ef1cb232e430f8c5a81df12d402d90b70686022c0bd80ef031613640948715032e0b54883839d07be) (ReplayFast.packedGroup 6 0x1ec014471f8cee1c7a7bed2131ee648527bdc45326c53dd67b393291e1d3dce30286071cd52346468834e958309ec13c88e8957b2b0455e4903a442486415589029edf004c911462f80b618ba779cef315e53d9673386011cc52b56378866715a903561dc90b301a915de2bb8e8e9887113c22b8a7c96c32e7c0144aeb95d600d401d8bfc95d731d401b8bf0843b08740e149019202244a309d2270c25194e00a88870ca6310a549c0d107752a3e0d0912506cb00a4068836495170cbc1918b6089732a3c5488a93148a25c425c8a8a959300545a58840958b0ccc5d149ab855626aa2f8c5f120992af6564844f15d5211655e8ac48fdf178c208811308021fbc422406980d200a2574cae915ed348e4d48455134133b60608d22876f114c67640d5876e0ed406a92549a9b444c58a837a978b47bc6a6832f066a2f126a6ce0306622f5a514ca29055e35326bdca4f05622ac25f3cbe7039a35ea5dcc1db039e2ee25d0c1cf17412b5685981c309f2017c1de4849854205a4424485b95aa1a5434f8af881a3034442d4f6197b607346b84f538c0216da79ec6790a013c0e0a68c7a9277159c2b2893a88131c7c20449db941e0abc4ed4ef594760aac5404d2f829a319a514ca2914a5347e79e822c8fc31f849184d0f8a1a160a673c50d1de9335600a887d05421e5c71a429d9e060a725a4c23d16910a760e287fd053a13f221bc107086d2ece5d98d2f03aa335266ec0a901c11f863f08582902b347c66e8d0f102a339a6e4cdc919f1371e6e383dc9e9b360c6d58df7102a37f238fc67f0d0a1a2438f4b3f967e2d327a1d0630de22f0a79ecbc30de2199a796d11321713bce50389cf22be3bca78fcf970de20d1278ec09d053607f2480c2ab12013c5611b8a010cfe0a8a517ca2f14b532be2379113195d3b5e76b85569e2714e47434ea980a213a47544e478152235267bc45512292aee5638413157522ee31a88508c131a6c67b869b0c1107de45d81f71c8d01a637780689e1f1aec7764f059fb22592424cb15054205ac4244efba31e125a5cbcb97043d391e45d8e468adf00542b74ef992de48bc4d146498536192217dc18505f53b8e29d8e86966b0e3c01c8b349dbf14ec59a4ed79d7a0b9a407c0150d4e203a37bc1710ded2fbe2d3859d04a12d0e1d08b4317de0a9a574c45115d112d67ac84b505453ae611290b2926b09dc49a4ea99ea61452752c5c50bae12fa751c2432172493a74dcae501713a3600a87191ec53a1e2678ed71d9107de0fb84be9d07024c0fc854899cb133467282e89d03293413d8aaa9cff44941034e778a7612f26e8cdd102da201218bd2a3062d39c672f8c530722396a737c3911851396674381aa86e70dcc2374687802a0af4343867f1606169c1514df5948637d2324c5450c9111a623486649ca3062c35a8efc9c9f046c82792d503911b260d086c89c9b14ec98e48d391a623821d5c029075612fa725c3bb01aa3f32724cd7f1e4e30a2711cac3097d341e26c8f6684df1aec1374bc38afe392259bcbc3166e07647114bad975a0cb46834e4981ae087a723d001097d38fe1f18254883711fc0b385fa82eb05d420d4def898e13346f74e3b81f21cfa71cc4d70a5938de42f85410a8a1a3271ac16b043d38c608082428b7b42cc1a345b78b7a12642db4e299bc62f040ed8cee9c4b112483d884f0f4a05643c78f889c47075c5ef4e2189e614ba663cfe71a3133166638cc49b7f25748f58dbf0a1a37d270fd20308a632ba707c3ed08520fc26fcd231058a471c5794df5943a0abc5444df1a41230dc1504ded8a1a0792038cb4d00e20e3c5c04acb85522b2a6f5c3a7074210bc1474de9978e40826ecca510a1a293a6e9ce13218a34aa51aca35055629826d0d06b13410c766d0831c9ba30ac45564dc9865e34624dbc9e512d606dc4db4dc790fa05226dfc95d23d6143452146a98d5235ba407c80f0b1d36f67318d6b039e345a6ddc83b195136e6903802896732ce46714db7895e3d5c42c4db598fe32d40e78c749b67394c6cc8e3f102a3702211c78f084536a60f78da58506090a6d1cbed1d9136863898166863f087c2bf831e9b2b43ec1dc44238276108a6c0c30d06c612fa66fc84b040d20b6342882c8203040466f4d438ae214026a0cd411b012b2e1f683f1216210a489345439a862b2c4c1850b130914fe29f8543112e4ca26c8ccf9265e2ff26c7c1d92125197629f865c8e534d4c67742bf857e1ca257acaf507d9363622d814897db00fc5f64d418a2235045424d819a8225aa6bbcc55029a32ca6bad0b30689359614c90e3048534ee0f98d3a9ab317bc4044d558bee3f3a6a9c4af094e14ba309c61305512fa601c8be897db00dc01d8bec9a9f32c40a68c528b5f0eec34286810b5e15da466c4b1119935361588a109a9738347f38d249a8f37fc7f38d149a8b15dc1dd4d4392e22a4c2868a909a83143c285896c9a7f05f47ca4d3b837e12fa69bc3f107da116c1ee4d35946634ce518850d12a921ee1f68253021221ec1ee472589021c920fdc1a103f5214622588509117114c44545a38b4621ea141c4b7050521f6320887c95ab1a6456a4c4783023be25c5cb8b003916ae0a28c4681970b04065429d8b560a72698c3412611047e08f91f69a53005425f44fd836a13f2693c6991f45153e34c854e9a47))) (q (q (ReplayFast.packedGroup 6 0x39ac6cd8e691102370a063cfa100f20674056824b07da041c406809901e210dc1f880c7074210b2063c22b015a02049628245051a092c78e8081015a00d611580db1dee150c01a8c5680f308ac05682231f4203a41038015010201f403c8127031201c40bc80f11db632f486b8fcf094e354c255828d04fe031c1238ef7084d01c65a68071218a2c8a213c5431d5603368628d18818f005403e8127015a062412983ed0506489c12180cd2176031c07887c0871b10c4654431d863a25d2055cfc5043e2f0c8f640359c3200d41c6803905a21b5c055438d9c3200d41c7838c815702ac0a68c8a871b305c6378881184900d66d38c6d198239ec6e6803524ed03de2138270815f02bc61d8c6d0716319a057c0af1c2e0e3473c40af87220e3c70940ad815a03ac0568081015e4c7c40040af815a200403e819d00f203dc057818901d207fc128812f02361bbc4088369072e47ca400c0f7015e0952056c801031203dc0998117022a00540564801831203dc91581328edf2b1c6938ab68e7f14ec4574409881248bc30745b38a1616ca213c73f245e109a39fc93d131e252c3b7898a8d1321f425f462b9cd6395468c87f31969183e6a08dd888130f5c4f08f8887af14442868aa881ef062407b8fd10e7d0f569178da082832eb419a8329175103de115807900fa020407b8141002a0f54122931f051a0a24453846703fe30dc6df9203145237d420a8e5c87ab08ac040814101ee0f7c222812704e602bc146828904fe094c07480eb01020624103822307aa1a2433e8f391f6a08ac103822307aa2dbc4ba831d16f50f560bc81011ab1050626c814081ef020403e8127015e062411583eb051a0a2413f92c5002a03dc1e883d518c2031c40683d704a64c7c20488a7162a2dbc3158ae902da105490143d7a176323485c40f7815e0fac04080cd04a64c7c4538081263e02bc1f58c61002a01f403c822b0c1e2dbc315872501ee0f5c1ec90d9189918ae15e8dbf1721183e05783eb0312102407481028813020498f80b5002a01f40c480c7101a05e404d83a2819b42ec066431d95362a72066c1a31e2e06241ec8801101902be26e80cd026218ac0c4812f00fa0f9400a86ef015e35da0a1cc95029a30ba0a0ce21171503362ea80cc81e3050c63240cd87ca318400a822b10f64b1412582890b92091c2ed827307ca0f8c26e85b10d7203c485a8127019a10240a080eb12ea1c9418e8b311652073c5c8431d81d242d411586b9031205e40748079002a0e8c04d880d027e0c746a28e7e82830f8c8648140881300545b781410c1e32ec0a680eb18bd033679c85ed019a10220a0c18910020504406460f80d608ac170816d15d2183c0758b6f031203a40bc80150746026c406813f240503c600a887b03123f4455280f08e4b05b4574906908262b8c2288ada8c1f183c3924aa58312423c02380af10c12a764ba8a9d0a1a278254ecaa915be104c57949e18a1e2aaa066c5f5230a01741b180cc932f265c4f04a9b953a1434287880514a1183e285919f0c1d265e20a8411132d27862258aa5081e2b724cbc44b153521ee040881f9fa2062439fc12d022a045c00a80ad01e1194e22992008b7b29fc540850d12d1149622a899687df19ec2de43db903e209a1b2c45523b9036606c801507e20fb4845827f06ca08041298283244e42e443d82dd1eee0f6c292858d0b1607dc343839b08590f6e2718827069e2c0c1d9c07b10810d9611283ed01b209fc129820706ca147c29285ac86cb42ec271834f068a16b4094807b00fe0c3432940d98b0209cc1908015036606c412283f107da0364294851f1d1a422c144827f044a07fc102858d0b160ecc856837f06ca03cc1ea83db164212fc29b865d169a1cfc6318b1e86cb0fb41f890ad1c1e111400a836507de0d0403d8c5d186e0f7449689e116dd0fbe1f68f3521360d1c0fb892d07de100c15443b387420eca57acc59029a32da1d9caf508de10ac58140d987da0fc412281b1002a0d3c1a2880f183a081402e8229044a07fc61b908b0252049c65790ad086e05e484283b301b132be1f88ef7074232ba4f0c95d13c2240a7b9ce671cca37044408d989c3338646d78d871102385a755cdab19f2355c7018eab19313c7623683f0861f006c1874acfa0a63c74567491f80f6218248ec91f0822247279ec6771e7938a622b8e28986f0a8458a8c3693c3480c6fa8411030a1a6c24387a50f623c3439e8ee5142a26c496789e0852f04e414b4f1da0a6114c57b4e2988a6268a6cac1d31a3135967148d6517ae07645d54d6583ba075c68c43ad843e0eb459e4b61861a35125aac0971a89218e369800700e909061208b609063148c41844ab896e218a192c32509551c7e38f91ca95933dcc5aa4abda18e2b22445c88b1579356604c8d64999b0a046ac485b8d3e3e6210ec05f0439151e2a38f1c85af120442d4089802a02220c7c2d7031d1db634f876c870b11d41c248838d0a220a5c2c541199920c6356883090c712bc5c2436783460d9a255c1db0955214e4318852802f1a9400b4beba4ca498a549c99b089626821b2c365061f0c3c5494b4982a605445f5423f847e2d22578cb9b03b6315a574cae908aa112c5784d77a05e35da37bc0b7009509b637b826c8be736545e14121896217cc0904f8995e648bc5424f8380fe) (ReplayFast.packedGroup 6 0x3b946fc423f834608fa136d1d104d9288654790fa93af01247b74955899a3b5a0fbc01503ed12d600a84b486d300641b44817806a205a47ece9f1a990c5e279831690eb068469d47ef86f62d541ba4141828234620a1cb4902851a8e0728f2f10e900c6018803b17451a5e34b869b0d3a293234bcaab0d46294203cc07919f91a4e34986a10d2e2b32349ca5d0d2629823afc4db11611c3602d80828df7011404143d7806a2cfa055cb9b07ae315a030cfc5178601840554639852607a22bcc5790c711aee13d8275141d173e4168fd689fb1d24190906e88d30b0415d83db806a08b21b2c1ff040a30421a4c03526050c3e03f852e856b2fdc619429599a230a2142cc3f1e89099e1b2928c841b07242588e3083272d5c35d4121847604820aec67f0cee13f4133410f8d620a1437d40b386920ad409c82ab18be28cc01a890702fa0c3c139827f12aa275c2f180b314aa11dc06183db146234d434c85651a4e3a643ef82950c6a1dcc0ae820d14b2456c0878a5705ee21a2059c3db06920aac187827f13ae255401a890718be28cc6188a35032629140598a2c83270d241558c31146a317c519830f12aa09fc4eb8a311a6a11a44d7827320c60ee47a192b905ee43ec52b87ef0326296a234c035120e1d7c516430f86920aac01a890718be30c451a85cf0cca11141ed8a311a6a0c3c4d78567223228b2187c3490556317c1ed8d35006a28c46188a350b9e19942228907061e29548aa846914b50c3e1a482ab12aa00d44838c5f186228d42e7832707b634d4510820511fa28cc0be920d146207fc5158f670cca11143868f6900de291410c81b1002a0eec7478f43061e13fc8c8880906e212fa386c1b5034a00d4483806b03c21c343d68f33145b40a452d4a2b806a241c5e18b9714aa01ac7ca4a218b9e095247ec5cf036609521edcc31146a173c7b1902906920aac01a890702fa317c5198c31146a0054517822507b625544d78c4d1489173e61885db14690d266188a35069231745194349942600d447e834914621a846188a350b9e275c2f182770ffe1cdc3f88a210c1616c48148665258228ba510c3491a65173e2fe83491a6a284c64585cf1442284c01a88fd069228c40bf8c31146a446c515902924de28bc8978a2c8b9f284c01a88fd069228c40bf850b12aa31bc13d856107850d266188a350b9e32245108c31146a0d245198a13082a255413d922e991332246188a350bb6166a644cc31101e28d21a4c28d19120d222e7d029145d164e2e785930691322e13d8954991300542e78cc298df17f42c08c3112aa34d413d87ff0e6e1ce438587db00de496456f8fbd03c9319611289ae98bf30c451a8c5d915e1652626c0c118931a6c20a806f1fc90fde05083f688d330c42348a3498630ac498d42bf9e7633fc15f4c2f899e00dc58f87011d9122fe26788be984b09fc7ab4c1789e60cf42974bad806a0d04950454d86621532587c05b22950cb626481db1daa0cb45874ba989922c3c8be4b918992076c86d4b8b85ce2c7c3a24083806a020a5bdd0e71ea20ea259fd2f517152ca61cc8ea6963f3a2c3e58f3f055e4c52571c4c30a2a3fa47624adf9f621ffa31cc6391fbd2b767d78f2a95b708940fe4ad197462ade0a68b9a915708044554593802a164a552c65b0cb216747114a9d8d3a182a54dc6a70b1d27862678e5893931364458467d8cfa3b1a4c7c5650ace27224a5c035103f010c950480d901a207a06cc22b01b124f60f78f42915f0a3443ec5d5253921ee2a98d0e90d7154c2c148358b661ffa1a9c3531f59207e18592bf10d60eea406c30b0cf21a148cd480190021a7c8db4801933e1a644d043278cee0c9a36bc38f18a1164e41a85928d1314ec0f646838c46473a33ecbed17d119267028df7070e38022d2c38b2435146e33c8c888923116c1e8851b092219fc8d8455b8026006c0414315862a102a27dcc4323b1099e13381c482ab05f4054815485e33c144a2404b85e2012a25ccf55261a11ba255c671231110de26c82f488133d9472d43d7865a31021eac5a70c9211fa18ed12505410af620184fb0b4a17ea138c1f9040d05c6204817104e109a608a812e833f09a46aa8fd68313494c67c416f9ed6184204cc09902de151466441719a8210241ea40f1899a3afc16840e995a23402056c19f00ce00a201ac03501d6207a040ce9f0d1101f6265855b1d7a3ad2032cbdb213e2efa01ac03500ca05c40748f4e80cb00d40c49031002a3e8403e80350312089c09786ef015a045408d83d70b9210dc1248b15045602042ea85330bb605a40ff80f1128e2f1c0328fbb129236fc86e40f19f4201f400a80350312089c09781150dde02b408d83d70b9210dc0ff8811045602042ea85330bb64a040788fc30a86325c0a68c3081e304bc08d817309561114078831d057903c608d816901e112ae65683a706de0af221bc207049a07d412143d78b5209447ac8da4863b0dbc23740f181e23eec00a86ee81e314cc0328bc7128e03c215ec533222a2f1c4a39281097103c62998ddf063a378a065c97707ae2aaa03cc1cb1ab900d67d08127006a032c03c824b010202b40c4822b051209fc9628c490cfa1a0c32f8b3f018f2cc415e8cc4806b3e84056807904960fb40ce8081045603c40838437101a02640638fc3051a09149628034884f)) (q (ReplayFast.packedGroup 6 0x1c4718420d80e20832210c07108412a960388aa4857f01c415f43d580e20f52591c0711d352b9e0388ae6963b01c45f7441b80e2106a364c0710d91040603881008a7f01c429f465d80e2197258cc07119552c4e0388b84961b01c4589492d80e224b23fec0710ff912ce03884b282cf01c40b3488780e2221a584c07116392b960388ae48b3b01c42ce4b0580e22c3223dc07108f51f0603887c0958701c456148c980e223222d3c0710b4d040e03881028ff701c43fd489780e2225a346c0710d1911fe038847e82f301c40bc4aff866a4662545c0710d4e18ec5614a35a0ae0f44639493980ba452a415c87f12fd068603881a11c6d20a651a88d70f6625e44be80cb0edb41543b682af12a51db6415882904421db449c4a35844e1eca516c18d180528ae29a82b1126d287e98b89488c1f183c6a0895e942b01c4210921689573e6c28584aa935708bc2d8825291b705f40bf88b5806a241a440c3b714b5218e0228b3e908f030c06089ab14290d861b083bc8aef36042bb45a5871e19445aa43818b4a390c1c08e6484a7094c04482508d1712dc2508b52897b15cc8318e4a88d3136460b444f84363f3215dc44f108d05de0238173806a02e20b2c0350ae615fc116407180e211a2099c4d310c501c60998b8116620aec57f81cd02ee2c243358071163205941ef836916d105968698b0882670aec0b981651646022409942bb87ae01c20bbc205164622d403881770d1622045bc8e8f003a45b41bf8b31036a0aec57f8b8116c6073429c88ab0b0212f245ac0711102224e05a916c910b00d44554881910201ac5c0909706422cc404488bf164522060388aff068611a660e846880e301c40b98165025d01c60388089164501c60d280708f33135401f81ab0e0a1d2416846f99586189a2dac6a1191d02263cc86f9169202242da802f03fe08140a6927718311e665a485b50df2132c044802f0ca228d237ccb4904960814618408981121be45ec475387123b2a37ccb490df2053410285b5110202240ff8b988df302241258bda8b7b3aec3a988a08b6b2d24122820518210f3e0178a3486bf3a5c3e590f2858314344be41df82a234ba083c0fb079d03663288497160a16da063c5b504590226144835f020e1184044824b07da1bcc0948127051a00d40d9827f008609140ce81ff01b2020c950854b0ab64b5c0ef82c10df22d345b788b5018e0aa45a98a8a8583052451692d50101077e2ad854b058233540a48b0c81b307fc044824b07da0efc1af810708c2119c3798445051a00d4021806b048a06940ce827301b201ec1168c37090a077c2de878b0f521e94385878f0f32489409e8a1e8f3329e44b38ded14f516f654185bd12d229dc91281e50e1e1e623c5c2d7090d077e2428a2b0e6e1cec38587ad0e6629040ef878b11b64894471478b83ca1434402892a83bf1a84799878b03be07940da850d178621fc569478b8562268a2d7c14d1869144e0bf8afc86bf092c1f88089840a092c083835f006a4b5c2ad854b008604a459f83d703662d241228513072e0f7c23085af16de2c340a481ff011116be0a68c4118a2315c61088b31811144e125810706be1bcc0218b3f07ae0a345a48bf30a2605440a68c6a8a2705440a68c6718d23114300865106522aca213c6510996224a1afc2ed020f06cc0218c0f05ea00d459f83d7048a092c0ce835f051201ec21380290a2605ac08385af1b75144e021819d0366303c17a824b006a0d7c0ff8245051201ec1eb84270052049c08583df07b21994630888b1ee5109e0948127012e026c59383cd183a08b21afc28903fe067412280430366303c17a807b186e0a3410283d71692092c1af880f084e02cc9958c130c0237d21afc035045a0a341eb842701660bd401a83212656304c1af88851ee60f7c262860100d637d44808651241a16dc1d687e90fca30943c586c109ca10749b1851286bf390c6e2835f1b39304e7228e6d0712316a607c20503fe31345a48245184e303c4408c11829a3082607c651029a304c6088c0e96ab2d5424f807c984f2d24613814d1831309e6268b49048a053461e8c27007a49da626cb49049630c60a68c5a9823134401e8a3497ef19e45cbc1291d4121264a5884896932d2465b4b55899616ec7c282d096932d241258cb9110207fc6434b49848a3242583ce970e462c1a388c2930e212c1e2cc8b06967f017419f808284cb09943fe4031806231d40178baa8e3b46a438e49ed93da0a9451242118ace0842454c69911510726258919103911c36022870c8a2f139c19485168e331c643314acd8f7a3aca547c32b26991cfe267873e9467025c0688378945f39041c18e0314660f947358a2f07be32d43f98e5490c700ec07a90ab10c61c12519ce41070e398a517ca2f1c820e1c5198d2a946b03e42cc8f8094670e1c1c4820518cd28be7208389070628bc67e820518750d7e07c859906bd28be7208d1907ca0f7c7358e55196a28bc5eb8a3181f6434475d4a2f86fe32d41ef8e5501f6397498f832107ca39ac19f8e2b07ea44c43f1c7e31d75205e08d8ae5102d17d632885b68a9b4bc475643698e0a00ec824402380460da2142c01505090f1626683c4806700cc2a640e780be039a18ac5f50629252e09f8cd885fb0d044a5418f85fa063a3b6c1850ed928b60838dc69457) (ReplayFast.packedGroup 6 0x31ec9968c7085f7088429980351bbe0bec3bb8e7485f720a406581810f0e2acc48c877b08aa0bea3c3c50d0f0d1dee48c8aaf1fe227023bbc0350eee24645558aaf267227023bbc0350ef61e1c3bb88d7123609e415788eb140223ea3c3cab112f20abc13c89ec8ef725dc5568279055e27ac5008a228eef4ce495b865113851dd613c912e8ec739bc6f246d587ca08146bb406780ce442a019c74b0daa00ca389c4db25f91a9672a8e5d07ea38aa343c07b00fe30fa297c5831e5e337211dc23b04a512462f982131e8510ee00a8b5b031608b21dac4cd17150c5e0c6908685af116c248428b82363ffa130c7131585047e35284ac81ef0ff421d40db85921ae206cc25504a60404130824281a30b5c24440b591a62b043b1401d806a00741a184d905da4acc12981311fa20a2413f8201016a0ff45a5851f0b1616343438b08816b136468391cf1155007600e8b79008e136490783b51d1e0c5c990801501a100763ba88cb0cca007410280d909b23a9c5bc8047016a080406d858d044a08a44ae868709e613c428e8849046e0954139930f209a25d407b40db89b22724297853301b60a2c12a40db92ba08b411f884881a3047c06840d9840a224c1eb80db09b23a9c1bf88cb008e1ddc77f829f0402194469e803104a603642998581092e1f4438381af18ea1de60a88d1681b317f406c83eb0b02042459e93028eef136427a8f71139208948b28b9c8eeb136414f43b5a41e0ed206dce6d040a347465c803b04a6095406d88cb16f2399c8728e4481b7081468e84cf07ae2f6c190833d1c5e014c0a888bf1db2399c6b880db073a13d486390f88d470614351476391c2244c13a88f68ec32fc464c838f196d1d3e01a84db0086020c458853323a6015c98580c68e5f086c63e471f8c2a197400346f584460ff22eec0150b92177439746c59cca1944733464989b214aa31cc5d507ae0fc224ec5030699126634e80c316d1111e0af8446892b005438f84f30be111f60c58119229d040e08183dc88ef06f466644758a7618e2239cb0904a511c600a872f19490cae5cd832b188110665468abb081e105455f44178e06127c3624381870219221e5c1310bb608ac2cd855b04a20c9c7b193170c6d0f265378a4914e50e0e26b8ac30a5d090600d8b088347068c120430384120fe43cb4005800a3a62180c0050de90bbe00287ba85a3097c625400789ae167425f400596e2001c58d803d000a0cc423a847108321e243a382e9099a0bbc168820516590016177800507060b42177c0051602001c19882ee800b00145be8b1b000e00f423a8471065e447422c4005800a0b440208bac800b00145ae4007800e2d3a02ac18b210d001e58d8055000e0c8424e400780aa0b441f28b7709ba11dc594800717062d94748912c85df11d4238911d20dd00160028b4f16e22e0c26682ee800f11f402a400580aa11f45b88005169e015426e80070eee1d3c3bc876105a2105c580830107322ca485b832121862df2180c05507ca2ddc23b8b65225a2e0a003d2e11635001623b847308ea2dc4191830107960f240028006860311dc23a87770ef61d3c3a38301060612548a64007800e126487083028923124433b876285a32c6c1688b6b16161dd41f0805485a32c2c3c392e10ef61d1c1688b828f0f2d3c585805507ca1e6a3bac14f16ed1d8e33a8a348a9b2b0c298449da5d611f61f18b6a88b30cbc23e441788ea11c4195849d08ee11d496e4383840a2bea177c47708ea11c419184190f0a1e2435e874716b101565c18b8900aa2dac97987750fc5015602a82ef07be2d3a177cb891706132c3b18b0b05de2c9401f83831d8e1d2c38381ae870740841c18b0106622dc21c1c37f07062d941adc0eb15790bbe3b18205161501565c48b830ec62c2c5bb8055169e0e2c22c879f0e8e2d443ce405596ee2e0c5c4876316162c6c1ad864f08e61e1c25284a709b213841778b7d164a1e841c3854d16ca2dac77883d116e2015420b8b5d21822c023d0c64f08b21e843f48f5316e10d6e1bf839906b51e1e753878716fa1f9419f8b7100aa2d723f2cb0116fa193c5b884170f3b08145924787864211dc23a8471216e0cf45b88b0125da2d721adc35b16c9105e300847508e20cd40ed84170f121e1c3e187e51d291d8e3b1879b96ee053c58d476397122e0c3b18b4f0b4a2c6a3b1c76307be2daa3b1c47508e22e145a7876316ca1e6c5bb839716e24bcc3bb878716361fcc592931f0642105c3028089168d1e6e1c8879c8ec711dc87a879b0ec52e1601c838f1f15015623a84710652180402a90c296b3453418147f9807213345ac43099ef20c2238ec71d0ff10e361c68d56970328bc734491f801e006448f4b6f8ffe47548ad4b6983064aaa5b1c5e504592236446807896ab01040984b4da3223c544298a008e33092c30d84d90e3200542c592d30a622a941d184f10c52337a38cc61b0a65140680a85010e312d26413822c96632cfc9414569966215a203cc07918650e36604838f1add0ad60b5838d22b212dc6a24079856a01e259fcb3f039607646b64b3f9b2a332a598cb3f03960764606488d911a2cc459f838f1a5a074c6694b3f9802074c5fa488d911a0e3c2b44b3183960764606838f1af1205e7818c0080e301c440b426580e2099237cc0710df10f3603883cc964f))))) (q (q (q (ReplayFast.packedGroup 6 0xed603f83d71bfe0c8400a82a51f2e19ec8848535044202ca152cd690396345410281ff18a6365c72f8039076904de4bc899f100204444ad8137082226440c58b5f0512256a09bc96b04e6256c0c58979133e17344d38c470f521e0c22a8695006a237c1578b5f12b22644152894d1dfa0adc08983ff0cea0efc110893f01823abc7f987ed026e260c8eb899892d7256c0c58979133e17344d38c470f521fc4396880102220abc144895916be0a944c8894d0c1a26ac823495b8b9a25b2460c1ef1e2921c617688c090032004985896a9003256c2e6c8010b9a4c2c438924c900300d446f8979133e06144008f9112d64a642228487249a1ec42fb873d248e3b924bcd0291c3625b64b5895b8562269a4a2c2cf1009250678683f7041d24861588a509047003c00c81bd10450ebe2b2869f075d06a60d48b2f034e327225ed0b30979247e79c8418857f3e5c15f491d833e425248cc205186232e2403c0f90d8d1f1e267925a8ecb35944588d3c8e2f233c11646c789921b1a2bbc5771a8909769308cdc83ab07740ea825c833314ec67240879a3a2eac68a8d1b17fa336c3b291770332021c38b8e970e921f1c8b9880719f2345c19e83df1a06344c5ba8c7491f7345c8108e0091d7346c7f38e0491c32f9c5d948d384f6143444882c50ce24c1a167c2cf1c52111463048c188c23cda45fc94f05622512449c1b30ebe164c7b3485383e22b9410348499e7217b419e8c04901309fc404456f8d5a15bc881483983fe095241bd2d31ee23c3c4a34235846a0faa414c8c104a51ff600a891e8fe70cfc1ef85ec8fcb3df40884187830e061448946f9896e2c8432e4621802a188497c46e3830a312218ed345063917de2fb8a008d6f02248ab46b5899e3b12132c69919cd03ae0758a1482d305a413245eb8bd61be20ddc4a50375008e0088022894314a4250411f8b9a047a33ec4db1ecd162601e8eea8aeb0b8433e4571830a389229ac2371be1064e00a819289270e6c55e448189ae2a920cfc119033d020600a8080844f005461b41bb89622d820c8cc7503b232d20afc4a11ee104ae5938252822306ec09589410222057a095c2210375044609589a9022226840dd81910d6e162424989850a6a26920ddc111134240a42ba412b822240a44d04111822226a409582af12b5057e11388e0825704444d486b50256250424081111a4620e441b822711c21f8c11489a48257044411085748223120437188010ae200d4470811112da06ec80e916902be05a44cd8a9319ae20143d582731d0a229c4c28cdd00d604aa0ddc1110dc60f6a088c03511c215c431e86e3134a20e441b8221128204447998445037515c64ad8571114e26122b8c6e3134a0aac4b6822711c220fc2b846e3845225b437182ab12b51b8e2ed82dc8da71a1c79845f78bee2d3235ac2b112d915d64b682b1135115c61108940878316c45ce418f8782063a127c24f23c6499c2fb88528a7b16c42ef860a80a3422c29e80510ae2163c35a8a9b104e111c3718255049a0f941f1843f111602cc6f08237129101462b8858f0d6a209c028931f009207fc1a6807b096a02ca2b8c0510b161b4c2b8834d263e35922b8c6d30b1615d42b886810dc601147e78b31263e13840ff807b0452177474684b50f8b3df46fa46d38b161b8c4c285dd1ef916fe4c08455130d01463719321045608a475c92f50b02301450f8ddf1bc637946a88bc12482130c274833500a214543e286d30b7e324a3c8cb6715351b8e8ab90b7256514f685b8130887b2474490435f89a6133c736408f81d62af450a82d5011e0d7c6ed8de50a7a37841f28b9c86bf023c0758abd142a485c048854b06420b541a1843d0076218c3718d9b170239a472084cf1d921bf41af87008dc700ec21281d90c0e1bf48d290071d2e362c70e84e522f21f9c1048fce887b00ec43181a51bbe397472f8e2703b2469456483e50f22195472d408f81d6485c16a808f034a285455e825513f20f941f18c61087a222c65942d581d6485c2a58321204203ac8639217010a1f9455e8a151baa02446c48dfb05aa327c5ce83e102a2385216acc9f0076382c87780fb0dc60b5474b81cb03b207ac6af8e1704123f323f2c0eb242e152c1908a15157a40842678df7193214f401d8e011d921c1437390ef1bfa0f845ce46dd8dba30e23f1c1111e65170687d82068a8315042a28896834317040d0477b8a3e328a364c1ef040d128614685230a3a12843bd829f0d9209523bdc4a1040d1a2e32f9088894300d4223855b002a15a4250868b206a4d04121877a8f77162c003479f97da1e7a3d0c28d22ad1e7e5f48cf88f3b3f3492a858e8f37136c561852c8f2f41640f78e348f0f42cc27c83ba86cf097c3c3426d905a09b211ec39d1645025603d8129024e005461f823d06ce0f340148095040d1e1e03d8129038608641e686870419022e04580f48ef717541284033806645ca2b4c03525ad0bee0c58e510bca4c2c17d87870ad204c40c580350ef51e1e0c587778eee00d4098877b888e2c123bbc043026115a62b4813102c6111c29980450f8225d45e38fc5166115a609880350316111c58280411a9d0bee098818b1dfa19dc5af930b1ca214cc34785e5059a00d411082fb12ea111c23e8b050ffa0114020804300f215a481085cb111a19f40a687431926) (q (ReplayFast.packedGroup 6 0x2e2096c12d2046186c04482470bb604b40bd84d71ee24b4c24a8381045209cc70f8e5b1452480c6fa900514910e06969930d162a0dec845888b1cb6345c6b5841912ea07341c083d717a905ee00a85c90ef614dc845851f064204b42ed82470b0202240bd888b11f60f5c1f18dc11a2e39947298031099e11fc157872682f71724096827f002a186c26b863f02f60f4459088c882f70fa421f83d71e6904b600a842f0bb6422c2e4824708de4c3428f84d70c7e186c1f0844504fe08a413985b10a0623242ef85fb0bda046c1a0812d02f6480c2608df4885f186c26b853109e613c41f285db07c2091c11488c9211610cc23784b9085e1654075852b1451165677b891f1a9d148e2c6826089831a6c3058f6b090d12de54e87f715f912ce40a90211b5a3824708873f1b0912a65ff814d18ed11fe2678c4e87df0fbc0e68d4919022ccc6ad43ef98f233ec71d8ce886fb10d41be40b78aca02da1e5c0c30209055e2b2810502ae48e2082c5651e0e3f2205ccdf71e2633e205bc6990b0d02b601a90c6802f094c00b84db2302095200bc4a705ba46f427a90f70c7a005c1e582011e8a0a8c0828533173e13641f78223017202dc14280ad00b60d1a05cd0c7017243e45aa43cb8a66136426d871704460fba147c321051e13d411290b31f9e12a43248f70851f162c2ed86650d4e12dc23f863b0c52176c147832109522d4c96983cb119614ac27984b3260a4a92259d317096512de2ed832689673a8c129428f87961a9c102832109524b4c11580150a960f5c0208939254e2c4425984d7054a12042a68a8b051e0e7c04744b38456152c3799216895312a41908523053d12a600a88330d4e197c00a88330d190f2e25483ca895b0f5c09844a9864200542c58b1925a612cc25b82dd095210dc98f801115b6081a254c4b7064e1a9c32f822b064212a42ad93170c6e094a254c321002a162c2548b19096612dc35384ad25a61604325852b10ca13cc25f901f09821e7c8c985c11dee125c84e87d0896f0c842c5801516324b4c2408d7689670c8481287190de512a625884b7095212cc5a94071831a01c22c9c6451e75149e790860a8947114c1f3442d881e41ca215c6690cde161a1dac42b085a42247ee438d84be0a721c1c16902590dce9248e5c854b16343dd425983de2f0a0d3c10504a5017e0e1805f0f0d04ae4f88ab3154e2ab448d89c319da2a7a067c883105a2c82009c013019e04ac70d80351e8e03ac33c8163115504ae020803509ea06343a88b22819f004c70d8035045a04ac0f880cf20ee3d1c33c821f0cfa1c5a095c1a70256004c00a807f046706345ad41a782560d040098e1b006a08b483190b700d6140c1398b9720ee1a3c33a867926520de477b88db0466069c4e881b50f2e02ca119c97f11b221fc4b041a794be295452e8f95120d04ae00990770a65004e0098035216e04ac1028073957a0b540c44013825600d485b8ef71006069c03980210946004c994837920c608cc11682c915ce1a2a119d0b702563bdc40181a700e60084009932906f2418c4668035002a08cc84484d70d4508ce166822c802700d485b812b1dee200c0d380730ab6008425180130466210c44b868d06e508ce1a4843a834f00d41a08d311aa614cc2a5917125bd01ce0958035216e3bdc401807313d2354c299854b09460de441e9063045a1ac41c18aca80e701cc85b812b10063bdc25b9159002a096485b812b10060ed477b4073a16e01cc0958ef704663e5c1c681a70a4e14847ae8206834f04ac85b80731a124ca44018ef722b23644190801504b24a040e58761022236c40d386051c0e37cc37e83e10d7a22846fe4233a16e01cc3cf812b1b220c844018ef7046613d433d9063014a1cbc15293291c720dd499a841f08521d8408390211bf90a9685b88031dee1df4346908884674d0409590b710063bdc00a932922b208cc12cc07f14660f32119d329216e04ac1c68d09002a4a040e581110c0a3c3c26b933480e742dc09588031dee005426d8043011201ec0148163076a351405282a51eea010c00a807b005242dc0958ef71006136c0448163076a35140528f5925023e5c1c6823304b2090c03943b5919a170c1b9c593211108ce85b812b1dee010c00a807b0052136c0448163100635140528f59048601cc15293290fde107c21482331bfa1b5c72b42a58b2a0dcc42f4073984201cc6e2412b825620041528e3909e2135c7b39316854b04ac40084d7119a0ed45d68035002a0a9483186a3087b0a2411642a58256135c01a8015076a2eb440093290be214cc19085b1216e01ac28185cd0fda10f415280891a8d10f6422843d112609e434c85e30c161fd43ed8d270ede06143ba4893958e14d455c42a5854a377a3bacab50eea2ae2400c5d502551fb64c0898311b214d44bf45cd8b9a23b2351c1631a8917364fb89f50a6a27ca095c5cd051a14cc46683b5006a005485b8289045a04ac159922704a504ae094827f079a1a1c09545cd806a005485b81630b9a08b441c8b9d04aa136c3a786831aee01ec10f84f51186224c0e484bf253a42242a445cd84aa0ed400a90b7040a07fc6bb818b1f2204bc84488108a6b030c2b286a2876b0ed429a804304a914d603f85330c3222bc1c143b584e601fc1eb8043258a1ca2152c32107ae37fc1da805b0549) (ReplayFast.packedGroup 6 0xeaa087c38f2071042e0ef8cbe819f001c08740b98afa3022058cc411c5a0e2470e406983e22cf2026c0c109762da44a0873480970b3c8bd4007805600d400a8007040a04c40b181ff0492012c250930b0b863d6c3a7822d10be3e5c42c404b89ae012c2c591ce8097001c01581ff088e135c12482a102620bf41eb806b02c6081401a85b10a060eec025807b11863db410f804d002608b45b1852d07420e9c0c582cd1dfa3ddc5a28351088a1a3c14a803500d2033c0588ad915ee455449940b18162268c13c8a08816302c405c827911c5033e067893b0b0e1f7c3d69055055e255a067c0cf056e09e44c78a39000a44842f38ae0819f033c5038a3910a2280a067c0b913f634fc47940b9816223bc478841102ad02c688c92b722aa159c20889c680d300d409b8069146e02c413c8a0513fa23d44ff8411226502c6576885115e501a657c827914190136015800709ae0924098816305fa0eec025807b11863db41eb8205002a163428f82a5009a3bdc40186f907c217b2026c02b000e058c09882fd0776012c28f858d0b3a394484584d700f6230c1248f6d07ae081402685ed00d20f841d3406992920f840a1404d802a0a9401580071ca2163426b82491eda04c41eb82050bf61be446487fb074218fc2378a1f0285012e003802b02620bf41eb8205006a005426b85330a964b4c298858d211617c45618deb06f23bdc20c8d4e800f00d400a802b09ae001c025813102c6111c03583d700822c3c04192a10ab62c1414f8715218e06340c58201043e0dfc455804d25a617c426b853125a6160400a806909022a2c18c4069805609342d18069162243140588c9b1c223b8c6c240b1932622b46e74069802a00ac26b85030f6620dc0958dde809b16342ce802b09ae185428e84710499012e003802b09ae012c2798531026213cc5d684a1061d012e003802b09ae04c4025815f1161012e015813107ae012c6ab8d69181235846658c7f09aa0c8c0a78f8d1ad60f846b3404b805604c400380350056135c1eb829f0a96013402584a10d1a37ac009404b8056001c26b829f009a00d42a583d7002a4b4c29985f12116012a026c1630775012e26b853109e223242c092d3005637ac1bc8ef70832377c6298d151c7a397c0e5804c8053178c25b4007802a00ac098807b068601fc00385210a52186430a801300520afc227871f074202c44044029805604c400385290026185430c852100fe0d0c0b18035002a06842e888590cba0e84058843a800f00ac098807f06820d0c03d81630642135c025851f1e46230c114858b002a1634003859d0056135c0348f5d03f200a410084070742187c589905103f602ca034c229005604c400a84d700d244d482685ed080e220c1f08841074e200c4a4814280d300ac2c580150b1a001c2ce813109ae042c10380690bf6033c08e884080d3135c29b8581006a00ac776865d08e22d2c1bf80691fce326405c88ea821700ac126406999f2318c475404b805604c41a18163006a005426b8f670026233499491cf0aee012c015818b025e0454098807b00fe00545ad84d7239e004c1a180b1168a0e845108206809708b4455821f03e233c2015c4d70c3600d4044802b1ece01a40a48247051214b48e783e109e60f94116804b075a085410081f1021601ec009812d0741042e79a810a809700d403f93431156012a0a4c02b258901a630d802b00d214ca096c02b002a186c26b88cd265223442bb807f170e0f32034c61b09ae00ac29684f3239e3d9c0448035002a04b400985db048e0a2479a8fd1045a123c455821f009607c44308069021606341ec80db04c104b61768c610c36135c015852d09e64ca401a82890bb60fa411686b920c62b9c46883a7073e10841be402b802a186c13f812d0056052428f858d054a0bb41f483a7073e1be432e9257057a0ecc1a341498c36135c7b8802b025a0dfc1238089029205ec6928dcb197635cc59590c5039a38341eb8bdc82f7054465841498056408c26b85db0c364b4c24a89750a6213cc7b8812d04fe091c114808904e6140c0a49023006a0dfc1128a29250e4c3458a9069025601ac1f78f351fa20f8c179810a8293186c26b853109e2232427985db25a612547b8802b204604b4123803502920f5c1f182f31e6a3f4435f810b0b561c920a4c3e9073e14ac21a855b063100ae096837f0bb6091c04480350c36135c1f0817b25a614c47b883e509e613bc23082710626156c015816b02920eec18e8cf107022c4486282011e990e06096861b011205ec12385db09ae14c4230827107ca4b4c27784f3005605ac1dd8cf1006a0f847b883130ab6052418e806b08ce125413f822904e6140c3d98225040204ac259402b8112091c09685db09ae186c1f0817b1ee20f9429884f308c209c4189812900d6119c969849506fe09fc114803504e6140c58283cd0056010410382251cfa0a4421984a9218a384470483811b5910ce4ba812b16224314217c5af19310e06267872682571a5c943812b0302248452489bd13a10c4e79a8fd10dee042a138cb150a45042e00a80690dde042a0bdc0150b921dec1f285dd07c204b412380890b1a05ec08d85ed1e720d04189867f1e6a1bdc08580291d0609c20bdc0150ef614dc190812d06fe09fc12385810112186c58986f911d6318c7a640b98076))) (q (q (ReplayFast.packedGroup 6 0xec6bf8de51bc614ec2678ec90d8e1bf40049310803706446494003801e08240588031000634f405582130386006c04380951afe075c5dd40958996082429d8ec90dfa1c1474b86e70fce07ac004809503ae1bd45e7409599263b4c5e04087838645840eb8e488037359469e80070426082400e82251aca13640438764800702c40018c7500360f943bc401b975631d468d8d1d0346054404840038062003c0588003012640b410982090446006a049cba303b632d200dc09500ca14ec267801b01262f6c76486fd1d2e07a41498247177d024e0ed8e6b03b60f940dd40659f7e39a200dc7af0e021f2c37e8e970a763c9c0f58af1010a011c16f8ed08007003c10480b1000e0d7c001801b1dfe0894234911720c602e41058093039a2f6c792916100ca2f3a049cd711e4a3c9c6b18c0900cb024c29f80648173006c01882011d921c0c38087bd0f962adc0e6923b1ae235846048a8f084d01961cc8378800713d410d821309b208241fc82251ece22c430e88970c8a02e400384d91ece17f4018806500060d7c0188ec90e0a1b9c37e8e97019237146be8ed30a7600240f540c986be00c476486fd1d2e427c6cf84751cd9000e1af8c87196e32e429d8003192102e612f824121f102ae6b28007034102767bf8ecd1cd102566cd81db1775006e00d8ba281230f7c68b401b98ea073463f400f802a02c404a801b03fe04c40078091205a0a2426c800701560f6c2c5858d0a3e027405c85451192094c13190b910922c4a05cc4bf0b4e094a055c529069102760fb829904a5024600792fb0122001c1a6409183fe018c97d834d001f07fc05c902d001e129426e925f0389003e09881ff017240b41008091001e055c8a08252812304c40ff80b9205a080417a809107c60f941d190d70192449413f805e81230bd404883971aed024617a81310de607fc04880b9205a057497d801501aa0e8c1b98123088a119c56880ab0512079c514928704a60a6c0c0809d0d1e0b42055c3350156053465a409d84e6121c40287a514923c341468a6b201226e2048c13103fe02e481680110032024404e82f522820e8c1f28252817304c40ff8015000e13640ef8eff03da0044048809d05ea0e8c1ef80b915a207340d18d1c83db136400381ed0a624b4c29981fd04a613c414d88c883db04c400a854103fa167c1a441df89b20a7c884815d1ee2272400c88c90a8220c4801401b812a006c09841cfa48a49045da81d317ad070e2fc8de4834731d45188d12834334745ed81d71bcd006e04a80b10112006c003801d040d037e98583da80c7497c7a5401b811240b4031825f2282071400d84b10486081c06f86751e6a0a9a076c34d1d4d037e06f825f09f20e342c780ed0459037e12f82c705920a72031c035011240b40ae90b3040e037c1168827183e0a8c1fe825304fe0a341f283e30386312c6d980f700c61acc206834d2406265c1b940df811240b41638382812b02c400583d7012a037c0d0815f0346072e00583d710c604a43fe81cb180a350c413820704a6137459485c91605072e01a843c8377054473141a380160f5c02280df0342068c04141b7808a020c00581a3840e0bb407541a1923a2cc206fc01501be04be005804507ae218c13f8035024e04a4144822d040e30141238ae502460ff4075839d0469037e06f83d700162cc46498cef1afe04bc01d8581040e3794047837f1dc5037e02283d7001601ac00a8273167e064439790951f9e016c09780830456422c7288163040e06ec3ce8a9b01421a3c0d189032406211c0a880de812b02c404a8273040220e40abc3e51aed0256058804507ae218c005815719de340c68c815f1996068468a83291a36091c13f828d1a3a16f43008d1313de025485c41a18016055c677815f199634541eb8d1910c6340c0bdcce31166344c1f1825282bf09fc84a4157808a0f5c005815702be3f3c02d84af1db608044138295212a221c12f91e882bf36d4100814d1129055e1eb800b025e36d40ab8201029a315a0abc1cf04020534604414987ca35c2097d095006a11f411640b18162360c100842e816302c4702412b855e16da001c59900062c1c7fc40b1816233e464c803b025614ec2678ec90dfa1c1474b86e703da00248a3412d9aea2c3a095c12b186a04bc5ce8c99025e381c0968291029237f413f90b8829302c467c87af0e061ef475d412f825a04bc1238dce825f02c467c8c990076001c70184250e0a1b9c0a88e0107c243bc6fe412d852636aa095c3f70163081421740499f5a1dc4799400b840a353c102812d025607fc36a80890092067401a8251045a058c005930f1ebe06347a3805902321bbc4088679173e36dc1068ee6801704b40958035045a1384044804902c61b5412883d70c4a07fc7be800b216a15a4379823f1be9002e01a8863045a418c10281ff0daa0f5c0358049033a0bb403d812f1bea3bd448080b32532060422283df0fe6118c005865f0d1e0972005d063253e02c45c08c1301522bd40058c50825f12d4889894b253e36e2096c12b07ae022436a862503fe209c7b18447054e1f12095c86301120bec044818b059a0f5c36a86250092067403d8b5b0442094423e8b5f040a3bf40e18b9f21721f947be80b9052a276c0e981b70d4a272a08ec0e50db23a1478687ab0f163bca08ac1bf0472) (ReplayFast.packedGroup 6 0x145424d84e50aae3f3c6b7419d9a36130c0ce87c90d82439c0ca419d9a36125c7658d0b072e17a207fc081044a160401980ff006e00e468c8cdb0002067207fc0ff000206bc66d8d9d1b3613240d690df263906be0ce8d191c9a39a20cec19d1a362b8c27284e91f9e332a0cec4c922fe1c0437f87cb0d823b14099d0e702474c640b640ffa3f60b9c3a587450e0e1f2c07f8ec51cd2346c6f281d9035903fe66d8d9b1b1e35fa040c2250b0200cc03e8089010203fc00580b10072040c1c780c50ff21d143e58ec503fe002c05889550936048c0998249123904ce6cd8d7f1a72074c21c40c5801608ac19080c48247255424d853b1b3635fc6cf8603184503fe044813081030224098808900fa08941148de5180a08ac310880f0366010c0ff8e69024635bc0e9811101fe0202091d0951e2a1cac6fa80ff84921b2a03ec0890262163426d80890b162c7417e8043001608ac00a80070162128403e85310a9a152c2ad84f1024616a203ec0150b0200cc3bd8537166a2bd2019c03317fa04cc03e8c5318ae0cbc810407d81fe01f462c858102660b84019879f17fa04ae0d781a10e06127c5664121806a156a03ec07d024230a40998c5300662ff45cd81d71171048603e8c2918a600cc5fe81330242315c0ec88bc824300cc5fe813326ae004a03ec28d18a600cc5fe813320420c84197853318ad00ce04481ff17e200d40908c1518b204cc0198c57098e00f403e82e91f1a1edc3a0874718a2002474b87bd07c21a2462d864d02550486019813305c20c848d980c5903e2f1a03ed02f18a900ce044803309ea01f40f88fce80fb2e6c0038c5b018a31445f88133006613d426d819d05c2039c0f88f4b2166048425f8d450a6e3164328807d1aee0dfc77b842906ed07c65f8800718b600cc26d8133044a31647b3875f0ca217f41908f86806703fc0998c2917e230240198b9b05fa31046298605064607c47c34033826630a40198c52818b2fc409984d10cae3e342fe83210e2603120f8c65118b104ce0fc8bfd18a62fc40f88c5b000230d40fd85fd0c02315c1eb932117360cac09941fb98b22fc40f88c5b000207e45fe80f50e061ef41b48c51186a16dc32783df18a907e662c8c3503e2316c6298089185218145f8800b1736132c32b8c5107be054462a41f1986a1b545fe8bf103f207c461a41f9800242ac264800718ad07c607d83e318a107b61708000837b0b0c0de8aa908a60aac6bd8805144a17dc4a341bd856205e68148ab082d302a4813409982d202640bc41b1928e09cc0fd894703f209cc0f681fd03e215fc4a381f90f9a09cc01a81ed040a07fc0638f1503622cec98f820d1dde077494841b18366464410483f9037e12fc0de81b10f9a0d8c2e78f31022908360f6853316764c7c86e41f1841a251c13981f9006a07b40fe81ff1e2a07c43078905149e291c2d0815322a907f62998d6512be0ac44be824f252107e603581f90ad207f401a81ed044629444af8905149e34fc5234223928e09cc00f81f083fb251c08c82731ebe251c0fe903d03fa086e106894704e646ec0f68eb1077e07c45278a4b174e28420f8c2ab03e10836740897683fb15fc06b894704e620741dd41f9928e00d40f68273226a3bb440d868503f207f434b906100d614cc59f88d712e625dc4ba913283fb251c13981fb82323d7a0fcc55b00860acc06341f192a609ec51341ed928e08ac139822503da07ec602880f03f23bb450081f10a9608c47e741fb84e607b400a883709ae09520fcc1ed128e09cc602880f1dda07c4587820683e335943d941ed928e005413981b3106e30147768569026107ae57f8bcb06522f5a0f4c2cf0b7d077e3038e62838b49f48dc408b89a6022a034c4d30f8d017e831805e8043008400880688387378c6eb83291bbd06ee23083ea83470dfc04741a18ca211fa0cdc3351a290666948901d0f6506564318d028323372468a417b9a36336c68e8651033105b671690b31add040e1708135099a131c0038e6881ff001c62d40d5a1662cc2069c3b7090e447c3d585650fb629b44358a5480b70a4c02d40ab88964a2a04ac3d504a50246285850f022102060ff895d044e020415180d31691021e2618e9d13c1016e07f8aa080370654362400f91160bb40b640038986346a000c0b10002022400581308003003c10483f90162000c00d80910426086466d805b10c601140418d1506420f5c68c8d0309ce31d40438cef0c0e38fc68983f51e821e143c686bd0dd20004183408780b6218c0228e4f006a0f5c68c8d0309ce0b4c0438129079a346c671883b098614ec07c8293033645142c881031a250246058800f00060f5c00d8d1910c6340c5988ccb1a2a05ec00d8d1510c6340c63a83d71a320ca41238d1d190a05440488d1280370f5c00d8095015636d46de83d7029a2254064c39d01d502ae01a804507ae08241fc8213010e04a409380ab019232dc6438f27047a2fc2064c20907f200d404383d7019203e407d82fe819300ec8a386c70dca39a438180b9899e3b22055ce631966201c6e04095803600d402283d704120fe40a88db5196a32dc10980870992321c094812719223c9c5f88b230dea0dfc65386550e21021e1b3862e80370f5c1048b310426006c01d808703b239a46cd84cf0a763b2437e87051d2e1b9c9aa81ea810f)) (q (ReplayFast.packedGroup 6 0x39a46cd8d190b0201dc01f8b2f1dc61c141bf8749196a003c73480371a32133c0478e5d215e2f5a03bc00f00e600dc7348d9b0a7634642678581016200048758107059e02d2039c00f040203fa018d0211a2d003e1128073006201940008045001e01dc5d18093196101de0188033001e021c1c88037000601cc032800122fe02c4022807717aa0f7c1b48bd080ef01dc19a8031010e01cc0328037016239c41ef819680ef01cc0188065000201dc0074093866a01da043c073006200cc0328001006e000c073917f0dfe1b0438087cb008a003c2c0931d1d8a126c5dd8515066a365a018c0e700e6003c2818581010e00c41bf8123190e2e8c0498e76824700c41bf80870a06039c039800f006e160464381230a7643aa018c073011e00c2091c00105c204b46da4031810e01cc2818093010e048c0398037000616040188ba303560cb437f8ca10d823ae498c8c7e824700dc0188073001e1604562812b0161021e2818133010e2f1404380b100e604bc6d840878a0600dc0018073007604bc0d586ff0d821604007813301ce1c043e5812306fe04ac0439319059e307c3288141069a3ae40a48d6a828308a43d9412b8642423c0958bdb066a3982091c073001e00dc001822b0b020ff40914133806e000c039803b025e06ac38087cb01ce003c11585810346048c35a86c309263662097c073000204bc59781330e0a13f449c4133800201cc17085031bd104be00082e100e6140c01b902d216637a2091cecb0d6a364a083d2d921da1f42073c20100e6003c01b80030b0200cc0228065000245fc38086ff0f961b043a981070a2a126c272855706fe048c0738077179d039e2ae85731d72039c1dd4123801e01cc0198065000200dc001917f0b021bfc3608045263201dc5da4107806601146a78335029a2e8a07bc1eb23e901ce0398033006e048a039c503006e01cc07b809d028103de07b80b110c6066c5d540f78642140c17091631272469a039c503006e03dc5d582250402301400a8d1500e602c400081af19de04bc0af81cb036d01ce01b80f71756003c1008cdb0a7608ac2c082e124da25541bf807281ef00dc68a8503006e31d40358031001e080466d853b044a000c115858101ee000481682e112aa42bc75c837f03121d0468190c70d7a014c18281c681ef00dc00185810266332c75c8b7b1a05003e01b800f1a3500de1028080801f067400084c90b02397c0078033044a011401b8bd9066a06b419681070dfd003e0e1819d0002140c007856f0221003e2818e5f17b20cd40588827002a180473683e50f2202c41f28e65204608ac1f180f7001d070e72f819d000202c42818c05002a218c826856f0222180473683e5204639944ba82ed0f2207a20d7c50304e6181c8888110833b00fc26485030b02397c197819d1ade1aa489c9318833b01941708503033a0894096419d8b022f6475c83251c5904ce19a8ea8814b33bc3038d1480ef00cc2c0866b0dfe1b04267851509364c74054807680cb00cc0228081044a0b840528133205a0194859838f178e3f9a099c0330f3202940228e6917b20ccc6d840a5814a0b840228081044a00cc099816d071e43120b6cbc921663bfa099c2e1008a00cc3cc8864820f43f40b640a59fce041c1708045010200cc1c78f01014a3bfc6d840a590060dfc11284bd02ba0294464410782620116083804501020f5c0588007006604cc8628c748267431468d85a51a39041e115804502660c8425092d30a9602041eb879f0162001c019837f071e3c04401933522e20dec72b841f020e1d82099c04502660f5c81080b0826701141eb80b1000e02042c080331a3634746c887f90e8a1f2c7614045810200cc0228123829a31d204ecd15032201461948194808b020407f800300a22bac1128581008a32dc72f809d035a1bfc3608123065e0ca405888631c59048e5d48122813b0004354832f212a097c5998dc4808b027404080ff00060144845812915d63014112822b0b0200cc1bf838f016200040228863035a1bfc360819d0a2a0c8409990b5160a4cac73884a722b106762728fcf22f104ce431904d0642264c85a86ad1799027604080ff00060144114908b15d609cc2c0803301aa32c404e8e870e021bfc24d85390f961b0465386c3196606740998000833b14545db832f072e02c2099c32f1fcd03fe65a80d5829a00ca05ace6307ca39aa001c4c90005014602880d501fe070c1158c0500a20c8406a80b10c5e44441128001016a011400a854b046502d6602806b045608a40888eed016a2fac34d8185082a12243d58e8501ca030449a893681ff218c05840d5844a020402882e1178e0354028808101fe04cc4058d1882670144040832f1a2a014440580ff85c200cc1c79333065e397a028c081044a1604019805101fe0b848fd932f071e4ccc94081d90c861bfc360813281ff01440408581006602c400080ff1bc633bc3b18037035a378437f83e50d823df428c40ff80a200040588c05059e44440888f7d07ca077c73840518102089401980ff180a209c2c08051007247ec173874b0e8a1c1c3e5819d1fce346c4aa83c50936342c21c884b1662478484a419d965e3462028c58101620004028819d1a3239a498e866b0a721c0472087cb072e1b0c731419d833a132401b81ad0e021bfc3e586c12632) (ReplayFast.packedGroup 6 0x136c007868302c619f408480c7801e031a084c00f09b61a0c17e81630776004c1eb8221040a09440ff81090cea3d22084d3290f362d0c1658b2702024c9415440df8b62165c2c881bd04e64a7431183410642003c009883d0212010c0b180df03e6087c2a48db706d611da084c591001e004c1bf82e11fce344c59c8109055103d6302832100b249b407a85b1001e004c1bf82e1218a0c8402c800f002600dc59c40f589a2003c78d85b906421fa402c87491d8e0dfc00987eb1a3103260078bd50026398a00dc2e1000201641eb83c10192345c07a87030f7a16c4204801b0b6d08a615c80c10601089e1868f3c844b0f44434886307d9088e2b2923283fb146c0fe4081945e39d201ac0350101005600a8f82823b00d408e4115802a045210ec0150da5086e00a8592830f00d40c3420d802a09b2105c0150d0d080e00a82b483fb005428041fb802a15da0fcc0150fdd031e01a80c683e300d448041eb806a485a0f4c0351a3d077e01a8e4683af00d467b41d1802a3a920e5c0351205071e01a854a838700545ad41bd802a217a0dbc035090906be01a83fc835b005441d41ab806a457a0d1c0351695068600a8fec833b00d446c419b806a23520bdc03511fd05e601a88f882e300d4472416d806a24920afc0351245057601a8908829f00d44954149806a24120a0c035123504ce01a88d6825f00d4494412d806a2442095c03511b9048e01a88e6820f00d447140ff806a23a207ec03511ed039e01a892e81ab00d449840cd806a242a062c035121d02d601a8912815700d4493409d806a245204cc0351219020e05585251339005e003801680b3010c041805700b200d440f8569002a022417d8099013a02d4116820503fe06cc42c826f00162f1c4a38294816b022404e844705f602d412481ff054203144078a28816b094c044809d006a207c2b4800b180a3bb4826882907da07fc796409d801e1d3a04cc6b70e9e08142504093801e14ca043cd3108060d0401a855b00ba452c17e828d04a609fc9628b530486232414d82068103084c0ae822d04fa0b1c164821d09f20262032c4610515018e031806505f501de054803280cb0a24031cd7b253200d4032806300ee11bc0318d7b00c62ac448b837f00ca2a8c09d80771552061444e889f20f61e943d587b10f1e3a141109225026e26fc00082b901820c0407180e5009e03f405180a71f4e15aa031c06308da2a440548033040a08042ed8081204249b40bd4081800204da03bc1791c360ac4527406580ee2a44032845b255e40640de8a4e80ef4c3c032c065149e01dc558807d88c6074203bc065149e018c5549055055e1e945128f0d0442444c4df81e7018240247f98a9720822a42032c2c31af6118c31d8661037a229c5484063806a245a026c80b016101166d880b0806f00dc12380b1006e0924936837f000e172c763874b0e0e01145978cee808b00dc1bf80b10492431463a804512720352022c03704920dfc05890c5000e346463a926d0b963b1c3a186c10e8e1e245e38d031a2a44343038ccb1e822c3c6898033029e0f8468b4037806a156c1bf800f006e14cc4f48045107a0aa2022c0b105fa24e409a85750e8e1d143de87cb218a34742138d1a806f00d4058837f261e184c14183f11e3a118401b881f019a01143128f7d16be1ca4088818b03b2027410d4045927200d440f855b0162003c1398289045a011414381710c1e0cbc6e840458d92090a01bc0350236156c007904d209e19fc3428ee104861e5c116803185120bea007c0370062003c0228c75040201da018c00f008a00c401ec00105c24d5c16a400f806e00c400082e1016a04d42c0800f1dfe00f4100804d1a3a2eac66d86510a7615543e7874922e63452026c03d040200dc018800f1dfe02d40008581007e082c7b0853b0341003e1128037016a018c007403d8062000400780330102001c0328d1d1a36169463a4031801e001c018801d006e081c018800f012616342c58007045201341298b0d0256041c464829b12b900c60078007006e163401e837f0452013404380b101ce080412a827301d62574889807d00362f54018848b06623be203ed08b08dd0136114800f051e001c2cd82dd252100f60078015007a02d403e80ff044a162c2c6801d04a62c34103812b020e232414d854520061dec008804d0de610da026c00f007a03fc05a807d0b1a162c586801d040e04ac9908253044a08a408388c90a8e4d6408882730456048c4c688e312de250c2b6869d0099048e01e80b504a601f4007801d040e16342c580ff04522c34095810707aa09cc043801b0246116c5db412b802a15044094123801e00f407f858b0b1a02d4129807d161a0074103801b020e11841ea410789b219fc2788263164215342d6884880fb003c00e807c81ff00f4049c4ad001d00f6058880b0126003c00380b10b0200f43288efb006e49b201ec00f0b02347465c807d040600f476f8d9e81cf020405880651b21021e0078007205e021c058801d001d02d6003800e810f02d404390c4816b00dc04384450b02346c2f4926d1df5021e16780010716021c049c0371a35021e167800107160b841bf902f034a089481082d502d901de007804507ae08ac66d807706fe2af40c440779a3602c401e85811dbd01ce1da846e801f01cc01b8207001e)))) (q (q (q (ReplayFast.packedGroup 6 0x270a06ec14100c6112c01689c301e2013e06e89f0805b1a7c66b87ab0fb63a143d28f0d0f6204ec22581850ace20fc1148f2b109a21b47f887b92232013c261802c81e304ec22580630d3e05040c2897d03ba03c499e41dd8282018c34f8cd70f561f6c74288a5114619bc319863108561614261850704423b3c529885d03ba3372078c97d00c633ac1df8eb101e107e61108a5281e30d440a080630d3e335c3d587db1d0a1e943b581f90cce2a64000835320ea4b241ab80f083f3018411081ef14510376110897d01ba294a0e8cc5d12ba058410e821b20b1059e048813681a711b4231864b01a614dc1f28047006602c401c816704662bd20b3c033029a1d82069c5d70cb2196c2e281d102ce07e2007c00f01a500d6007803480c7003c03141c5801e071208ec00f0239004e0078012826f003c09b40d1801e034206dc00f01b50aa600788848197003c06542a5801e183a151c00f11a107a600781e8853f003c6df429d801e26da14dc00f0a850a6600789e8852b003c4664293801e2902148c00f26510a3e00792c48517003c8f5427d801e471a138c00f16e509be0078f6684db003c2964263801e1ae2130c00f147d097e0078a6884bb003c502412f801e04ba096c00f0259095e00789e4849f003c5424243801e29fa120c00f143508fe0078a78847b003c4e940e7801e039a06ac00f01a908e60078aec846b003c57941fd801e282a0e4c00f14e105ce0078a86828b003c56b408d8bae1aac0fe40478bb60234023804102623cd41f6828904fe094c0a290b8811b08d4098929908da080404680ad8bb6094a046c173011a02b414281a3001e176c144827f241a22140e48242846b229c10280eb13f108ce2668ebf05d508c65d88651045b2ecc5dc88e0825704ac116898b093225a2116c69b100a0f9c06189628097012c4b841b9859e02a4095c19b100a04aa0c7c45304b905ae1cd835a81032f841ad8080828b0b747a281ef07b504fe007916907b5047e0e381ea822702c4045cbc100162f046f283d70116379c1f28de102a2324a045cde3098633bc0008ddf0c02022c6f0864f2149022e00083df1bba022c6494105801e0412067c5ef0d62033c3134105a61614ca074cf0b22362e445b740d384b20f6a064ca5d21160032051c00d25ee028c52b80d314be1784006908b14ba22d406480e913be25242488113135e34342b3871c81d300340c68854819303245308a590c5a003427d8961211629740698a5f0a1a1a4c46d80a314ae21cc45a8a5501863e542b28105115201b41ab83590fbe1f5c39987730fa648941d8854f031d034e83b800c8147028c006818d04fe2d7a064d0290019028e006818d16be00340c689df04e602242468961001a01c483b8a5f062e01ac0518a450a2240a453086910bc6236c16b818d14b20fcc45a8ea10cee3ce431682b7077e0f841ef922501d21e4c3ca87330eb21c2c74282ef03ca078c78584eb218a368c0dc8309066d028e00688db116a422c4068a5d1f2a2952006c00f0019025e17b849c801b00340648a5e801b028c04b800d14ba22d452d818512c214340b782730261028e04b809b135e296c52e869f116a06140648cf50236034c18580a30bda199c4348487077e0d4452c84230f49034e0648a5f012e003452e88b514b6295406189610a1a000478482e11f71032604b800d2565025e0078a5d14b6291445a811f18ba298434a818511022584037850f0192034c2378097080a295c2078bd2823f296c45a8a4514be258403786e3023e0304632411f916a296c52284150eaa1eac742818501ca03044d7869b2266295452e92cb1fdd028e52d88810ca6047c67a811b061621a204dc20902c100b60168075163e1b4204bc161001a291402c801320c625844318001218a0642006c9610642296c52e806b116a21cc43b8097088e08b400a80f301363a2442780a7014602fc006874b05ca000204dc23114b5025e52e806b012e05ac1e6813f0165025e04b807f14ba296c00a809b079a0acc0b0409b80d622d40a28653109e21b406189af0772295204bc3510466005404d8097079908ce093812914b6297434f806b02d60f3423d813f14b222ec509416b94b622d405d816b109e08c622288810886194a116c9610026297403588b514b60614223816100020b841a282f7208629541dc869f116a0d441b78a590ca62144436862d0c6a26bc530901d142505be84091ad0ce205ba115c0c3057506f633883c282d305f40b44175836617620b0c00f07b503660b080d8826b133c7bf84171f79009601292bc82133ba40ac83e680bf1bc402f40f5a39a40d469440df800e021e07a80df001e0d046988533010e4b7a07ac3d70162037c09a800f00260dfc044926d1d8e1d0435e90c51a3a31d45888d03021203d41f98edd199504261eb80b101be003c009808918ea2c443098d1d118e338a07ac08907ae02c445b8f9719c6095c2c440df87ae02c4007801306fe43141eb80b10212037c936800f00260dfc2818d1d18ea345444780f50c0a03cc78d81750b220fcc1544109801e037c009837f07ae1ca206fc00f00260dfc1eb80b100b20c8409a82e30e8e1d143de87cb01be379c2138de481bf24641eb80b100b20c84007801306fe04d417187470f7a037c2dc85fd119a042206fc3d7016201642c880df0213) (ReplayFast.packedGroup 6 0x5d400b82a8810b171c11d402f80a625740178075914e028a017c821026e03bc190819b104a014c4a88f330f4a1e3c7e9813d02721e9c37580d30d323dec02d815506aa00bc05f80b680a704dc0cd8f330f561f6c3d386eb01de0c84069869910422094063911312ce021409d805312c23dec02d8155005e02fc05e807519d602de07d82da80eb00bc3188633085614243da86cf00e9014e09b819b01a6031c042911312ce3ccc3d587db104220941bf80530cde18b4318863308560b644bd4053826e066c06980c7010a444c4b3882510421f8c49b8f330f561f6c742818501de0c8434c885119d60d441dc8963018615948b380b720ea3c2c1ac835700a6142405383c70d9a0ea2087c0ef01a617f40cd81370896259c176804720be0e944b18351075e017427640c783ce03bc19080d30bfa2084412819b026e07bc49b80c70fc613b416780a316fe00b44b3410b814611b4078c0471f6503be077896f008e229c4b081df006503be077930f01e1040e233908c81e303bc09b895f01a617f4152809312c2154c73a841312ca01c40ef8c6c81df25a409b80d30bfa0a944af84150336061432580d10f561f6c95b86510b05034e08880ef01e2034c03592b281e3044414681d081df044483b896881a7066c0888c5d12de04dc06992df077e15c41e8896681a7257c0cd8111026e1a7c4b2840f085a338401287a912c603043c1893720c60bdc7e2934105e1033e8318160818f2b7495e40a59662002c0e740498bfa012204fc1691e5e349a04bc06b012d026e2a98e6880bb118c02e40858a0a158c89040738bc609e4286861080b702a425140598152011c019403980722f02005c00b00b101262888166801b01cc02d800d08c237d402d8a8900a22a0422a80b5049e3edc3368a6b06a20122006c0b500a201dc006407380b62a2405a824f00a22a0422a80a1055e457450e91691371017680a8fea80b7118c94c405180a2287415790291511014602d846b00b6051c323845d08820d445448051054d016e127805b1512297c0a38647016a45a44dc8567018221e43ea8f0d041e079c153405b88be404a028c0b5049e079c0f789b91e561c8478687730faa3eb443c8a6b2066028a021c00b04a900e6035811300460c848104023801633ba00dc20700170c84028800b004601ac125800700ba1d043918c93040a050c0a683e106ca306c02d8c2a801701441028023000e006c0058321008600e46a740439a12181c86e40398c0e02c46e18e3b1969008e1248050803701441248051008601cc0ff824b0bca058c10282cd03164c2c0e1801b159e008c574401b80360144125820500e64c2c0888221123a001c60581d30215006e02884450b92014412584470086058c102807303fe062c0e1809f010a4c2c08887c11dfa0b34110891d04d6001c2f284df001601ac190809b044e0004019810300720ba43a38789006600046a78af5083a043c0c2801a8137026c694407380a2010c10284df0496111c039819f1eb63db48c888751fae123c1068df501a6405204dc371162d01ce0058f1f00a2092c0b184df02c2031c2e4830280bb044c6f78f8f192501460ff80890086002c028807b00ba094410283ed0506184c12290b9264a06cc2238163022a049202ec00b2226082c80082a70c8206cc4148f771a51014604481ff04a20814913801506420fc41f6844702c60a0c04f8e0f07ba2db408d80730c960c9c78c8375016200cc29b80391d822bd200dd04b0239000e1028c7500360c8468a8051067e02c402e80df1a32026c3038cef000601042108b4101e61eda028c05101be0fec00d40519a2a037c68c8c750136181c0758cee8037006c17080a112722c4403180df18ea3464067850d014a04cc031806b04e62b7c144895e8037006c058800107ae423c1f18d151a3201442fe8863261e17b44ba40cf9a2a026e68d81511a2e0144058926d08b21d143e587411d2e140c2e5816b1a1606248798e9280a3006c17083e50002346c0018d151a2e06bc68583e31a26065428b87bf070e03ba00dc0df1a32347406780b11a2a180468d8001098a006c19f8d030136145a00dc0cf0162346c0288d1d18ea006c222864f0cca013a028c0df1a32033c05880511a29033e06f82e10322033c68e80df1a32180468a40cf98ea347427b87470f7a17d468d409b8f861ef42fa405583e62162027c04f155a0154529809b019e28b407889f0819f0154529809b156609ec4be409b809e2ab4987805514a6050403187ff0e761b7c04d8a9510de337204dc14100aa294c0318273019e446c54c809b138609fc49e8a28819f033c55982c100c5033e02790771559026e04d8055809e386c556404f82820774035806300aa21b44e180cf009d01560ee8055088a18e43d041dd82620a3402a40f184ea25f2067c055050e04c402a9341161e015402c80cf268203764678160819f0a1c06740559566015407888991d620f4406e4055956627c402a827912f901564f88ab30282018c0c2897d0a1a1c6c0b789c3113201540358f95153215fc06b83bb0282018c0c2816f1132046c4f885e310c6077406ec0dd154d077611283d10b620fa422284c080ab046c0a0806301ba2a9c43482f70de2015481b8a9880ab015412c8a2881e305040318ab30eaa1ec439e869f030a25f47f8933b03f2)) (q (ReplayFast.packedGroup 6 0xbb40988089000a11841f8802b1ba50016004801b150629dc31680c5005e09f402a850d001e04c47e8827f13c60adc2f1871b000a26d42b2805b2572299a02dc00914de2a0c53b862d001e0bb4017826300aa278c15b83850abe15944968a67019e07ec49e87090835014e004802f00aa343c3ec87df02c21cb439982af143204c413f916903de3cd413989e314ee0a841539225045e19fc1df90471e7229ba00dc00904fa0154017850d001e06dc02e801b014602740db832102623cd4139912f14ea019453e8267005a45544dd92b914d9006e04e850d08a6014c054801b00b634842438f9f0212056c33887a90aa21cb43f8813104e644bc3058a75079e49bc12d89e680bb00240db827d00aa00bc286800f20aa1eac3ed81311e6a09cc13f912f00ba21ec051405d8a1a41543d587db04ca1e943c787a90fe201744d88455019a0abc8aa8a17127a298a02ec4550a1a019402e9225077e3ce429e8aee80bb02644d991552572299202ac05500d6093c096813104e609fc044825700ba05cc453804700ee032202ec00904fa090c096802f08aa0abc82a82410f521cb43f8805d0142081c0f7816080bb178c036810907ce056c0ea852704b501561278009048601540e4800f04fa017409684110eaa1ea43f882730c1a16c43c1827f04ae0ffc1df801b15de028a02ec03904e204c4005801f04820abc4fc817280ab003c004824f04fa090c096818502c2006c05192b905da097c7858e850f564a2482a8172803706140c7400f80360a94004802f036e003c540824f001a294434f92ad063629ec8fc806f137229ac66b884f1d1244847cf8f7b0afe035c3d480bd014e19bc3ac885106a20d741de874d05ee1d041758336801f00240db801b054a024c017805d00c629340408a4902360f4c03989dd128e1c6c4d68de30112003c52380011a32027c7f3400f862a017c06b800f00aa34a45148b571d4602b2039c27f00e50206031816f267206c44d6407380c6292481e91bb1d62292c50883bf174d0176004827d036e006c152802f00de020412192ad063626d4533808505ee017413f88c1143201cc20983c9226a01440984073848601bc19c87570eba1d6439887810e1e1b843ec8cdd01ca038491985830856056c338840114de3adc89a822f036a0a5c61781e080bb0bdc0048243054a00bc4f186f1001e480c02e875b00e5017620983c9114e01742f940858012020401781b7003609f4121831b14ce4ab483189b48103006c017806f01262e5420a82f70eaa1ea43ac91bf05c22f1a03ad2a90499006e1528093003602d2028c00b161e037200dc12d001203140a48415005e06dc8d687a90f4a1eac3f8878f0fb601cc42d80ff02e223040e580510c1216c43328463088a006c04c40518ce23e6a00dc27f232200bc2fb81791fa60d442bc8193262e208c0df8d2902ea138437d8b36801341dc8148009005e0144037809d010a143c0c6806b0036024c05a930f0146154c8438e7508260332028c085003640a4027907701260a9404d8074801341dc042801b20520a940048a89016a014402b80a280a3006c004805114f640a454482a5012611442338e628013006c1528085205200240a4804f00ea015e2a9852e8013015c004801b054a024c040803b261e0b8486e80a28103006c1528093005e4c3c05182e10172047c09081c7001605842bf80d701023f144468071015e36341e6408185c21b741c78819010102e688a8bc680af006c1528093017e2f8c5ef8085026202245f28baf08ce015c05c8413204102fe00d8093054a05445d240b9814640a42a9831714e901c6688816080af00040174009a0ee006c0e38093054a002437d870d00ae058402a8c6108ce116c051837b1701002600d82a5001200ba01dc0711272040a004c093001633f464e803b1c2e063409080bf02c2082405c88550dfa1c1474b86e7021a002407c91751b5e36a461640bf80162c3c61d8e1719fa05841098209016f3c9c6c34085816e0324042823f0036018c814817308b60b5c0e480bf049e024c152841308ae39ca05fc085047e116c95740b78036021411f845d255e0a94049824f2066097c096802f00c601bc16b81c908260be45ef91151c650216987801b20ee0a94127818d083e04b4017806300de40a40648085025a05cc0178cdd0db61b64145870b0f1e3f0442a835104e22b540f182590539006e00d8075a61e028a00dd07725ee0dfc1909029005e13ec00d8085016e2a2453d80b500ea29aa05bc0530aa6343c3ef87d70dda1b7c39987690fa602dc054809f02fa038c1ca8a6502b218b491281550a9e3e3205bc15d089a0262042c12d02e6097c11f844d0f2a3a140b4401ba5ee0dfc042816109220ee408c90fb0036219a042c37f20ee02140b292e6810b068c406817703d60d3c151829509ae34da029c09d013e29b2017c02f12d240a44b781370336014c4b082af145625440f7916912ce18b411589630772124411b88fc80eb18b41154053805e25a4233802f18c225a2017c02f00a611544b74053805e0b3c08780a2805f014c4ae8075026e066c79987ab1d0a00bc0b48962805f014c09b819b1e661e9c41f893703be00bc4b3895d0ece1ea43c183b906a20db41c982e1010a03bc06985fd2572418c27682f705e102162bf80d701de02142bd80331a52) (ReplayFast.packedGroup 6 0xa609b897702661db40274021a0b2257200cc47d00410046008801903ea0a12013cc7b190607345d2401d82c20a2400e816102620086005818b1dfa09a417d8015173e005a00ec1610232333a009c4ad00260cf4144816120c60b84000828d02220a5426c826d011200ac13983d70a06007410381ef042a03641888867001204dc0db9243105e44bc4c44013800e008400982548043024c30b861d020a004c26c801d18ba0a0414c81c504a6081c0b081ef012a42e44eb81bb05e9004e04484ac801f00840b0400d886249d2002c005001e0c5c0028321001e00ec005800d2052386c0b080130011003e007800902c2003400290290642009c52181ef12960224103802900a201045fb8b3c8053003c0029029001a05840048a4303de0c84030809301ed009e007800902c20034002818d06423d7c0988777022e452c81480138d92290a006c00d001f386c002400d800a0584007801300121a74024902902fe0ac4013827b13a216d40da87370e761ce438586df0fb60794111802919ba0032014c1cb04b205b2006c69d1a1e234c09a800c804f00241589029020e257496381ef11823d0c4c6401380121a740249029026e05fc13d82c513a21cec0da86df002611e401382b10289009e00482590525004e8148012801f00240029029001e04dc037801385620352007c00510de09cc007800904e601ac8148317002616cc289401388260ac4055400f80d600240c6902900de20d4209908705622652002c005001e0024009827b200a001400781b702c2004c013800904f62bf439b870b009200a4016812f105e19cc0af8259036a078c1988000805b07bc00481b704f62bf439d86df0e6e1c2c024806f001a44fc0f24029801200a4155817a805316c400481b704f62bf439d86df0e6e1cb4385827d009201bc006885703ca27440ad81b50f4628f4381864b064e1ef498b89d9113645aa013c00904f609f4024921d096e00a420a85df0ce2009c4488009025e01bc4e881b5262d009e448825c8027003c0048161036e001402481370026006c01386710bfe48e40164027801201240db81370036009c016d02b1182490a013c4150c11009646088be803706f425b40138026003c004800500360ac400489a3129e401200dc5b106420014049827f1ef9004e2d88321001e00240db800501262b242d88321026e01240498afd0956004c4ba80470de60c9c33289811e720f7c86e401780ea0952002c0050222005c1978000802f003c190801700120444049801b008e176c73580011cd232d42d28032803737d48b488c115d2006c40282750562283a00dc2b115ed005e0b0800f864200c2002c1110642024c0028161002e024400d8111002e024401391210302120c337855f0ace263c3d287ab02461e3c742806f001e337401282f7138a02ec1de836106a21f744e640278222005c0488321012606ac0a7806f02fa039436d875906760ce417082f7178d006e00b84450296054c00d81ab139e053c7ce80e300de195436d86d915ee1d6478686650672084417b81b50119006e22584552472159c4ea807d1399005e11a823d01ce0304037818501ca3a143d580d109061aac22286630c76112c11c40058222001411a8221001248bc13a81fd11820aac13040058642006c10481110126005c002827304420294088800904ea009c5f58f151de9009e0da809102220c8404991ad0f521eac3858e850fb6014492c802701fa3c540f8402780de00340f08f271779005e190801b0222005c109809303fe4a1200dc2210012061c0c1814e802f08841098217042a0244088800900e21a84162922f07861f8451d87370e76053c2b082ad0eb21c2c36f806f06760794006838f1f7900160488111002e088400240178d420b14917882f0e6e053c569870b00de40ec5e14013826e16cc088400f80de2e3a006c06f01c1002600285d52566021c3d0400580aa003c004802f000a2a0400680b5030e1a7c53d8013151241ec7f889b9001a29ec0c3907b0f563a143d2878f0ed6112405a801714d60ee41a88fc0802f45548ad80971e15004e002800d14f601540048a810d3e02d40078321008e335c01687a513721cc4085800d14f602d47bd806b02623cd480e8a1d0112176c1298635040e08bc0f38296800b002400280130146005c02c80c4802f00bc0f680050026028c00b8463008e200a00bc055005e143400280130036028c0138047015e014c0b090fb002e2f0a013c055005e143400280130146002422281b71e521eac3ed8583008e009a00bc01704dd014e1dc8160804f00041c780328037028c0178001008e3c0440190dd08c60a441ba4013800a11b4078800e800b00bc02a800f000a004c1bf800b0a1a0c8406f8cc70001004e00d80050026028c02a802f0a1a0024621802708de2a0c2a98e788037003c002807b00fe002c0358055005e1434004801b0146009c06280571505009e00481b7014601ac02a802f0a1a0edc79487ab0fb6160c2a98f7b0139006e0d6832106fe0bb443884610342006c28680530a6a29b45318455004d014e0eb80cd004f10446a5401b818a299c0db8f94800b002413e8055005e1434007801b018a2a0c0db8005088a115c94680a310e20bb453380c31a4e0f2c3ef83510dbe009a002c00900362a0c02a802f0a1a003c02985530146))) (q (q (ReplayFast.packedGroup 5 0x137413f8273004e00cc07681770de21724181800e8067009c01980b312ba40a40dc40278062009c01580358072094a013c027006a00941a7403585da009e01c81a5049a0a34013837f000a3f9c100800104e604dc146827f05120014004816102661ffc39d86df1e8600f2013c03106fe0694103803f004e0a347f380350126301c144816103de4a42013c013034a081c01a803f004a00dc11081ef25222224009814d004d00fe1468004807b018c004813312e605f40744039807e00e40f680310072009414680051e6a004c0b0803d1e220d340cc403d807a00c412380251fa23cd410082a90d024834153895c807b00f401fc289006100f601c8013004a06940b08031048e03741038069172608540f78ec90e061ef413f803d20520634593859112ba08b411885ba807b05840d28031040e07bc13f8025048e0a345c98039002601a476487050dce085c06e8273007a19942228013004a0694453902d176e06e4019403d848e00e400980db08e603cc8a3802712b900e601e8007007200940d2803f051209fc79a8fd11a0a45a40f79059040e19fc34082a91e2215642058828807f00f40038b8c804f00940d28026807b00e401881a5048e138c012803b84fe3f4479a8221244e0fb414190b9060645a407a807107ba13fc0e08e4e804f009c0ed8ba0807300c401bc28902c100c60128130805f09cc02590290f650096012803101d601ac017802504e60a24004828d02221a740188037003a037c13f803910c6418c01d81a5006606e47a38c6102ae19d433c803f1eae086425283cd07be080c315803d032d00fe1398033037240a43cb895c807b1804609403b9056067201cc321005e0112018c03705da00c201bc02505120a3413f8009005e0444139806b000a04cc0be85130e761b7c785897302c200bc02f802984b24a42012c06b005200e4021802f0032074400e85db0012044413b802512b900a601485e52052037c01781a5002e0024002877e802f063412a86af145a174c223826910fa33fc00b85eb03ed00c61bf802f009900a6017803101be00a2018c0370062023a01bc02f01be06a43828749016200fc4058d4f08b24372018c0df005e00c4014c06b05c2022c8ab8005005a3e440144031834a00dc126402f81be00ec0178ddf00d6044c01f81ed007a2cbc3828749218a1164902402f805e00c43d0802c806300bc0b0803b03da00f403583210072076406f9021041206940188078807700f40d28207051a00140178161007a06940f682130076094c003902117f100ee017816103de09fc0f682471a0900c61098e17016e30ea017c289003100b60b080050361) (ReplayFast.packedGroup 4 0x42007c00f000627e40048015003e0ac435d894e802b0024462895c8023000c098400f8002000c0118130801b05840f782a70d0201c2001c00d0512003c146800502c2002409b806b04e6000c028813303061ffc39d86df1e1600a44b940038512003c001800d0512003c093812902c20224429807f00f62d0410381ef042a0404056895c801f00341468f3502c200140cc80150402003414681111e6a3f4413f800f008e09cc008820102c20bb41a586f1043e1a04010401184020d3c0bb80250022006a012c0a1035e25740f4813f010604aa00ac161001a0224139820703de00544ae88a700370024921894501650056814895c801f05847e88317031a1ff4007834c801b0a2400d828d011205840f68025110e080410a83cd005e00c42ed800104a619940d39275001a119400a8bfb053500c6044801b051a05840128201005e07bc14f402f8002205a013cd0504a50096044820700070004001401b85120094013816103de175413985db0b62002414f8a430516072c0c1801a804f0a24012824703da176c0008089234e3cd4150834f1451009614481ed02c20224271803b04a5003e378831e800300c4146800f000a4084000400f8072003c0158252801f009c012800f051a0a24002834f005d003e14481610072009479a8035091e)) (q (ReplayFast.packedGroup 2 0xb40008c9301960544402400f800600348148e1b001209540038017000a0ac4027400380060a3c006c00f001a04c2007c0df001d0036144800f01be3f4479a800f0056094c13f8013004e04fc008800d105219fc033904c801f003c00180190261003e3d0800e8023416400e4001800233ca007c00f0016) (ReplayFast.packedGroup 1 0x10016000c0984001800609542ea8003001a0bec006800500060954003800f0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26275 : (runProg 6 (evenMask 217) (s26275,get4 s26275 0) p26275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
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
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h14 h30 h40 h74 h76 h84 h86 h88 h90 h94 h104 h106 h108 h118
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26275 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3880,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5641,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2214,Z6914,Z2214,Z2214⟩,⟨Z3085,(R (R Z7750 u40 40) u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u76 Z185 76),Z4532,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u90 Z1424 90),Z5748,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2454,(R Z7064 u74 74),Z2454,Z2454⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z446 65),Z4847,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1786,(R (R Z6003 u40 40) u104 104),Z1786,Z1786⟩,⟨Z2645,Z7256,Z2645,Z2645⟩,Z3491⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z5281 u84 84),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1929,(R (R (R Z6646 u40 40) u104 104) u118 118),Z1929,Z1929⟩,⟨Z2859,(R Z7429 u108 108),Z2859,Z2859⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4209 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5663,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2300,(R (R Z6964 u40 40) u104 104),Z2300,Z2300⟩,⟨Z3119,(R Z7774 u118 118),Z3119,Z3119⟩⟩,⟨⟨Z247,Z4584,Z247,Z247⟩,⟨(R Z1494 u94 94),Z5779,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2522 49),(R (R (R Z7138 u40 40) u74 74) u104 104),(R u49 Z2522 49),(R u49 Z2522 49)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z555 79),Z4874,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1818,Z6194,Z1818,Z1818⟩,⟨Z2681,(R Z7281 u118 118),Z2681,Z2681⟩,Z3542⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5308 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6732 u74 74),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u113 Z2946 113),(R Z7480 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4336,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1273,Z5706,Z1273,Z1273⟩,⟨Z2345,(R (R Z7002 u40 40) u104 104),Z2345,Z2345⟩,⟨(R u127 Z3163 127),(R (R Z7800 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4692,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5807,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2541,(R (R Z7170 u74 74) u118 118),Z2541,Z2541⟩,Z3320⟩,⟨⟨(R u79 Z657 79),(R Z5220 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1854,Z6434,Z1854,Z1854⟩,⟨(R u113 Z2739 113),Z7306,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3632⟩,⟨⟨Z962,Z5471,Z962,Z962⟩,⟨Z2095,(R (R Z6822 u40 40) u104 104),Z2095,Z2095⟩,⟨(R u106 Z2994 106),(R (R Z7614 u40 40) u104 104),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4490,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1370,Z5724,Z1370,Z1370⟩,⟨(R u106 Z2379 106),(R Z7028 u108 108),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R Z3226 u94 94),(R (R (R Z7826 u40 40) u104 104) u108 108),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4782 u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1712,Z5858,Z1712,Z1712⟩,⟨(R u113 Z2577 113),Z7219,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3399⟩,⟨⟨(R u79 Z743 79),(R Z5259 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1899,Z6590,Z1899,Z1899⟩,⟨(R u63 Z2808 63),(R (R Z7363 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3665⟩,⟨⟨(R Z993 u24 24),Z5602,(R Z993 u24 24),(R Z993 u24 24)⟩,⟨(R u106 Z2168 106),(R (R Z6876 u108 108) u118 118),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3024 63),(R (R Z7669 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3931,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1129,Z5649,Z1129,Z1129⟩,⟨(R Z2238 u108 108),(R (R Z6925 u40 40) u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3092,(R Z7754 u108 108),Z3092,Z3092⟩⟩,⟨⟨(R u1 Z201 1),Z4540,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5752,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R Z2479 u40 40),(R Z7076 u74 74),(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z452 65),Z4851,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1791,(R (R Z6074 u40 40) u104 104),Z1791,Z1791⟩,⟨Z2658,(R Z7263 u118 118),Z2658,Z2658⟩,Z3501⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5286 u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1934,(R (R Z6651 u40 40) u104 104),Z1934,Z1934⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7451 u118 118),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4213 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5671,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2326,(R (R Z6975 u40 40) u104 104),Z2326,Z2326⟩,⟨(R Z3123 u108 108),(R (R Z7778 u40 40) u104 104),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u14 Z262 14),Z4592,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1499,Z5783,Z1499,Z1499⟩,⟨(R u113 Z2527 113),(R Z7146 u74 74),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u76 Z608 76),Z4898,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1826,Z6218,Z1826,Z1826⟩,⟨Z2690,(R (R Z7285 u108 108) u118 118),Z2690,Z2690⟩,Z3560⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z5312 u84 84),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1977,Z6755,Z1977,Z1977⟩,⟨(R u113 Z2955 113),(R (R Z7571 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4422,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z1323 90),Z5711,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2351,(R Z7007 u118 118),Z2351,Z2351⟩,⟨Z3175,Z7807,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z331 79),Z4718,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u88 Z1650 88),Z5813,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2545 49),Z7180,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3326⟩,⟨⟨(R Z669 u78 78),(R Z5238 u84 84),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R Z1867 u104 104),(R (R Z6468 u40 40) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2750 u118 118),Z7328,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3639⟩,⟨⟨(R Z967 u84 84),Z5486,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2104 u42 42),(R Z6846 u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 (R u90 Z3001 90) 106),(R Z7621 u118 118),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩,Z3811⟩⟩,⟨⟨⟨Z139,Z4502,Z139,Z139⟩,⟨Z1388,Z5729,Z1388,Z1388⟩,⟨(R u106 Z2386 106),(R Z7032 u118 118),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3232 63),(R (R (R Z7830 u40 40) u104 104) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u88 Z385 88),Z4827,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1736 u42 42),Z5864,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2598 49),Z7223,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3420⟩,⟨⟨(R u79 Z747 79),(R Z5264 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1906,(R (R Z6630 u40 40) u104 104),Z1906,Z1906⟩,⟨(R u63 Z2821 63),(R (R (R Z7378 u40 40) u104 104) u108 108),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3677⟩,⟨⟨(R Z1045 u22 22),Z5611,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),(R Z6884 u74 74),(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R u127 Z3045 127),(R Z7673 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4002,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1154 u24 24),Z5653,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2248,Z6934,Z2248,Z2248⟩,⟨Z3096,(R (R Z7761 u108 108) u118 118),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z226 65),Z4548,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1447,Z5758,Z1447,Z1447⟩,⟨(R Z2504 u104 104),(R (R (R Z7100 u40 40) u74 74) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z524 15),Z4856,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1799,(R Z6094 u118 118),Z1799,Z1799⟩,⟨Z2667,(R Z7270 u118 118),Z2667,Z2667⟩,Z3517⟩,⟨⟨(R u79 Z794 79),(R Z5300 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1944,Z6690,Z1944,Z1944⟩,⟨Z2912,Z7460,Z2912,Z2912⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4234 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1248,Z5677,Z1248,Z1248⟩,⟨Z2330,Z6979,Z2330,Z2330⟩,⟨(R u63 Z3136 63),(R Z7785 u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u86 Z283 86),Z4612,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u30 (R u14 Z1516 14) 30),Z5787,(R u30 (R u14 Z1516 14) 30),(R u30 (R u14 Z1516 14) 30)⟩,⟨(R u113 Z2531 113),(R (R (R (R Z7153 u40 40) u74 74) u104 104) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3297 127)⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4902,(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1833,(R (R Z6266 u40 40) u104 104),Z1833,Z1833⟩,⟨(R Z2697 u84 84),(R Z7292 u118 118),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3589⟩,⟨⟨(R u90 (R u86 Z907 86) 90),Z5458,(R u90 (R u86 Z907 86) 90),(R u90 (R u86 Z907 86) 90)⟩,⟨(R Z2002 u40 40),(R Z6762 u118 118),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2965,(R (R Z7598 u40 40) u104 104),Z2965,Z2965⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4458,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u90 (R Z1337 u74 74) 90) u94 94),Z5715,(R (R u90 (R Z1337 u74 74) 90) u94 94),(R (R u90 (R Z1337 u74 74) 90) u94 94)⟩,⟨(R u14 Z2358 14),(R (R Z7016 u40 40) u104 104),(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨(R u30 Z3195 30),(R (R (R Z7818 u40 40) u104 104) u108 108),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u79 Z341 79),Z4732,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5826,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2549 49),Z7184,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3353⟩,⟨⟨(R u30 (R u14 Z690 14) 30),(R Z5247 u84 84),(R u30 (R u14 Z690 14) 30),(R u30 (R u14 Z690 14) 30)⟩,⟨Z1871,(R (R Z6544 u40 40) u104 104),Z1871,Z1871⟩,⟨Z2765,(R (R Z7336 u40 40) u104 104),Z2765,Z2765⟩,Z3647⟩,⟨⟨Z978,Z5505,Z978,Z978⟩,⟨(R u106 Z2110 106),(R (R Z6863 u40 40) u104 104),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3005 106),(R Z7647 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3817⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4516,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1393,Z5740,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7037 u74 74),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3241 63),(R Z7842 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z401 u104 104),Z4832,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u106 Z1753 106),Z5868,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2622 113),(R Z7233 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3460⟩,⟨⟨(R u79 Z751 79),(R Z5268 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1913,(R (R (R Z6635 u40 40) u104 104) u108 108),Z1913,Z1913⟩,⟨(R u127 Z2837 127),(R (R Z7382 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3684⟩,⟨⟨(R u86 Z1052 86),Z5616,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R (R Z6894 u40 40) u74 74) u104 104),(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R u127 Z3056 127),Z7733,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4028,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1161 88),Z5659,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6944 u118 118),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3108,Z7767,Z3108,Z3108⟩⟩,⟨⟨(R u65 Z237 65),Z4568,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1490,Z5767,Z1490,Z1490⟩,⟨(R u49 Z2511 49),(R (R (R Z7130 u40 40) u74 74) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4866,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1813,(R (R (R Z6142 u40 40) u74 74) u104 104),Z1813,Z1813⟩,⟨Z2672,(R (R Z7275 u40 40) u104 104),Z2672,Z2672⟩,Z3525⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5304 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1957,Z6716,Z1957,Z1957⟩,⟨(R u49 Z2921 49),(R (R Z7470 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4247 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1264 90),Z5700,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2340,(R Z6996 u108 108),Z2340,Z2340⟩,⟨(R u127 Z3152 127),(R Z7796 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z295 u78 78),Z4644,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5794,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2536 113),(R (R (R Z7157 u40 40) u74 74) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3316⟩,⟨⟨(R u15 (R u14 Z621 14) 15),(R Z5212 u84 84),(R u15 (R u14 Z621 14) 15),(R u15 (R u14 Z621 14) 15)⟩,⟨(R Z1843 u40 40),Z6410,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2706 49),(R (R Z7300 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3617⟩,⟨⟨Z925,Z5462,Z925,Z925⟩,⟨(R Z2027 u104 104),Z6778,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z7607 u108 108),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4474,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1343,Z5720,Z1343,Z1343⟩,⟨(R Z2369 u42 42),(R (R (R Z7020 u40 40) u104 104) u118 118),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3209,(R (R Z7822 u40 40) u104 104),Z3209,Z3209⟩⟩,⟨⟨Z349,(R Z4775 u84 84),Z349,Z349⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5837,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2570 113),Z7190,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3392⟩,⟨⟨(R u15 Z732 15),(R Z5255 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1886,Z6566,Z1886,Z1886⟩,⟨(R Z2777 u22 22),(R Z7357 u108 108),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3654⟩,⟨⟨Z985,Z5594,Z985,Z985⟩,⟨(R u106 Z2116 106),(R (R (R Z6867 u40 40) u104 104) u118 118),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u90 Z3009 90),(R Z7655 u108 108),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3828⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4520,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1403,Z5744,Z1403,Z1403⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7049 u74 74),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7849 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4838,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1770,Z5872,Z1770,Z1770⟩,⟨(R u113 Z2633 113),(R (R Z7250 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3465⟩,⟨⟨(R u79 Z757 79),(R Z5274 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1920,(R (R Z6640 u40 40) u104 104),Z1920,Z1920⟩,⟨(R u127 Z2847 127),(R Z7395 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3701⟩,⟨⟨(R u86 Z1059 86),Z5623,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2193,Z6907,Z2193,Z2193⟩,⟨(R u127 Z3063 127),Z7742,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z1108 86),Z5645,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2229,(R Z6915 u118 118),Z2229,Z2229⟩,⟨Z3086,(R (R Z7751 u40 40) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R Z190 u84 84),Z4534,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u76 Z1426 76),Z5749,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2476 u40 40),(R Z7065 u74 74),(R Z2476 u40 40),(R Z2476 u40 40)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z447 65),Z4848,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1787,Z6006,Z1787,Z1787⟩,⟨Z2647,(R (R Z7258 u40 40) u104 104),Z2647,Z2647⟩,Z3493⟩,⟨⟨(R u15 Z766 15),(R Z5282 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1930,(R (R (R Z6647 u40 40) u104 104) u118 118),Z1930,Z1930⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7446 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4210 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5668,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2317,(R Z6966 u108 108),Z2317,Z2317⟩,⟨(R Z3120 u108 108),Z7775,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u14 Z249 14),Z4585,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1495 u94 94),Z5780,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2524 49),(R Z7139 u74 74),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z556 79),Z4879,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1820,(R (R Z6206 u40 40) u104 104),Z1820,Z1820⟩,⟨Z2684,Z7282,Z2684,Z2684⟩,Z3553⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5309 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R (R Z6741 u40 40) u74 74) u104 104),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u113 Z2947 113),(R (R Z7481 u108 108) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4348,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1287,Z5707,Z1287,Z1287⟩,⟨Z2347,(R Z7004 u108 108),Z2347,Z2347⟩,⟨(R u127 Z3164 127),(R (R (R Z7801 u40 40) u104 104) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4696,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1606,Z5810,Z1606,Z1606⟩,⟨(R u49 Z2542 49),Z7173,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3323⟩,⟨⟨(R u79 Z658 79),(R Z5221 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1860,Z6454,Z1860,Z1860⟩,⟨(R u113 Z2743 113),Z7322,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3633⟩,⟨⟨(R Z964 u84 84),Z5472,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2096,(R Z6824 u108 108),Z2096,Z2096⟩,⟨(R u90 Z2995 90),(R (R Z7615 u40 40) u104 104),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4492,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1371,Z5726,Z1371,Z1371⟩,⟨(R u106 Z2380 106),(R (R Z7029 u108 108) u118 118),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R Z7827 u40 40) u104 104),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4783 u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1733 u42 42),Z5859,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R Z2593 u118 118),(R (R Z7220 u40 40) u104 104),(R Z2593 u118 118),(R Z2593 u118 118)⟩,Z3412⟩,⟨⟨(R u79 Z744 79),(R Z5260 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1900,(R (R Z6602 u40 40) u104 104),Z1900,Z1900⟩,⟨(R u63 Z2811 63),(R (R Z7370 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3666⟩,⟨⟨(R Z995 u24 24),Z5604,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u106 Z2170 106),Z6878,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3025 63),(R (R Z7670 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3934,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1150 u24 24),Z5650,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2240 u108 108),Z6928,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3093,(R Z7757 u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z213 1),Z4542,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1433 90),Z5753,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z7079 u74 74),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,(R u127 Z3261 127)⟩,⟨⟨(R Z455 u74 74),Z4853,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1796,(R (R Z6075 u40 40) u104 104),Z1796,Z1796⟩,⟨Z2664,(R (R Z7265 u40 40) u104 104),Z2664,Z2664⟩,Z3510⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5288 u84 84),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1941,(R (R Z6652 u40 40) u104 104),Z1941,Z1941⟩,⟨(R u88 Z2892 88),(R (R Z7454 u40 40) u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3730⟩⟩,⟨⟨⟨Z35,(R Z4215 u84 84),Z35,Z35⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5672,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2327,Z6976,Z2327,Z2327⟩,⟨Z3124,(R (R Z7779 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R Z270 u22 22),Z4600,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u30 (R u14 Z1503 14) 30),Z5784,(R u30 (R u14 Z1503 14) 30),(R u30 (R u14 Z1503 14) 30)⟩,⟨(R u113 Z2528 113),(R (R Z7147 u74 74) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4899,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1827,(R Z6226 u118 118),Z1827,Z1827⟩,⟨Z2694,Z7287,Z2694,Z2694⟩,Z3561⟩,⟨⟨(R Z887 u22 22),Z5446,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1989,(R (R Z6757 u40 40) u104 104),Z1989,Z1989⟩,⟨(R u113 Z2956 113),(R (R Z7590 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3761⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4426,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u90 Z1329 90),Z5712,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u14 Z2352 14),(R (R Z7009 u40 40) u104 104),(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨Z3177,(R Z7809 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z334 79),Z4720,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u88 Z1652 88),Z5814,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2546 49),(R (R Z7181 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3327⟩,⟨⟨(R u30 (R u14 Z687 14) 30),(R Z5243 u84 84),(R u30 (R u14 Z687 14) 30),(R u30 (R u14 Z687 14) 30)⟩,⟨(R Z1868 u108 108),Z6538,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2755,(R Z7330 u118 118),Z2755,Z2755⟩,Z3641⟩,⟨⟨Z972,Z5497,Z972,Z972⟩,⟨(R Z2105 u42 42),(R (R Z6849 u40 40) u104 104),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3002,(R Z7623 u108 108),Z3002,Z3002⟩,Z3813⟩⟩,⟨⟨⟨Z141,Z4506,Z141,Z141⟩,⟨Z1389,Z5730,Z1389,Z1389⟩,⟨Z2388,Z7033,Z2388,Z2388⟩,⟨(R u63 Z3233 63),(R (R Z7831 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4828,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1737 u42 42),Z5865,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2607 49),Z7224,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3452⟩,⟨⟨(R u79 Z748 79),(R Z5265 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1907,(R (R Z6631 u40 40) u104 104),Z1907,Z1907⟩,⟨(R u63 Z2824 63),(R (R Z7379 u40 40) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3680⟩,⟨⟨(R Z1046 u22 22),Z5613,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),(R Z6889 u74 74),(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R u127 Z3049 127),(R Z7679 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4006,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1156 88),Z5654,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2250,Z6936,Z2250,Z2250⟩,⟨Z3097,Z7763,Z3097,Z3097⟩⟩,⟨⟨(R u65 Z227 65),Z4550,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u30 Z1452 30),Z5759,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R (R Z7111 u40 40) u74 74) u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z531 15),Z4857,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1800,Z6098,Z1800,Z1800⟩,⟨Z2668,(R (R Z7272 u40 40) u104 104),Z2668,Z2668⟩,Z3521⟩,⟨⟨Z811,(R Z5301 u84 84),Z811,Z811⟩,⟨(R Z1946 u40 40),(R Z6713 u74 74),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2914 49),(R (R Z7461 u40 40) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4238 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1259 u26 26),Z5678,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2331,Z6992,Z2331,Z2331⟩,⟨(R u63 Z3138 63),(R Z7788 u108 108),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u86 Z285 86),Z4616,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5788,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2532 113),(R (R (R Z7154 u40 40) u74 74) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3298 127)⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4903,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1834,(R (R Z6268 u40 40) u104 104),Z1834,Z1834⟩,⟨(R Z2698 u84 84),Z7294,(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3613⟩,⟨⟨(R u90 (R u86 Z908 86) 90),Z5459,(R u90 (R u86 Z908 86) 90),(R u90 (R u86 Z908 86) 90)⟩,⟨Z2016,Z6763,Z2016,Z2016⟩,⟨Z2976,(R Z7603 u118 118),Z2976,Z2976⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4466,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u90 (R Z1339 u74 74) 90) u94 94),Z5716,(R (R u90 (R Z1339 u74 74) 90) u94 94),(R (R u90 (R Z1339 u74 74) 90) u94 94)⟩,⟨(R u14 Z2363 14),(R (R (R Z7017 u40 40) u104 104) u108 108),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R u30 Z3196 30),(R (R Z7819 u40 40) u104 104),(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4771 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5833,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2550 49),(R Z7186 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3357⟩,⟨⟨(R u30 (R u14 Z691 14) 30),(R Z5248 u84 84),(R u30 (R u14 Z691 14) 30),(R u30 (R u14 Z691 14) 30)⟩,⟨Z1873,Z6546,Z1873,Z1873⟩,⟨Z2767,(R Z7338 u108 108),Z2767,Z2767⟩,Z3649⟩,⟨⟨Z979,Z5506,Z979,Z979⟩,⟨(R u106 Z2112 106),(R (R (R Z6864 u40 40) u104 104) u108 108),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u90 Z3006 90),Z7649,(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3823⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4517,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1394,Z5741,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7043 u74 74),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),(R Z7843 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z406,Z4834,Z406,Z406⟩,⟨(R u106 Z1756 106),Z5869,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2623 113),Z7235,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3462⟩,⟨⟨(R u79 Z752 79),(R Z5269 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1917,(R (R (R Z6636 u40 40) u104 104) u108 108),Z1917,Z1917⟩,⟨(R u127 Z2840 127),(R Z7388 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3686⟩,⟨⟨(R u86 Z1053 86),Z5617,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2189,(R (R Z6896 u74 74) u108 108),Z2189,Z2189⟩,⟨(R u127 Z3057 127),(R (R Z7734 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4036,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1162 88),Z5660,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2266 u12 12) u42 42),Z6959,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3112,(R Z7768 u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u65 Z238 65),Z4576,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1491,Z5774,Z1491,Z1491⟩,⟨(R u49 Z2514 49),(R (R Z7132 u74 74) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4867,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1814,(R (R (R Z6143 u40 40) u74 74) u104 104),Z1814,Z1814⟩,⟨Z2673,(R (R (R Z7276 u40 40) u104 104) u118 118),Z2673,Z2673⟩,Z3536⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5305 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1959,(R (R Z6724 u40 40) u104 104),Z1959,Z1959⟩,⟨(R u49 Z2932 49),(R (R Z7471 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4250 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1265 90),Z5703,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2342,Z6998,Z2342,Z2342⟩,⟨(R u127 Z3153 127),(R (R Z7797 u40 40) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z300,Z4680,Z300,Z300⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5803,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2538 113),(R (R Z7163 u74 74) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3317⟩,⟨⟨(R u15 (R u14 Z622 14) 15),(R Z5214 u84 84),(R u15 (R u14 Z622 14) 15),(R u15 (R u14 Z622 14) 15)⟩,⟨(R Z1844 u40 40),(R (R Z6422 u40 40) u104 104),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2707 49),Z7303,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3618⟩,⟨⟨Z941,Z5463,Z941,Z941⟩,⟨(R Z2028 u104 104),(R (R Z6786 u40 40) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2990 u26 26) u42 42),Z7611,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4478,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1364,Z5721,Z1364,Z1364⟩,⟨(R u106 Z2375 106),(R (R Z7021 u40 40) u104 104),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3215,(R (R (R Z7823 u40 40) u104 104) u108 108),Z3215,Z3215⟩⟩,⟨⟨Z353,(R Z4779 u84 84),Z353,Z353⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5853,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2571 113),(R (R Z7195 u40 40) u104 104),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3394⟩,⟨⟨(R u15 Z735 15),(R Z5256 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1892,(R (R Z6574 u40 40) u104 104),Z1892,Z1892⟩,⟨(R Z2778 u22 22),Z7358,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3656⟩,⟨⟨Z986,Z5596,Z986,Z986⟩,⟨(R u106 Z2119 106),(R (R Z6868 u40 40) u104 104),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R (R Z7660 u40 40) u104 104),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩,Z3829⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4522,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1412,Z5745,Z1412,Z1412⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7050 u74 74),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7852 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4839,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1782,Z5963,Z1782,Z1782⟩,⟨(R u113 Z2634 113),Z7253,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3467⟩,⟨⟨Z758,(R Z5275 u84 84),Z758,Z758⟩,⟨Z1922,(R (R Z6642 u40 40) u104 104),Z1922,Z1922⟩,⟨(R u127 Z2849 127),Z7396,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3703⟩,⟨⟨Z1069,Z5628,Z1069,Z1069⟩,⟨Z2198,Z6909,Z2198,Z2198⟩,⟨Z3068,(R Z7746 u118 118),Z3068,Z3068⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3884,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u86 Z1114 86) 88),Z5647,(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R Z2236 u108 108),Z6920,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3087,(R (R (R Z7752 u40 40) u104 104) u118 118),Z3087,Z3087⟩⟩,⟨⟨Z194,Z4536,Z194,Z194⟩,⟨Z1427,Z5750,Z1427,Z1427⟩,⟨Z2477,(R (R Z7066 u74 74) u118 118),Z2477,Z2477⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z449 65),Z4849,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1788,(R Z6030 u74 74),Z1788,Z1788⟩,⟨Z2652,Z7259,Z2652,Z2652⟩,Z3495⟩,⟨⟨(R u15 Z767 15),(R Z5283 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1931,(R (R (R Z6648 u40 40) u104 104) u118 118),Z1931,Z1931⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7448 u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4211 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5669,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2318,Z6968,Z2318,Z2318⟩,⟨(R Z3121 u108 108),(R (R Z7776 u40 40) u104 104),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u14 Z256 14),Z4587,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1496 u94 94),Z5781,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2525 113),(R (R Z7143 u74 74) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z557 79),Z4882,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1821,(R (R Z6207 u40 40) u104 104),Z1821,Z1821⟩,⟨Z2685,(R Z7283 u108 108),Z2685,Z2685⟩,Z3557⟩,⟨⟨Z864,(R Z5310 u84 84),Z864,Z864⟩,⟨(R Z1975 u118 118),(R Z6745 u74 74),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u113 Z2952 113),(R Z7482 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4356,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z1316 90),Z5708,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2348,Z7005,Z2348,Z2348⟩,⟨(R u127 Z3165 127),(R (R Z7802 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4706,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1631 u24 24),Z5811,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2543 49),Z7175,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3324⟩,⟨⟨(R u79 Z659 79),(R Z5236 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z6466 u40 40) u104 104),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u113 Z2744 113),Z7324,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3635⟩,⟨⟨(R Z965 u84 84),Z5479,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2099,(R (R Z6841 u40 40) u104 104),Z2099,Z2099⟩,⟨(R u106 Z2997 106),(R (R (R Z7616 u40 40) u104 104) u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4494,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1375,Z5727,Z1375,Z1375⟩,⟨Z2382,(R Z7030 u108 108),Z2382,Z2382⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R (R Z7828 u40 40) u104 104) u118 118),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4802,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1734 u42 42),Z5860,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2594,Z7221,Z2594,Z2594⟩,Z3417⟩,⟨⟨(R u79 Z745 79),(R Z5262 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1901,(R (R Z6603 u40 40) u104 104),Z1901,Z1901⟩,⟨(R u63 Z2814 63),(R Z7375 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3668⟩,⟨⟨(R Z996 u24 24),Z5605,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u106 Z2179 106),(R Z6881 u118 118),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3031 63),(R (R (R Z7671 u40 40) u104 104) u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3938,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1151 u24 24),Z5651,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2241,Z6929,Z2241,Z2241⟩,⟨Z3094,(R Z7759 u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z221 65),Z4544,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5755,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z7098 u74 74),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,(R u127 Z3263 127)⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),Z4854,(R (R (R Z483 u12 12) u26 26) u42 42),(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨Z1797,(R (R Z6076 u40 40) u104 104),Z1797,Z1797⟩,⟨Z2665,Z7266,Z2665,Z2665⟩,Z3514⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5291 u84 84),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1942,(R Z6666 u118 118),Z1942,Z1942⟩,⟨(R u88 Z2903 88),Z7455,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4216 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5674,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2328,(R Z6977 u108 108),Z2328,Z2328⟩,⟨(R u63 Z3127 63),(R (R (R Z7780 u40 40) u104 104) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u86 Z276 86),Z4604,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u30 Z1504 30),Z5785,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u113 Z2529 113),(R (R Z7150 u74 74) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3295 127)⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4900,(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨Z1828,(R Z6227 u118 118),Z1828,Z1828⟩,⟨(R Z2695 u84 84),(R Z7290 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3575⟩,⟨⟨(R Z888 u26 26),Z5454,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1990,(R Z6759 u108 108),Z1990,Z1990⟩,⟨(R u113 Z2958 113),(R Z7592 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3762⟩⟩,⟨⟨⟨Z88,Z4428,Z88,Z88⟩,⟨(R (R u90 (R Z1335 u74 74) 90) u94 94),Z5713,(R (R u90 (R Z1335 u74 74) 90) u94 94),(R (R u90 (R Z1335 u74 74) 90) u94 94)⟩,⟨Z2356,Z7010,Z2356,Z2356⟩,⟨Z3188,(R (R Z7810 u108 108) u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z335 79),Z4724,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1655 u94 94),Z5815,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2547 49),Z7182,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3351⟩,⟨⟨(R u30 (R u14 Z688 14) 30),(R Z5244 u84 84),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z6542 u40 40) u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2761,Z7331,Z2761,Z2761⟩,Z3642⟩,⟨⟨Z973,Z5501,Z973,Z973⟩,⟨(R Z2107 u42 42),(R Z6854 u118 118),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3003 106),(R Z7630 u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3814⟩⟩,⟨⟨⟨Z153,Z4510,Z153,Z153⟩,⟨Z1390,Z5731,Z1390,Z1390⟩,⟨(R u106 Z2391 106),(R Z7034 u118 118),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3234 63),(R (R (R Z7832 u40 40) u104 104) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4829,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u106 Z1749 106),Z5866,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2610 49),Z7228,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3456⟩,⟨⟨(R u79 Z749 79),(R Z5266 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1911,(R (R Z6632 u40 40) u104 104),Z1911,Z1911⟩,⟨(R u63 Z2826 63),(R (R Z7380 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3682⟩,⟨⟨(R Z1048 u22 22),Z5614,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R Z6891 u74 74),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u127 Z3050 127),(R (R Z7680 u108 108) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4008,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1158 88),Z5655,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2259,(R (R Z6939 u40 40) u104 104),Z2259,Z2259⟩,⟨Z3099,(R Z7764 u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z232 65),Z4552,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1454 30),Z5760,(R u30 Z1454 30),(R u30 Z1454 30)⟩,⟨(R u49 Z2509 49),(R Z7114 u74 74),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4858,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1808,(R Z6118 u74 74),Z1808,Z1808⟩,⟨Z2670,(R (R (R Z7273 u40 40) u104 104) u108 108),Z2670,Z2670⟩,Z3522⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5302 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1950 u40 40),Z6714,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2917 49),Z7462,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4242 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1260 u26 26),Z5679,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2338,(R (R Z6994 u40 40) u104 104),Z2338,Z2338⟩,⟨(R u63 Z3140 63),(R (R Z7789 u108 108) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u86 Z289 86),Z4620,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5790,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),(R (R (R Z7155 u40 40) u74 74) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3299 127)⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),(R Z5209 u84 84),(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨Z1838,Z6310,Z1838,Z1838⟩,⟨(R Z2699 u84 84),Z7297,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3614⟩,⟨⟨Z917,Z5460,Z917,Z917⟩,⟨(R Z2024 u104 104),(R (R Z6772 u40 40) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2986 u42 42),(R (R Z7605 u40 40) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4470,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u90 (R Z1340 u74 74) 90) u94 94),Z5717,(R (R u90 (R Z1340 u74 74) 90) u94 94),(R (R u90 (R Z1340 u74 74) 90) u94 94)⟩,⟨(R u14 Z2364 14),(R (R Z7018 u40 40) u104 104),(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R u30 Z3197 30),(R (R Z7820 u40 40) u104 104),(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4773 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5834,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2551 49),Z7187,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3359⟩,⟨⟨(R u14 Z693 14),(R Z5249 u84 84),(R u14 Z693 14),(R u14 Z693 14)⟩,⟨Z1880,Z6554,Z1880,Z1880⟩,⟨(R Z2775 u22 22),(R Z7341 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3651⟩,⟨⟨Z980,Z5508,Z980,Z980⟩,⟨(R u106 Z2113 106),(R (R Z6865 u40 40) u104 104),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 (R u90 Z3007 90) 106),(R Z7650 u118 118),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩,Z3826⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4518,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1399,Z5742,Z1399,Z1399⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z7046 u40 40) u74 74) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),(R (R Z7846 u108 108) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4835,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1761,Z5870,Z1761,Z1761⟩,⟨(R u113 Z2624 113),(R Z7236 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3463⟩,⟨⟨(R u79 Z753 79),(R Z5271 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1918,(R (R Z6638 u40 40) u104 104),Z1918,Z1918⟩,⟨(R u127 Z2841 127),(R Z7389 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3697⟩,⟨⟨(R u86 Z1057 86),Z5621,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2191,Z6901,Z2191,Z2191⟩,⟨(R u127 Z3061 127),(R Z7739 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4044,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1167,Z5661,Z1167,Z1167⟩,⟨(R (R Z2268 u12 12) u42 42),Z6962,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3115,(R (R Z7769 u40 40) u104 104),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z239 65),Z4577,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1492,Z5776,Z1492,Z1492⟩,⟨(R u49 Z2515 49),(R Z7134 u74 74),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z550 79),Z4870,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1815,(R (R (R Z6144 u40 40) u74 74) u104 104),Z1815,Z1815⟩,⟨Z2678,(R (R Z7277 u40 40) u104 104),Z2678,Z2678⟩,Z3539⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5306 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1968,Z6728,Z1968,Z1968⟩,⟨(R u113 Z2940 113),(R (R (R Z7472 u40 40) u104 104) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4326,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1267 90),Z5704,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2343,(R Z6999 u118 118),Z2343,Z2343⟩,⟨(R u127 Z3154 127),(R (R (R Z7798 u40 40) u104 104) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4684,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5804,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2539 113),(R (R (R Z7165 u74 74) u108 108) u118 118),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3318⟩,⟨⟨(R u15 Z634 15),(R Z5218 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1847,(R (R Z6424 u40 40) u104 104),Z1847,Z1847⟩,⟨(R u49 Z2719 49),Z7304,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3619⟩,⟨⟨Z960,Z5467,Z960,Z960⟩,⟨Z2029,Z6790,Z2029,Z2029⟩,⟨(R (R Z2991 u26 26) u42 42),(R (R Z7612 u40 40) u104 104),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4480,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1366,Z5722,Z1366,Z1366⟩,⟨Z2376,(R Z7025 u118 118),Z2376,Z2376⟩,⟨(R Z3224 u118 118),(R (R (R Z7824 u40 40) u104 104) u108 108),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4780 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5855,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2575 113),(R Z7197 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3395⟩,⟨⟨(R u15 Z741 15),(R Z5257 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1894,(R (R Z6575 u40 40) u104 104),Z1894,Z1894⟩,⟨(R Z2779 u22 22),Z7359,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3660⟩,⟨⟨Z990,Z5598,Z990,Z990⟩,⟨Z2135,(R Z6874 u108 108),Z2135,Z2135⟩,⟨(R u106 (R u90 Z3011 90) 106),(R (R Z7667 u40 40) u104 104),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩,Z3830⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4524,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u90 Z1421 90),Z5746,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7058 u74 74),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u1 Z421 1),Z4840,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1783,Z5990,Z1783,Z1783⟩,⟨(R u113 Z2635 113),Z7254,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3488⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z5276 u84 84),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨Z1923,(R (R Z6643 u40 40) u104 104),Z1923,Z1923⟩,⟨(R u127 Z2850 127),(R (R Z7416 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3704⟩,⟨⟨Z1075,Z5629,Z1075,Z1075⟩,⟨Z2199,(R (R Z6910 u40 40) u104 104),Z2199,Z2199⟩,⟨Z3071,(R (R Z7748 u40 40) u104 104),Z3071,Z3071⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3885,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R u86 Z1127 86) u94 94) u118 118),Z5648,(R (R (R u86 Z1127 86) u94 94) u118 118),(R (R (R u86 Z1127 86) u94 94) u118 118)⟩,⟨(R Z2237 u108 108),Z6922,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3091,(R (R Z7753 u40 40) u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u1 Z200 1),Z4538,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u76 Z1430 76),Z5751,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2478 u40 40),(R (R (R Z7075 u40 40) u74 74) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u65 Z450 65),Z4850,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1789,Z6062,Z1789,Z1789⟩,⟨Z2654,(R Z7260 u108 108),Z2654,Z2654⟩,Z3496⟩,⟨⟨(R u15 Z768 15),(R Z5284 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1932,(R (R Z6650 u40 40) u104 104),Z1932,Z1932⟩,⟨(R (R Z2884 u24 24) u40 40),Z7450,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4212 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5670,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2319,(R Z6969 u118 118),Z2319,Z2319⟩,⟨(R Z3122 u108 108),(R (R (R Z7777 u40 40) u104 104) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u14 Z258 14),Z4588,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R Z1497 u94 94),Z5782,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2526 113),(R (R (R Z7145 u40 40) u74 74) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u76 Z599 76),Z4893,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1822,(R (R Z6208 u40 40) u104 104),Z1822,Z1822⟩,⟨Z2687,(R Z7284 u108 108),Z2687,Z2687⟩,Z3559⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5311 u84 84),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6751,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u113 Z2953 113),(R Z7486 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4366,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1318 90),Z5709,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2350,Z7006,Z2350,Z2350⟩,⟨(R u127 Z3166 127),(R Z7806 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4716,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u88 Z1649 88),Z5812,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2544 49),Z7178,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3325⟩,⟨⟨(R u79 Z660 79),(R Z5237 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z6467 u40 40) u104 104),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2745 113),(R (R Z7325 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3637⟩,⟨⟨(R Z966 u84 84),Z5482,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2102,(R Z6843 u108 108),Z2102,Z2102⟩,⟨(R u90 Z2998 90),(R (R Z7617 u40 40) u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4498,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1376,Z5728,Z1376,Z1376⟩,⟨(R u106 Z2385 106),Z7031,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R (R Z3229 u94 94) u118 118),(R (R Z7829 u40 40) u104 104),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4811,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1735,Z5862,Z1735,Z1735⟩,⟨(R u49 Z2597 49),(R Z7222 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3418⟩,⟨⟨(R u79 Z746 79),(R Z5263 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1905,(R (R Z6629 u40 40) u104 104),Z1905,Z1905⟩,⟨(R u63 Z2815 63),(R (R Z7377 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3672⟩,⟨⟨Z1023,Z5607,Z1023,Z1023⟩,⟨(R (R u106 Z2183 106) u108 108),Z6882,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u63 Z3037 63),(R (R Z7672 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3982 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1153 u24 24),Z5652,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2247,Z6933,Z2247,Z2247⟩,⟨Z3095,(R Z7760 u108 108),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z225 65),Z4546,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u76 Z1439 76),Z5757,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2503 u108 108),(R Z7099 u74 74),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3264⟩,⟨⟨Z512,Z4855,Z512,Z512⟩,⟨Z1798,Z6078,Z1798,Z1798⟩,⟨Z2666,(R Z7267 u108 108),Z2666,Z2666⟩,Z3515⟩,⟨⟨(R u79 Z793 79),(R Z5299 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1943,Z6670,Z1943,Z1943⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7459 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4232 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1235,Z5676,Z1235,Z1235⟩,⟨Z2329,Z6978,Z2329,Z2329⟩,⟨(R u63 Z3128 63),(R (R Z7781 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z277,Z4608,Z277,Z277⟩,⟨(R u30 (R u14 Z1510 14) 30),Z5786,(R u30 (R u14 Z1510 14) 30),(R u30 (R u14 Z1510 14) 30)⟩,⟨(R u113 Z2530 113),(R (R (R Z7152 u40 40) u74 74) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3296 127)⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z4901,(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1832,Z6230,Z1832,Z1832⟩,⟨(R Z2696 u84 84),Z7291,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3578⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5455,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2001 u40 40),Z6761,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2961,Z7594,Z2961,Z2961⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4454,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u90 Z1336 90) u94 94),Z5714,(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨(R u14 Z2357 14),(R Z7011 u108 108),(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨Z3194,(R Z7811 u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z340 79),Z4726,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1659,Z5816,Z1659,Z1659⟩,⟨(R u49 Z2548 49),(R Z7183 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3352⟩,⟨⟨(R u14 Z689 14),(R Z5246 u84 84),(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z6543 u40 40) u104 104),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2764,Z7333,Z2764,Z2764⟩,Z3644⟩,⟨⟨Z974,Z5504,Z974,Z974⟩,⟨(R Z2108 u42 42),(R (R Z6856 u40 40) u104 104),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u90 Z3004 90),(R (R Z7645 u40 40) u104 104),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3816⟩⟩,⟨⟨⟨Z160,Z4514,Z160,Z160⟩,⟨Z1392,Z5739,Z1392,Z1392⟩,⟨(R Z2398 u78 78),Z7035,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u63 Z3238 63),(R (R Z7835 u108 108) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u88 Z396 88),Z4830,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u106 Z1752 106),Z5867,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2621 113),(R (R Z7231 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3458⟩,⟨⟨(R u79 Z750 79),(R Z5267 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1912,(R (R (R Z6634 u40 40) u104 104) u108 108),Z1912,Z1912⟩,⟨(R u127 Z2834 127),(R (R (R Z7381 u40 40) u104 104) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3683⟩,⟨⟨(R u86 Z1051 86),Z5615,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u106 (R Z2187 u74 74) 106),(R Z6893 u74 74),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u127 Z3051 127),(R Z7685 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4016,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1159 88),Z5657,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2263 u42 42),Z6943,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3106,(R Z7766 u118 118),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z233 65),Z4556,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1473,Z5765,Z1473,Z1473⟩,⟨(R u49 Z2510 49),(R Z7115 u74 74),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4865,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1812,(R Z6130 u74 74),Z1812,Z1812⟩,⟨Z2671,(R (R Z7274 u40 40) u104 104),Z2671,Z2671⟩,Z3524⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5303 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1955,Z6715,Z1955,Z1955⟩,⟨(R u49 Z2920 49),(R (R (R Z7469 u40 40) u104 104) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4245 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z1262 90),Z5699,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2339,Z6995,Z2339,Z2339⟩,⟨(R u127 Z3151 127),(R Z7794 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u86 Z292 86),Z4636,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5792,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),(R (R (R (R Z7156 u40 40) u74 74) u104 104) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3300 127)⟩,⟨⟨Z618,(R Z5211 u84 84),Z618,Z618⟩,⟨(R Z1841 u40 40),(R (R Z6322 u40 40) u104 104),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z2700,Z7299,Z2700,Z2700⟩,Z3616⟩,⟨⟨Z922,Z5461,Z922,Z922⟩,⟨(R Z2025 u104 104),(R Z6777 u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2988 u26 26) u42 42),Z7606,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4472,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1341,Z5719,Z1341,Z1341⟩,⟨(R u14 Z2368 14),(R (R Z7019 u40 40) u104 104),(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3198,(R (R (R Z7821 u40 40) u104 104) u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z346 79),(R Z4774 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5836,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2569 113),Z7189,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3380⟩,⟨⟨(R u15 Z728 15),(R Z5254 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1885,(R Z6562 u118 118),Z1885,Z1885⟩,⟨(R Z2776 u22 22),(R (R Z7355 u40 40) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3652⟩,⟨⟨Z984,Z5589,Z984,Z984⟩,⟨(R u106 Z2115 106),(R (R Z6866 u40 40) u104 104),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3008 106),(R (R Z7653 u40 40) u104 104),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3827⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4519,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1401,Z5743,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7048 u74 74) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),(R (R Z7848 u108 108) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4836,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1765,Z5871,Z1765,Z1765⟩,⟨(R u113 Z2632 113),Z7249,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3464⟩,⟨⟨(R u79 Z754 79),(R Z5273 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1919,(R (R Z6639 u40 40) u104 104),Z1919,Z1919⟩,⟨(R u127 Z2846 127),(R Z7393 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3699⟩,⟨⟨(R u86 Z1058 86),Z5622,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2192,Z6905,Z2192,Z2192⟩,⟨(R u127 Z3062 127),(R (R Z7741 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4206 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1181,Z5662,Z1181,Z1181⟩,⟨Z2295,Z6963,Z2295,Z2295⟩,⟨(R Z3118 u108 108),Z7770,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z244,Z4579,Z244,Z244⟩,⟨Z1493,Z5778,Z1493,Z1493⟩,⟨(R u49 Z2518 49),(R (R Z7135 u74 74) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z551 79),Z4872,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1817,(R (R Z6162 u74 74) u118 118),Z1817,Z1817⟩,⟨Z2679,(R Z7278 u108 108),Z2679,Z2679⟩,Z3540⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5307 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6731 u74 74),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2943 113),(R (R Z7473 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4328,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1268 90),Z5705,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2344,Z7001,Z2344,Z2344⟩,⟨(R u127 Z3162 127),(R (R Z7799 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4688,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5805,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2540 113),(R Z7167 u74 74),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3319⟩,⟨⟨(R u79 Z656 79),(R Z5219 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1848,Z6426,Z1848,Z1848⟩,⟨(R u113 Z2738 113),(R Z7305 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3620⟩,⟨⟨Z961,Z5470,Z961,Z961⟩,⟨Z2083,(R (R Z6811 u40 40) u104 104),Z2083,Z2083⟩,⟨Z2992,(R (R (R Z7613 u40 40) u104 104) u108 108),Z2992,Z2992⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4482,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1369,Z5723,Z1369,Z1369⟩,⟨Z2377,(R Z7027 u108 108),Z2377,Z2377⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R (R (R Z7825 u40 40) u104 104) u108 108) u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4781 u84 84),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5857,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2576 113),Z7199,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3397⟩,⟨⟨(R u79 Z742 79),(R Z5258 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1896,(R (R Z6576 u40 40) u104 104),Z1896,Z1896⟩,⟨Z2806,(R Z7360 u118 118),Z2806,Z2806⟩,Z3661⟩,⟨⟨(R Z991 u24 24),Z5599,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u106 Z2167 106),(R Z6875 u108 108),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3018,(R (R (R Z7668 u40 40) u104 104) u108 108),Z3018,Z3018⟩,Z3831⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4530,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5747,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z7061 u40 40) u74 74) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u1 Z426 1),Z4845,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1785,(R (R Z6002 u40 40) u104 104),Z1785,Z1785⟩,⟨(R u113 Z2636 113),(R Z7255 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3489⟩,⟨⟨(R u15 (R u14 Z761 14) 15),(R Z5277 u84 84),(R u15 (R u14 Z761 14) 15),(R u15 (R u14 Z761 14) 15)⟩,⟨Z1924,(R (R Z6644 u40 40) u104 104),Z1924,Z1924⟩,⟨(R u127 Z2852 127),(R (R Z7427 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3706⟩,⟨⟨(R u88 (R u86 Z1103 86) 88),Z5640,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z2212,(R Z6912 u108 108),Z2212,Z2212⟩,⟨Z3081,(R (R (R Z7749 u40 40) u104 104) u108 108),Z3081,Z3081⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26275 ok26275)
