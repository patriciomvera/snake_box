import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s26945 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (node (lf 26940786663461) (lf 1135043453861691464) (lf 26940786663461) (lf 26940786663461)) (node (lf 7315529797) (lf 97859890708492) (lf 7315529797) (lf 7315529797)) (node (lf 16443662547) (lf 846767993437683750) (lf 16443662547) (lf 16443662547))) (node (node (lf 756683911430455428) (lf 100065222246416) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12617883818) (lf 860285396771553322) (lf 12617883818) (lf 12617883818)) (node (lf 12544200348022960848916) (lf 134148204068876) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16846315739) (lf 936857579513495600) (lf 16846315739) (lf 16846315739))) (node (node (lf 83418980840616371454885892) (lf 119858042454056) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 31339772796967) (lf 8117233999950018412552) (lf 31339772796967) (lf 31339772796967)) (node (lf 123160135155868) (lf 7748479269057321205780) (lf 123160135155868) (lf 123160135155868)) (node (lf 3211529) (lf 846777892263657528) (lf 3211529) (lf 3211529))) (node (node (lf 846764701413228692) (lf 12214255668) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 138551150198956) (lf 882780300735184904) (lf 138551150198956) (lf 138551150198956)) (node (lf 62129453998121) (lf 115454224236580) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342661) (lf 936856481612562500) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1204363) (lf 774711505823563816) (lf 1204363) (lf 1204363)) (node (lf 57728186064937) (lf 909832137216704520) (lf 57728186064937) (lf 57728186064937)) (node (lf 13624729743) (lf 846777889042399244) (lf 13624729743) (lf 13624729743)) (node (lf 112434528969722038816768052) (lf 93465468076074) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 80999653353768227677749252) (lf 8855446040869469945872) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1071961176664227982) (lf 882810542271004722) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1843415) (lf 1098959680723779604) (lf 1843415) (lf 1843415)) (node (lf 141304224522429) (lf 1098992666072973360) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1237141) (lf 9298275998224501112872) (lf 1237141) (lf 1237141)) (node (lf 1515577) (lf 74774038741000) (lf 1515577) (lf 1515577)) (node (lf 15101206689) (lf 891794097059708948) (lf 15101206689) (lf 15101206689)) (node (lf 3391773) (lf 909828287046959160) (lf 3391773) (lf 3391773))) (node (node (lf 1564833) (lf 131948912214068) (lf 1564833) (lf 1564833)) (node (lf 1663171) (lf 9002947931467330224136) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 846777889042399268) (lf 15772246187) (lf 15772246187)) (node (lf 3342675) (lf 936857581124190278) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13221568645) (lf 14362894422) (lf 13221568645) (lf 13221568645)) (node (lf 96218878664843) (lf 120959097602060) (lf 96218878664843) (lf 96218878664843)) (node (lf 53331750363153) (lf 1098981670956531724) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130791) (lf 882803388063301680) (lf 16712130791) (lf 16712130791))) (node (node (lf 44533509398537) (lf 9150368772665060474908) (lf 44533509398537) (lf 44533509398537)) (node (lf 92487031319405306755432466) (lf 111063493083210) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003407790235) (lf 891794094777827348) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105535) (lf 7231970451485188653106) (lf 2105535) (lf 2105535))) (node (node (lf 3959660571) (lf 119858310889516) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124557991190806554) (lf 74773770403848) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990851) (lf 9002956945263654748180) (lf 1990851) (lf 1990851)) (node (lf 3162411) (lf 7748515319844572790844) (lf 3162411) (lf 3162411))) (node (node (lf 15100813457) (lf 136351925076026) (lf 15100813457) (lf 15100813457)) (node (lf 1035945575395639430) (lf 846758097832804364) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194287) (lf 936856480001851428) (lf 16175194287) (lf 16175194287)) (node (lf 3473761) (lf 945866979670638666) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13355901063) (lf 756683907067609104) (lf 13355901063) (lf 13355901063)) (node (lf 24741897609229) (lf 105015306240036) (lf 24741897609229) (lf 24741897609229)) (node (lf 102158438020456222074355730) (lf 111057654333452) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130805) (lf 891816085010481200) (lf 16712130805) (lf 16712130805))) (node (node (lf 5570453523) (lf 9298140883638609985564) (lf 5570453523) (lf 5570453523)) (node (lf 64324987412517) (lf 945830694041518088) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725718605853) (lf 801722104780570644) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050865) (lf 7748542335944778924082) (lf 17249050865) (lf 17249050865))) (node (node (lf 33537050976269) (lf 9150593961442522431532) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504365) (lf 8117396129536604045320) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892455) (lf 1098969576328445988) (lf 1892455) (lf 1892455)) (node (lf 3506487) (lf 9003002003250161090620) (lf 3506487) (lf 3506487))) (node (node (lf 88859811084653856798556166) (lf 123159664394326) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7181393995) (lf 107756703219724) (lf 7181393995) (lf 7181393995)) (node (lf 111225898279995991730552880) (lf 945870276460675108) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3408241) (lf 1098992666073202768) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 155655) (lf 3416479) (lf 155655) (lf 155655)) (node (lf 31339370061863) (lf 9298276023513268551766) (lf 31339370061863) (lf 31339370061863)) (node (lf 7315529741) (lf 108856349163532) (lf 7315529741) (lf 7315529741)) (node (lf 16846315731) (lf 7231925408891845099558) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033517067) (lf 117657408552976) (lf 5033517067) (lf 5033517067)) (node (lf 1540269) (lf 105014769811498) (lf 1540269) (lf 1540269)) (node (lf 65426781003847) (lf 81367081975828) (lf 65426781003847) (lf 65426781003847)) (node (lf 2072701) (lf 108858899480624) (lf 2072701) (lf 2072701))) (node (node (lf 85771907383428) (lf 138549740404776) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107957927) (lf 747672307484622856) (lf 101717107957927) (lf 101717107957927)) (node (lf 794719) (lf 9002857866071852417044) (lf 794719) (lf 794719)) (node (lf 3293453) (lf 7674728341350577111096) (lf 3293453) (lf 3293453))) (node (node (lf 990895282853224596) (lf 688180) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 516155) (lf 7748524298456525225992) (lf 516155) (lf 516155)) (node (lf 108807751456828358694338600) (lf 134148203610148) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293511) (lf 945863680867319876) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1089541) (lf 783720904101576748) (lf 1089541) (lf 1089541)) (node (lf 101716168335497) (lf 1098953083654234120) (lf 101716168335497) (lf 101716168335497)) (node (lf 114362766901390) (lf 936849882931986444) (lf 114362766901390) (lf 114362766901390)) (node (lf 139104933028069) (lf 9002812842170206535722) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731956871) (lf 92369446043676) (lf 9731956871) (lf 9731956871)) (node (lf 26941189333009) (lf 882810542673657912) (lf 26941189333009) (lf 26941189333009)) (node (lf 1794139) (lf 747678908983590932) (lf 1794139) (lf 1794139)) (node (lf 1153060609606779068) (lf 1098993765584617520) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1319061) (lf 94562832252972) (lf 1319061) (lf 1319061)) (node (lf 66524279119913) (lf 747672311913824264) (lf 66524279119913) (lf 66524279119913)) (node (lf 942183) (lf 8117477200926966628372) (lf 942183) (lf 942183)) (node (lf 3522845) (lf 936849884811231288) (lf 3522845) (lf 3522845))) (node (node (lf 1237135) (lf 1080987063388209204) (lf 1237135) (lf 1237135)) (node (lf 97926681115941660810297348) (lf 9002956938666584981512) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68726792478765) (lf 936849882931986468) (lf 68726792478765) (lf 68726792478765)) (node (lf 3424599) (lf 990900776652734534) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1543577607) (lf 16107724912) (lf 1543577607) (lf 1543577607)) (node (lf 102816082649227) (lf 105013292859412) (lf 102816082649227) (lf 102816082649227)) (node (lf 15101206673) (lf 990899676335603724) (lf 15101206673) (lf 15101206673)) (node (lf 16577781943) (lf 97863783039024) (lf 16577781943) (lf 16577781943))) (node (node (lf 82209907429036952849072136) (lf 10469572636) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1089973376620322978) (lf 134153237332072) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1126020867820175514) (lf 990873288056373268) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2023663) (lf 7305793456577180106802) (lf 2023663) (lf 2023663))) (node (node (lf 10537361547) (lf 138550008840236) (lf 10537361547) (lf 10537361547)) (node (lf 103916399583387) (lf 7305712368694143107080) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315726437) (lf 81371109064724) (lf 7315726437) (lf 7315726437)) (node (lf 3457325) (lf 9002893916859104002108) (lf 3457325) (lf 3457325))) (node (node (lf 417827) (lf 688200) (lf 417827) (lf 417827)) (node (lf 57729796874311) (lf 936830091722391564) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911023) (lf 107759387836452) (lf 16040911023) (lf 16040911023)) (node (lf 3162467) (lf 111057923014730) (lf 3162467) (lf 3162467)))) (node (node (node (lf 40133315338247) (lf 774698304234946576) (lf 40133315338247) (lf 40133315338247)) (node (lf 33538393350181) (lf 111063492804644) (lf 33538393350181) (lf 33538393350181)) (node (lf 1089988771729391762) (lf 990906273405468684) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303956283577) (lf 103361072824368) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14161191059) (lf 95668786282536) (lf 14161191059) (lf 14161191059)) (node (lf 64325524332597) (lf 1098953083653816328) (lf 64325524332597) (lf 64325524332597)) (node (lf 8389402717) (lf 7305739396888977145876) (lf 8389402717) (lf 8389402717)) (node (lf 3162371) (lf 9002947954557074407474) (lf 3162371) (lf 3162371))) (node (node (lf 85837127537679366701088780) (lf 11677368366) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723570860077) (lf 7231970428395444469768) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047274535) (lf 846770192460890148) (lf 7047274535) (lf 7047274535)) (node (lf 3326265) (lf 7453376426261984362564) (lf 3326265) (lf 3326265))) (node (node (lf 127005338443943) (lf 131956428636256) (lf 127005338443943) (lf 127005338443943)) (node (lf 14698504331) (lf 115454224138252) (lf 14698504331) (lf 14698504331)) (node (lf 16175186128) (lf 1098992666072973348) (lf 16175186128) (lf 16175186128)) (node (lf 3506545) (lf 115455969525842) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (node (lf 57727112241161) (lf 105012487356424) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315628045) (lf 120952453464076) (lf 7315628045) (lf 7315628045)) (node (lf 66528306159701) (lf 9002893904764476096550) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13624369291) (lf 136349106503696) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122137102) (lf 107764957872176) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430134471) (lf 882786895388770324) (lf 14430134471) (lf 14430134471)) (node (lf 114852675792889672121417788) (lf 990902974870536240) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1237127) (lf 1008898681950863400) (lf 1237127) (lf 1237127)) (node (lf 135802102669479) (lf 828737101985251336) (lf 135802102669479) (lf 135802102669479)) (node (lf 12987084341976450695248) (lf 7748515297854340235284) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3522833) (lf 882806689282687032) (lf 3522833) (lf 3522833))) (node (node (lf 221207) (lf 16107044916) (lf 221207) (lf 221207)) (node (lf 1564855) (lf 7748542312855034740744) (lf 1564855) (lf 1564855)) (node (lf 8255283307) (lf 891810587452260388) (lf 8255283307) (lf 8255283307)) (node (lf 3457353) (lf 9003002007648207601732) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630585349) (lf 426019) (lf 4630585349) (lf 4630585349)) (node (lf 101166412513416) (lf 12818087948) (lf 101166412513416) (lf 101166412513416)) (node (lf 1712209) (lf 1098979471933243404) (lf 1712209) (lf 1712209)) (node (lf 136355885498596) (lf 9002920928561263624234) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1171595) (lf 8264898035527627112476) (lf 1171595) (lf 1171595)) (node (lf 62125695672361) (lf 107764958167108) (lf 62125695672361) (lf 62125695672361)) (node (lf 104576584825608357357895706) (lf 6567806583544469602324) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056887) (lf 7248609328) (lf 1056887) (lf 1056887))) (node (node (lf 12416458889) (lf 1080958476085526572) (lf 12416458889) (lf 12416458889)) (node (lf 16711622839) (lf 828737101985349640) (lf 16711622839) (lf 16711622839)) (node (lf 1925349) (lf 7748569341049868779540) (lf 1925349) (lf 1925349)) (node (lf 3227941) (lf 990893080071340088) (lf 3227941) (lf 3227941))) (node (node (lf 2214830097) (lf 123157516910646) (lf 2214830097) (lf 2214830097)) (node (lf 125357547602052) (lf 74774039298056) (lf 125357547602052) (lf 125357547602052)) (node (lf 7584194605) (lf 1098979471933243428) (lf 7584194605) (lf 7584194605)) (node (lf 3359067) (lf 1098987168515031110) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4764917767) (lf 6198808649475800924176) (lf 4764917767) (lf 4764917767)) (node (lf 8633859947400709554314) (lf 909832138022010900) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 50033618231379) (lf 936857579513495564) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528440393833) (lf 891813885987192880) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 87970662170760) (lf 138548935098396) (lf 87970662170760) (lf 87970662170760)) (node (lf 33538930286643) (lf 765686706262343688) (lf 33538930286643) (lf 33538930286643)) (node (lf 6510321755) (lf 6789203541226405904404) (lf 6510321755) (lf 6510321755)) (node (lf 2105473) (lf 882803390479368242) (lf 2105473) (lf 2105473))) (node (node (lf 14698111123) (lf 981879282807242796) (lf 14698111123) (lf 14698111123)) (node (lf 138001260109979) (lf 801715507442368520) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852630117) (lf 91262686642212) (lf 7852630117) (lf 7852630117)) (node (lf 3162419) (lf 936852083566051388) (lf 3162419) (lf 3162419))) (node (node (lf 29140078370853) (lf 16107044936) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120437257) (lf 81371108376588) (lf 44535120437257) (lf 44535120437257)) (node (lf 70926084186217) (lf 990900775847247908) (lf 70926084186217) (lf 70926084186217)) (node (lf 3342691) (lf 945870277937086544) (lf 3342691) (lf 3342691)))) (node (node (node (lf 9740205152082650513412) (lf 8855211853688846254096) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59927477755949) (lf 105014500917286) (lf 59927477755949) (lf 59927477755949)) (node (lf 51132995624981) (lf 990907372917112844) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056315) (lf 909834881834975280) (lf 2056315) (lf 2056315))) (node (node (lf 14161240211) (lf 963862685005807656) (lf 14161240211) (lf 14161240211)) (node (lf 33538661720085) (lf 666607514862911496) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241820701) (lf 8117396136133673811988) (lf 6241820701) (lf 6241820701)) (node (lf 3260675) (lf 1098976173398786098) (lf 3260675) (lf 3260675))) (node (node (lf 85837127663781805736230924) (lf 11677630510) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570810909) (lf 8117414143935113560072) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577781927) (lf 1098971775351734308) (lf 16577781927) (lf 16577781927)) (node (lf 3506491) (lf 891820485607211076) (lf 3506491) (lf 3506491))) (node (node (lf 100617059360903) (lf 138554572243056) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436432397) (lf 134148203511820) (lf 5436432397) (lf 5436432397)) (node (lf 1990771) (lf 120953259130916) (lf 1990771) (lf 1990771)) (node (lf 3342709) (lf 1098999263142969436) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (node (lf 31338833158153) (lf 860280996443275272) (lf 31338833158153) (lf 31338833158153)) (node (lf 16040730823) (lf 828760191729549324) (lf 16040730823) (lf 16040730823)) (node (lf 68727329169461) (lf 1098969576328986662) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 24740957921293) (lf 1080943082922901520) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384938639) (lf 120959097602096) (lf 131403384938639) (lf 131403384938639)) (node (lf 118211661586583) (lf 945837291111481364) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067245757) (lf 945870276460675120) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12282159239) (lf 8855446054063609479208) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925158) (lf 909801896485879816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12987084341976450596896) (lf 9002893894868871446548) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3277077) (lf 891813888537444408) (lf 3277077) (lf 3277077))) (node (node (lf 86441664369572614215221262) (lf 131948912115764) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 614467) (lf 7748569334452799012872) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 990889780730806308) (lf 16040943819) (lf 16040943819)) (node (lf 3162451) (lf 909835983359918150) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2483200005) (lf 12483584058) (lf 2483200005) (lf 2483200005)) (node (lf 32438747504683) (lf 105015708942348) (lf 32438747504683) (lf 32438747504683)) (node (lf 7584096337) (lf 945859281344233484) (lf 7584096337) (lf 7584096337)) (node (lf 8121147479) (lf 1098971775352242218) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 8264916049926136627228) (lf 1187857) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 945864786217418822) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 138003542139083) (lf 801722100888240148) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138689183988937637950) (lf 7674674294856513683506) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 828750302433935496) (lf 102266124582956) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 33539064487979) (lf 909801896485978120) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990887) (lf 9002947938064399990804) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 1098979471933636664) (lf 3162407) (lf 3162407))) (node (node (lf 10805813393) (lf 12482936890) (lf 10805813393) (lf 10805813393)) (node (lf 12027736542807803314182) (lf 765693303332175884) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7584210991) (lf 103361341259812) (lf 7584210991) (lf 7584210991)) (node (lf 3318163) (lf 936859780415881290) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 8855139796094808195088) (lf 13355786375) (lf 13355786375)) (node (lf 26941055131685) (lf 81371108990996) (lf 26941055131685) (lf 26941055131685)) (node (lf 102158438020456222141603906) (lf 1098987168514752524) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13872528070710259515448) (lf 101162049536048) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 114359947894920) (lf 1008892084881096732) (lf 114359947894920) (lf 114359947894920)) (node (lf 33538661834789) (lf 882780298318807048) (lf 33538661834789) (lf 33538661834789)) (node (lf 68725718605909) (lf 7453286327881157722132) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658034801) (lf 7748524321546269409330) (lf 8658034801) (lf 8658034801))) (node (node (lf 8043618171440365453450) (lf 1135001672419541036) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 7305739390291907379208) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852564517) (lf 882796790993436708) (lf 7852564517) (lf 7852564517)) (node (lf 3506485) (lf 945859283089244220) (lf 3506485) (lf 3506485))) (node (node (lf 88255274414891845003001860) (lf 15033172052) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12101424440460528091144) (lf 3221520396) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 62129454063665) (lf 945866977925742628) (lf 62129454063665) (lf 62129454063665)) (node (lf 3309929) (lf 990906274479308880) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11342520455) (lf 79169669464080) (lf 11342520455) (lf 11342520455)) (node (lf 59926403915789) (lf 105014501376038) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327672045637) (lf 120953259130892) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980599027) (lf 107759119401008) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182836931262867980292) (lf 102265856147496) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93091568025198314593337380) (lf 7231790284410349322248) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709890977949) (lf 7231970434992514236436) (lf 123709890977949) (lf 123709890977949)) (node (lf 3350935) (lf 7674692312553558081592) (lf 3350935) (lf 3350935))) (node (node (lf 103914654638229) (lf 131953073193006) (lf 103914654638229) (lf 103914654638229)) (node (lf 139100906021037) (lf 7305793433487435923464) (lf 139100906021037) (lf 139100906021037)) (node (lf 66527500755017) (lf 107756703318052) (lf 66527500755017) (lf 66527500755017)) (node (lf 3547567) (lf 909834883848290372) (lf 3547567) (lf 3547567))) (node (node (lf 8486285992611741450374) (lf 136347495596104) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7315628107) (lf 891806189405683724) (lf 7315628107) (lf 7315628107)) (node (lf 8255332435) (lf 134148204068900) (lf 8255332435) (lf 8255332435)) (lf 3424633))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 31338833174565) (lf 1135030259721961556) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436383245) (lf 101158828245004) (lf 5436383245) (lf 5436383245)) (node (lf 16443662515) (lf 882796790993518630) (lf 16443662515) (lf 16443662515))) (node (node (lf 1006739467) (lf 102264245534736) (lf 1006739467) (lf 1006739467)) (node (lf 1417386) (lf 860288695306485802) (lf 1417386) (lf 1417386)) (node (lf 12544308438262509879316) (lf 134148204101644) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16846250203) (lf 945864778902454320) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182981059645553156100) (lf 123156577386536) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 93696104730989123407855654) (lf 666607518621007880) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1135030266232520860) (lf 8117414150532183326740) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3293449) (lf 9002857885863061717048) (lf 3293449) (lf 3293449))) (node (node (lf 990879889489084564) (lf 12482723892) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 138551150198940) (lf 882780301003620360) (lf 138551150198940) (lf 138551150198940)) (node (lf 66527500509225) (lf 120952453464100) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162439) (lf 936856481880997956) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597579) (lf 11275624488) (lf 1597579) (lf 1597579)) (node (lf 57727649128457) (lf 945860934235734024) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040681615) (lf 882806686598234124) (lf 16040681615) (lf 16040681615)) (node (lf 112434676543674628493180980) (lf 93465736511530) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1171471) (lf 9150666003643397701648) (lf 1171471) (lf 1171471)) (node (lf 26941189365801) (lf 891817741525762098) (lf 26941189365801) (lf 26941189365801)) (node (lf 2040023) (lf 747678905225494548) (lf 2040023) (lf 2040023)) (node (lf 139104664395965) (lf 990907372917112880) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1237129) (lf 783720896652492844) (lf 1237129) (lf 1237129)) (node (lf 31339772813353) (lf 1098953083654012936) (lf 31339772813353) (lf 31339772813353)) (node (lf 1153045214430625952) (lf 891794097328144404) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3440925) (lf 9002920936257845018680) (lf 3440925) (lf 3440925))) (node (node (lf 1269911) (lf 138546787287092) (lf 1269911) (lf 1269911)) (node (lf 1728707) (lf 8117513223126915891208) (lf 1728707) (lf 1728707)) (node (lf 1126030764498567338) (lf 882806686598234148) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3424597) (lf 936857581392625734) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221666949) (lf 14631329882) (lf 13221666949) (lf 13221666949)) (node (lf 129204361732267) (lf 12818645004) (lf 129204361732267) (lf 129204361732267)) (node (lf 62127843385361) (lf 891820483057057804) (lf 62127843385361) (lf 62127843385361)) (node (lf 16712130775) (lf 936846584397054000) (lf 16712130775) (lf 16712130775))) (node (node (lf 82209907356971112272592904) (lf 10469408796) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 102816619585683) (lf 115461539594322) (lf 102816619585683) (lf 102816619585683)) (node (lf 1126020867820241098) (lf 909808493555744788) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2056439) (lf 846774593460338738) (lf 2056439) (lf 2056439))) (node (node (lf 6107144219) (lf 123156845821996) (lf 6107144219) (lf 6107144219)) (node (lf 103916399648939) (lf 74774038839304) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990819) (lf 990873288862040084) (lf 1990819) (lf 1990819)) (node (lf 3244331) (lf 8117450201319434911804) (lf 3244331) (lf 3244331))) (node (node (lf 303139) (lf 138550948364346) (lf 303139) (lf 303139)) (node (lf 44535120453701) (lf 882786895388639244) (lf 44535120453701) (lf 44535120453701)) (node (lf 1958123) (lf 945863679390810148) (lf 1958123) (lf 1958123)) (node (lf 3490145) (lf 9002956974950468698186) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13356032135) (lf 8043537100045640073232) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964965) (lf 105015708942372) (lf 59926403964965) (lf 59926403964965)) (node (lf 133605361344659) (lf 111057922768908) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905775554745) (lf 936852081955274800) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10134659219) (lf 9298167905236374257692) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412501) (lf 990866690986311688) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510321749) (lf 9002812830075578630164) (lf 6510321749) (lf 6510321749)) (node (lf 17249050849) (lf 909824988243640370) (lf 17249050849) (lf 17249050849))) (node (node (lf 51129237020685) (lf 9298167914032467279916) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064504349) (lf 828737105206640648) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449944167) (lf 93461709930532) (lf 7449944167) (lf 7449944167)) (node (lf 3522871) (lf 103361341620284) (lf 3522871) (lf 3522871))) (node (node (lf 88859811120682653817520134) (lf 131955757547606) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107521035) (lf 108856349065228) (lf 6107521035) (lf 6107521035)) (node (lf 111225898279994892218925104) (lf 990906273405468708) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3441009) (lf 990907373722501202) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 155659) (lf 3441021) (lf 155659) (lf 155659)) (node (lf 26940786663433) (lf 9298167939321234718810) (lf 26940786663433) (lf 26940786663433)) (node (lf 7315628101) (lf 111055640854540) (lf 7315628101) (lf 7315628101)) (node (lf 16846315699) (lf 828753597881057318) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476787339) (lf 119856431841296) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 105014769844266) (lf 1433647) (lf 1433647)) (node (lf 47834326425623) (lf 801722100888141844) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329366109) (lf 1098987168514752560) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237015) (lf 92364614467624) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 765686706262540296) (lf 101717107957911) (lf 101717107957911)) (node (lf 778331) (lf 7305793440084505690132) (lf 778331) (lf 778331)) (node (lf 3408145) (lf 7748515317645549535288) (lf 3408145) (lf 3408145))) (node (node (lf 270363) (lf 14362001460) (lf 270363) (lf 270363)) (node (lf 516151) (lf 891787499989942280) (lf 516151) (lf 516151)) (node (lf 108807751488355205353373736) (lf 828760191729549348) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3342663) (lf 9002956971651933814852) (lf 3342663) (lf 3342663)))) (node (node (node (lf 872488965) (lf 11544059948) (lf 872488965) (lf 872488965)) (node (lf 101166412513416) (lf 1098983321566609416) (lf 101166412513416) (lf 101166412513416)) (node (lf 130855844003982) (lf 990893079265738764) (lf 130855844003982) (lf 130855844003982)) (node (lf 1135043461982863588) (lf 846770195682263082) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11745239183) (lf 756690504137375772) (lf 11745239183) (lf 11745239183)) (node (lf 62125695688745) (lf 105015709368376) (lf 62125695688745) (lf 62125695688745)) (node (lf 51133398278219) (lf 747678909252026388) (lf 51133398278219) (lf 51133398278219)) (node (lf 1139548161054572732) (lf 120953259130928) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12416360585) (lf 94563637559340) (lf 12416360585) (lf 12416360585)) (node (lf 11511308765289750364200) (lf 9002758780282980319240) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 942187) (lf 909808495569223700) (lf 942187) (lf 942187)) (node (lf 3490079) (lf 9002947957855609290808) (lf 3490079) (lf 3490079))) (node (node (lf 1564823) (lf 1135030259721961524) (lf 1564823) (lf 1564823)) (node (lf 15302435010) (lf 990866691792273416) (lf 15302435010) (lf 15302435010)) (node (lf 62129722662957) (lf 990893079265738788) (lf 62129722662957) (lf 62129722662957)) (node (lf 3473751) (lf 990900776921169990) (lf 3473751) (lf 3473751)))) (node (node (node (lf 2617319431) (lf 16912769148) (lf 2617319431) (lf 2617319431)) (node (lf 129205167055019) (lf 860278798225293332) (lf 129205167055019) (lf 129205167055019)) (node (lf 16174948497) (lf 107759119400972) (lf 16174948497) (lf 16174948497)) (node (lf 16577650871) (lf 1098976173398310960) (lf 16577650871) (lf 16577650871))) (node (node (lf 82209907429036952849055752) (lf 10469670940) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1089971177395601554) (lf 134153237332076) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1126020317460381850) (lf 81370840170516) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2023615) (lf 7453367409167124955186) (lf 2023615) (lf 2023615))) (node (node (lf 12550643867) (lf 94563637723180) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393259) (lf 7453286321284087955464) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852597349) (lf 1098959680724336660) (lf 7852597349) (lf 7852597349)) (node (lf 3359023) (lf 891816087292264508) (lf 3359023) (lf 3359023))) (node (node (lf 1368227) (lf 14362001480) (lf 1368227) (lf 1368227)) (node (lf 44535120453641) (lf 945837291111350284) (lf 44535120453641) (lf 44535120453641)) (node (lf 1958063) (lf 1098986069003108388) (lf 1958063) (lf 1958063)) (node (lf 3195235) (lf 1098989367538286666) (lf 3195235) (lf 3195235)))) (node (node (node (lf 40134926016521) (lf 94567664025616) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941055082509) (lf 115461539381284) (lf 26941055082509) (lf 26941055082509)) (node (lf 1089990970752647314) (lf 114356189265932) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712114361) (lf 103361341259824) (lf 16712114361) (lf 16712114361))) (node (node (lf 12013723795) (lf 11274715176) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 666607514057605128) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510321693) (lf 7453313349478921994260) (lf 6510321693) (lf 6510321693)) (node (lf 3187075) (lf 945853785262669874) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736280084) (lf 100067235512366) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860061) (lf 7305757404690416893960) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911047) (lf 891806189405683748) (lf 16040911047) (lf 16040911047)) (node (lf 3359035) (lf 7674737355146901635140) (lf 3359035) (lf 3359035))) (node (node (lf 100616656707719) (lf 136354475212896) (lf 100616656707719) (lf 100616656707719)) (node (lf 1053962173196812426) (lf 120952453365772) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140753663541456) (lf 990907372917112868) (lf 140753663541456) (lf 140753663541456)) (node (lf 3178869) (lf 1098993765584797778) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 31339370061861) (lf 860268901815189512) (lf 31339370061861) (lf 31339370061861)) (node (lf 14027415751) (lf 6979715084) (lf 14027415751) (lf 14027415751)) (node (lf 68727597867093) (lf 9002902911963730853926) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13624500363) (lf 138548129792016) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 108864469516336) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134423) (lf 891794094777729044) (lf 14430134423) (lf 14430134423)) (node (lf 114852565098911132447113276) (lf 111057654333488) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1499287) (lf 1080956277062533160) (lf 1499287) (lf 1499287)) (node (lf 100617327796375) (lf 846751500763168776) (lf 100617327796375) (lf 100617327796375)) (node (lf 12986944728738600452128) (lf 8117450179329202356244) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3178773) (lf 9002893914660080746552) (lf 3178773) (lf 3178773))) (node (node (lf 221199) (lf 16643981364) (lf 221199) (lf 221199)) (node (lf 1564847) (lf 909801898499457032) (lf 1564847) (lf 1564847)) (node (lf 7315742795) (lf 909824986230177828) (lf 7315742795) (lf 7315742795)) (node (lf 3490121) (lf 107759388131396) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1409392645) (lf 1335348) (lf 1409392645) (lf 1409392645)) (node (lf 101166412513416) (lf 105014769303564) (lf 101166412513416) (lf 101166412513416)) (node (lf 6510223433) (lf 882808885621522444) (lf 6510223433) (lf 6510223433)) (node (lf 138554908754148) (lf 945849387484594218) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 11745222791) (lf 9297915703657241051164) (lf 11745222791) (lf 11745222791)) (node (lf 62125695672337) (lf 107764958199876) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510733439179) (lf 765693307493105684) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056879) (lf 134148204068912) (lf 1056879) (lf 1056879))) (node (node (lf 1319049) (lf 1135001672419278892) (lf 1319049) (lf 1319049)) (node (lf 16711622825) (lf 846751500763267080) (lf 16711622825) (lf 16711622825)) (node (lf 1990885) (lf 8117504222524730900500) (lf 1990885) (lf 1990885)) (node (lf 3260709) (lf 990893080339775544) (lf 3260709) (lf 3260709))) (node (node (lf 6509830173) (lf 131953610063926) (lf 6509830173) (lf 6509830173)) (node (lf 1630279) (lf 1098953083654569992) (lf 1630279) (lf 1630279)) (node (lf 8389500973) (lf 882808885621522468) (lf 8389500973) (lf 8389500973)) (node (lf 3391835) (lf 1098987168515063878) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9597689991) (lf 6420169578360718196752) (lf 9597689991) (lf 9597689991)) (node (lf 8633913990596238000266) (lf 909808494965243924) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 63227757764691) (lf 990900775847247884) (lf 63227757764691) (lf 63227757764691)) (node (lf 70926621122665) (lf 909828284765110320) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 114358941237384) (lf 85767544700956) (lf 114358941237384) (lf 114358941237384)) (node (lf 31339638579237) (lf 74770012012552) (lf 31339638579237) (lf 31339638579237)) (node (lf 68725987057755) (lf 6936777493816350752788) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067577) (lf 882803390747803698) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550627467) (lf 1008900880974118956) (lf 12550627467) (lf 12550627467)) (node (lf 138001260044443) (lf 9002812823478508863496) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315693637) (lf 801731996492808228) (lf 7315693637) (lf 7315693637)) (node (lf 3227955) (lf 936852083834486844) (lf 3227955) (lf 3227955))) (node (node (lf 88253503491431971867082756) (lf 16643981384) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729259970569) (lf 1098959680723648524) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722695761) (lf 108858631045156) (lf 62129722695761) (lf 62129722695761)) (node (lf 3178857) (lf 945870278205522000) (lf 3178857) (lf 3178857)))) (node (node (node (lf 9740205152083120300038) (lf 9150359758868735950864) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 59926672416781) (lf 860285396503117862) (lf 59926672416781) (lf 59926672416781)) (node (lf 64327135158341) (lf 115455700910092) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615707) (lf 936856480001851440) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161436819) (lf 1008898681950601256) (lf 14161436819) (lf 14161436819)) (node (lf 64325524299813) (lf 6567707497755597504520) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725718556701) (lf 828743702276407316) (lf 68725718556701) (lf 68725718556701)) (node (lf 3285391) (lf 7231970454783723536440) (lf 3285391) (lf 3285391))) (node (node (lf 103914386186389) (lf 117659421818926) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570745373) (lf 846751503716155400) (lf 68723570745373) (lf 68723570745373)) (node (lf 15503777959) (lf 97859890708516) (lf 15503777959) (lf 15503777959)) (node (lf 3522875) (lf 9002902928456405270596) (lf 3522875) (lf 3522875))) (node (node (lf 127005875364007) (lf 138555109113976) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241738821) (lf 936839987327189004) (lf 6241738821) (lf 6241738821)) (node (lf 7852679251) (lf 120953527566372) (lf 7852679251) (lf 7852679251)) (node (lf 3252619) (lf 134148204101736) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 13087408144) (lf 1138823) (lf 1138823)) (node (lf 57728185999397) (lf 860285394489851912) (lf 57728185999397) (lf 57728185999397)) (node (lf 14027382927) (lf 882803388063301644) (lf 14027382927) (lf 14027382927)) (node (lf 112434676557187077582389332) (lf 1098969576329019430) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1946296333) (lf 1116971880478736400) (lf 1946296333) (lf 1946296333)) (node (lf 855780147877691534) (lf 12818645040) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804116066455) (lf 990873288056274964) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067049149) (lf 990906273405468720) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14429905047) (lf 9150593959243499175976) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651925142) (lf 936823494652755976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305041) (lf 7453376399873705295892) (lf 15101305041) (lf 15101305041)) (node (lf 3293461) (lf 9002902921859335503928) (lf 3293461) (lf 3293461))) (node (node (lf 1319067) (lf 138546787188788) (lf 1319067) (lf 1319067)) (node (lf 680003) (lf 8117504215927661133832) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 97863514603556) (lf 16040943787) (lf 16040943787)) (node (lf 3195219) (lf 9002920943954426413126) (lf 3195219) (lf 3195219)))) (node (node (node (lf 4630683653) (lf 13087752250) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 107764957872140) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510223377) (lf 990895278289027084) (lf 6510223377) (lf 6510223377)) (node (lf 8121147447) (lf 1098971775352274986) (lf 8121147447) (lf 8121147447))) (node (node (lf 26939175837705) (lf 95667980976156) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466419) (lf 108864469827654) (lf 1466419) (lf 1466419)) (node (lf 121510733373595) (lf 828743699055116308) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105595) (lf 828760194950823986) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 8264979109117012951084) (lf 1269787) (lf 1269787)) (node (lf 94902964506261946789871642) (lf 936823494652854280) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1892515) (lf 8117513229723985657876) (lf 1892515) (lf 1892515)) (node (lf 3211559) (lf 1098979471933669432) (lf 3211559) (lf 3211559))) (node (node (lf 15100813469) (lf 119859250413626) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821732469624815622) (lf 81367081844748) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175194347) (lf 1098981670956531748) (lf 16175194347) (lf 16175194347)) (node (lf 3375457) (lf 9002947967751213940810) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208351879) (lf 9150287701274697891856) (lf 11208351879) (lf 11208351879)) (node (lf 26941055131661) (lf 105014500835364) (lf 26941055131661) (lf 26941055131661)) (node (lf 102157552558725185994768402) (lf 936859778536783884) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13872496543863466164280) (lf 101162317971504) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1204243) (lf 1116978477548601372) (lf 1204243) (lf 1204243)) (node (lf 33538661834773) (lf 891787497707765768) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133398294557) (lf 7674647256766074994708) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034785) (lf 8117459203021131530290) (lf 8658034785) (lf 8658034785))) (node (node (lf 1286173) (lf 8265123224305089069100) (lf 1286173) (lf 1286173)) (node (lf 9224227824150619963546) (lf 7453313342881852227592) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6778560549) (lf 909818389160312868) (lf 6778560549) (lf 6778560549)) (node (lf 3359031) (lf 9002956967253887303740) (lf 3359031) (lf 3359031))) (node (node (lf 88255274414894044026257412) (lf 16107044948) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12101532530700077023240) (lf 97859890610188) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 111225898279995991999184976) (lf 111057654333476) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3244397) (lf 9003002014245277368400) (lf 3244397) (lf 3244397)))) (node (node (node (lf 9731907717) (lf 79170474770448) (lf 9731907717) (lf 9731907717)) (node (lf 59927477723149) (lf 105014501408806) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132995510293) (lf 120953527566348) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599019) (lf 107759387836464) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182981046450943836164) (lf 11274879016) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93091568025198314593337364) (lf 7305577260705321746440) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 139103053766813) (lf 7305757411287486660628) (lf 139103053766813) (lf 139103053766813)) (node (lf 3482023) (lf 7748479288848530505784) (lf 3482023) (lf 3482023))) (node (node (lf 121506840682645) (lf 136351119769646) (lf 121506840682645) (lf 121506840682645)) (node (lf 139100906021021) (lf 7453367386077380771848) (lf 139100906021021) (lf 139100906021021)) (node (lf 66527500754985) (lf 108856349163556) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178821) (lf 909834884116725828) (lf 3178821) (lf 3178821))) (node (node (lf 8486322021408760414342) (lf 138546787287112) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6241738765) (lf 93465468026892) (lf 6241738765) (lf 6241738765)) (node (lf 7718199347) (lf 134148204101668) (lf 7718199347) (lf 7718199347)) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 155653) (lf 155653)) (node (lf 22542605918217) (lf 1117024657037197396) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315628113) (lf 103358119936012) (lf 7315628113) (lf 7315628113)) (node (lf 16577880275) (lf 91266444820518) (lf 16577880275) (lf 16577880275))) (node (node (lf 2885787659) (lf 9664266256) (lf 2885787659) (lf 2885787659)) (node (lf 12617883818) (lf 882810541734133802) (lf 12617883818) (lf 12617883818)) (node (lf 12544308438262509764628) (lf 747678904554389524) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16846119099) (lf 990900775847247920) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537312403) (lf 131952670539816) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407855638) (lf 666607518889443336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138553297944732) (lf 846758100785922068) (lf 138553297944732) (lf 138553297944732)) (node (lf 3326217) (lf 7305793459875714990136) (lf 3326217) (lf 3326217))) (node (node (lf 990895282853224602) (lf 1008908577555300404) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1135011022429847708) (lf 9002893888271801679880) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 108807751488355205487820840) (lf 6979715108) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3211591) (lf 9002947964452679057476) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 13087604776) (lf 1597587) (lf 1597587)) (node (lf 57728185999369) (lf 990896930509520904) (lf 57728185999369) (lf 57728185999369)) (node (lf 16040648847) (lf 891813885987192844) (lf 16040648847) (lf 16040648847)) (node (lf 112434676557187076642734132) (lf 1098971775351783466) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3154255887) (lf 9298239956233342550032) (lf 3154255887) (lf 3154255887)) (node (lf 26941189365777) (lf 105015306682418) (lf 26941189365777) (lf 26941189365777)) (node (lf 2040033) (lf 7231871355800711905300) (lf 2040033) (lf 2040033)) (node (lf 1153060609606975708) (lf 115455700910128) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1515671) (lf 95669054717996) (lf 1515671) (lf 1515671)) (node (lf 66524279136309) (lf 747672308155727880) (lf 66524279136309) (lf 66524279136309)) (node (lf 942181) (lf 9002902902068126203924) (lf 942181) (lf 942181)) (node (lf 3473693) (lf 8117504242315940200504) (lf 3473693) (lf 3473693))) (node (node (lf 1269903) (lf 1008926169741606964) (lf 1269903) (lf 1269903)) (node (lf 1613893) (lf 945830695518486536) (lf 1613893) (lf 1613893)) (node (lf 7584194667) (lf 891813885987192868) (lf 7584194667) (lf 7584194667)) (node (lf 3359063) (lf 9002947965552190685254) (lf 3359063) (lf 3359063)))) (node (node (node (lf 107762072748165) (lf 15033983072) (lf 107762072748165) (lf 107762072748165)) (node (lf 102815948431499) (lf 12818677772) (lf 102815948431499) (lf 102815948431499)) (node (lf 62128917192721) (lf 909834881834975244) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130743) (lf 990889780730806320) (lf 16712130743) (lf 16712130743))) (node (node (lf 82209907429028706310520840) (lf 1008892084880834588) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 133603213631667) (lf 120959097733212) (lf 133603213631667) (lf 133603213631667)) (node (lf 990912328639266970) (lf 936830091722620948) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2056431) (lf 846774593728774194) (lf 2056431) (lf 2056431))) (node (node (lf 6107389979) (lf 131952938975276) (lf 6107389979) (lf 6107389979)) (node (lf 103916399648923) (lf 1098953083654111240) (lf 103916399648923) (lf 103916399648923)) (node (lf 8929278100447367282850) (lf 990873289130475540) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309867) (lf 882808888037507132) (lf 3309867) (lf 3309867))) (node (node (lf 319523) (lf 102260219117626) (lf 319523) (lf 319523)) (node (lf 57729259987013) (lf 891794094777597964) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943791) (lf 990899676335603748) (lf 16040943791) (lf 16040943791)) (node (lf 3514795) (lf 990902975944425546) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7305658333200028598407) (lf 8264898028930557345808) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59927477723179) (lf 107764957872164) (lf 59927477723179) (lf 59927477723179)) (node (lf 1089990970954113218) (lf 1098989367538040844) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130745) (lf 945859281344233520) (lf 16712130745) (lf 16712130745))) (node (node (lf 10403094675) (lf 774711498374479912) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286629) (lf 74773770108936) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725987057749) (lf 6936804515414115024916) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249018097) (lf 9002920932959310135346) (lf 17249018097) (lf 17249018097))) (node (node (lf 51131384569877) (lf 9150666019036560490540) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860085) (lf 828737105475076104) (lf 68723570860085) (lf 68723570860085)) (node (lf 7986815079) (lf 801734195516096548) (lf 7986815079) (lf 7986815079)) (node (lf 3211577) (lf 1098981670956892220) (lf 3211577) (lf 3211577))) (node (node (lf 100617059377319) (lf 123159932829786) (lf 100617059377319) (lf 100617059377319)) (node (lf 12175328519691862294538) (lf 111055640756236) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 140753663541456) (lf 114356189265956) (lf 140753663541456) (lf 140753663541456)) (node (lf 3457393) (lf 990907373990936658) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 548875) (lf 3473789) (lf 548875) (lf 548875)) (node (lf 57727649128487) (lf 9298276025712291807322) (lf 57727649128487) (lf 57727649128487)) (node (lf 6241689613) (lf 114354578391052) (lf 6241689613) (lf 6241689613)) (node (lf 16309182643) (lf 7748515307749944885286) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624270987) (lf 123154966773776) (lf 13624270987) (lf 13624270987)) (node (lf 26941189349415) (lf 105015306240048) (lf 26941189349415) (lf 26941189349415)) (node (lf 12618104422856248672278) (lf 828743699055018004) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329366077) (lf 936859778536783920) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838921751) (lf 1008898681950765096) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669491) (lf 74770012209160) (lf 135802102669491) (lf 135802102669491)) (node (lf 778327) (lf 7453367392674450538516) (lf 778327) (lf 778327)) (node (lf 3457297) (lf 8117450199120411656248) (lf 3457297) (lf 3457297))) (node (node (lf 270359) (lf 14630469684) (lf 270359) (lf 270359)) (node (lf 516143) (lf 891787500258377736) (lf 516143) (lf 516143)) (node (lf 1925227) (lf 846774590507466788) (lf 1925227) (lf 1925227)) (node (lf 3375433) (lf 990899677141106756) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1409359877) (lf 13087637548) (lf 1409359877) (lf 1409359877)) (node (lf 12349415590) (lf 1098953083654496264) (lf 12349415590) (lf 12349415590)) (node (lf 130855843971214) (lf 101162049536012) (lf 130855843971214) (lf 130855843971214)) (node (lf 1135043461982863588) (lf 891806191956049962) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1187983) (lf 756690504942682140) (lf 1187983) (lf 1187983)) (node (lf 62125695688721) (lf 891820491177246788) (lf 62125695688721) (lf 62125695688721)) (node (lf 67626072694859) (lf 9002758786880050085908) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609204125884) (lf 120953527566384) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1220745) (lf 981879282806980652) (lf 1220745) (lf 1220745)) (node (lf 1405189058262892584) (lf 765686710691774472) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 106994141370981130044981282) (lf 909808495837659156) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178789) (lf 8117513249515194957880) (lf 3178789) (lf 3178789))) (node (node (lf 1564815) (lf 12214403126) (lf 1564815) (lf 1564815)) (node (lf 13222035588) (lf 990866692060708872) (lf 13222035588) (lf 13222035588)) (node (lf 8389533805) (lf 101162049536036) (lf 8389533805) (lf 8389533805)) (node (lf 3490135) (lf 9003002008747719229510) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4764803079) (lf 16913031292) (lf 4764803079) (lf 4764803079)) (node (lf 6862972516324592599178) (lf 105013292957716) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 131956429430928) (lf 107759387836428) (lf 131956429430928) (lf 131956429430928)) (node (lf 9150697582724241866934) (lf 846777889042399280) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 114908697059465) (lf 123155772080156) (lf 114908697059465) (lf 114908697059465)) (node (lf 1089973376418857106) (lf 666607512983797768) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1810525) (lf 81371108605972) (lf 1810525) (lf 1810525)) (node (lf 1958079) (lf 7674728338052042227762) (lf 1958079) (lf 1958079))) (node (node (lf 14698127515) (lf 1008900880974020652) (lf 14698127515) (lf 14698127515)) (node (lf 102816351084699) (lf 7748434226463977652232) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258181) (lf 1098959680724369428) (lf 7047258181) (lf 7047258181)) (node (lf 3506479) (lf 9002902924058358759484) (lf 3506479) (lf 3506479))) (node (node (lf 1400995) (lf 14630469704) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 990873288056143884) (lf 57729259986953) (lf 57729259986953)) (node (lf 1974385) (lf 909835981346619428) (lf 1974385) (lf 1974385)) (node (lf 3260771) (lf 1098989367538319434) (lf 3260771) (lf 3260771)))) (node (node (node (lf 9740061023700435124228) (lf 774698305577123856) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59926672416805) (lf 12818645028) (lf 59926672416805) (lf 59926672416805)) (node (lf 51132995625029) (lf 114356457701388) (lf 51132995625029) (lf 51132995625029)) (node (lf 17249018041) (lf 1098981670956531760) (lf 17249018041) (lf 17249018041))) (node (node (lf 14161207443) (lf 92363808997416) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864357) (lf 6124985639985762959368) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725987057693) (lf 7674674278363839266836) (lf 68725987057693) (lf 68725987057693)) (node (lf 3195139) (lf 990889781536456754) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736280076) (lf 102266258800686) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33538661785629) (lf 7453331357280361742344) (lf 33538661785629) (lf 33538661785629)) (node (lf 16040911015) (lf 93465468026916) (lf 16040911015) (lf 16040911015)) (node (lf 3391803) (lf 8117459212916736180292) (lf 3391803) (lf 3391803))) (node (node (lf 127005875314855) (lf 138553498501216) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436432453) (lf 6979616780) (lf 5436432453) (lf 5436432453)) (node (lf 140753663541456) (lf 115455969345572) (lf 140753663541456) (lf 140753663541456)) (node (lf 3277173) (lf 1098993765584830546) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 105012487553032) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040730827) (lf 7248150540) (lf 16040730827) (lf 16040730827)) (node (lf 68727597867061) (lf 9002920926362240368678) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1140957195) (lf 79170474934288) (lf 1140957195) (lf 1140957195)) (node (lf 131403384971431) (lf 111063492804656) (lf 131403384971431) (lf 131403384971431)) (node (lf 16577650887) (lf 909808493555646484) (lf 16577650887) (lf 16577650887)) (node (lf 114852675792886373586534460) (lf 111057922768944) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1761431) (lf 1116985074618368040) (lf 1761431) (lf 1761431)) (node (lf 135801968418983) (lf 882780298319003656) (lf 135801968418983) (lf 135801968418983)) (node (lf 12987084341976450695200) (lf 882786897804951572) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3195157) (lf 7674737348549831868472) (lf 3195157) (lf 3195157))) (node (node (lf 778267) (lf 16912449588) (lf 778267) (lf 778267)) (node (lf 565315) (lf 909801898767892488) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 936846584397053988) (lf 7315742763) (lf 7315742763)) (node (lf 3539273) (lf 1098986069003403332) (lf 3539273) (lf 3539273)))) (node (node (node (lf 2483134469) (lf 548916) (lf 2483134469) (lf 2483134469)) (node (lf 12349415560) (lf 12818186252) (lf 12349415560) (lf 12349415560)) (node (lf 7583965257) (lf 909830483788398604) (lf 7583965257) (lf 7583965257)) (node (lf 138555110105316) (lf 990885383758381098) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1171591) (lf 94568469331996) (lf 1171591) (lf 1171591)) (node (lf 62125695639569) (lf 1098986074036666436) (lf 62125695639569) (lf 62125695639569)) (node (lf 138003542139091) (lf 765693307761541140) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007735) (lf 134148204101680) (lf 1007735) (lf 1007735))) (node (node (lf 1515681) (lf 100067101294636) (lf 1515681) (lf 1515681)) (node (lf 136351858475176) (lf 882780298319101960) (lf 136351858475176) (lf 136351858475176)) (node (lf 1876131) (lf 936830093333495828) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 9003002001051137835064) (lf 3309861) (lf 3309861))) (node (node (lf 6509830161) (lf 136351656640566) (lf 6509830161) (lf 6509830161)) (node (lf 47833655336967) (lf 1098953083654602760) (lf 47833655336967) (lf 47833655336967)) (node (lf 110016824881924623630630956) (lf 990895278289027108) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3490139) (lf 7748569370736682729546) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10134560903) (lf 85771570872336) (lf 10134560903) (lf 10134560903)) (node (lf 8633913991695749628042) (lf 81371108728852) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63228026200147) (lf 108858631045132) (lf 63228026200147) (lf 63228026200147)) (node (lf 66528306077753) (lf 936849882931986480) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 114359947894926) (lf 981870486714122268) (lf 114359947894926) (lf 114359947894926)) (node (lf 31339638579221) (lf 828737101985054728) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332555816989) (lf 7231925398996240449556) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067569) (lf 9002893911361545863218) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111115) (lf 1080958476085788716) (lf 14698111115) (lf 14698111115)) (node (lf 7010609527555859234970) (lf 6936804508817045258248) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315693605) (lf 828753594659684388) (lf 7315693605) (lf 7315693605)) (node (lf 3375413) (lf 9002947960054632546364) (lf 3375413) (lf 3375413))) (node (node (lf 88255274414894044227608610) (lf 16912449608) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729796874249) (lf 91262015537164) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129722695729) (lf 108858899480612) (lf 62129722695729) (lf 62129722695729)) (node (lf 3211625) (lf 9002956978249003581520) (lf 3211625) (lf 3211625)))) (node (node (node (lf 9740205152083120300036) (lf 95667175669776) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 33538124849165) (lf 860288695038050342) (lf 33538124849165) (lf 33538124849165)) (node (lf 46734814781461) (lf 115455969345548) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615675) (lf 945863679390810160) (lf 8389615675) (lf 8389615675))) (node (node (lf 1220629) (lf 1080956277062271016) (lf 1220629) (lf 1220629)) (node (lf 64325524299797) (lf 6789068426640514777096) (lf 64325524299797) (lf 64325524299797)) (node (lf 8389369885) (lf 828743702544842772) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 7305757431078695960632) (lf 3293443) (lf 3293443))) (node (node (lf 121506572230805) (lf 119858445107246) (lf 121506572230805) (lf 121506572230805)) (node (lf 11658900734476825231388) (lf 846751503984590856) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1108016365720617126) (lf 101158828245028) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3277117) (lf 7674755369545411149892) (lf 3277117) (lf 3277117))) (node (node (lf 6715398561535624495238) (lf 119852807913544) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7315480645) (lf 1098969576328445964) (lf 7315480645) (lf 7315480645)) (node (lf 7852679219) (lf 1098999263142838308) (lf 7852679219) (lf 7852679219)) (lf 3375481)))) (node (node (node (node (lf 1204359) (lf 10940022812) (lf 1204359) (lf 1204359)) (node (lf 57727112224777) (lf 882810539452432392) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040730767) (lf 936846584397053964) (lf 16040730767) (lf 16040730767)) (node (lf 112434676557187077582389300) (lf 846770192460939306) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3020038157) (lf 1080943082922999824) (lf 3020038157) (lf 3020038157)) (node (lf 1071961176664260774) (lf 12818677808) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1108003719927611542) (lf 81370840072212) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304224719069) (lf 114356189265968) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10134659209) (lf 9298167911833444024360) (lf 10134659209) (lf 10134659209)) (node (lf 9076653869361651826838) (lf 990866690986508296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17248821469) (lf 7674737328758622568468) (lf 17248821469) (lf 17248821469)) (node (lf 3326229) (lf 7674755362948341383224) (lf 3326229) (lf 3326229))) (node (node (lf 1319063) (lf 119852807913524) (lf 1319063) (lf 1319063)) (node (lf 1614019) (lf 936823496263729160) (lf 1614019) (lf 1614019)) (node (lf 16846250187) (lf 97863783039012) (lf 16846250187) (lf 16846250187)) (node (lf 3277139) (lf 7748569368537659473990) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4630814725) (lf 1597512) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532266470469812234) (lf 111063492804620) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7583965201) (lf 103361072824332) (lf 7583965201) (lf 7583965201)) (node (lf 7986667575) (lf 828760191729549360) (lf 7986667575) (lf 7986667575))) (node (node (lf 44531361882121) (lf 783712101901647900) (lf 44531361882121) (lf 44531361882121)) (node (lf 32439284441139) (lf 1098987173548294214) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003542139035) (lf 846758097833033748) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105591) (lf 828760195219259442) (lf 2105591) (lf 2105591))) (node (node (lf 1946378259) (lf 11543314476) (lf 1946378259) (lf 1946378259)) (node (lf 94905178124558541550665754) (lf 945830694041813000) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990891) (lf 945837292588253204) (lf 1990891) (lf 1990891)) (node (lf 3326247) (lf 7305793462074738245692) (lf 3326247) (lf 3326247))) (node (node (lf 1319057) (lf 123157785346106) (lf 1319057) (lf 1319057)) (node (lf 12027736550504384708614) (lf 801722100888010764) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194343) (lf 891820483057057828) (lf 16175194343) (lf 16175194343)) (node (lf 3408225) (lf 8117513259410799607882) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13355835527) (lf 6346436645261274316816) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416811) (lf 105014769303588) (lf 59926672416811) (lf 59926672416811)) (node (lf 102158438002440724053245970) (lf 945866977925742604) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872528070710259417144) (lf 1098979471933243440) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3422724115) (lf 1134992876326518812) (lf 3422724115) (lf 3422724115)) (node (lf 64325524299827) (lf 909801896485683208) (lf 64325524299827) (lf 64325524299827)) (node (lf 8389369947) (lf 8117369114535909539860) (lf 8389369947) (lf 8389369947)) (node (lf 8657969249) (lf 891810589734125618) (lf 8657969249) (lf 8657969249))) (node (node (lf 15944730714125) (lf 9298140892434703007788) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227823600260169882) (lf 7674674271766769500168) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443547845) (lf 91266444738596) (lf 16443547845) (lf 16443547845)) (node (lf 3408183) (lf 990895279094595644) (lf 3408183) (lf 3408183))) (node (node (lf 1368103) (lf 16643981396) (lf 1368103) (lf 1368103)) (node (lf 12101532530700077006856) (lf 101158828146700) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 111225344864161882050265136) (lf 111057922768932) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3285391) (lf 114356457898064) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11342520453) (lf 1008885487811067920) (lf 11342520453) (lf 11342520453)) (node (lf 90673421238059478307602444) (lf 1098983323579875366) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 64327672045589) (lf 1098999263142838284) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599003) (lf 1098986069003108400) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182981059645553156114) (lf 11274977320) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 93091568007182266614972436) (lf 7453151213295266594824) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 139103322218653) (lf 7453331363877431509012) (lf 139103322218653) (lf 139103322218653)) (node (lf 3383707) (lf 8117414170323392626744) (lf 3383707) (lf 3383707))) (node (node (lf 121508719763613) (lf 138550143057966) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100905906333) (lf 7674728314962298044424) (lf 139100905906333) (lf 139100905906333)) (node (lf 66528037642313) (lf 111055640854564) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260741) (lf 9002920942854914785348) (lf 3260741) (lf 3260741))) (node (node (lf 8486322024707295297670) (lf 1080987063388209224) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315480589) (lf 93465736462348) (lf 7315480589) (lf 7315480589)) (node (lf 16577896691) (lf 801731996492890150) (lf 16577896691) (lf 16577896691)) (lf 3473785))))) (node (node (node (node (node (lf 90119) (lf 3391869) (lf 90119) (lf 90119)) (node (lf 57727112241189) (lf 1135039055815114836) (lf 57727112241189) (lf 57727112241189)) (node (lf 6241787917) (lf 107756703318028) (lf 6241787917) (lf 6241787917)) (node (lf 16577880243) (lf 1098969576328527910) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033271307) (lf 9664364560) (lf 5033271307) (lf 5033271307)) (node (lf 12617883818) (lf 891817740988891178) (lf 12617883818) (lf 12617883818)) (node (lf 1761367) (lf 765693303332306964) (lf 1761367) (lf 1761367)) (node (lf 9298289549712696230074) (lf 108858631045168) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537312389) (lf 136350717116456) (lf 10537312389) (lf 10537312389)) (node (lf 93696104730989123407757334) (lf 9002677715489687502856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138553499295900) (lf 846758101054357524) (lf 138553499295900) (lf 138553499295900)) (node (lf 3244301) (lf 7453367412465659838520) (lf 3244301) (lf 3244301))) (node (node (lf 990895282651873428) (lf 589876) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 138551150084252) (lf 7674737322161552801800) (lf 138551150084252) (lf 138551150084252)) (node (lf 108807456308923179341512744) (lf 7248150564) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3260743) (lf 8117513256112264724548) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7158066364012550996100) (lf 92369916166184) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 89464347826477860678582280) (lf 105012488142856) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 130855844004038) (lf 909828284765110284) (lf 130855844004038) (lf 130855844004038)) (node (lf 139104933028083) (lf 7231925411090868355114) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956875) (lf 756690502795198492) (lf 9731956875) (lf 9731956875)) (node (lf 62125695688749) (lf 105015306715186) (lf 62125695688749) (lf 62125695688749)) (node (lf 16644833494) (lf 7748380189865518874644) (lf 16644833494) (lf 16644833494)) (node (lf 1153060609606975676) (lf 115455969345584) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10805747849) (lf 11543150636) (lf 10805747849) (lf 10805747849)) (node (lf 66524279136297) (lf 6789149491433807593480) (lf 66524279136297) (lf 66524279136297)) (node (lf 876647) (lf 7674755343157132083220) (lf 876647) (lf 876647)) (node (lf 3490077) (lf 936849884542795832) (lf 3490077) (lf 3490077))) (node (node (lf 1564827) (lf 1135026961187029044) (lf 1564827) (lf 1564827)) (node (lf 5704851525) (lf 945830695786921992) (lf 5704851525) (lf 5704851525)) (node (lf 8389501035) (lf 909828284765110308) (lf 8389501035) (lf 8389501035)) (node (lf 3408215) (lf 945864780378947654) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1105927) (lf 16107462768) (lf 1105927) (lf 1105927)) (node (lf 129205167038635) (lf 134153237331980) (lf 129205167038635) (lf 129205167038635)) (node (lf 16175079633) (lf 936856480001851404) (lf 16175079633) (lf 16175079633)) (node (lf 16577880247) (lf 97863514603568) (lf 16577880247) (lf 16577880247))) (node (node (lf 82209907429036952849072140) (lf 102265050841116) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 837769598262853778) (lf 12818677864) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1126020867820241050) (lf 945837291111579668) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2056383) (lf 9002857882564526833714) (lf 2056383) (lf 2056383))) (node (node (lf 10537361555) (lf 136350985551916) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393267) (lf 7231925392399170682888) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876069) (lf 9003001981259928535060) (lf 1876069) (lf 1876069)) (node (lf 3326251) (lf 882808888305942588) (lf 3326251) (lf 3326251))) (node (node (lf 352291) (lf 8855419042361449857082) (lf 352291) (lf 352291)) (node (lf 40136939708425) (lf 909808493555515404) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958119) (lf 107759119400996) (lf 1958119) (lf 1958119)) (node (lf 3539297) (lf 9003002010946742485066) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1122313) (lf 8855193839290336739344) (lf 1122313) (lf 1122313)) (node (lf 59926403964941) (lf 108864469516324) (lf 59926403964941) (lf 59926403964941)) (node (lf 981902380672499858) (lf 945870276460675084) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17249018101) (lf 990895278289027120) (lf 17249018101) (lf 17249018101))) (node (node (lf 12013707411) (lf 94569274638376) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286613) (lf 74774038544392) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332555767837) (lf 7231952420594004721684) (lf 53332555767837) (lf 53332555767837)) (node (lf 17248952545) (lf 7748569357542543196210) (lf 17248952545) (lf 17248952545))) (node (node (lf 51131384569869) (lf 9298276000423524368428) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064438813) (lf 9002839845076273135624) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047274567) (lf 828755793682972708) (lf 7047274567) (lf 7047274567)) (node (lf 3277113) (lf 1098981670956924988) (lf 3277113) (lf 3277113))) (node (node (lf 96218610196615) (lf 138553095848026) (lf 96218610196615) (lf 96218610196615)) (node (lf 15772377291) (lf 114354578292748) (lf 15772377291) (lf 15772377291)) (node (lf 17181843694) (lf 114356457701412) (lf 17181843694) (lf 17181843694)) (node (lf 3482023) (lf 9003002015344788996178) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506557) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 9298276037806919712880) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315431437) (lf 115454224236556) (lf 7315431437) (lf 7315431437)) (node (lf 2007157) (lf 882796793409601574) (lf 2007157) (lf 2007157))) (node (node (lf 11476885643) (lf 131951059927056) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 105015708942384) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12618104422856248573974) (lf 846758097832935444) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852675792889672658288700) (lf 945866977925742640) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237139) (lf 1080956277062434856) (lf 1237139) (lf 1237139)) (node (lf 101717107859607) (lf 801715503818375176) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843297) (lf 7674728321559367811092) (lf 1843297) (lf 1843297)) (node (lf 3490065) (lf 882806689014251576) (lf 3490065) (lf 3490065))) (node (node (lf 270351) (lf 15033172020) (lf 270351) (lf 270351)) (node (lf 1564859) (lf 9002902895471056437256) (lf 1564859) (lf 1564859)) (node (lf 7449976939) (lf 882803388063301668) (lf 7449976939) (lf 7449976939)) (node (lf 3424585) (lf 990899677409542212) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2483101701) (lf 13087653934) (lf 2483101701) (lf 2483101701)) (node (lf 11342758024) (lf 105013292728332) (lf 11342758024) (lf 11342758024)) (node (lf 130855441318030) (lf 101162317971468) (lf 130855441318030) (lf 130855441318030)) (node (lf 138555110105330) (lf 9002902914162754109482) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 11745222795) (lf 8043537106642709839900) (lf 11745222795) (lf 11745222795)) (node (lf 26941055115281) (lf 909834889686761540) (lf 26941055115281) (lf 26941055115281)) (node (lf 104576584825608357357961242) (lf 765693303735009300) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056891) (lf 1098999263142838320) (lf 1056891) (lf 1056891))) (node (node (lf 1515669) (lf 1008900880973856812) (lf 1515669) (lf 1515669)) (node (lf 12416639145) (lf 9002776794681489833992) (lf 12416639145) (lf 12416639145)) (node (lf 1892581) (lf 9002920916466635718676) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 9002956965054864048184) (lf 3195173) (lf 3195173))) (node (node (lf 855771900466610318) (lf 12214501430) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 125357547602052) (lf 9003001974662858768392) (lf 125357547602052) (lf 125357547602052)) (node (lf 68727060930605) (lf 101162317971492) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539287) (lf 108858899759174) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4764852231) (lf 5637734435) (lf 4764852231) (lf 4764852231)) (node (lf 8633913991695816810658) (lf 909808493555867668) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1728595) (lf 1098986069003108364) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 882806686598234160) (lf 2039929) (lf 2039929))) (node (node (lf 114909770817673) (lf 131951865233436) (lf 114909770817673) (lf 114909770817673)) (node (lf 8929061901273685835922) (lf 74769206706184) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555817045) (lf 1098959680723877908) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153058960071049406) (lf 8117450195821876772914) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 12550627475) (lf 1080958476085690412) (lf 12550627475) (lf 12550627475)) (node (lf 138001260109995) (lf 8117369107938839773192) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258149) (lf 765703198936973348) (lf 7047258149) (lf 7047258149)) (node (lf 3244337) (lf 909830486070214716) (lf 3244337) (lf 3244337))) (node (node (lf 1466531) (lf 15033172040) (lf 1466531) (lf 1466531)) (node (lf 57729796874309) (lf 81370839941132) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856946281) (lf 936857579513495588) (lf 62129856946281) (lf 62129856946281)) (node (lf 3309923) (lf 8117513262709334491216) (lf 3309923) (lf 3309923)))) (node (node (node (lf 79791760605864921497911300) (lf 8264916043329066860560) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 33538393350157) (lf 12818677796) (lf 33538393350157) (lf 33538393350157)) (node (lf 64327672045651) (lf 1098992666072973324) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153058410315284664) (lf 891820483057057840) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013756563) (lf 92364614303784) (lf 12013756563) (lf 12013756563)) (node (lf 64325255864341) (lf 6272559592575707807752) (lf 64325255864341) (lf 64325255864341)) (node (lf 8389369941) (lf 7748461254658811691028) (lf 8389369941) (lf 8389369941)) (node (lf 3219847) (lf 1098976173398753330) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663780156267462668) (lf 11677532206) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570810925) (lf 7674692286165279014920) (lf 68723570810925) (lf 68723570810925)) (node (lf 16577781959) (lf 93465736462372) (lf 16577781959) (lf 16577781959)) (node (lf 3440955) (lf 891820485338775620) (lf 3440955) (lf 3440955))) (node (node (lf 127004935774343) (lf 136355548954736) (lf 127004935774343) (lf 127004935774343)) (node (lf 7315529803) (lf 7248052236) (lf 7315529803) (lf 7315529803)) (node (lf 17181843664) (lf 1098993765584617508) (lf 17181843664) (lf 17181843664)) (node (lf 3309941) (lf 120953527664732) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 57727649128485) (lf 860278797419986952) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027415695) (lf 134148203610124) (lf 14027415695) (lf 14027415695)) (node (lf 66528305913909) (lf 9002956955159259398182) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1946263563) (lf 1008885487811231760) (lf 1946263563) (lf 1946263563)) (node (lf 131403384971407) (lf 115461539381296) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430036119) (lf 936830091722522644) (lf 14430036119) (lf 14430036119)) (node (lf 139105067245789) (lf 1098989367538040880) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12282159251) (lf 1134999473396285480) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 891787497707962376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106390194929471084095471648) (lf 882786898073387028) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3227925) (lf 891813888269008952) (lf 3227925) (lf 3227925))) (node (node (lf 778263) (lf 5637734452) (lf 778263) (lf 778263)) (node (lf 581699) (lf 9002920909869565952008) (lf 581699) (lf 581699)) (node (lf 7181262891) (lf 945853783786012708) (lf 7181262891) (lf 7181262891)) (node (lf 3162443) (lf 1098986069003436100) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630618117) (lf 1597492) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 105015306240012) (lf 1400875) (lf 1400875)) (node (lf 5436416017) (lf 936852081955274764) (lf 5436416017) (lf 5436416017)) (node (lf 2023543) (lf 93465736970282) (lf 2023543) (lf 2023543))) (node (node (lf 1433743) (lf 774704902646890524) (lf 1433743) (lf 1433743)) (node (lf 11216124826914795126824) (lf 909835989198389318) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 121510733439131) (lf 9002776801278559600660) (lf 121510733439131) (lf 121510733439131)) (node (lf 974959) (lf 6936804531906789441586) (lf 974959) (lf 974959))) (node (node (lf 1515657) (lf 8264961094718503436332) (lf 1515657) (lf 1515657)) (node (lf 1531963) (lf 891787497708060680) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 936830093601931284) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 101162318364728) (lf 3326245) (lf 3326245))) (node (node (lf 1319069) (lf 12482838586) (lf 1319069) (lf 1319069)) (node (lf 12027664485213765386246) (lf 81366276538380) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1957999) (lf 103361072824356) (lf 1957999) (lf 1957999)) (node (lf 3539291) (lf 936859780147445834) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11208302727) (lf 702640711539064848) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 105013293449236) (lf 1417261) (lf 1417261)) (node (lf 50033483997203) (lf 108858899480588) (lf 50033483997203) (lf 50033483997203)) (node (lf 13872528070710259515496) (lf 990893079265738800) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 936836693155233928) (lf 981870486714220572) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 64325255864371) (lf 846751500762972168) (lf 64325255864371) (lf 64325255864371)) (node (lf 6241869909) (lf 7305712375291212873748) (lf 6241869909) (lf 6241869909)) (node (lf 8658067553) (lf 7453376416366379712562) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698373275) (lf 1116987273641623596) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 7231952413996934955016) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852564549) (lf 846767993437601828) (lf 7852564549) (lf 7852564549)) (node (lf 3424565) (lf 945859282820808764) (lf 3424565) (lf 3424565))) (node (node (lf 88255274378863047984037892) (lf 14630469716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12101532530700077023300) (lf 93461307228172) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 62129722499121) (lf 1098987168514752548) (lf 62129722499121) (lf 62129722499121)) (node (lf 3260777) (lf 990906274210873424) (lf 3260777) (lf 3260777)))) (node (node (node (lf 9731907719) (lf 9664102416) (lf 9731907719) (lf 9731907719)) (node (lf 59927477723173) (lf 945860936248999974) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327135158293) (lf 1098993765584617484) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255135803) (lf 990899676335603760) (lf 8255135803) (lf 8255135803))) (node (node (lf 46732801187861) (lf 100066832859176) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987297813) (lf 6936642379230459625480) (lf 64324987297813) (lf 64324987297813)) (node (lf 139103322218715) (lf 9002839851673342902292) (lf 139103322218715) (lf 139103322218715)) (node (lf 3326211) (lf 7453331383668640809016) (lf 3326211) (lf 3326211))) (node (node (lf 121508719730843) (lf 123156980039726) (lf 121508719730843) (lf 121508719730843)) (node (lf 103916399599773) (lf 9002857859474782650376) (lf 103916399599773) (lf 103916399599773)) (node (lf 66528037642343) (lf 103358119936036) (lf 66528037642343) (lf 66528037642343)) (node (lf 3350935) (lf 8117477227315245695044) (lf 3350935) (lf 3350935))) (node (node (lf 8486322024707362447522) (lf 131948912214088) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5033730061) (lf 93461709930508) (lf 5033730061) (lf 5033730061)) (node (lf 7986896979) (lf 7248609316) (lf 7986896979) (lf 7986896979)) (lf 3408249)))) (node (node (node (node (lf 1335431) (lf 13087506460) (lf 1335431) (lf 1335431)) (node (lf 31339370061833) (lf 891817738707189768) (lf 31339370061833) (lf 31339370061833)) (node (lf 16040681671) (lf 1098976173398310924) (lf 16040681671) (lf 16040681671)) (node (lf 112434676557187077582258228) (lf 990885382684278826) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 3020136461) (lf 1134986279256752144) (lf 3020136461) (lf 3020136461)) (node (lf 1071961176664260750) (lf 134153237332016) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16711950551) (lf 81371108507668) (lf 16711950551) (lf 16711950551)) (node (lf 141304224719037) (lf 114356457701424) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12416376981) (lf 9150666016837537234984) (lf 12416376981) (lf 12416376981)) (node (lf 9076653868811560468630) (lf 74773770305544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248821457) (lf 8117459186528457113620) (lf 17248821457) (lf 17248821457)) (node (lf 3375389) (lf 8117477220718175928376) (lf 3375389) (lf 3375389))) (node (node (lf 1319055) (lf 123151745450036) (lf 1319055) (lf 1319055)) (node (lf 1630403) (lf 936823496532164616) (lf 1630403) (lf 1630403)) (node (lf 16846250155) (lf 1098976173398310948) (lf 16846250155) (lf 16846250155)) (node (lf 3293523) (lf 8117504250012521594950) (lf 3293523) (lf 3293523)))) (node (node (node (lf 10000343173) (lf 1597524) (lf 10000343173) (lf 10000343173)) (node (lf 102816082665643) (lf 115461539381260) (lf 102816082665643) (lf 102816082665643)) (node (lf 62128917192777) (lf 103361341259788) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130803) (lf 846774590507466800) (lf 16712130803) (lf 16712130803))) (node (node (lf 44533509398541) (lf 8855220867485170778140) (lf 44533509398541) (lf 44533509398541)) (node (lf 92487031301390908245950482) (lf 111063493050442) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 120410684874907) (lf 882786895388868628) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105583) (lf 9002839868166017318962) (lf 2105583) (lf 2105583))) (node (node (lf 1946378251) (lf 11543412780) (lf 1946378251) (lf 1946378251)) (node (lf 94905178124558541550600218) (lf 990866690986606600) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925315) (lf 945837292856688660) (lf 1925315) (lf 1925315)) (node (lf 3506473) (lf 7453367414664683094076) (lf 3506473) (lf 3506473))) (node (node (lf 1843361) (lf 131953878499386) (lf 1843361) (lf 1843361)) (node (lf 15503909063) (lf 828743699054886924) (lf 15503909063) (lf 15503909063)) (node (lf 1974511) (lf 909834881834975268) (lf 1974511) (lf 1974511)) (node (lf 3440993) (lf 945866979402203210) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11208417415) (lf 92368640737296) (lf 11208417415) (lf 11208417415)) (node (lf 33538124898341) (lf 12818186276) (lf 33538124898341) (lf 33538124898341)) (node (lf 102158438020455122562727954) (lf 990902974870536204) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710125199416) (lf 882808885621522480) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5570207763) (lf 8265123215508996046876) (lf 5570207763) (lf 5570207763)) (node (lf 29140480991253) (lf 936823494652559368) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241869853) (lf 801722104512135188) (lf 6241869853) (lf 6241869853)) (node (lf 17249050873) (lf 9002902918560800620594) (lf 17249050873) (lf 17249050873))) (node (node (lf 18143888187405) (lf 8855446056262632734764) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548349) (lf 7748461248061741924360) (lf 1548349) (lf 1548349)) (node (lf 16376438980) (lf 91266713174052) (lf 16376438980) (lf 16376438980)) (node (lf 3424567) (lf 990895279363031100) (lf 3424567) (lf 3424567))) (node (node (lf 30239724216359) (lf 16912449620) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 103358119837708) (lf 1663051) (lf 1663051)) (node (lf 111225898279995991998988336) (lf 1098989367538040868) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3375473) (lf 1098992666073170000) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11342585993) (lf 1080943082922737680) (lf 11342585993) (lf 11342585993)) (node (lf 12617883818) (lf 105014769352746) (lf 12617883818) (lf 12617883818)) (node (lf 64327135043605) (lf 7248609292) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980598971) (lf 909835981346619440) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182981059645083369476) (lf 117659019165736) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1499191) (lf 7674512142180183867400) (lf 1499191) (lf 1499191)) (node (lf 138553499295962) (lf 7674692292762348781588) (lf 138553499295962) (lf 138553499295962)) (node (lf 3178761) (lf 846777891995222072) (lf 3178761) (lf 3178761))) (node (node (lf 121508719730837) (lf 95663149350958) (lf 121508719730837) (lf 121508719730837)) (node (lf 103916332482716) (lf 8117450172732132589576) (lf 103916332482716) (lf 103916332482716)) (node (lf 66528037642281) (lf 114354578391076) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293509) (lf 8117504248913009967172) (lf 3293509) (lf 3293509))) (node (node (lf 1384489) (lf 1117024657037197384) (lf 1384489) (lf 1384489)) (node (lf 6241787973) (lf 1098971775351734284) (lf 6241787973) (lf 6241787973)) (node (lf 16846332147) (lf 828753594659766310) (lf 16846332147) (lf 16846332147)) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p26945 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd5e1c7835686ab0e3c1aa41fb839607ea0fbc1cb03ed07f60e581fc84a7073412942c7839e0b1a165c1cf0595119e1d1846683eb072c0fa43c1873e0f0218bc391062d0c6e1c8831a859f073c16742c9839e0b22166c1cf059909560e6825487d70e841f5446b874611aa802c3a1200942b619890aca0eb073483a503f839e40fa0ebc39103ad42ce02190188f5b016c0fc429f83ea07ec2b6829e8ec31d843e287ac8ebf1fec3af50b18b82179a70bc14b030132b606e8e16994b329465650af8e361fba14cc6cf053206ba057c0b3015e009a1d4c395075142b61c8864502260c6a706ccc91cce05846084ca7855e0ac44474469874611a2652cca5194e11fc7064ca588ee11cc65250ab872602ac80d4f8788ee3e1a053c155014e06ba854c6db09ce426c0d987c702d61ca63bc8728a14f051433b8451095d420e33f83569b8b420c6e18c9108e2371228cc5090a310ec602083b0a14b16f42dd8544a1470e440898316a143142436d8515213f195c84ec7bf0ff31fec3fc509b8a1206cc27385149fcf0fd42078c649f23351c7c884751fcd418635e86c30d49385e1ca803b01fe41841d444698c1a11a2708c6e10d4d32b66568e1708ea384284ccd091eb611d47a450979cfa333c23a8ea888d303cc2344359871e0d6284ac19b034604e2849c595010a14b411d87d10e8f1ddc3a340e981d211aa848c05703f5423e2b8856d0d9d423611f8356857f072415f508b836e04e2844c2ad12f509ee138827b17b1421e1d180e908d1421633f8358a107420c64c846d1935420e23d84751bd541063709040a1030e8c234507f8ace01342c480710fb31f64381c7b90e0541f6089831ca0f714b40f186f90fa10d6e1c7835aa0f30e3c33f835aa0ef052c0c250758b42024c129507389fa1132838c6d30c2a1a3a150c393054141be2a685888b9317242e28544a0d7071c042823c98bf317c8358c4907ea31ea835cc5f20d60fcc626506d87a615341d4506b87f2317e6318c5f08163112060c0c1166202f460140c1817e030456a506987f60fdc7c7477f8f721dfa833c0df00720bdc23b902120cb407c07f471b8f721c6a831c6a30c5d41863c0871d8eee1c725d4c40b081a2b9a5d1cba308fa11c45d44ba3974611dc5d746878a6e14e434346fb8ae61bea82fc0f702d51f862dc838d055a029414744dd8daa19cc2d684dd0d22177c40388090fc141762dc85af0bbd416e28486dd088a145a82cc7410e59415e06c8712a0ab413436f86ce8ea3022411d40d990021d42069c0d9033e034a829c2ab10e9414682885590aaa3e5a828cdc90aa2372a182c38b06091d2e40a874aa09f1ef4390c8090e41413633d86790a8907e60e581f88df7072c37d50479d3e0fd47464f759f723e0c8238f749f733ee41fb83f518d93ee67dc840f18b5412e0c980c6a09319f427d86a8a08f0ff41fa8c468f2f02dc3cb504596fa2e7c2078ade9fb33f647c1840d18d93f662058411188d3dfe6348fd9081e3dfa3e1c7c50f85410e33b8145067941062dd86ce875f010c1d7503f8c1a03cc16541898bfa15143208630830f061c0cd8188a07b153c0ec503b8e5e1c0640187008bd717042f5503985e609dc0ed5037809a01c281ac15b0a0940ce0e1872d0ef61f4c0ec83a90c2e1622818c6e10d4940be10e8ebea05b1a2c23e8622a057070c01a827903b540a61a481ae8fb71fcc3ed502785e64096346862283af192c08d831a824f00dc0e382610ab6075a08ec127023a06ba811c47701be0402810c55905ee076a80fc7330e331f7438c501d8b7e17aa80dc5c1054117be33e84c68bd317a4136826b15cd17a65678273164103962f486bf0bdd038e07280e3035d1ce680d87388f2f172c215473d87260a7a356c5cb085d1aae35586bb0d591be637c873c8f131ee43c4478390021e5a375c6eb0f05406e40087d2a0330e7480c474190021d023cec115035d1da637c87688de71bcc3ce47d58ace0ee2377c6ef0fa91e163778784875b0e741d6473b90061cea80cc55d07610a6e1c9829aa02f200439c4753873a0eba3a1c7530fe61d0a80ac7c10e1b1f9c38650138372060a808c119022e009a807c111021e009a37ec67d029a131a37dc06303f518d62dc84390dba142c05281b50a2e1eec3e086fd0df61ec438687e50962031c1fe85de8c5f18d4299862e936b403c4da8323120d403e192832911ed2fde5fe8bf704f2388a5fec26d04d609645fe4d6397b2361c1338d62a01b37ec6c4827317e1402e13c826d182d4026804900b06c225064a084cf1285402e4de84cf1375402649f83611371401e2ec85d71e6d3c7e8038f0d07ee3c7a803c3fb081a3c1a802c149029a0faa790d0051e42103c783500587fa0fdc7884f3f881e3cfa801c19f034a06127ffcfff187e10347af4fff881e102c61d4ebf8386075a75bc1cb0a720b140fe42d185a23adc7ff8dbb05a63b1a168cebf05d20b441728d9e9ff73fec17482e51b11400636086bb02960d627ffc2d705da36327fec84910360ab44174eb79d6e3afe75f82dd05e6362a75fcdb105b23afa7fdcd7505e6397275bcda11d6e0b847814ff99ff2175c2e98e689ff339ac2ec8f6293fb27f421d88989fef016c02f81ae9feb3fd47fb802b005e2eda7fbcff515d600d45664ff5805a00cc01c8ace84cb099413882771ac5) (q (ReplayFast.packedGroup 6 0x41e28bbc1b5088214628bac63d021a0c1a3b7c75f0edd45ce39b872aa2e33a1c1e38e78a2df3ac45d882151bed45b610c8d84a2d745ac8b68dad042a39628b6c223043a35d28b5cb3116c6085c58851698c760c1a8b3d16704f209cc6c25167982609b45f65165a2ca300c1368bdca2cb09e41398d74a2c730bc1358daea2c337dc758826b18fd457e08d849ca2bb18e432c4fc5828e06027bbcc5f0fce3ddc2078fc481e303c407681aea2b716c42d68966a2b316041ed4df384e637ca8abc18520ee0524129515589d213ac27188dc938f19d433989c6a2a70e3c0a581aea2a3052c1ad514f8b9602dc2164e1d9aee30141308e1ca24f0434893510186f64402861c677218542160a59084a29b180c31841bb89fa06ec83b514b8286136c82f508d83621c3c393908ca293026c0d8843b228f43ac8a2d015018d450e05981f1054144f689e8151058d450602581e2a253172c894513da07e44f4164513f8b3e094a89ec60b098d44ee18b8647059944e615e9042a2630434898513781ce0b1a89ad0b72267410434751318a1a0e2431e82bd060a44be3b186b8a0a71b5c829512d815e0a82895c3a307421312894c0b70541449e31e8304a24b1e5c83a9068a24705440d7511f8d7a1afc88f512184821cf288fc1e5054206a418e511d847e41a605b9068a2371bd43a245238376148a88cc03f00aa009a88bd041216d445602083aca227018424b856f078144460a681aea08f411c739510f8a6214f4318510d8f020ea2400c6e31001442e0db81808bd71b842f551098d8a2042883c11509390cfe0a0833ea20b051c0a48026a20708fc142433f86d60cfa880c14b20f143fe35e86c30d5143f66088c0707e6302a87dc3f71cf5181e30386cea1f3162487bc6ef0e5d43d62fa87c8a1e7401421750f1a1e210341fd8e70a1e339dc1fb8e90a1df19f427b86a8a1db1efc3c783daa19b0dac86650eb89da1b5c1dd50e9847e1aec35f835b034a204219fc675067d148e3738522a1cf1e443e050e5820e041401350e38146064c2f145c585360a842e28252a1c3050486fc16d0e421ef428947818e6e1e0286ec1a90271436e808831ca1b30c8409c50d7837e148a86ac68509950a3e0d984450566026482d828f0f82064c38680c6a1a7141c26450d18c7a433e086848ea19b050427681b30f7a1c8404d816ca19701fc864c1bd01a1431e089831aa18b14cc1654811847e1cf238fc7b10e3d1ca63948810a187051425850c184aa0a0a85ec05703f1414e82983baa11b412c0b64801837613f429147df829a1322359c57307810a3e0d990bc847319d440085b904721f7c3a5876b211a0a3a2f1c33f046e1cf22eec5e30d66177285fc0ab0e7942f682d904f02d942ee73b8403182142e62008c06a14f05b482783baa127048c0d7508d83260cfa83fc1430ce61144257507d8f861fa2836c5c10e7941a62e5873ca0cf06c404d816d01961c34392505d8ce612ba829c69120831f743de503d84223612819c77f0ded40b63a3872aa04f396c727840f180501560298055035d40862df842c9fb311cc65f4f7f95d611dc5914e2198263ac41338e209033170414e47c78ee61f1a40bc0f30c1a0b3240ac011003a0422409c55720650a661c982989013071c849463589a218d214fc1cb053d201e1c8907c90070f3483f45158db61452400c6d520b91fee2a8902c8fe7156481347ed9fb23dfa285c50b214d1f9e1fe90688fab00c483647c58cf6410213dc27704f51ee61c9908c8f6b0ad482947798386419a3a8c5970ea10e5e1cb87d48a2f00e4810438d838640f20e9c1c303a50a3e1c6828e847b071c11e423b838e08ea1f2c39907c90eee284851687170e5c1dd430787160c1a0f1c1c503c507860e281e085230e34148430387160c0a0ecc1c303b107560e181d483b7070c0ed42c183920b0222ec39b08b90ede1cb83b687730e5c1dc43bd872e0ef222cc39b08b111861cd846088b70e6c22d44b18a1612c23b9c7790ee51d8e3bc87628e231de438841998f8a0662393c7c50e4d1e4e3e287b48e1f1f1438747778f8a1e4a007c777001d1cde3bb87368e0b1ddc38246f58f721bd2384c7b90e111e7e3dc879e8fcb1f9c3f247918fce1e423a4c7e70e911e8e3fd87a28eaf1fec3ab47a98ff61ea23c7c7fb0f1d1f7640488068f6720243d9476d90121db23e6c8150f991ec640a87b08f4b20543d2476b902a1daa3adc8150eb51f463ee87ec8eeb1f743ba47678fba1d9a3a7c7f30e9d1c1e3f987068ecb200c3b247c990021f22374c8010dd11e6640087988d73206435c47cf902e1ae23e6c8130d7114b63e6852c8f971f2c29647c98f9214b2395c7d10a591bde3e7852c83331cac0cc400f8dee003a37ac6f5001d1bc6378800e8ddb1bb400746e98dd2003a81cc1c30aa240e21a0c38906810cee1c4833a867b0e2419e433f87120cfa257c50b095d1236286848c891f1434247445f8736117a85bc5090a29144628485108a2714242895083871e420a1d8c39d076142460e59090a10b0e3c84240e9874603a282dc1b520b540ae2aa902aa0870e2482143af873a0eba80dc39320351bf627d86fca16b010c1d6429d87260a72126c1cd049909460e68250849f073412743ab873a0eaa18cc39106310c761c8831c863f0e4418f4465874611921aec38f06b9) (ReplayFast.packedGroup 6 0x1bac1dc456194420f142b385f503920e541c78391072615843088a15009a1dfc0ff81f503ee006c29b825514ba165437b878907711dfe2b381c9072a0fd453491cf14ba16548e086f68c23183c36686c10d96465411485e714be298c33785d50caa27fa2b0c5f5071e0e441c9861103fe08740fa81f7232a287c00d85370b2a095450c4047824e28841ca91a7008e299c5518abb038600f43a18813157207fc2f9847303b21cb439a87330efe1f443ea86230ac21dee2d387c8808f0f145658743102607fc0238a6f158600f423981c7a21a0762023c81303fe1d0c1e28567072a0e3c1c883930c2229ac2f98473008e07f429b8539059e008407382551492297401d81c70b2a40cc1d44047878a0e540238057142a1f548dd877a90270e3c1c8839303ea07dc00e91b48c2300f40e183c50ace0e540ec88130e6a1cbc3bf86ef075241bc2c3861114ff16943e44127824e29fc55b8a82a35b1cbc37785870baa2a42565d1a707220e4c5508aa314c22a9c01e8a3303ea07fc8d7838c9507469c1c7839107262a0c55a8ac914c22a9c01e8acb0a6e28cc0fa81ff235e3afc12b8263235946be0ff85670e5e1bbc2c385d5151928ce5658537007a0e3c1c9801b00ae095450d8a81043a28cc1318ebe959700f41c78391072607dc0fe81ff0036015c50d8a331d7e095c13191ae95930e3c1c88393158f0b241638539157b00740fe4a83871e0e445414ab5871e0e4455a4ab7871e0e4455b8ab5956a292c5504ab7a34e0e3c1c883c515072a8c5258abc94ff0e3c1c88ac914962a92093c12714472ac4510cac7081e290a093c3910726049c8ea856114422ad450e8ab3232a08a402b81ff15222aa40fe826d0baa0b4c297853903aa1cbc3778a230b09289601c8a789443469c1c88393007a28845138acb15764654114805703fe2aac0fe82d30a5e14e41c6872f0dde41bc511c64f0c61288601e8561234e0fd42d191cf144216342ca91d7143246541148a7f150617541698a87078a07fc8dc81da94430fd42d18a1f0be217ec51145a3807a15848d38a21156e168c8ca83c503fe4722511c391072647640ff81f503ee465400d853714460fac259840b144947668ec840f1421476601e8561234e0e441c9805703fa14bc29b91d71d7e1cc439787db0dde47642ea91db881e28d28ecc5870b0a16d41e2864f0d1218ac55e4a1f807a0e542b081c9071e1f2c39587850e6e287c0ff838d1d7e0b4c12b82630b4641d454182291431287e8d38391072607d48ca8047143e0f141cb4561a34e0e441c985610ace07f402b8a1e8b471b1c1c786cd07220e4c12b91d70a6e168c0fe801b0499475e1c7839304ae09b4131824f14fd049e093821d23a9049e8d38127155a299c55d8a9395260fd455b4a9387a600f48d391cf150e098c75f87350e5e1c0c37791d70baa2a4a8ebc3910726161c2b081fd008e01c2093c12723ab2994537840f1461472e29b81fca38300c41e6804d238128ce01891d2824f0f34026802f024e2acc51991bb0e5928ce75f82791475049e01783cd2396049c20791d31d7e098c51951d3879a46c602691b0824f00bc1e6804d151646c40938a44a3a300bc1e6804d0dfe01c28e5c5672396473c56083f71489473e1c78393239b16840498254a397103c1fa91cb012628f28e5c38f0726095412685a104ae472675f872f152a1bbc8e3c5d50b0d47163828070a38746c475f51c18e0601c28d5d1ab08b946fe01782e1071946f63b083ab07260e4429781fd00220eb28ddc6eb072d46e687b8586a36f00543a951b58a720b3a8d9c6f30f0d43e62a790f9071918d60a286770c6946c681d8070a35f093454051ad849e2a0253cc0dd05be29e28d5c79f0e6946a637a8734a34f0e441c991a58ae6018c0fe51a380720bac53c519f8a6e006c0fe519d8922466e02c83c0a33315741d550d9a0ca076a539c51b0a011d0e1c7839101e61834167423d8fb616d2001c003000a08f43a182c081af112c06b4a7181fe42bc31041ab8356068486c4a5b8baa21fa525c60305911d8652d876114e629c416f8a4b05a6466a53dc57d132529e607f901f071929c65388a790d9a1b0453d85e70baa26421c5c3cd0ace01341c550878072465a837c3c50ace41ba53ec491210d29de2ae83b08ec31d840ff838f07220b24163903f226e180c06d8a77149629f423b82f7007215648cbd06503b145d63e887328ec3296c8cb83910ec2260253ac71b01fd285e8cc833491e317d4310476194ea0c8452d919f0c9e467409781370946292c53c8a170072153c10e880311e218f408691750ec2123a8d0c60101d129d68ce8a7514b629e410d88eaa33f46741c88993066a29d419388eaa3331b04365812f0cdd465e8cb8a73072246628ced19714e60e4452d919985a60b8453a919914f9466e0978a74a33319ac19a5197871e0e4416491370c06292c53e82f714b546561c883932327015c0fa5021889640823e6c3890cea1f328c8c98706ca26da3c0c7811d7d463e0e681cb0539463637285e68c0f182c303518b8cea1a42890c027015e448231ac2ad0c69462604d81b102d9461e31c8656a30b1ba438980fea3071af436485e6a30300bc10c855905da45fe038903b03b145f60ab8685098d44d636b9134a2f705240a3917980f601dc013413f812e04fc0b6507986f2))) (q (q (ReplayFast.packedGroup 6 0x1d1651887450f3e117422f848709520f041f58a7894632b2c184916a872f0f3402683fd14620fac254845f23660e5a518cda70612356a37cc52f0a8e291c2f980df0a6614c451882f505de0b2c16686f90f161e8422e845f090e12a41e083eb14f2287e2b383cd143d29e653c8dd48df30cdc17f87470df221ec56583091b5e368456483431acd2b2e19b8d5f1592355c1a18d4e95931654133906a94e7117422f848709520f046e78a731ba128c606f8a310a5e151c52385f301be14c438ac6210c9e2b2c380c5f301be117422f848709520f041f584a701fe1c543808ac9143a3752564c7fb08122b241e68dcf0a363742564d03714f30ff46e64a4781be1bb617b8a78838b17cc06f839b0dda07145238a79843a465a523c39b0be607145238a7895470c240fd4a798be6037c3d0845d090e0f045f183cd132d291e1cd85f3038a037c523487b8ad245020e2c2f705ea0bbc16582cd17de2f7c5ee82ff06120d0c5ea8bd7038a15a4108804b0b2a41ea376c6ed05c60bdc5ed46ed8dda088c10e8bd88ddb17cc06f80ff0e261c5438c87990e021ccc22e838d090e0f0450e8be2801f14cc2a38029002a003c5f88ae9043a1bb453c8c1e8e77159c1e685888ddb037c5f8821d234630c464180fb232d078e1ea85d30b0d03ee10e82f105960b3462082ff06120d0c5fa8bff0ad2012c13181e315463afa007c0df0a66151c01480150736003c6fd8bb5038608748d18f3b01f63bc443d82f105960b347b382ff06120d0c70d8e3b0ad2012c04281e30e761bb243dd1971bf503ee10e802914f1003e29985310a8e00a400a8013001e2c8c04a902b0e5a1e6407d8b53150612a41f5845b87fa2e5a07dc0df164640ac39a871b0202058c5d7816116ee09e40ad892b059a102404d8379174221ec2248506812b09e416f82f116a62ddc04a82cd16560cdc1a1820715922cba04ac2eb05960c245b3400f8812037c29985310a8e14bc014839b012a37a41fe8ddf0826375c2b383cd009a0ee4427878b0e3a003c04b80fa812b037c0148015002600440e18279043a3afc8d1872d0e6a1e64381906505be0bc404a804b009a32b41e0848708b612a41f583fd195132b678d8edf1586384a654cf231dca3854561c309059502563cc90170dd600a400a801300220e6c3748085010e2b0c16582cd05fe02541e68ca90782121c22e845b0a5212a40f183eb1c2a0c247914ca99c5e0d0c7a64095812a01ba561c01300223b941f584a908b6121c1e08edf156f0f341cb4ab58b5a27da1f1c5330a8e00a400a839b1586037c1f18ff31bf232045d98279156e049e0e18029002a0b7c17882eb156a3bbc7b28f3906120b3470c8343040a012c71c81271d7d2ade06f8029156d0f8e06f85310a5e00a400a801300220f8c6fb8bb118fe0bdc56585f301be00a4009801108ba117c24384a907820fac7d78fc9009a021c65643e38be6037c29985310a5e32a45f68ae505ee32cc656902508be12a41f583e318c1409617b8aca9967037c0268c550782121c565845c995b0bdc0e180df07364612654c0df07361de458f8ca905c60bd41778d9b1b6e36b416582cd06120cdc1a18d5d1ada0714025859504ce021488d906a99531de42f980df07fa376c1f584a908be2b2e52387a08ef309e43bc4ac39a92352c64e8b03179e17cc55c902b0e661f44311862115861a2c32784871a86129c28d84091a692ae613c82e105e60bb455c8cdf1a0a33cc1668309066e0d0c6548cb3040a2b262ca8ebf20b241aa561c5f320561cb439987990fa2116431184a90d121a2c2048d431a6a2aee28d84fe95730b841658cde956f41948154ab585be0b2c7774ab18c96457a556c03d03b506ee1bd81ba9543038416c82c11542076a554caa103b12a8e39d872e954303643964a938cd6418a543c15b01f12a0e07085fb08bd29be1fa8a4494db037407c4a6b8e6a1c6c07c4a698cd618c2530c66b0c5d291e38e80fe946329d43f741d58a620752517ca2f146128fe0ad9022945f0aec517855b0ab22ad2517ca47147629245178743147e00f45308047040228d22f8c5f10591298617b8a6103b1299e1c783911495299601082c694c311dc06f906494bb11dc2f9902494930e3c1c89136948f0e3c1c88a4b148d28ce29e82c8944309e475f4a1f809a0ee250ec3cd206d285e2b385d30792161a3ecc06f0fb2161a001c33900052856152897893ff159c2c347898c0242023bfc0df01fd1d861c783910726093c8cf824c808f46f402387610a9e153453247619562156c5364047a37a011c3b046f7855a25c2316c4b308c9184623f8cac8b4719544c94561807208648bf41d58a7a18b2093c0852351011e0938047159207542b08a6d05c22a922b0cac90c1e469c1c8856114ce29bc53083c50bea0b5c171861114c6292450a877f03fe285a2b0cac9234e0e441c982e1007a2a8c55383c5146607d40ff91af1d7e09b454641d594ca0b845504047824e469c0238aad15622994559856703aa28741e6821d005e46b40ec41d5a34e2ab42b39195045207fc5488aa904da175432a81d521ee1612023c127234e011c2fa8a210ac2299c55d85a3043a2a4a2d1d1a715760fd450f85a30b2a473c543456194421584537803d0dee289c8ca822903fe2aac0ec86550e5e1bbc83746f7878a159c026821d23a2) (ReplayFast.packedGroup 6 0x194467587cf026a1e4c03681af001204ec2588460860f2944344868d09fe141c67e84bd02fa06ba0e2c21d04f23afc39786ef0e661f4439a87090e5a1e64375846f0be60fac2548a1f038a001c004804b0812118402384870782347c68e84b9082a146c253864f060e141c0ad80a1017201a422685cd0b150c1e32786890dbe187436782ed0cca33a20e2c21d04f23afc39686eb143e1cd438181c508ba01b20e2c21d04f23afc39a84090e06104c03680bb198903866a68c9f1a5a17cc10e81c507d61cb439a84a90dd61e643818a1f1a460f0420984871a6e11841ea80bd001201ba024c39b010e0ff46a68c9f0be6070c0e2872d0f3201242938597196a0c1c67080e10dd2013469183c1090e0f8423043079a9a327c0e2872f0dde1ccc3e8872d202e11bc6a2821d0be60c1c43d82ff05950c1e6a68307043a295c65583b906ea1cec2c485851a460f542e683c11a6e125c20d851b09fe113428381b922210dd61ba8caa87733534344861d06eb195430d430785e60b341a18d068093071439987750fa21cb43c180d908de35140e185f314b22954043839b0f9215942b1856907ca12a422b84ad07e21ba469b80490a3613fc280868902b60c1c67086f51a0e0bcc13a8374860f0b8415f861d0caa194c8978306838b08742d291bf19c1002e29985310a8e14bc5e88bb717a60874296846f0e5a1cd43998731179a1c0c3e887db0016474c5e2400b8b4e1e642f9821d0782121c24b800b178e0fac20984a9179211841ea8071801201c2005c7990f0617cc0e1839b0b261f241f78bc9038a12a41f2800b08c1071620d851b09fe140434485b50b9a15dc226861d03720b848a982cd1779003e29985310a8e14bc0148015002600441cd83e3001e07141dc8bd1176e2f4c0e185f30a5a1cb439986eb0f321f443f98bc10df22f1c2c987c90ace2f141e084870de611645de84a909562f3437a83ef0a362f2237cc3eb0952116450f848707822f122d3c26d177514b610e85330a8e40e48df8ebf17822ef4131852d17710ee629985310a8e14bc1dc8d4d193e08742d38d23079a01342d486ff0e5a01bc04e8ebe8b531bac50f45a7843a17cc1e084870de633842d285a70e5a34b43cc85a907d51bce10e85f301c246ac8df45a7843a070c2f9839b0b4a1cb439987990fa211641f883e107f612a469b87c91a8a15a465585a705da186e165830919e9169e31186891575169675f827504c2341c65a852d86860b321dcc5330a62151c2978409077214b46508c970b4a324c20983fd192916962f9839b0ace0f3442783fd0822325464d83eb0952287c3c387850fa21bcc3e584590b4e121c30d89fb0c9e13dc253452d8812087413c8ebf0e5a1bac2968d3907fa34bc2098a1f1a4914b610e82791d7e1cbc377872d03860e6c2f9852d07fa16942f9821d04f23afc39987d10fe61cb43cc840919fa346c69383c1090e116425484111a52146c37ac4ff0a020dec16646ed8176330a296c5f3043a09e475f87330fa21cb43cc86eb08120fac254845f08b2002424383c1156e3474296851b0822347a296c4a70c9e188417682cb066233a222ec0bb19810ee6298854708ba1cb41dc821d14410ee62048c9719160ff464a83eb082612a46498a830ace0f34026879b0f0a0ee222ec5310a5e0e6c3cc852d1942322c2f981c901c22a0c22e84a9090e0fac1e08c951926021c02686e88a5b1e64298852d19c62a0c1fe84a907d634ba296c2790a8e087475f872f0dde070c2048531073617cc29682e119b61bb466b85a58ace0f343e485a50b0d1bb620983fd19b114b62f98279043a3afc39987d10f32102431186210d121a2c327852d19b6337428d84a709fe121c2d4c4a908b114b63cc80e1150611741fe84a9090e0fac6948d270a36129a0e2c5330a620e6c5828aeb160e2b342f9809720561cb439987410f321f443f98af7038a2bcc54184a907d60ff457e41c5859a0cdc1a18ac915dd025e0e185330a8e0b8417982ed15e62bdc57a82cb059a0c2419b834315da2bbc2b48595205a2b22007c5330a62151c2978029002a004c00880df001e17cc04b81c516422b3c5188b130a5a1e843cc871d0e8e1fac2d482e3161e0b3419b834315922c2a2d4cb210be6408c31187fb02b61a2458e85070a36102458d452d88be12a41f5839787fa2c620e2c5f301be0e6c0e182f7038a2b9c1cb845d08be121c25483c107d62b6c56e85670b2612ac2968ae30fa21c6431190230af71a2481a439785ee070c3d086f30f321cdc3f5838d0a2e188c310857b0b5214b20e2c2f7038607143d0871d0e6e408c04f8516838b1de417b81c30be6037c1cd845d08be121c25483c107d62e345ca856709562eb41f883e1173e14b428d8719147e140204bc0df0a66151c29781c5072e1bb42f980df0a62151c297839b0df2102438981c905c61c0438d879f2046056c0b18a73009a025c37a4713881214c46ca87130f361e141fe8d930826287c6c8471388be12a41f583fd1b251c063f786f90be60e6c31186210c9e1dfc38987990e0215ec2c1884f0ef51be62f980df1b3a0b8c37c87450fde1c523a2c0df14e91be61118d86872f151c2978a470df207fc1128211072e36bc5518d5e872f17cc06f85330a62151c2978a31218a0b341088225072e1d12518c2f514ba05843f7871b2045)) (q (ReplayFast.packedGroup 6 0x17e63d287f48bef0bac0ec45df847e41e22e8c0e70211173e53581da8b470bbc2d145a788ee18822d2c0df08ee03fa2cbc21d03b116468ba81d88b1f405c37f41c7807a071a2c5c617140d162618481f48aef00d42a7826b042e3afa2b2c9bf055a25b20f0c569009608440f045638a9e40ba296c54f1d7d14ae83e85de8a2b180c25ec0e7059912c62ad8aac895b427432e448b8a6646da244c01508cd118630182cc88bb14c43a9445986860e0222bc0ff215e188a22ac37d0d51114e83e85e087c7060428043e185ee07621dac6d70d290e6e46e84d311ad0c1e87890fc8583072c11642bf80c61aca13bc50909ca184c28a81e3a13a19620e2c32f0639066606e85f505c603fc82b82c082bf03c4840415d8446471a07dc3091d6e0b2a07cc2790a2d03863b6833c81b309845964097812e0b841718aea812f2bcc17b8b0e812b00241d540838cfa130a028c251009f14dc0fc400b8b420faa004c041008600a400a80130022113c29785470a6214cc2ae800f001611dc06f8097000e2ed45d18f7f145a2ba4514809504f240ac39687350e621bac38d87db001214ac29485f708a617e42048ba10a360ff45cb8413171e0ef4028804f01f2056c0af815d0a0e066434481c4801340ac39786ef0e5a1e6406f800917420fbc5cb83eb0952118424383c1171e453c50b81ff040e07e45954009a0561cbc37787350e361cb43cc81c3145628a451680df0736146c1fe8b9707d612e4209841509522e3c23085670916122424387c9094e163c2c8864f01f2056c0af815d0a0e1b7c367866516ce086c2c48585076a174437487cf01060662003c01100260054014800b08e211dc04b80df0a62151c297800919062fc463e821d01c23afc39686eb0f32287c62c83c1090e0364003846109520fac63283ef18de146c27f850101730df4144400788ee151c2388c7d043a3afc39686eb0e6a1c0c39786ef143e316439887db0e361e0c06f85330a5614a422a85fb03c6307c63784130a3631941f2800701f603e4036815b0172141c22686890b9a16d206cc44f08ee151c2388bf1043a14c40708ebf0e5a1bac39786ef143e316429787830a660364295852908aa17ec60f81e318de09dc07dc2eb01f630c213bc531082631941f2808917fe094c1a7834d099624b206ccc7d043a038475f872d0dd61cd450f8c590782121c38d879901be118425483eb18ca0fbc06c8c6f183e146c13b85011882056c17880f881b3070c06f82df01b109de1f586f518ca146c1f78c6e81b31e6406c874107360b0415f833705fe094c5ff85950f92159c2b48c5917ea0f040fe8487051611843a884a907d63192070c0df04ae098c13b8bff1882094c19b834307c2307a004c01100260054014800b08e211dc04b80091bf637d41fe8ddf01c2088c6c440e18a8e0384209851b1bae159c1e6804d143e1e2c37587050fa601bc2c380b9060d03862048de88013004400980150052002c23b80970a62151c297821d01c200247e683e31d7e1cb439a86eb0e06287c7d984131fc20f5405e807487c7037c014801304ae09d41308f671c76094c19b83431de20f862fd82df15520b02004c477001209ac75a4009810e11dc2388ff1043a070c06f802900220e6c75f872d0e6a1e0c3cc86e90e061c240268fb30782121c004807501763ad2004c08707aa01a47f080a10a36056c28084a9001214ac1f240e18022004c00a8029001611dc04b821d0a8e09e475f872d0e6a1cc437587990e361c0c384874f0fb60382183c5cd089907162da85d10b9e1f3a070c47708e214c42a3852f01c2287c0e28409060e03dc036800701410c1e0e2830701a6039452d8ea0860f037c2098417082a3eb428d830721921132183c5e70dc22a1c28341c5817607142098e8a81c30c1c07083fd1f8d0c1e06980e5038a0ff474b8fbb0baa0f5444c41c5817602f475040e1943e038405d83fd1d2d038628d83fd1d2e3e6c1e084870baa0ff474b82b9051603840ad80a1010a38c412a8251024f0ddc14440e18a0e140434480090a5616d204bc0df0a66151c1cd8ff31bf232045d98279024e40ac39a870301c23acc05d81c5012e0ff47e540978052104c04b8fb0838b32047f984091fbd038610a8eb2801714cc2a3800b1a92352c64e8b03179e2ae481587350e06038410a8cca81c32f3c1fe8d2b081234d42098d21009a01b405d8cca812f0134036400b8736002c5828aeb160e2b340e185f308de025c580902b0e5a1cbc377830701c20ff40e28afc81c314c41fe8afd07d612ec0704307842e2bc20e2c5470ba62bfc2098afb0ace29fa070ca130a8e102457f8413082e2bec2b385850caa2bd4024c135024a06ba005c5330a62151c297800b009203840e28ca11a5e087413c8ebf0e5a1bac50f8d250826102469c41c58a62151c29781c5192a0c1c1118c88860f102464b841319260f340268a1f238a1e2a0e2c21d04f23afc39687350e621cbc38187db0dde071418384091a4d0c1e2378d290f321bac28d8a1f1a360f0420c841b090e125c24a86ed060e1754661400989521184004806c86eb13fc0a68506860f34a4528844f060e1b3c36883750b6a1a241dcc4ff0a0e0534265437594a2294c52785f30a4e163c2c885850caa0dd2183cd2914a2294c52785f30ce20c1c2da85270b1e161432a865306eb) (ReplayFast.packedGroup 6 0x1f7432c86b520e1266e04582508e5328044fd8617133505ae347872902d5378e30c89929653085c1008b289abb3c9c78a83c51e112ff6111820b042a35725bcc6d30c262de239ccbfd0e7109a6134826e9bbb13944434dd189f61f7a6e6c343049d1946328880a9b7f1b6c28c48b7813622da151cdbf1b9a21ac15188749b9b217c6dfcdbf055e0aa44924dbf91ce0a944744dbd89ce144a6d3c37114b9364688b83b49adf1d443b683cd012d357e086848c9a470794116491f8db6247a5bec223042a2df23a8c75116fb348c6af8df88eeb1dd46f48c9705c6365204bc09716f935b6635865518dd359e56f8c6b07a6311a6afc2e305ee366a6adc3c31b8d32ce21f8cb29aaf1b5c27290b69aa701fc50a4d4f8ef237926a2c1370cdd34de1d383dc973b0e9c2788c488ef31de46e044c9973a088c10b8b1a89871324261815121012e766f2821517391fde3ee87f69a531b7428c4d278dba1442691c7511939347e1998234971719dc898476d8eda2e2a53cca1514f22512543c2b1150e251268dc3d3079a36f2674cb1b1b820f4c6f24cb38afa32ca2e2c5c5035d33762b390f899870d340d74cb38dba295c28c4b7989de1a52565c4e912b129ce5bc8acb00fe29ca656c0ef035d32ae7908c2f18460fd46134ca997622e4c1fe8ae4994f2d942078ad494e729cc5bc4c8582360c725fdcad117f20f345fd4c65826e08b215bc7310e9e0ada3bbc7770fd1316663f8c4d078a315a61fc02f006a2b9a5cfcb9f1fba0f347d14c3598fe2b9c1e68c5696a72ec47c983c71f5d08f611e8730960b06d428c80c3a02a030a0c5cfc918fe0fdc7c9417181de2c1204bc097160e0b7c5a9416f82de062c0b84bff81ee42a25fac26904da09ac61f4a5d89da2284827817094b7297452d894497cb172c0314ba5974a26425ebc881064a21da5eac2b3110d2f161598890977306f406a4baf844208246ae4ba593de0c944d94a15942a0acc15388749747401c79485d51e4d2e0602f81fa8e732e0439c4b9785c6321a5c5cdd719260b8c6c84b8993a20acc442427184e2372257acb890e8e0f1457a827317c12e265f182731ba9297652e8ca70566217a2c7c58f1b92100c5f74b0193a20a9c4b742b196020a9c15888e8970f055c1ae4acb970e2b2c2e58b0196022412031c06303f12c26584820d163d2e1e56582a70562172c4744b7996f22b2a566cb87159a09746b683cd1ad51ce66b7825b17dd07862b481e10e72161a5c3cb2104ba2c2a5c0c27304ba2f5a5bec09716452de65bc85cb14292de615382b30b9621d2597cde704e62f9a0f1c61503c614622c5c6150b152c6631d82768b8b06942e2829a961f2e3c5d983c51709125e030849707812c161a282cc942b28544474b01854625e252eca5d194e219a57ec5d51f052bb636986150cb12b2e4a28aed15952a86550894695eb37dc6ea83c51b912b2e57a82350b962b2a57ac5cb150d2bbe64282e31aa52bb609b8a730b9629e2566cdf7155a2c82565c07f14f12aee24787a50f192ae687385188b8b0d2404785c4956f0d241294aad879a3752256c6db09592aa6787840f18592a861928934950f239c1558924950718ec32c4a73837a29cc0d480d094ff0f341e98f7092af24ac4ac861512ad29e649282ad10d512b6256851894eb07940e24a738d9a28fc380465d8c76197252ec2af1209296e43582b511cd296684e8518945302ac5144a578f821f942ed4a0f8b66283a52ac92714a724e41b2894894a32514473857f128d293e61a83f51865291e5238dbf07fa2f82523c40f07ea2f92515ca2b1e8d259e30c861712cd28fe0cd81a501a128c67cb8fcd07ee320a516c0eb059528ae61f83f71e9d163e200840917c101be01883d3009607842c7806e84e337741fb8bee84df28ac138826f17dd28ae5ef82731b7128a60dc80d0944302ec2ea8870942f17ec5504a13a31e4482404c267101109de369827682bb15240ae456185d615823a3d16722c108e61b482388e2b1d1c38a471381de1c4a376c1b50dd9165e2a78596940f00d451045f7807217da07cc1c301f1237626d907e810b099c0424563805e158a43dc21110f5071608981c4914306cc87547d5872a1f5228bc1c30a2d22660569020909f066c0d280d48fe70f241e78dbc8fdf0e041c3814b06b908ee8b5821304422c7a042c0850b2a08ea3e7c4b307d51f2e2e2824c81c7038c08447c98c760c123cfc79f07aa0f245c4479f9f4e0f2c5d2479b834606740c1405d80ba06ba3c3c433086e10d44504785843e08948b6477f856624f23a2c77f0f0a1d1c1e687448f0b1dfc38a8b7d07922e023bfc7850e8e1dfc3a247858e2a2de23bfc74707aa3daa3bdcde50796374a3a2c7451f011d1e1e887468ef30f141e78dce8eeb1dd416f82f71dd11dd669c82e119b51db63b682e105be34923b6ccd705ee3b7a3a8c7511dde0bdc66f475185c20b7c6a5474787a60f1c7d0474587aa0f2c7b747158e2a2e741e28b868e2b0f3c1e18b8a8e27069c382c60705991c0605681ae85f70af417d46ff8b42024c27d83ea8df334cc6f182f71fb51bce2e185448ddb0ab40528445228a416a374c09109760faa359c6bf0d8a1a92053c1bd014e448c8bc45e3827606942f14671836605b2329c6db22b919463fc86588c3b0d7c0c0461b8c062b0a1cdc39b11b1)))) (q (q (ReplayFast.packedGroup 6 0x119a3accd290afa114a3aac57d0bc11c9e69d84731a250c0e31d83028ca73f64663456587920f3c737450d878e3152284c52b0a2511564e8843313d1109611f814b06ee0d6a140c23f06f20a0219fc8a10f8e0cfa1dac15121a50e2630a861713bd0c1609b822e85f701f411a422b87ee3c7202fc5bf00bd078e0da809b21c1065e0da809b21bd04461be904881c318ec19286db03c502fe1658541201d017e53983b5037e017c0889116815310543f3405f9f42038483f83b5037e02a47fe8a73205a42a405f8889222e02a483d86c50b6e0454089805f12e622040cb83e91ded065e28686d312ea43ac4e38389137d02fe53980bf032b0e0c14440bf81c241fc054907b2152185453985650c5e0a0c070907f015241ec4408325076a29cc816824500be06fc366828906860d240d78425083a41bc0ca8f2b017e30c20cac137025e1db202fc0a91ffa403c02f807d024a08aa070c3b5037e02a453985b710ee142444182fb08aa224c1b28675223641ec844887717ae220415e8389032e065407087c885f702a42848883076a06fc5398855110e13c488d887701ee41ec30b836302822f5c440863b05f60af43ac87550e4e1d6c82f818d0609142653985650ee214222b2c6c9065e3c52284c0a920f621dc449861514e640b47fe888910aa2f5c44788870c5e03dc28485ad1e7514262d6812f1a990ed605486bf20f629cc36290790db60ed483f81b50f9a14242b281b706fa1a9c35482850876183c26686b90776045408987bf12e622043fc83250ca51596054907b076a1f3483f90790db642dc2b2814106c619c621d8f768a1341e483f86db0a1216dc8548671036e15941b286750712220488dc113222f0a0c35cc6cd0b360954832808b035d0e261c4863b064a0af435c87630ee63c063e48191067919c6854907f07060a142b28f01046e19c23e6c0a91ffa29cc81688890ee21f32444c6c5036e052c1bb91510302091408390e5201e02d48a947cd876a29cc36487cd11123c568638ddd85060d0c1444889815241ec83c907f036a22041928f148f9b02a483d9079076a41fc0da83211e290ed6054907914e60ed43e68893017202a483d8877110621541b1814117fe221a3e6c0a9110621dc83c907b06ca19d46ee88771106445c33a83650db6142436285b70d921dac3e686390c7622244408115218e0aec40b9043067a1274445813b083e132a88bc67506ca1b6c28485b7065e220431d87cd1bbb20146ee9070876b02a443b8ffd14e640b436686c51f42224c1da81b702960ddc8a88181048a041c80790e5016a06ba1dad07b0c2a41e436d8e2f10aa13b41b883b5111d3e86539877186f20a22338d079216e13b42b2833f02821dc43e18727114202fc3384f77836a3e8262fc61309ca44d23f3cc5f1eee1f9c208840d1ef5410682090709f43026c7d050a7985202ec5ae427f839a09fa582c09b16090386070875c9103429c4405111826608d2780c36306ca234277bc4f90fbd2e2e7798f0107ea3bda4e0c365138104460898123022125d619286d9055a25d45c5896c8def1bdc4ed50fd8fea2bb24ddc673137536fe0da8dbea1f325f44b4836512d943c62268f26a1d70d944df4f158db642dc78a90a8a1cf08d4116807903f9030e06183baa19703cc23550c589ee1a92853d0a713652f5e5eb8890a16f233c857c2ad117542a64f882ad12f9429e156896a8633185c18c50898db2223a83fc991055a25a2837d06f13a141f62d6897c92e725cc4445079a0f222324b9c973055a278a83cd07913d141ee448908913dd41e61568976a0df0ab44b740a980fe02a2835c3c513fd3cde1b189b688ab1b1435f84fd08a92aa65548f3683830704056844901a94196047901095732ae41ed4cb38b5a32ca7a9c6310d493d467a985d51ea141661fb8d16a0a716b48295057993e0b8c6ce50398c060b2a81bc0ad085140d636d89e8a0670b84670415d8ace057202fc05f205540462cd8254803f007c00d801103d64044032502f85060a241bb8254a05b07341414a5d836629727d6c8c913aa3dac4e74f7f81ee344a088c111024a3dfa054d0cb01521b3436286bf1f5940ae36686c50d7e3eea814c0ad21953eb611a822f065e3eea7bfcfad1efd17163668295052e1712812c6cd18b2266c814502181de0d141634e378b062412596c2bd224d2b36566825904da38dc71683cd1659401e04781ae9f8f41f46934fbba11e07f26d3c1b31b4d3eb62b682329f4704cc0d74e2b84da38aa19dc76f0675280630a86db14013e8627590a698b3166c12746b18d623f7257acaf504d631627cdd16522c51db63ba809707961db218cc7f90cb5046618d8319023207e20b5c4f302d53dae3698f6a9eff07f411943b5a16e44d43df87bd0d6a1fe43ee86570baa0ed27b7c115094d3dae0d98f149e9f05041b1905e9e9b072c0e783189e43427432d4f1586e213b430a8a01940242da777cf2b0a363cd2379c5c70de53b9636986130cb12df61b888b48d63146c7f744af96fa025a0a2c677028a12ba32fcdd3078e371a32dc65f0d62196a11dc23b043e45aa76fc96f054a221270cc6d71c313ade0a681829c77184c3474a738b7e29ca71cc43101c938c627189de9c5f06cc42a4e1b865e08d270cc4e90a21385630b8615122d384e36d86150a2228063df87bd0ff2) (q (ReplayFast.packedGroup 6 0x2ac2113c57f044d101e20384051899456e8ad8403081e3f828adcf9708123e128a8d1510806103c7ee51519f2610247c04f078d923e8418e422b8456308c61483ed184d08ae1158f0907e23c1a115c403045531ee2008c7a9dab05fc1444de79a363b5416f8d188aa7154c2a685571fe5283e201840f1bcd25968ad8a0f12c942961c986e70b821b3a08bc391022e32b4559c64506352abe8828180952342942f34523888e148a542c90f1477146c3f3425d94760a0c12e4a3b95660e3c1c991cd14750976559838f04ba41d451dcaaf07fa28ea12ecab315222a148a8825d072624928a8c047051a2a1263dc3a50fda100c1ff8c7a82cf00fc0718175023905960b38bbb02ca30123ecc0bb0fb116462ac85911e29452e21c91509b231b5c6c850fd81be11dc2f9845e9e03153c10e856321ee1cea3adc325057a18ec33a90fd0eb61dac78047b3816e018a38fc4db22961c7c28547a78f661e9a0aac155230946a640587f91dc9468e283917c86b3055c3428358a33f15743a980170a89465e29983aa956b2ad44fd518582a2009a8bfc1a50842132a8bac42708521b240d4849ca2e30694265516d8cfa132a86ac15721a9459e34086830a89458e2df842aa2c302441f5515f892212cc3e7853d08c9457614591a48f170bdc2cb45f7843617da2d8c78b0dd61cdc3e985630b6227fa8a8c6dd077516d634685510b69451662c9141a39a10aa379c6270c521bca89fc3910c8a1b3a005c093001544c6321866ea2373fdc0fe4d1ba2360bdc1708cd4916f027445b465fa262346c32f5133826e04bc6b75131963e2c541e28b16a25f12843265121869644fa88dcc9105c6363a88bc60705911ca639489979bc6265c30a89f89bc7184c6f14e919d5a3a441fe8c108c0b182430286ce856f09ac2bb8217056d17fe2ff85fd0d9d44360d88373013205b2870c6d709ca186433a91330a2118fe320863f0a8942162e0918c9c0b0cc44034a758c8a29d26b2c4470b7e1b9c2f64bb78dba2eda1f4c3e9085d2f6e36f86a4976f06d42228518972f2edc1718bda92272e5c6b2446383a209f203ac49900c20f02039c4630995000603a800100e51bde8428904841f1bdc443410f821e381410d820f1aa1242e489890a9c2b15bc36749218a6214f449049159c2a245286fc3251101425e8c889d4a0df41bc442507fa0fe21da842c8e9055a217a7a9c107020a0e4c05781af02924392490c67b1ea524564c989150c32248247ac57d11e9382e10082131c151d5636c87549f13044c09c4e879d0e34d2535c03914d6076273acf8d08e23e225c4ce731d3611ec662477f971221b43bf894e97ab24fc5ea89da978b251c5e289ee8567264415988769a4f349c73b8eaf08fe33226b1c47b1ce9043e72c8d631ae902fe0e7810f022602fa81ec0590101244e48a857d122540d673b8ea308ea33223acc6c50d76179a0e9c6d9087e1d62081c113063d03f62ad847501be421a036c0bb04d6074c03640058206001407e47d9809a17542a482230ace0f343ec416782c6059c65e4e879a1e0f1468e4d5d9b0a35fc1e48d7a8ee31b7436b89f08bbb3a1c48144b188fe12c21e1c5810bb90a9e6ae87711e1e0f0c78b4239854e08e25fbc73917ed3fae2ad903c9ef71b6481a4597805e165a503c555140d374633e8dd0990b192c64240638ae6018a7bac37b2109394672c8e4f078a3942702ce05040636125f2c8fb13a60c9c4d6456d8ada2f926b1c2071bfd243e7ba890f080210241f78c4498c7318c6b184010812308a6b1cc29081e3c22631cf291e22100c6174bf79ac6437c5fb82611829243e48783f108063dea487cc4d07da318a486c90f087224324ebc9d9119613544eb4f2b91f62744155896e88e711cc7954fa180ae3e82795cfeb08ea352a239c47308fe3cac1038d3c9e3b3cac78e8ca09e5711cc23f8c988ca73cac32990969f3b101c2068e729a4f349c6678479197d349e23e847b1cf91e7e3cf8fd11f3a0f345cc452b8dba14ac6934b418ada07da284c6dd0a112c265848b4094af1b7452b83baa1bf358c1318bf696172d0c10e8d8695a32b4413382791615432e56a83d3184540ee0d988a89beb396472783d316612b6e56d83c515c937ae1e983c71f612ff62c1858114092ca66f58c9b08ee37d2584cbfd16522c220e9d03b03a512c6258855b007a443285bcce719ee11cc6775089864e24d2592c2191649417e2a78ff2a07b154c2a68df69fb3153c2aa855b1f253e862b681f880df08440374f779eee11fc23a8f2e9eef3c4c23b8f0a9e3b11d46f74b419eee2d0478e8b0c9eef3ddc81e8d509eef08741028e049edf2d0410d8b0c9e57425c23b847f1ce93c7610e820716493c562f986229b87370c64884771b953bde0d990de9d0f27a41558976904b209442482ab105d39be7378b3b1d3a0f4c7394e6f9cde0f3c1ea8b349cdf2d041e88e789c47388c5a08b37078a2cd2711d171079a0f4c7374d3ba20e129a5ebcf0916ba0f4c7934b2f9a2a0f445814ad195a2098c56740d995ce036459049df8c1a432a4e3c03915f125d6597826d18da09ac59748899afe09e4606426584ca38723e6c3ef080239c22b2c7cd0aca39e41e18e868f9b39cc74083c51d3909961328e2304be361a3e4c455087210d44e747c79ede04e23b8cd5d079e0f24782476d81e2) (ReplayFast.packedGroup 6 0xd0455f818d19b21bec1ec8abb0f6604ec83685bf231e290c4088059010200fc02082890fce013c2098b050bd60e0a582c1b71d6d2afe0c6813b19b21ecc83686fb07b22aec2df918f00b20e7c1a0818d027633643d985bf10222aec1c9805901020a24582842b02661e7425d8abe960b1ecc55d86fb0726111c85886e106ea2c1266cd12903192e062078c30832b08fc0ca4abb857e44a2521c059073e004c1a0903c82770634894813b14862aea5a5cdcb1e260bac68c4b0582363e8a55fc015002605dc0ac4abb857e019c1d984a1121a128c55d490d8f0e243255dc9031d8e241442f81b5157223ea521c2bf0df60f640c690690f66072c02c839f0681222e6838db905ee3d9a3c6c78d05e6338a3c6c78d19420b74645478d85b60bd46cf4341872606f403d879d026e023c6e490c6827706347049069046e0afc37d811b07b21ecc0e5839300ce0ecc1cf81370946128409990c7035e0aec18980ef011e45e47638a4302760ad42bf88851106223466c8b8103661e3442a876b029a0d0433b888a94873dec4f4888f036a27441fdc4411d9d0636705818d07f61bdc432c6e50bbb16fc2f343fb920e0634151818d00ce0fec2ee890310be10ec36d88e9115202945824863850617b68e687e68bbb06346b286f68a471b9c22385ec87f7063437b8059010200fc0db83db05120d7c1be89091486060c0a6852307f6219443184d30bb90fee48183fb09a62402521c18d0dee13342ee89030b7e1b9c28d85ec8bbb217c1fdc1b511f219d4475861522690f6e1bb8e1687b315bc325919a831b382c68d8413089210c4056844b037a0f6403383b315763cac4828907169617747bd8ab907b6063481d879111fe05243e0879d0a222afc1fd8a4295731b742be8ab89577346c2248431089606f41ec805900ce0ecc1cf8f2b120e208c5a585dd1ef62ae41ed903b0f2245ec87281830f821334288418d8c722d2c55c83db031a2aea49dc2eb01f924de49d875b126d3b3e2c18ab891af134427584e311ad2b061bc83770692434c28147ab881e0fdc56043d99c16112c68d843100c6019c1d98e0511ee3cac25188ff0c7a433c3d5879107b223f2705c0631c1304dc5d7ce09175e382a225c44b1a353b2e27484e3122d0f661d383d89a3702b45dc45679a36159a6e4c0ef004d0ea62ad83a89987264443b82b511d50c4e1898cc295fb180423549a99fb23fac6e485491b8d189e31386290a890ea601e83a88f0326a421d887e8baf175c2ec8afc87531e041d445d79f02175c7c94ec7920e27bc15a88909c970ad447e4e419ff23d4271bd15118fe454463591510802312a713c9710556276a707c9710552221a6cdcc9d05b6366a6acce0f1ab208346e34e0f842e080470747b58f6a25e4154888e9c1738246aa820d1b59382610b8e0a9bcf170402f41c78ab6071a6ccc0ab0541365e04a83ac9b1f0c9c4c04cd9887e43b46944b81887e45625a7c6e121612d2e2be8e36916f111c25082bf229d09ee0898b8084d30d7c134827b1b0e09d460a476f94e6179a2bbce4b05be333a2b3cde71b95124e75a8c1704ce3892078c365057a44e43b79126810b03c4259876d169a124c29e8b4a801f22dc4364007881e001c1fe8ecb010a0234048825d001e16145a3400f881e001c00785671d921f647204567881e10240038ecd07fa104c7654085800e103c00784091d9a0ff47658e41010a2d1c3ec84131d910216003840f1c82159c704800f010a15dc6c74085881e10240038ecd04ba104476783fd1d961cb43a080851c4e168437484170b0b04cc8494567801e15241fe840f000e3b2c2048ecd08223b3c2098ec91c8217543ec8b47169e363c7208577042e159a098c1af02620c6a027c3eb0b62013a2b3c4131d92159c39786ef0b0a146c09b84170c9e015c12e84a703ae04cc0fa879d097616c25a7c05703960e8412e84150a3601fc091807d0266113401385e70dc2105c89184fe8fb300ac3ec4b4b8dd206ba25cc59d09720faa2d8c00b20d1003e2078ed1000f42d40038cdf07fa10445a58549000e003c1e690b51d8e322a007c00708120ff400785b1082642d466d45b1a16a335a007d0b519b1001e0038009802a0eb2003d197169e019c07a840907fa104400385b1075646641d6800f1dce00247704007a32e2d3c1fe84110b622d3c07a840907fa001c1d5855d00123ba423b8ee68013104c1d680091dd63b641e68d96800f019c77083ab2332001c1d645b1a10212442d88eed169a3b8a2d8c5b1079a3b6c5a68ed68b63152484084870b622d348d78d988b6315246c985b11dad46be76d85b1843a16c41c54d978a92365c76c8ec7843a16c450f4b4f87fa10445a54b4d896611aa5a5c3ab222a0eb42988b4f1696004c00487cf1699334e17082f305ee334a671cce305be0bc47634ce39a120b646714e058c8a38128a2c3710c2a1a520b6c14106d605b2126c24d016245128d6c5310a7a18ca538c909056a224a042c28d0109063e16b8992819717cc06f8a70818b03140c780ca854b0a9405280c6a3570b8c6c44119849a093c0108118a30b14bc29c86328eb70d943ad5007849a37fe04590069663080c1028b30964b2c946ff4453855a16e436e8bb7088a114a8adc4b508c942de7bb90b6823314dc29e82cd023131368ad8c83189e100463749df93be))) (q (q (ReplayFast.packedGroup 6 0x40b4415410f8bf6043c12c48259da6001c60d481f830e061480287e721661aaa13fc0ad0855043e087827f10560d84419481d888e200240dc1cb0fc3008c09b8b0885571a5415588468e171b8c877410f839e073408790831071043e08782590bf5043e42585fb04ae073c0e683730e16043c40e45fb84fe20aa001c5fb0006285a0b5c14102d51ed636b85188f4f327c16a8d9c8ecb0504338474b9b2a36a416a8c968e1720ac425836910711abe3d3850a8d2b1a540e591288d2b40b4414825b839a2fda12cc1cd0d2a09645ef825b1ad1096612c8e2a8d2b073470e46938d2a1abc34946f78db6197237ac491057d035e05680d68ddb198433386ce8da311ec23a8f2c8aeb19042ba4691833e06940c14635808202022f7cfe518e20ff47de45e389b613cc2738a0a82cb05947064541836606c444640c3836613ac21d809b018514fe3da86f6898b132c262867d0a0d14ae6058e71081e3a52284c9db1c96221a268c4d116d20f347a244d1878e0f145b944ab879a3c12239cc2d078a3092106c653194a35641068472893b2d641e28b62891b0f1c1e98f1686d718f41b54485894a1132240c4e71e9d0f8e5988b2481b32b4406c43bb8eca1cba18ec64506390e8e31d83251dc90646228848d032241721d0cf1f18550e7e8d48b78873b28c47f38f7d07fa313a1b5c4511abd0c1e04d851b1739076e6f385e682d3321c65882e1196d043e0a583548213070c2aa859322e6076a05fc66f004b1b0c3534023975e043a00cce09108a008c40f883d004a0e7400c84eb017e20dc41f850102120e9c7bf40bf9c122114011881f03660c1c21884eb0a261ef439083a107464354671883a80470dac4268169015a0e7c1d0842f004620ec6e888431c12211418384d10862226442486dd0a221eec3d886c9074620fc28591071081008e0dc802300323dd405f9152860f05a41cf83a1206d05a640d836b109a12044228169060e13f41f14307948e0eec7fe839d07420c1a0b4c36b109a12044228db91086291c1dd8ffd07420e8c0b48c0b0956303a0b4c481108a05a452383bb1ffa30420b4c36b109a36e44218a4707763ff4424882f1036029426684fd103e20fc21e81b10286031c385872102d203dc41b44818776212440d8a47105e178c26686ed10360dac42683a30902210c37e83e2890312a4523882f0776212440d84cd20b61eec3a587e1046e143c1b5884d0a0218d4880883a87c7026c40f43bb86d6213440d85e31c1622dc0d2819f035220f41f183bb107d0f8e1d083a322d90eee1b5884d108a133428481b50a261efc3d183a707760e7c1d188430a0212140c083e301ea1b0c240849d08a22102242c5010a8200941ce817f0dea159c41b43e386d6384442643bb899a0e841d1860f0d2e1a8c24284cb01ea0f8a1b5c52b06d60eec41f8619106d0dae52b884506d6207c26684d30bdd14ae52b8845073e0e842188509206e206a284c431088a1b4442443bb8bc6142452b88450dae0eec3448a47004614fc1d083a309fe16cc86a882d0d2209543de82850fba0d7c34745098a12212429584310da114ae29585e28da30e7c1d086d08a571a2452b852b095213fa348ca571c322112295c84314ae211427486d7077614443de87dd0d220e8c1d090d510760d9441b45098a56173452b88450bc613342848a4720522092295ca57108a178c26685091522291c41785b90a552a461cf83a1086240da284ca47105e16e42e6881b1ffa06d4222850894af382c1b5881f0bc620fc66c8843073e0e841d188490b5a146c8ba90371082206c228843d1fa50eee1d083a30cea2a421b5c39f07760dac44c88488777382442281b30dae13d40ad8689073a0e841d1881b08761f9c1dd85030f7a43543908d1b10750dae704884503661b5c27a815b0d12291c417839d073e0e841d185b90b5a10e48a58a570f7a1f7441e836b107643542818fab078a3e3a705c39f074216fc22384269b7313dc6dc4ce3907e3d3c41b4cd399a6338a704c39d07422a126e4c6db0a2136e61d083a30105367e86688a09a37026c0b645ef8bde210a0b5c0f70c3205aa66cc4f90bdd0dae1b5918a957f06d4064870d0f822eda523c5cb148d2a4641d867321aa210a523c39f074202dc2174a439fc611d46a148b7873e0e842df842e8da316fc21345ef829a44aa2f5cf8d16fe0f347b645e3873a0e843f343d9816e1ab21a7c461102e03bc2f743418a5e14e4548418d8c12119209dd0b50305046e0c683d9027616fc1a78abb231e01641cf811b015642ac1a086fa823706341ec813302350f661ec83538df644a208dc3530bd6239c0c68393027616fc2f58353157644a405b811b116e1e7436786d10dc223ec481885f121245dc3dd876b148623e413486750bc5290e1c98abb0df604542df834f06262afa3d9c9b511d50fee37390b086a7063409d85bf069e17ac55d918f0726016403383b3073e33643d986fb07b2046c36790a50da21b941a983fb068221ac0e88876903306dc8a943fb855e24f44a38943036a0fea08dc6fb07b216fc1a7859f02350d4e09d8059089603940408413008209c65238270823716fc1a78abb231e0e4c08d434f903204c63d9873c82371ecc37d811b1486094c1a7835302612afe09b831a8bd7063409d8cd90f6641b437d83d9157616fc8c78059073e) (ReplayFast.packedGroup 6 0x3dbc56d83d30a190926159828b0d2a09bc12b86ad21621b8413582730526015c1248387036e3824424826c84e7170415982a1215602cc136c11b1dae18d457a827304da2f82124c2b304d6046c35690b10dc20a4c848852f04920abc1d885b315ea3b5a124c26b0d5a42c437080e505161a541c9826f04ae01ec0678249070a28a6424858484d71ab485886e10d7a09bc12b826b02260e1c1c083431efa2062157c909055e224a2f4c539210109ae1598a2906a63b5c3a3826b0bd128a635690b10dc209bc12b8a288d5b0acc137825714b602ac0de90c9023601ec12490750d592ab66d78ebd19e909ae13583cd186a09b45f1426b84d609cc3a38aad0bd13dfe3ee86929efb0a4c18f4f67a11e07ea5f0cf6717c13dbe6218c4b079a2b62159c2b320d13c0e7818ff09dd711ec1894c65862611fc7c842b385662d3c63240c38326030a6f9cdf313d53ae60da80e098cb3bac1378257070e0e0403e8eb918c93db629e82529ecf2f8c1e28bec84ef06d452b86b504ed3d4e26c89e49dd70acc5a7825704de08bc149823507263bac1c049e7899e13944f34f5180321aba796c5371e5928a651483869a5b1a843674bd1a0b234b25e3cbc317a20fd45e34d219a4211ec23e8f129a433c3423f8f3495f72bec68a8b03078e348257dcf5107a60f1457d4f5195f20f346854f058c92191c2a2424985161a541c98249069220f40d742b385661ce4782822d03ce0a4c1458695072609bc12b807d024604cc0d78349116e0dfa7a5c59d0d9d3c1609b82b3846a0ccc1178739052608d4782839304de095c0248349011e094c298853d0566095c5e28bd50c62185c4174f0580fe3c1275ec2df1d793cb629e864c9e0b3c1412b8a729e2f198c33486ce9e0b09bc85f823501560e4c12b8a291dd60dfa781c47f08fa3e3a6d2cda31b5a0f146d24eb985161a5414982491d713bb621c887c9dd70d240244ee98cca19b43674ee7930e26b419289d29dcb463453c4ee3879e3bca5a9c6c10d9a179a53fcb5314fe2e0c1e28b8c9dc33bfc5aa83d51df118fe31f866e90af027c04e885696d7048409481ae89a313445b58f3c9adb35b46144c2da19630b276dc6af2319131626285009db31b7c3534ce98d861aec3374b1599d23b6458a83d51b8d3b661e783d1163d325e6f48c969daf23ec157888496d73d2c1e98b6a9da706dc3ce4ecf9e060bdc6724eb9907a206275bc32f23492fd618491a484df2fd41374e518882263a6ddc2ef1b75392e45b81ae905b039c01345778aee20b25f7ce4b17de15245f64e4b8a9e155463f4e3b8296060a716c83f0d4938ae17582ef1b1138761758d7e9be70c944d84aa19b12402c75a49759542249a444c97511123a7a5f5cbeb1be6360a13acd7f181a09d47314e19834206b406a4de985d60bbc6f44e15855225a2706c28306920a222bbc2f70aed35ae7cd8d6a87c3156401c83e09ad7459472d4cd199a2320a62bc60705952fe66b58bf918ae09847164bf984c609e45fc4ced85e20bcc6674cdb99da0bac1698cda99db33b416f8eb89bab0b941698e3e9ad72f8c6ea82671ad51f360a9814f004d0fb682387cd1d2a0fb473d42ad8b720ab43aa4e0b833e4372704c391022606ba6a0c393022a06dc44c879d027201f445b4cd39f1a44545d54aaf837a02ac0d7472799a62abc647468387ce1a0c8b8842e8c1b0d0c40b456d834a40142e1842c81e703cc3068ac288f30f4c10e81c6826315b4098806286270c4c3938d4108f23442393c46d08de3462189c7271a8d045e06780cd02260cc485681af014e045c1898849011e0562258c2f7096137466c48eb3043a2d126dcc29520211e16190878504763dba6cec6d31c75365639786ef13fd0ce62ab83389b1b14e431846118042094a19cc2e30c21000e19c800292bb1394267895c9ad3006c0404d5f871e1b8c33f856a9ab3086c10c8ca88323203c3c9880b0f52064268dc63d1abd338e09b8e5099b3415c17b903299a32f4417b8bee996f0bbc0654cb1a07e4352652c099228d321e2088e7a98f7073c0e5832f2145317e1e08744989f0bdc6684c2584ce37ea60dce5d1aea0b8471e4baf836a031a2f0c6dd0bc12e766678cb905c23222030c72122190176030805c972f026c8464b59916e060a598c0930b420942592c1b7212a0602568c2cd05a12abe6dd82e31b192a4605a802694af06d462f47ad86ba06bc14987ac82d719d40b5445f81be117a357c6c90d7e19ba313c37d030d15ae2b58e1486d71abc1b540198032189a1a0c0190681291e00c912c946300648cf4a178032459a0aac01902a9284e00c8aae916f0064882463f803218fa44cc0191ea5213600c90da8de70064379401f8032007a053c019014d212e00c9178909300648bd48478032284a422c01921c9172600c85c89087006488c4841803241520c4c019031120fe00c904c907b006480740278032009a2a2c0190a8920ee2be91869073176c35b8656905f20bc8064837972e2fc2419c295050629ca417c26b04da320a416d1ab1ae520ae01c90d88ef71dec58f48298c32139434747f3834e1b3a240c1b309010aae15588228f1b0d7c3c64779886231ea304c201166117162e287788bef18248ad41518a9e17da039c15100e502be00c828b0d2a02ba3bcc59b204917ee3f9877882bf18040af425984b6)) (q (ReplayFast.packedGroup 6 0x39da81dd03b0816103460a503b9d5a103c608503797ee0d0c1344e3f85be38fa819cd770752397a507cdc1141e2f9a815c6df0cdd409630186329e9735d465d82df1c7916662cc8f4a9c8f095c723501194e642fc543500f8966119a715ce2b19120bb4667500d85ea3622805c221042637920dcc1b907b5387670e8cc49ffb194c2348576973b2e746c24ff9847e0e0a61acc351aed3b8e31488409b533b8c6d44ff19bba0b327f5ccc505ee3a825cecccb05ee3aca2bbc57717393a568a78b309d1b3a347f58e9518293fae20483ef18153a366068e8d07fa3a7a74ac3f11d293f9e78f8c229fc7160c14f89ee9fb30a7c48242af87220aba1a9c353229d12e625c86ce9efb13ec0c3424d849a2fda77fd06920ea0f6218ec1af05260c72324c64921793b0e15a888c9c4f389c47e435980160d648e64e4796622fda710cef51dfe0f147794aa1a286211a14fc5810afa241a055d19500ae464c055829e948f291c17882d919bd291e76182df1a09284e6658d8505be391a0cec19d030120be4178aa08b3f11dc2cf416b86ca05aa0c8c4d9032120a636b882888c7035c231410f821e284a44cc1b7113101b610a806c91a3035c71043e391a20f8a1c2c29307090ab622182ac90771b6441d42b9a31e291a13ec0d704f9080e06b82b88403080c1004aaf8c163df2341c5c30d051a061c98aae86a3182c1a840738d0201ca7d5c4b30a620fac010853308d53b7e0ee8ede819711dc065406d805e01b255cc43f15713e8e36991448e3f0d8c38f4fa186ca43820f0c21103c133de17882f319ed3e6e6bc8e7b04f2301a562c0d71912333413c8bba84132b141044327935e0c9c4ee4e0f9c1e23f27c8ce7d1af20bdc65f4f8b910a0aa44b74d69802635a27c3c9ed09de27627a6ce0d07053ca61418ddd04a93bae2388eeb1f153c9e7938c1521723032793cf271ce6103c74f4f278812100c73d4b5d96ba08546d44ac5958a0ffc2028f109dc7085c793484d9e9a2132562cf291e12102c7924a039dc63bfa46cca0311c613bc46c4aab86f2095251ccaab04ba103c51c4a45815a4322104cf331e1a10047924203808e080c1048a5e94830974520840b081a2912520cac5081e2902718d1db153908061008046972b1b9433748f7920e23dc47c89090eb623aa501c4f109ea280a5bed011003640aa56ecb7d15ba0fd45734b7d881e0fdc5ca452b8a562df2632cf9118ca3e1c1894d55842a37c2295c52b07ea0ff46034b7d8a5643ec60a434189d238c2160c2c10dc22d4c8c183411db61f1400c40cf819e03340d74b118dca0d022bbc0f50aed0f8e5be894884170f8c6ba8b1104163552593c65f15f60bc426846098b822d021f1c3e30c1208541098b2694c70ca44a34201951e08045314f7d868e0b227b7cff703f1254e27189529e830d1c38244b5896a13fa5c7c6db0c2e3c8484d465d8cba24d25b9c6c50d512d561e48b8e96272d545898db704322dca589c21b044a2c4a5aaceff1b4208745aa4f3f88fe11dc7a0484b829e212a798d089128d1f361c787cc9e0707740fb8edf808e423a565c56b15b504261cc810889c7138c565495b89b2256a76bc3cd16351f363e685849d7b043c0c28187007e22da1b3c8d111850d6e1b388c286a30d4407782ce86af0d6c0a78c5706ad209e0aa91609037206c4134e2596c23cc410e8daa9bd337a47554e1b89d6138c45647858f0a45aa6f4cb3f079a3a126c8c4ed1b21374e84084ca9b1f17047d04d8b9b12098471249b5871e06ba3d9c9b50f65353e08780190d4d2f5e23d8f0291c3133c4704b6397ae2d8c1ea83d11e1d2d8e5ab83cf16c532de1f78c60973f29dc337462b8a5e14e43154b1787aa2c5a58fc3c907962c7a5c6cb9f196e3ebc1ea8b8c996f0f241e58bb08b3f00b465b424f8b3e093a527cd4f149d356e00d81f49aa711741284a3581ae28d454e827914bd353e1fe8f3e8f671ecc6c789929a5b39a459983d31cbd325e6bb8e69043a2cca62ccc13180e0f146044c35997a0bdc736437386e62652468c36d06de234213ac0d704e9099606b826484d3035c1348d77180a09e4735449381ae124a5c3cc971bd20bb469c4acd9e0a431a55bc08f156d1ce636d909f22ed0ac60a5838084df023c1294249874e097206bcacd0492095c1518acd04920ac412b826f0492035c0de873916a6039406681230b0a0d248034acd959a035c124826f04ae2d4c39c8b870bce1af409b8123026608b480383430692431c1c28584970f16ec62c899b06921612566c0d70492354a50ac685170d17ee2fd8d4f1ab6374a34ac6e10bcd035e12b8a1501ae1b843b740d7942a2d4c06b824904de095c151822f046a2b341c3838102960cbc34a4acd8492035c12b8a1514e60a8c11782351dbe179c35d826f159a2fd43f74be383ae0afa5f0c60521012c0609a812f03052bd64c7861513d5035e57a8a150372035a57aca1504de095c5398af4834306840d680d095eb179c370838695b701741e0464d8bfe18c4297864c947f3fdc0fa4a15942a092470d82b0942b092450a8a3f16020ac412b822f234a2b341c290c8957b423c88d4761957a0b2a356c69b1a591a5602483858ec2067c1c2450d898611921c2c99b0a6e446a124c2490e710ace2a78a6a855f3c1436742738d860d1c18d426d9b62362c1718c8c84d7) (ReplayFast.packedGroup 6 0xd861b68361118d0dbe1b0836f138530866728efd02c6308214ecd99053934266a88e0686b7260c1ad892699ef035c4934c8d852e266a624c32f1f1121364268439087621c2426c86f087a257a0f8d14303e21b2442642e9989234241748dbb191d0ba617482e7194131266248cf71b620bd46464da1836a21da612cc251b4138be0da8e2e997742ac65d4d0985d60b941768d08a173026c45d45db8db2176a855d0ab199e0b9c73650ab85d20bbc65e4cbb9c9a397417a8cba9f3f03ac16344df89ea137a7b0c3cd1f3d340e6818db505ee3d821b5c36b13b110ae21584290b8e0f02780c2f7161934c6780847d08de34c2854c0570c693fee37d83d91ff5429e3a8877507aa025a660caf119960f346604d5199460bdc6a850a5806600e45f348978f0e225a84fcf011f9e11dc69950939d46332423b8eae9e0334e47ea84711fb52b0e5618eaa908f079c4234ac3967e360c7808e8495472b0c29c8aa2a11f05e40b980548d731ae42174347861a0d1c367508d99f20bdc7a44345868a3702844c38f058d27e64fb857f13f13c7678e8c06a0ab0bdc57d4b49878a2d227c2cf851a1f41541e783d1176532c685488929417343c69a83d315fd137e26f8a0a8bf332c4164410d8c76043424785f90ded420e89491cc93fb2c2418484af895e15da14dc0af053527d611182171639225e4fe843d0872225a32cc6db0cb1235646a89f509be234a46ac4d709e2235283bc51b062512e628e84b8a0b723ec82d88849ac741a400583d898cb40d42388d62806300c401d8aea958f077402381cd0526079c1208c6493af0c2456348df85b638fc6b948d791ae237c4eb4eb79d6e08ba82ec49108d1416e15a89d09f3b079411743ff87fe42ec74d43ff9f3a301c1ff8c0c833f06940cf8180899313246bf8e9d043a2cea82cc0af0e79415e6c18eab043a2cfa595c21d040e2caa82acb8507aa3e527fdc06303ea2d0402d842e952302c45484f859fbe3e141e98ba08207040c19a4f1f8dd23c7a7a9c5f71ff62b2c25b876c9ac304bc88549a780e60b1a4ccc17b02ea06ba43cc999087a21e24d1c2f105e63462433c435086e219a4cec43d1129063633e818c916713c427788b289a7268c269899c89cb133c27289a686a306dc1a848df89ae13c446f48e39ea627b2409c8e309b2237a0fbc81303ed28fe33f911686a3061c83b84bc83ef07dc51f83511dbd2c8e5918df9042235825efc09b018900de01b8be681df03bc16547819b6a323c0b18bde8b9317243c0500d87ee103c7e44f7383e23dca470c8e111cd3dce0898899211537c66c98506959b14bc29b8539097a2b325d4cba91706104456c4deb843208946f8420b90ca082a587cb0f1bd63dcc1e68f94942f28d447344cb942e132a7ffc7591c210c964c489af064a2772193c32711f93fee0d281ad159530be7768ece985b22a404d885e841708cc7fd87b31ffe08cc225820b1bea2d8c616848d10be104c6174fff9ff608cc5f28233041623ea7fdd183100d22e6437809b117132960da8ca49fcf06dc84a818294b31b6c52c8fe38db6195a7ecc08b16d5245648a88ea8c4716cc3114339867239727c7c1bf1f1137ce6f9898e9f17035c49e4f059e0a201a7a8c433086e21ba42bc0e70e0917ae50a8b3121a912ae32a854b0b3d127653f826b0822103c2f5448d8956123424e400f90ae003a7a1c40118ce11d45e44f319e62318a799c51b190d3cc628d8c229ca3394443b4f1f882e06ba2dec6990dd916ee12c85bb0b7a3d425bfc40f16fd3c7660983d315a511e659d8d7f1d3a11e47394c2f81762d5c1fb8b5a89573c3c2558b56985702341f54c23984630ac206840f1e6530ae617840b18553bb604e809f10a93bae33f837e9d9f22d475dc09b10d530ce7ff8c331e8e10447a14c239e223c342088c229c533e2c47d46058c0a1192123c2470a892c6e109821f1635377e2e082b89b8700441e04a6394c623ea11ec23d1d7d36de79888e6967b025459e432d865a0eec0ec4d719dbe3dba612c3a91de52fc6889842e94c7274c194898691c3298c49345e39ff6178c4708e6c87cf0f9c28148519afe2cec10c8e54818303048538e548c4b027c04e8850853b172c14e461f97e230946b842cf81d60b3a0acc34d02b1149631285250c3d36b615d81d698933b3c6d048e185da35da3f6c0eb0599178e7fd8e4c8b9310f477643f38bc61394470416982d20fcc16f82f71c5107ce32285c903e51de64e9857f13a11a1e34383c086cb26f41b289ec880f1fb43bc84071f1e1024624478d9e3a370a1b5c9b113ca27841b589bc868b3e141708ecc83e707cc420430b86160d140d747278f1a1c9a507ca471b6d163e2c78a0e8d0f1a1c2b54d9980161e5a0cec1a30339364e0be8177035d34362bb88f4950f112c5438a731b3132b68068c8898cb009c075c0eb19590c4e632831308fa3baa613c6cb0d8219ba489c27105d62f1a1f9c9131ae10e8678f83a11fce0fcc6134cf39fc63f625e8ccf31b5a0b7c75d4bc7978e2f441fe840f1a1907ce0f98574832b06541414c95992a377c1718d92a09b035c10b83a8969b32fc2368cc68f9f1f3c29e8b4c936b40e430180ef81de03ac4da82c8a08f38ac6ba8cbb05ee397247ac99311ea23b42bf899891eb160c47a503b8b320faa71fc2f11c7d321e81d8c07190e))))) (q (q (q (ReplayFast.packedGroup 6 0xfdc791484f8d7e2dca425d0150189212600d80130103008c040481b94e6416415147cd8c263c846ab4761805e470a0e6c1cd107a1d823bbc107020a073401388b71fb11d861298251015e20623aac015003a0202380cd631ab60faa340cbd915a60874609466f95c631e41e68c528c9339f45a283d31d650d6e5bb8f4907a63d92188c6cf06223eea0dcc1b906b512b635b84ac8b731b7c2718a3f1db1150e69a8fdf05ee379229ad08d1b650d8629785330ec10d6e4a7843912990aae15583d516a90aae7d883cb176508065d08fdf079a3e920decd31213d06e6219843512bd043e1e68c5081ab16e42be87550eee0f5a068c19d200e06748a940cda0aa2c3a056ce83079a3a92053cc431ed20ff47b8407f86c228ac1ad407b99b632fa03bc5510a923aca011c023025a2912011c023034e029c8858023148a04dc03f80770402285a03bc0a706fa008c0d39013148a01ec8319185235a1294251919b014e008c0d390130d9a06b41c98077037101ee52280a706fa04dc03f8023071e1b041c886cb040219bc47b407787d213fa011c1bd004602b406a4023948a01dc05381bd019a008c08e816702e63af2011ca45222a291405380cd01a201fc03d8a29039a2fdc011407b948a01dc0de80a700f6043c053837d148a033403f844b024616146c988490a6a150c15586331a4e206a0dcc1b9218115ae3408cf311f5138e35f86c50d4d0c5e18b8649218d09260d29065228108462718952812f025c3a8821d04222bbc59141318ad60f02067cd9b130d02ae56e8b7a814f029c70c80ab0246029c0de884f0e0102ae06980a781a240a45229115014e09741008e3111f5029e0678a45019a048c25180ab04b2029c6d440ab819e12945228123222a033403d8077015640b43e680a70a02218a067c449148a033406781130722034481481bd094e25fc0eb81cb014e277c0ac8130819f092452280cd0246112c81480d11096033c47d4249889240a45228123019a0924425c39304b241a489480a700163fea124ca45222a033406890290156112c193902d0492048c033844b2052029c28088d7074e33cc66940cf97ca3cac0674327822e0c9c7138e58904710bc04889c50fe50c8e4c48323135d208633f8ed8877719b4332842f1dd202446dd40d1837a04dc068425b8afa196a011c1cb004507061dd838c822f045c485402380462082055c0ad01562ee208bcbfd13f1033e3408e5881572914066812d024604dc03f807b00ee06f40e084a3094a033c12d81cb232a1f3405380ab022e212c49f91151045212e225901084b7008c47340cf948a07040918a35019e096c0e5884b0156045c1bf826484b7291403d8123146a033c71281c1026e008c12d812301ae129425180cd025a01fc0de80a711fa208e28088d712cd07060e08a45026e01fc4118db7232a2a1a6dbca45089601fc4118a51094e048c09b8a87019e033403f81cb1096029c055850111ae277c08d8eaa950f112c528897f150e36dc72c4823948a048c51a80cf01ae129c0668137037a208c0e5884b014e02ac28088d703ae30446c1815904c2387a411ca4500f6048c51a80cf1c4a035c066813700fe008c47d88230a02235c73b8e31874e23f2411c07f1046029a4efc9df03ad38963a98bf704d214c455b49679a4e057c81a49339bc6259c4994e158d3a1a5c3f94e0799b23bc46fd82df1a9937ae32686ce990b3c343688cf093f707740238f89212a446a4fbc6a51dd61aaa26cc4d91c49271626083ea92ff321470284a692970c8c49a4239929625fc4e289f7047227ea6c6c52f1b1936ee260903a898719f4261434d811e0d347b687ec9b532aec6b145538aa641426cdcf371191336e66583d315e10d9e1f1836686db24f41b688c886cf0d9c4934cd19cf23296609840f1d611d2e66d874a97f338c412e4a4f97ee239a523c48d0cbe0bb45874a0f948e366c5074a33a01a0ff47bc4a2b92720d8c45a49f5949e28aa206c40d189631fc2058c78881b27d47c9840d1fdd27d6208840f1f190d861b0835a82b30e4470480eb02b1036646880d9079a2fe2118c2bf0461098e130826319a116564fa8ca4800716540014159811e0562340c1ff0d011de66ee8a331e51034605680d08d0333cc3bc40ab80fe464c84880ab0d0214dc137484b82a6212a6d0c149200a3cb481d49ab935621da6cccf491d820b8c67c4ae788022b9a5bdcb8316f60ff456c4d5581ae251a6a8c2d91971353e0f2912886e72bc47808b4486cf0dcc1b3496194e629e41c986ce926f24dc4b0434186823e1a62bccbd1c7e35da5aed08918ad138e27184ef12c5239606b893e841b24ac10688e4963711c4785485190a22c6c5ae4d459a8a402c6d44d459d3a35fc10d8e548187030c3384ce5855225ea652cd5517552c766bf8e6305e2331226fcda1131d0e6e26f839a9357385447544e596e202ec61d44d99bd62eac10d8b1c80e31c0c03844d389a613944d584d913492f3606b8f9a84bf035c652400384be000a26fc4eb09bd294e35d8bcc86df0dbc5294385834a0e12588c53b162132362cd8c8c905b073c416464d8d7a193208bc1171c091eb61c787ac95830d2c5604ce399c6388a001c2d900052f363628f4090271b7c6a743f38dbe35121cdc39b07e6204a269c4d3133d270e04c80c4918f2f3463e847718e1) (q (ReplayFast.packedGroup 6 0x4c00a8c7308d6420428b84a9090e12443968c5507b21bac3c1804d07ca0edc0448bfb04aa0944560828880e300e41f0908700e21cd23d0c06d07fa0fe463c445781ba17d422b462380da0ff45f6406d98c228cc88a8c61146642d45c98c61146634ac6ed83ab075a365c8cc8533002a3efc7e5908105ee12447cc804d00da3a4a2a8c2f70aa217cc23b90fd0f421e6439b87eb0c46145a522ca45081232da522ca4518d51936364864c896b008c29f41ad835a12d242ec6e310b906a636481a8852b0a545be43e981620fa24f3c6c714a526fe1d283ec932f008c71741f3872207ca4b9c40f1e850d5e1c78356863b0e4c18e464d8d961932471c9e711c5237e1af88de8a7714ec56648c78046076a42ec67d21890b0e0c9867083b70b0c8378e2903b627144e741db8586274c4428f8b0a1e06d421d885d119202e44ea81db135a03844c3485d930e221404d843b058641bc7148de70d2a27546d380f713910b0e432906e83b71a244cb885d06be076c161909690bb3e2c42e8675136e0ddc16181da90bb273c44281b509d244d2161d00105860b147f88f8a83b741bc0ed8e2890771b842ee47f59bfe09423d7c28906cd077e0ef82bd1bf9189625f83ea8557189445a809b10b908565728681042a2fb2100c2ab04011dee3bd87af163e2c5a3d7ced71b9d1e9646387a50fb211c463b47a588de11f45e5476396521d8c65084711bdd1d8e237847d1931171e7268e69043635da1e7cb03079e2be2213c9d30db6273a1dfc9cf088a274213fc2f71f29083e1448aab0505071629783b1021b0fb42e3827f0f2e295407285c7084e0efc13f8797021a1294837897320fe41ec2b78573076607144408a3d041e434430b87af0f4a1d8c3fa8b2d10760e8c6588d5f137d04362e38427077e09fc3cb8a890ae615bc0e283b320de25cc83c907b110228f47bd90d1021a1e942be87bb22ee223a544c5c7084e15cc199822c94ab039429f47d994aa34e46a687d90802346252ac7d91a32353452a840b1a8e2a1e28d8a6f804611323ecc7d9222a2c1a3eccccf17a6352c6a687d91a4a10241fe8a871a7129565378b071a9a333c5e98d4b01ca1f6452a8d2494df44545378d188a5b00f42a780d7042e14b487b906a950f104c6974a8180ae0202537cd4d081e2f4a52ac41307fa34ba4d3c54f07a6012a2fcd03f0bf243544d3410f95be043c6354a4587fa3eda4e2c6e703b5266e1168edf21cd25fe7598c171d1636245a28d8b1245258e0c3897e92bb13e4253495b830e22d24a9c8cf215e21520f0c047071e0e441c9888120fe07841468a8b15022a242ea82bd137d07861c883931102011c3ef82bd14362a9c55285490baa07823efc38f072625b2342d1cb04a91a0e06b8beb182209e4756463f92ba256c4b14607932a0df446145eb8a8a07b4782455784de060214bc29705050da61b789950d1229541b48982896b022c4e240cb82960e3c12c80cb020a041c5488b6a8197032c1aec4a502a7008c432844c8197128c25281b703320d7421480cb1eea13fc2f580ef9576453a065c023094a128c0cc83370c9e03bc8a781530d7e19b43728667085a382c44b8a79222a032a0a9c4a5085206dc0cc80ef096a13fc34284a306ba4354341914f02960e3c30385571c0a0cc40898f89227e054c783460784b214cc30186070c7e108c0244557833203bc8a78023059600541d689531e4d12d60a5837b030103be21484a3094a052c1c781b701de13fc36f867f159503be251814b036e0e3c56d8539057e3814252819906ba1a148bf80ee885306dc71d435d82960e3c2348f7506ba044423390810d0a28543ef853915b63a521aec469071e12d427f84b306ba1e5c2148adb00ba14dc4cd842a8853109c6468428833306dc1ed40cb998a39547508e730aae11fc177803b0332032c72184691d312906351902a8c3b03d430e47b9a2121ee22d3c5f30b4d28f683d90df20fd268e10c893a9263156401782ed04320762494c0232079248e2a7821d0ac60f346ca47618a9e08741e6804d0ec1207e322902a903b3bc40038c1e900312cc0054005a03e0012313c0910b0914863708a5a89fb1af40814449986a33b465641898d9e1bb488781888647225c878423d9306430c4c640258d7a0092102c32311f906ee4d185348097012c102876081ab207406a41a78aaa08f2088c259002a00745ac40d5903e200421885210dc613f42248187030606ec31381a5034e05240a68111074a466435990610d4a1c4c81d9121085e0ecc51e906914f228fc5fb8993125224c406a8922947f29e42bb4a3d893e28ae1d583ad0a5e370a088c81f09fa200431384490fce04448348a79190d28a624a8aca93f32adc0c1481fa16a207a088c6e300164124088837b20e9207e40085210dc613f44fc86a90cf6207a4fcc4fd148205cc4fc8801082e2daa074d1a101d219e435248ed846a23b250bcce90d4927e685a8a8493bf041454849c5a242323436749af8cd645320d4c1a917e125fe13281651169259e27a84eb12c5121681f917d2279072e0118484823f047c0ce415380fa015c0ee804703960b0c0138a9102a616124a9ca731dc9247e0ee804703963b8a48dc62f0d3237aa48cc9190dba247a48cc9190db2246a308cbf7206e1844163494f858e0b240108f6c8f571eac5378a3c9217) (ReplayFast.packedGroup 6 0x1b3c2de87cf0cfe3bfc0118a79049e07bc0fa8235025a258a0f7c1ef00ae1e140e0c26511cd00a619581c10c76381401483310c8a40ac31490ad0c06096425182bf03e61b7c17e80190b86247a17ecedf0f9e19fc127851512c50706014833100ef1b7c2dd85e6805301dc85680290a2a180c1958369102e0cc40e086e5230a46b4518876f0cb1070603b90ad00520cac1b4851507260cc417f864f0c7639347348d770b8e0bf40e04077865600a41b484a31c0a0cc43228b9500ee18ec7268e691cda2ccc15f8e61079a01348c08d768053032c1b384d1005201de702832b215a0cc432282ff0c9e2e5431d84a3025a11a415f82e90b8e169a014c4d10656032c1b38e05215a0cc4322864f172a18ec2518e6b1c9a39a47368b3308d20afc03b82251cca39842cf8803072600a42e844d1a15a0b1431980cb06ce157435c84d1008e0cac856833109461bb409684690eb218ec32c44d18aba032c1b3833106562c4c702823509460afc26888fa8d7315742a3832b01960d9c70290ad0662193c53984a308d20afc35c8b131cd2397c6bb8e61166600f440146b9825a19661c98e4d1aee0bac32c432b8d7242b4301832b0cce044c1988259019609cc1c386f3227d0cae1c0837f059a12f4351832a8d730cc440f868b870e032c1c0432b836e04420e0c32b0072070232cce650726397c2e380fd1aed169e7268e6d1cd23984732832b0a961d9c3b487d70fe2187c2d38b33025a0e4a31dc02314b629d453c46219e663c9a16ec2db103a0bd466a8af307a6337a16dc2db05ba1f62256c4a509fd074e0e9857d087e12b22f8c0471dd1164602381b71c950ae642382b88a9b1d54166416584d205944ad4525808e166c2de44cf925624bc27384cf116a1bf449644cba18e0c92044c08900da3ac2044cca51cf2022475583b71b2e3a92044cd85194a39e4758841101110f268e686b88773008c4d543af834a105c2654395804641fa1a8c3510ba10e4e6828d07072633fc2048bc08727341c1c98d07072a33f41fe8bc0872b0e5457b8c8f1a0e104c67d892304f22f021cac391222a33e21c9c5d519790e46683840f17810e3e011886c801f008c007436d86da261a1c6c0470fe90d561aa80d3071a2cec6bf821d1112239a1c6c3c907aa2cdc58688670b022c2415f8b4304f22944438849f0882257a1aacc0d07aa2b4a182c1371cdd0c0644f85ad11390a3611f8355034a1ee212ece9d1caa3a842d18cc4840f15542a78eb0835707fc0288b08834316fc226418f8922104c28d84c519d240ac1dc410982a21ccc3e882eb0caa11f4345852480e30ebc2998a7c80df0bdc0384047804601bc36686c107260684084804703ba0c12084c02300de1b34360839303421b1c36083910726266a037c04714be01bc1038a9a80df042454f806f14ee06ac327818f151e042454f8a67008e0774365828c8357011c0c78a8f02122a7c03781dd14ee19ac11789068213297c0d58a4d007201bc023855905ee2a6c2b48207071a1ccc3e8825d152e1d0c54685f50602188423e8a99153a28d408483b715290c0612e8a970e86011c0c78a8f03ba1b2c3278137051b08bc081425d808e297c54d82070356293417b8039071a1cd438d872d0f3217cc23b859108be408c34484a909c2056c2828a98835742d4037418f95360e3c1c8818f151a292c0c78a8d149229343a18a97153e152c32a82ef0b4e1fc439b815114bd063e03781ab21660c8454f8c270caa063a0d5c32100de1b043658a4d03562e7c12e85a3153d097653b806f97f209741c9838f0f5601ba0f0c63b0cb106862f3853e80df008c0378b5307260e44440804714721fac1808c2714ce23c2037ca2304ba0e4c09b806f14320f4c463406f826e1b343608a230bce011c146856904ba15341ca838f07220e4c0d0907f0fbe220415e806f1422289c50d85f1101101be36686c11446179c12e804700de0f4c05d8a2f03c1258603c807d004d23c651b8007154d1fee01189608f5747343d547eb804628f2262c51b0832131425386670bce072a262c51b0826124420c84950fd6131420d91990046113476986c7234e0ee435187fb1ac2082a3fdc12d22151fae70a83748f9f1a5c34e8ede8f4312443c4473b85ae23c230fc655044a1cea01dc4910075028605d80a08c3b3134209839c8077403c010915e806700cc016803b15b10f3e79f909884fb25f448482a91125099e5058b2f14160f541e742638e9209f2068c19f01a105a60b482630c3e20dc1338cd885fb39342f18d771baa0bac28a8cbc85f30bf430e82f88c47008c4c984a50b9115ee6448ccb03fe08741038af1194615460208a8087630ec4297919c8a5320fc3544517803a005404043f5842a1024208806d1b2e0fd42098fd7076e3f421facfa9076e3e9a10acbed00da0224635840518f2085463983b79f561d4c00980150f9d085610a91991901085685a8bcf00720224635840518f2155403682f70aa211dc254800b11a2145c39a87330e361f44811857b1e29000e2aa800281130edc036841318aa4454572804d2332365c1d683ab190231cc00a85331f560bdc8408c79090e022410a83e081131cb439986eb0fa20ef429487fa80db1d1c03683f507fa312c52287a10c46164c04483b7a16a2f3a044c51b075644548cc83ad1b2e14c42998ae51902))) (q (q (ReplayFast.packedGroup 6 0x34605c802305460344132846f8892249a068c1b701a1119606a844c885731945a69034883b1aec37087ee87df008c43743ed98d61754636435185d6037c2389086864f106c024430d80460682167c01f1029028628a86030ba20d441bd80cb0c5d00ae06b802b01410ac625d8584853b09e42b1426f92060aa44bb4239882e1612046c08d0c4d06a633a89ba82d3454c36340d99b46103c6d7405d803e008c02e8111216a0eac8cc85310a6608e435080d90862407444b40d9875614c41d6801300ba044485a8d972332445429983eb002a11ac11c837b04a60b34350869b02ee007c0db802304de068432c81a902721e7406c913302d224f206cc92701b2261a137cfd31f6a0ff463342618342179c2264239836e067c0c08e1704de099411c424997222e9c1fe8ae0847306dc363820d8e4e249a0f7c2c709160b22088c111003e06dc85a83ad0756365c8cc813b002614c4299814b07d609bc2358261128217ba088c1b7020a0442086c01b0eed017600f84ff036e42d41d683ab1b2e466409d8111002614c4299814b08d60fac13782610c7e17ba00fc1b701aa128400f805d021a10c428d851f041a07bc2238249222a46641d683ab02761e6c0c380130a6206940a5835f07d60f6421787f50b6e0a7453982cf0472036426e429d836e0174086851b049204ec0d2814b003e1e6c10683ad00260eac29883eb0fea0a0a124c29d049204342238023036e128428f820d03de146c00f84a501aa060c1ed81a50c5e41dc15884150e260c341978509190d0c3606a84a50c5e044c0868447003e3e3c2c881170ea22622158ca3b02190a7608681b70942147c106851b003e12940c187431509092606a801f021a146c0c381b70562060a0f7c59f083a1812086c01f03de043488a8e3701aa1294317813700ba007c2508249053a15b42c28c63189a30ac39486551bc6168c29e83a7141a282423284511a210a7608691151509092608691151c6e04dc072805d003e129406a862f18c631342d1872908de10d4743420d803e07ba086c01f021a07be27c8b04821b017425081d50219076e20483ef18b907563a28199034712241d6410d821a01740118d6303b5043608691991e4d0436250810d08ce119400a80210a7a0eb41f583ec821b039402e801f094a035408681998e8a365c3cf410d8e523aa475a8d970ca62ad202ec42b0a3612840db81a30c7614bc1d5805d0842043202ec1b70942068c31d852f075610ac28e80d509f2017434384a50c56146c15f829d0e6e007c01180490b0a38240cc820b14f2194c1198326834710ac28d84a1057e13e40db80d50a3a0a7439b801f094a068c0a5817704921a1c0088059075a04e42e786e90e86107c2cc81d5065e0c342f2828903de08322e7c42b0a3a128406a84f902961a1c00883ad150910ae00f81b7030610ac28f84a101aa052c0a6868700220eb4032442b894206dc203813b075a0eac0d28149029a004429883eb0855007e85a85cf02ea007c203817500cb104c3f3401f8b9e05d485a87e7024242d42e78175029a008c25284a1025a04bc203851f020e096445b81a500ca1d0c7b9801f088e14fc31045cf820e041412c8a910c5100e601c85ce8fe3096405782410fe113764a8895909ba25523fac3d90791164612c807d00f216423f8c83d035d1fb601185088b17170c2ff446f9342162c50243118c2a3ce20f6c1ed03d620fc18842cfa1260b3c663846f0fb11e96539873d14f109b613687a50fb21f3e16f881c8f4b0b84627433d82820cf2130c7630f4a098413c87ce8fd722d40d8886a8fbf165c01791b08faf1ee489047cf996a38d42388e32859f424c238847d1d5107168cd8537038a1ba42108584808f011c16747c5808e423a313c0470c4d1ee60238dfe8f57011c48d4189808e06223cec0471451034602380d08b73011c2dc4131808e04c2185c04706150c4602383108eef011c3bb43bb808e0eea3b6c0471bd50d36023834c8ed3011c7cf4347808e0d1a3b3c0471edd1d0e0238da08e6f011c7a944b9808e12e2382c0471be11bce02389988ddb011c78f46cf808e215a2dec0470b79181602386048d9b011c6b84687808e1a1a365c04717c11b1e02387ec8d83011c81d40eb808e03aa35cc0471b25166602385988d5b011c5654659808e1ab231dc04715b518a60238b6a8b0b011c2c24623808e2af22ffc0471ecd171e0238f168b87011c7fb405d808e01722ddc047222d012602380488b4f011c8034085808e02120b3c04702cd167e023876c8af7011c3824575808e17fa268c0472235038e02380e2895f011c3ce411d808e04720afc04702bd0fce023884280ab011c02a4355808e1f12195c0470d9d06be02381ae841b1c9c106416d89da06cc450904f02d90bf616982eb19be33541e28cd6849f0b4c1758cde83ef0b4c1758cd483df23440b488f483a30bb43ec41c18dbe00a432781c120560fcc19984a50946008c097813503de1f840e884310c4612bc1a981f683a3008c52d87e11ba2093c4e489871ffa12bc2bd80f308ee24f40e88d80849f008c1278581111e01ac2268b3a849f113474e41ef921a296c47d844d06aa3a720e0c66b008e18a436f8259094607bc0f986cf108216f433f85751576093c3f0822d038107ce12c86f283df0964379804700521b7c25182bf123e) (ReplayFast.packedGroup 6 0xa8e34f8574844346643ec421f881e2efa106c023041a296c10f86e50edd087e52d82a301ae087c1fd8942843f035c4a488e501ae251c43581b51aae1efc3c788e7091210c424d8221043e34dc7c5449b81ae21ac0da88e70f9a160c7c5448981ca296a21fc43f1a5111be0d2882288cb1c047fd442b9d6a195475843f38d2e1a74195437b836a074a137c26f11190d8e2a5821d00dd0d3e85e85390a990d3672a8b3b198a39cc4d18e98868f20cc02f43159f8e1782165c84b1b7d0a6e5818af9209a2baa098c6c30c8604c212ec053085d077e1c18ddd070d074615e881c839f12ec0244189805e271a0c2c2eb03a105fe672890682f723ac454836311f1047e6898d1708222f0a068c02301a103a636087e681a303a41bc86a3069e034408f85b10fcd047e07480d106f21a8c431411d8c52161402240e981d2000c1bf80d10d461a7c08e817f068d047607480d10d4605fc06886a303021a5418a822d14b6321a088c4170fcd03a630182cb00421a8c24280d1039e101c351869f0d321f9c1f584150a620622068c60301a203a416640d181a203a600a901881a30de430182cb0052180c050c55d0c6100e60b18cc4804b3b7c0fc4003800606dc05c802502f6028440c81af028e00e423080d1030217145fb893f004a000c0bd81b7014206bc0a3881908c202e401c80d1030229cc351814d15fa044421540d18172009413481871c2a29cc08e4039804a000c0bd81b70142206408f80b900461af436485fd0bce296c363803904d2047201cc0250d46000c0db80b900722fdc4fc8525221d00e601286a3036e17f4001817b01422064363811f004602e435e86c90bce296c0d78147029a2bf406a815b023200e42678f4b1426198c52840399992360c7518e45040e0b7c01c40a1834a067c35181828007096408281070242000c54886f2800702e408f8121020e04140db8025004603540508f7504ba03444279003030a05340a491a10006455c3e58537123e443a001c26901d2000c26790091cd6104460240d19eea047c05c80250d3e1a640c0817301a229cc2e2829b063e2fdc4738927124a24e40ef893484bb041c01280a11eea02e408f8121020a06dc35e86c321fe05cc0d780af0d9a169c3f08a4e8073037c01c40039b063a8c7568e1f1cce000c72241cd9c92361c16f8ccc83031a7c34c832a82f70674351879a823f047c0db80b9004a059c12681870666443c0bd89f917ed05fe5398c8682f7047c0b3824d026e00940bd9199008905ee0b3811f0172061c0db8025049a0ccc88789f90306051c34c869f065e0c84011825902f641643d587f3031212542ae869514f2338c49e417b823e059c05c81b7004a2c140c1814715fa29cc80c842b127d059e0978298825706dc3dc81cc823f06dc12c817b020a05d408f823502ce02c41f9411f82f605d40838025020a1a8c34e8697036e0cbc08f812b035e02bc311822e82f7009435180b904d206dc011910b033a067c70b8fc50b222c94624866b2072443c2ab811d14e61e948c18e14823b249c059cc5711be3544644402581720474012817b02fe02cc12c8235007e277c0b34025804a008c0c0883b14f205fc8234025823a00940be81770046060441d8a7902fe02cc06a825d1482207c32084d1045909762e4825c810b105c04240258046060441d8a7902fe035465d80250b9240ac12ec44d04b9047608e817f049a02ca168ce9f1d361044606411d8d560d343e2817304b20b4408e434d816605fc11a42d18162211214cc12d04690606059817f03021aac1268173020a041c0578628849b06dc0c1879b034a164484a41ad8dbe285a0c0c1810f2e1bfc83441818302008c7ff90728303172c32c869b0d4213ec83491291ac636a424d84f882ff05fc1be837b035a060489241ad907605fc1bd837d025e02cc011832f035a41cc0db879b0306169c8108bf7147e249a0d6c023107605fc1be8a7906f603540d6817f06fa04bc4448d7f1fd6249a0d6c24d10990606011883b08c905fe7ff8023025e0a241348f7d02fe11bc67b8bd514f22f1430b805d0c3a358a0bfc33301650466470892700520462074ca5b20da0a8a068c2990d9902ce068812f01a202e401180b304d2138c01280e9065619e433f84bd05a2249a074c5210bc6249a059c0d10172008c0bf80b301d21b7c29088e11cb605e672b8411180503a605980d102fe1acc830837b01721b3c0748927218e04664a588e681d3008c05c80d106f605fc83080b30d661b3c35281190cfa0354082810701d2206c72b8c1b099d04660b98118816703440bf906102e605e41bd80b904b22fdc6b580b30dbe04660d6862881671ecc0898e09023202cc44c40d181a212240c080d701721b7c35086e117ee1d1c0db8183034a0d3468644898a121224068837b017206dc08987d70b4e13e4894450997ee060227cc2930d721a9226ec5770612411a244c4890d8a060406880b90d6605f40bb858b0fc223ac06b857717ee166c308448981a2122434d867b0302034405c8bf7036e27e2244c0d106f6060406b85bb0d4a0cac0be8177091215c4245c5c303f512263f0857711d5060605c81810046083652d85210edd06060c0857701a20dec05c88170dfa083405c893e841b017432941818172249a068c1b709c603440cf873d017206041a682690419)) (q (ReplayFast.packedGroup 6 0x1484141803f00860044097820b0c1207ec0fa869504762c4411f88f68303004401f85410086149482d91290b9607ec2a385710301151e37d8a468a8308d429f4525807e08d2290c12f007e147611a820c84e71b0c13986cf063500de1af87ae806b00dc01e8035188d00de01b8dc08a1b1804286450988623b8488a8a028a0b251427cc44b10d5138e0118bc489c3008c10684e106662f12270ccf709c6138423844e38046137406b886b036a2514222820d065e038449a44e18046083419780d708f2137419080030fd61dfc42685190f7e1fe449a89450afa1bda26ec0d7128504c636f82bf0262247c89844798db22512238c0d71291117e36986510d1d0ffe30a825a86c724cc4ab434d89ba3422168c063168210b212ec5a10dd905967af8db504f230ea0b0cf631eba104461e415185120592080c3930f020bac61040f584ae3a5413240598512083201cc05904b900be017850901ea08d401c82d102020edc7464101998a0b4428481511d422a4c58e8161020105467398d7f05ee11fc23c40f581ea00bc662815102c23a8423f80011ce5058601c87a1002a40641ff4151805e03d42848b3b1d3a3a041e6804d198a35fc2a785611caa040458e8feb198a14945498b8880e30f343ef402f9d3a00e42848b3b1afe1324017812f1caa138c739804300e23a041e6816105da195466e41018a122cec74e8d7f0b2e1cd4381802f0992287474040f581ea331427c80431d3a35fc0808e5502a2058680c8ea082a3153c01c8509167624c432a87330e5e1f44377873b0c3e0d8c721410182c203d62848b3b005a03d401c81010e3235fc0a88ea11fd603fc06e8e431d3a0d341b1d05d1d010d361e6836282a305442ae84f882a3040438c8509167600b429080ff01ba390c4d7885111dd04063be87330a122cec6bf81011d4205442ae85210b2e3a720a8c509167639cc3ea8e9c820335fc399834c80733a642848b3b00723a842f98d7f005e15640a88cc51fd6037c23b84710e5a1cd439987990e361f4422f81011e2a12a40ad84e10d12141474d447182a233146bf80391d420d3628484c907c1054609780391d3a3a846bf85590a122cec72a84e3126239cc39786ef0c3e11c201cc5410a122cec6bf802f0072214472a80f5069a3a740a887350e062874238c0011d0100e628e8e990a1204bc662847501be11c47398e9b0aba2a4c4d78e9d1cc600e446f8d7f09920aca28ec51d0a83331485984f88a3b147427c85258aba148607a8d7f1c3a0b7c72a89af1c85147674c80df0a122cec01680ff0e321ccc74e85971afd142688a84f99ce6138e1d28f2687ff39cc4df803b07fd05860978cc48073303407a803902c23a6c5498e6289a3044c51644cf8136027445a44bb932e150446644b78c5e378c3ec44ab990a1b4458d4031807a00c201cc0391819127e3748584853b0bdc0c2829c892f102410a4301a22a00048cc83ad03320eac10080150a662e34840846b01ca1e1c24f885d092e0c043098437086a228a180c4370601125e21b843511490fc6705842e8797000c27f430b86161b1a101cb9b1ec23f5a0edcd331e4a3f3c5cd8fd709563f6a0d3cecb123a13bc48840bd879a0f2c69a4001a16a076c0d3919904920eb488a801100260eac6cb852f18ea3fb46f68d3f1fd22e9c24b83c10f16087424a87350e061c241f882030b7e0004209841b09c63f047ac808702c200ac75340019fd23f4c05e83d500010fc663a851b1fa60fc47e0841f0971080e8cc81a703b6092488a83ad0026365c1d58531216a34fc7f68fe9174e37b43c587310e9e087463a8ea7017612dc25d828b040617645378fd289770944107902f0a0d12de63a8ba71d4e02ec06b8fed1bda0bdc141849a85e70bc417987d8849342d40ed81a7233209246cb8fed1fd212dc88a8ba6896f37b410e8ded18ea34fc210c47d02c60bdc002c00507c109260ed81a71b2e3f920edc4911455069e88a81db23320eac1d68d97216a3fd42978011078212442678421097609a41248c3918ce31cc5708c0f0d1a104c10e85d5034e164c62e4249a16a09a46cb84bb099e12dc14483fd0492104c5cc8fd101a603945108e9884930a241348e8f049202ec24dc02310d110860ed8d97075614bc1d680110782124424a8497002613e463383fd1f6a108420f849b0972134227cc1db1b2e0eac29783ad00220f042488495092e106c20c849b09c7146c268c6590e09133e7ea8c7708260ff47e144bb97d2378420983fd1bb112de17b82f31a01126e24d83f9082231742098c66893731c47e783fd08263ef21fac0231c72225a0edd19907560eb46cb90b5222a3fd429785470022004c24b83c1092a124425b849b07ea076c204840518e1126e2048be883b712ec24d85d3081231dc5e5878b0e621cbc3ed86ef0b0e149c0ed80d7181d076e0d385b503b61a2461c841f084212e438244bb881231ca1fac3f5043a085c59e43f587660fd225bcd97222a0eb400883ab0a5e0f0424883b307ea0f5424dc40915c1122675b823483ab07543a28199075a0eac7d584b7002a14cc6e9429d853a44545b3438b83fe15443f0429d9e763ce46d883ad075630c46cb80150a660a7479790810e5a121c24886eb07163c6a10fccf5177e122410f8ce707fa33ac1db8d9719dd087e10f8cf489132efc678841119e9) (ReplayFast.packedGroup 6 0x2bc0db81132332244c141831d2399051600f80cb131e01444ec80af036e09643ec8145030a0b5440e881703523e2488a878c8353205c3b482c903de14e429983af1899064628584a313c1051605787d9003e032c4de898f00a227640a289b1057a207481f81ef216d051606580af036e044c7c48ab3222a205c7bb40f18182007c4ec898f0c321a2402880b906be008c44680af036e27ac31787d901e2040c4a18377137a1d6c4d88f89222a05147bb8c311e2612cc4854145815e1f6400f898f13b2061416a881d102e1e32081c619013a16cc6188b79030a098c40640f1803e27ac05c80c1099a263c02889d906be2794339907110161fe407889bd0206278431c81908207007c05c837712861a2431789eb13b2263c30c8051074626c40eb8343092503c63399071100a1dac3ad850b208626c46d689e08183007c4ec898f0c321a2402880af036e060c582824d029627944718903137a142c4f084a313d618bc1948f3480a3007c4ec80b906be02bc0db898f000627b430c805103062c140a589e511c606a44de80c10fb203c419889eb1b3a203c40287930ed60514821844f05be1d8a078c1d1131d03064f683210c5e0cc406089b080a3007c00180b9036e05dc028862f230a0cc4199890309161f82060c0f113c9014600f89d9131e000c4f686190172008c446805106660cbc4f589b10eb626f41bb894301ae0daa028c01f131e276400189ed0c3202e40bb84cd06420d7c0db890306820d94198811313d60be40818051137a19d46ce880b0ff2196c2c189ce80a3170c1bb8a150f720304028410393d6263c30c832106be040c31b839f08be16cc33a894306ee26f217cc01f13b2263c00189ed0c3202e4011888d05f20ddc4a1820d06d7027460b42f986820d9418482bb0006007c19889eb120602e40bb84cd13b2263c4f6861906420d7c0db89bd0cea367440587570ff20be419081371656196a1b2c01f13b2263c00189ed0c3202e40db89b1066a032c4de82bd103a0b1c3b482c9155e01cc21185f08683007c1e541d1936240840e840f1894603c44f040b9803e263c00180af221605340c384cd036e3f1470b801f13b227b430c836513ca26f405780b909460dac4f08467215a11442308f5a817327b433b89eb0c5e41c4402876b20860aec393405d817201720bac01f00462234327835f02ea084600189ec82eb05d404e85b301ae1b4c3448387003e06dc0578af5131e0844349880b101e20343fc870f0e9203142318067120631246f98a83136108463448387003e0d020bac689124e250c30a801f099e0e1c3178c4082e72c2c1118217164104865d4812082cb264c4e089f2824f43ac4c8412195c62dfc5d6410d8df61f82082d1530ed102be0828283015d041e29f802e820b02bc0828107036e04343f88173051104360938121020e05943a98531021a09520b2c1210bd9049e76a80ae8243049c057c105020e096409080af15222062057c0af00060e02095d13b100d02be0b38121036e0414083812b035e02bc2d38003025e08341b48e4d17ee0462095c17302ea000c0978167003e0da4095811904223bf2095c14d02e605d4001812f02420414083801f04ca04ac29e91ad15a2134c0b2454b9bc627722a0c01f14dd07ee00f802303f514ee0978cc88a4b0a4c0244301804629e20f8c4310601062600881f082bb0f340ae40ed98f6149203ac0ed00e900f601e81888a6f27f43c243bb834a0eea292c32f0bd50c5e089831685af0b5c1778c8a8a431f6440e82d504d91266252862e88db12646a18d1508da34f224cce7508f6290a03ac4990bd201d228ac4cf10e6027c42d425f98fe0854206406184be22840c980610f7913f62749052897b008c763448d904e16121c8cedb089902f605e8d1c86b70e04001837e861f15744d742af85d60b941c8425d85de0bb464f423b923e40aa0fcc7450a361272069c0d3190d0476097803f046a04720c0c44d005d047601f8785002e010c08e818114c6409a0c0c11d0086005c01f80151bea3c747378e2302b206047f886030c920bb420989930caa10ac1fe8e92830300fc00b80431c4606045f190a2830300fc00b80431bea1ecc08ec017007e010c47d8e6f1c46128c141801300222aec1e0841b0a6e0954706811c82b335e458683d31b09034e793825d0a5503061878293035d009611784fc802f04bc012801701c90096012803f002e034c29285210086416c661853f16c62c5483482ed047e14547c24025807e005c06985250302010c0eb802520b614fc55d8744804b0604856818103ae010c01f820b057e005c069852504761d144308a630181005e2928181007e010c00880230226150400b81d721460c6c15f86bd0d860094858905b198608ec246865f04d60b4c2b5885f01762d4200bc541020e008c29281810a4200fc021801703f2416c661853f0fda3b1c11d86171bba145425e881702f6291c29e85330c160d6c20c841b082641a409482af07060564350808283f314846ee8043007e082c083852503021484008853b03f217042a3c695032915060c08645215a15042a385151729151e6ee85208a83060401185250a42416c661853f223a42b401f80430a2a128c55d8a468303060401f812f046907ee2268406830304bc0fd852105060a2401181070a7e330c0c08ff883f7)))) (q (q (ReplayFast.packedGroup 6 0x6f44774047a16a025c25281cb034a011c19881370cda0494242813b03b60e6c348810483b71a9455786aa82770ccc04b84a50046091437c82d71219011e88a8097212a04ec04b84a308d2382c84a8f89008e06940e584a5004607bc11a81db09b224320f7c4a511ad011e263917d0c16011a0d2c30f0c0629dc268813882d70a7410f409782d60cc404b81a5019607ba0d2c4a50013002404b816b0a0e199433583310b72070432c902106f2012416382c9052e008429e820e80130024372809702d60cc42df8b5c812f09640b581a50502463404b42818cc619a42ae83f30aea46b48c28544834f15640d3409782d60ccc19880230946129409781370396025c15f914f00b506960b583330662008c35f86c50b7e0694252812f026e0eb400885ff0342025e1228775012e2432122c5c9048e23aa0d2c66b02d5066e3bc8283048a29920b5c4a5004605ac8cc839082d7445485a8e0b019e000421640cfa3321aba00cc0230032109446380cf169e4214097816b11f60cd44c38a610a6d05ae09b80cf8032109406787e111f5033e00c88c707f600644639085118e00642128b4f094e04544e48a630c5e033c00c88c7084a08340578341043e42a4690828905060a4c35c40cf930e3eb44e940198032274c15e89ad110a1dfc4638987019e273c1df81b501c236fc4ea87bd0006066c39088c9136e12044e440cf8032231c3bf82bd1dce261c44289d3003e2324067819b0e5227544e8843d02d6272431784f31ddd033e00f8ee7019d05ae00c89d3057a26b43bf905b118e261c14089d50eb644744db4019a0b60ccc14689b7110a274400c8003003e01444ea83bf036a19d48c884fc8033231c834905b0efe0af446381a503d20a341218241130e36e412c816b02ce00620b5c987110a23240d8828d136e27444ea86d502d62722146c8c7223a1dfa0d2d05b066608b482d40eb826603aa0cdc5df06f219fc0cd81a5051a43a44da86a6857b416c4638d23065e416a140c42500062324190877f118e0a0419989d3019f033c4db8141135a0af4894906903ba08dc19d830280331b7c00c836a8957445411a44259f16231c6a788c7210a27144e788c70b821a54842875901ca10c42558425132e27544c389ad01c2274a255c9d5136e261c4d6875b13a50f3e1e78392892714c4817448b86f2208223cc655120d119e2d689f288c735f410e8b3882e705cc8b743ed88f2251a0c5c06d03150d161f6802e859b42d415342b7832a0e1a123c4c9026e3512108c211048e0b3206dc0db0f41047608e882c854f039401785d7054d08a61149128854f0a9c7c08c47051600bc15b8dc0854f118c1448dc1054e008c231802f080e243c141841f239a37741a58ecd20fe0b4c1a28f090b8e418a153d14f054e00ba231cf83005e3e0407281a888c337e46e583c51bad0936057824c88bf1e9c6d7445185d60b4c670444f9fbe3f4423b8d34884727fc2d487d285eb221404d88c885b7366416d881d05ea335206cc0d917b90fde34e862e875f12ac10f4033806632421d1c8a9055221521cfc0030a01025604a8b5e8703008c6614249849235ba1b5c5bb02050d960578b04868302bc84542fd815e174217cc57514d10b5e2ca905685a301fc33f8366858b1a2425b40bf8dbe02fa161c0ab178e0e744fa82f5130e21dc03588ea81e3141c0788b3e8127022c049842e854f0854463426d834a43ca0fac39b1bd1016e0fa805b05a1098e09987b912c109861308b4916a109861e383d31db9095622791a280c313b40304215842a453c0728254811f023c2c24255804629e42b242158aca039410a82a70bf6008c3a2890f050602342d0914f1e5241fc29f816705f9085609b8744842314f4162825483a329dc11a41c7862e464a0d4c5d501ae2512042cdfb222a3e5c641812d026e04cc3ec8f3b030a06a407e8fed010a3fcc20183c51fc23ecc20983f71f9902166418f970806071c7f0839d010a2f5a0d4c1371e76084c75a41a78aaa417a0c8c54f105505d610a8c7e828b2b64573904481730dc405c411f85060832081c26d0a420bb416b40f1a2aa2362041cde70d2901ce039800300e6007c0d3407380e622cc45684f5122d01ce03984f111f901ce70d88b1094a22ac48388ad09ae22bc70d88b1099a0e9c06088a70c2e01cc09b812d0e162174611811f01a20b5441240738182128437190d70cfa03c404184c300e614343658419161d03c606086e321ae104c0fc40c1a332217205cc6d70586452202ec0af16490146057801f01720d7c4ec898f01821edc3b98051019626f402e89e5160a133427d89ed070218640a2405da08644e415d90ad1361014606087b70ee6007c4c7805101720d7c05781b700ba060c582814b13ca26f48219139057626c40eb84a680bb007c4f580c10f6220144c7805113b202e41af8023111a02bc266906300ba27b48388675137a0ddc081894280bb007c4ec898f0c2e02e41be84fb00ba05d42188c4c8183007c108801f131e276405c86890c32030426680f1019626f41c0819113ca05160a281a90946007c06589d9131e186402880b906be008c4f081d11c0a466433382bf139e098415341d1937a263c4d88a4b057a2cb460c875d000e3dfa0d4c01f019626f405c8177131e01444ec81a91362292c15e89cf23320e9c41241a98196) (q (ReplayFast.packedGroup 6 0x344c64d82af043d00ce21e802e806300c401e8032896710f41604391872227a2258c0e506420c9c67144af8b9a01dc0c783348523007c06740fb81f6275a12cc437086a0a420d0caf11946269c665402380460682108c25904210bd601182f48747008c1d1426384b2098a161c023058512460118514891b008c25d41f1804607c2137c02304dd121601187ea8903008c3d24469804622e20f6c25903d90aae01182aa84fb008c13e445f84b214a2228c02312a511360118eba8647008c191444b84b238b2223c02309bd10b60118cb0884f008c43c4425804617221f4c0231ea10f860118e508783008c61643bf80463b3a1dac023185d0e6e0118eec8723008c761436d8046383a1b5c2591a810d660118a7086a7008c5ea434f804641e21a2c02320f50cee0118786865b008c43b431f804621f2181c02310bd0bee011886a85db008c43942df8046220a166c02310a50b2601188748583008c44a42bd8046221214ec023110d0a5e011888e8523008c43f428d8046226a143c02310a90a06011885884c3008c451424d80462232122c023112108e6011889283ab2bec16f811e833307542fb819884630d9c16886a88453174c24b41ef9b460bdc78941d9987e07620e3d07d12f1070e556845108bd06960d480788343276c21a899c832704dc01341918582020a0a8c33523060c7a0a5c14b05d205441448cf6829729dc3f38413080d04ae5ba807903222da456b814b16660a240d48a73230646341fe8b6d082610445b883b70255064656b840f16e9063e06f89d082972dd40a58b6e83030394482416185be0e4a0aac643031d052e2048ad68257146c69d411f84c23b4476483cd168d01de0728447023e0c8406f8023023222144e788c90976298c856812b0f76128c3d889c9139611a403b89d51b3e23744db91a31399047e08f81ef023e046419889d3036e02bc0118885139e272413b835f1c2e464208fc023139e232425d811f0e1a1f04095cdbd1391047e4648023139e221400c809b175e028c0c980a512de047c2138671119216fc4e7836d102206944db411f8662300a08dc09b11a50466089803f0681041e3ac9199206103f68878e1081bf3594225883b110a273c0da88650e5227544e981bd003227243178b191cba0cbc4d640d3803e0e1a067c023112e060203ecb8701a21d2a03ccf63187a01e47b1806d02c20edc6cb8f5680f3103c7a2402781be112c12c80e51aca068434a8759009e01f403c803f0a0605541f4802704720ed2027c5bf0d2a013a02dc2bf0459013e027805588260392027c03f1aca141c88a87e6807f013c02a805b00f2096403e88b70b0a00fc067405b80aa013c03c825900fa22dc08281b7015e21944ba8e090d22067c0729063222a105c02d405581ca013c03c825900fa445445b80fd0b09013e0db80af0896034c027814b00aa18d41ed820d204d013e88a804f01a632ac8139083023d013e6b28865089635a406981b700ae42a46558c63082e013c0a684af094d034e43280d3036e02bc082810681a7112c09580d3069e071a069c12b0f66044c0db844b020a42a408c80b71c120a0c0a680d30016046c3fa412b88961ecc08987550255041e1ed8118820b44545fb81230266035c06940fd882e32aa06fc5bf0d2a039412c9115049a1f9c0468417020a25842d0807507060a12067c12d033e4454432837d0c5e016e0c58bc70b460e7201fc0e5082e048c2c8403581ca00d46148137007e00d4614810f074a359c09781c2806b043c5f3855b074a00d402d81ff007e31bc17683211ada0cb202dc02300b6041a01fc22904ae033c02d8be7021e0e946358c6d1f72101c07e86a3186e0a1c40086ff06b2319c01f8bc912e60bc406f8190807f00fc2e840fd821e0e94203822901fa30a4549828881fb043c1d284071f72033c6358be7043604b45e482eb01fa319c300862d0966128427f422991120d144a240cf821e0e94067405b805e08a408783a500b508a6114811b021e0e946b380188453043c5f383a503fe006455d849118ce08a46148d67025a24ec5e44229821e0e9400c82291acd070e6378be7021e2f2444484b0819f359c067410f84622f9c6378c6b019e091c1668bc907c2429439a871b05ee169463381c3048a1244087424588d2289460e410f821e311a0e1c247059a2f241f0872d188e429439a871b05ee15642d28c67038611f463483b718b631b41cc8593048a043e88a810e848b1bd42488bf308d215a487a8c1c8463466462341ef800627520decee70642298c0de896f03b7447c85841bd9c72076c0528129084e3b9c08983210032273c0da85190f821c3406480c700ce0d040de412983b604a437390b112dd076e225888482530c847738a63003e006409480a5003e06fc08980e505f610c48c18523100e431c2db81dd05221d3438780c900ce174409c41bd9192112c04d8884834b112c4428d9f169e27520a7c2bf078215bc403413b815e3f9a094c1b11191041617d8079091902f638a82cd017a2bfa002c2eb02c611f400240cf803200ba03ac14f0b09016e10a8018808f04a4021c4a5004611340218333008e42b4252802300ea041c486805b0fc101d60218333008e42b41a94043894a008c2268047012e129401183ad0086010470581390946033c8cc81030b92091c216823100ea) (ReplayFast.packedGroup 6 0x1fe199800d065e0c8403f84cd06be01443b885110f7e1ef43fc87dd016227bc4f984670d2502c612d81e1136501fe199862f001a007c0db80af00fe02c4028407f801a0a2403f40b1864239b43b8835f1c2e061c84b8165099a02c428881270f7e15f40e983150ff2111c35b8aec816327c41bd8238808b0034190801f120a01144838919000602c400c838112060d641ff83030ffe1f0c8bb40b1920e241402888fb03a606d41814045896e0a44006c0e5008a0034432813701a602d40bb81b7066a382405b817f016213ec31785cd0862106c25784b1075614bc2988767205e09443f0891512fd02d6022800d026e034c1978177009202d42df80e50bce105c2fc8100816b02c405b80b506ee08bc342828281a7007c1e5804480fb184c4c4400d808a02bc006800322160534256400d826e0034022807d015e442c00086e9033e458c2628431095e0b0c05781b71c2e3f140ad81ff065e154c16380d301562f1c0c583d3104a03745358270801b03940db80af033e067429e81690b1a01f4000804502b610c42628413095e0034069c2dd05b600ae03c83d3025500362a9899301562f1c0c5839d07a600b42bc8825039229b42fa87170e3a1cac3838399001a39c40158c4480fb007c2df8045015e442c0cf826d085e167407e8374808b02bc0c38131050604c4069832f00fa02bc348879b0b2208bc14a81b70306011424483c8808b051c15c8243008a000413640d3815e06dc0988183028e0d94348837d003e04dc06985c1210a039419a914320362a842188aa3095e01143178149049223aa0a4c53709a60b5a069c0af036e060c1b28691034a0544185853d0b7e052413683eb01a505460d28131015e06dc34881510f3601f41e4828282a30cc4057879b00c605420d2c0af036e060c0a48365066a1b9433285bf07761b04069413180fa0d6a069c0010fcd01f60578428808f0834023833300fe2714069807d026206e40c38a730d2a0d9c06b81a5116906e6098807d01a6011c106807f14e61a5419989c501ae02bc45a8367034b13e44b384e48263011c09780d7008e0c84106833300fe27145398695099a04c41b3894901a601f40958485034a02ec53083631881069617683ef1402126a098c1b7099a034c023820d00fe03942188a730d2a0ccc4e2832f0642035c70b83691292249c49b8e13128d040611783850839034e03f8a730d2a035c4a48047041a01fc0728431066629cc34a80d7124e0e1c2e6832f128e141449a8eb900a101fe106804700fa035c270801f116a0ccc2718cf7060204bc250801915760d4c07b861704422bea03ec137008f083408080d3045a07a40148a7303b6000c36f823b0d86011c1af807f1026092c1ab404781a629cc106822d020207a40ed81e70262463467b80d7128a006425281b9034a29bc5d18215008e01f20edc0d314e6463406b89450d16076c1b381cb1c81076e069868b14e6463467b80d7128a032c00f836f034b29bc72040d381a608340d2803f0469069606980d7041a04040ed8975169e0d9c1c380190a3a013c88a8e2081a7035c4a2823301a604040018485034908ce11980d309c633dc00180d7128a040410686e306a6185c00c822d0afa079403c897505a23ce417487fa8467034c2718cf70006035c4a28101041a0dfc33f82330dc60d4c3fd8617003208b42be81e512ea3ce4174c4a10c9908ce06980d7000612144a28101034b137406b83ed09c600640d2909d087d069610680d7003208b42be81e512ea1972069ccf701ae251406984e3034a007c1f182a900f10696069847109c6185426e81a5015e18bc17441a588e2035c45a83e3090a06946c840d381a6137423884e901ae251436e835f003206e428887bd0fba08cc1b1835f12ca1a4a119c6dd0a221efc3fc86150afa08cc35a8fe2855315f400c4233a0823722080c3a314e6083406b8301231a03944e28d550862137408080af007e046484590950466042c0ee8183099a37243df875f055245a449a4101860229cc34a803701ae08345398301231a1a5445a838702ce179c67b82e907ee04021d1d11104190db655d840285bf0e9c15341b3836606c41f742cd872a10b430a8344801f003c01a42a9989225d208fcee7064a2e9457d811f08da0b5453d427d888a2afa13bc18516960bbc648426f841a065402cc17f00b1095601f805c82ff0ee41af84b7041a0954166800306ee05fc154827d05be091430a867506520064028858306da196c3fb882882ff0b34001825506be12dc00f826f059205fc13e832904ee25c2166c4b504aa12dc16682a9074622ec0bf809b003201ac2c186950fc2363c57243a384aa0b3415488bb04aa0b3415484b712f6095419484b5090609f2166c20d09860b341bc8238859b12dc25a8245059a0d7c16f814106da2ffc1d144c3896e09141668255065212d4241cf6b0747359413742cd87460b3212ac30304aa22a425b890706be000c484820d06ee23e433a801f04de295c1b64255896a35941b680f7096e241c30b815b06be083413786db17fe139c84d814302821efc47c89010f460de412a8482896f219425b84b48977219409a8042896f21942518abb0396453a111c12b044601e2201ca6f229d0516157814508122e0a157c1450806411201ec03d055e36ac1738db4855f0bc41758efc807b))) (q (q (ReplayFast.packedGroup 6 0x35240ba8df71fe6021c7f783b71b2e3fa2043c1ff084101367e48bb10b9a063c0ff80c714fe3ebc8cc90b5009a37dc0ba8ff31a92069c17b81d9010e0eb41d5872d1b2e005429986eb0f063fa423590810952121c1f285270779031e000818a804f08d488a8027008e3342061c4730032300a05dc0a5012a393c05d822b1e1e368c10b8f110baa02ec0728905054e006410a841f00b6023424a833b0972082205dccab082a105c611851b14de00fc34a82b10a05029688a8094813b0bdc10f409596ca329c5ab8ad5013a0ff45ad841116c20edc04a409d994e0eb45ab4099846a1e140c0407d8226005c09c4069824208946114017825e129400b90b500d204a47984069825a128400b90b504160afc0fc40238a36147c4908a8520c21acc209841700d1005e011851b216a06fc00f8017216a321a00bc51b002e0444071406988de06ba02ec6c11e5a0faa011c2cf216a129409684a100ba008c034807d13a2109c21e8617051901f612c8435086e185c130406980c2343c6c68c5e80c3274402fc43d0579017601a801f05ea42d4096807c805b00b44c8832d087a01740168987094a050202ec987005a01744c584a1028101764c3899300be121c077802d00ba29ba02fc993005a26441968969072a029415687e90e1e017c46181b10136031a02ec05f118600b44c889870afa0262016cd6500ba230c4c7883b132a1b5c4c383e111421ef4390832d00c2249c41a883101ca13b4223830d01360a241af8a5d0ce2030c09f802d027a01a43788719231a03fc6f185070c5e31f204cc987065a026c4c483a7021e05d4183405f80a2143c02ec987131e017402281b7015e019c7c48981027204544c5863d01320f8422385190f7e1ea4085848f078e346c09d805f12ba365c0a982a680bf011402e8067079604ea02ec045131e02641f08447065a02ec05180a512d2172c0a0803f0a321eec3e0876b0e1a0274062805f008e20444ca805d13060d7c064409d807e0cb405289690b96056c04e805d124e0d7c1bb86071306032633a90e28177263c19680c9132202ec13e40c9808a263c04c83e1015e06dc223832d01ca00fc08c830d0272382c4c0810b022a14644c587bf0f761f0431e87a90f621c3424780c90766011c217813b07b60f7c266823d231a25720a0c0cf017726444c7809907c2111c1968cf7072a14640a087bf01761e3c0a383b320d208fc4c18143118605b44ca8009132615f41eb83a5006a104c0c5414788060e520a0c39519ee447483482370282230c0a1c381072a44a40f380b7008a0dac1b64141930626441f08447131e0cb419f89950012264c55c83b30805017e34a80090b82017a04cc32d0db61b5c4c9899500131294004402983e239ba004c143094610dc00484b7066606441b6834e801300240a0814313b203dc25189e10006123405f835f02921b7c0a389f7128600a42668099136205bc39187250f521c3486882a5076625dc8a7908514dd051e00481410286276425189e10006123405f814906f226f438f89e50cfa2f6c04b83a70136301a0a1c141017e11040a3814306f213ac4dc80bf06be078a0a1c151028611040a38141000612340a486df13ee133428987c10e1a23f449f806b13850546220814100061234004814902a2139c28987bd0e423d3c0b2848b008d05460a0883b008e276c05f837906be1b743b289b8828720ec0a141478282000c2468009017e0d7c0a3414388820504001848d001202fc1af814313b6051e27380f70a261ef43908146828705240a88bb70f7a1c840a08003001202fc1af8149099a0a3c0a18165091624fc07b83b502dd059605f835f137203dc0a3c09b02dd050e2668bb70f7a1c840a080bf06be051a0a0c0030292050446482870882050c41d88cf176e05944548333035a025c4658a6f05bd05963e087e50e1a1efc3c7806b0b020f0c062840f07b9050e41d800308a229bc25180ee8283000c46640098006002446186df02ca052412b800313ee133424680bf06be263c06b85130f820cb4386809920963bda004c009124e000c0a486df028623140b28141099a1a9433e89a509b6267a0b2c431203a10920a0c0030286231405f8379130a05044798987063e01ac25b835f20cd050e05f898706f20d7c0a486890c0e050c5ed84cd065a0f840f18982828719f44c684d502860cb41f081968013261c0a4800902a30ccc0d6400982ca054400180bf0d3619642f88643045a0afc5378009042905960a483330d5d054636f85dc817f02fc1998150817f052405f4151894a12dc0a48ed90eb2033a0a6cd1f096d052643281f30cc216f414481c0828f05048c441318aba18ca093c1b7003e1f1a091c12304c502c635d80b0821b006c0c44101896e12f2042c0851769017e02f8058804b1b9401240fd8df6119206ec1e503d9034e1718456817b088c64b40b5887213f2058c6c504e5027e10c835080ff027c2264071843a01c2022c003008901f671b82a707a60aba022c137001a01f4022807f0c5e007c53787c9000208041b2877b017a080c17b84d280ff01f400681fa808b003419081b706620ccc02184b7008a0434671407d801a06dc03e8333008612dc182807d001a072a03ec07d016a02c403f8247008902d600f800d0f9101f603e83890a9627ca03ec99300fa2652058c00d0a81) (ReplayFast.packedGroup 6 0x2c2408265001a22d44a28005005e174c03f8c1280df26a43f083a9166a012c7014027800a00340378027001a01bc03a8549150e000488a8681005e3024569822903e2108a013c409004d01d6006806f092e009a037d19900ea3044202802f07f2302c2098c0917de097c5ec807d006e04dc5698681079a00e45dd847d00dd01d62088d831d56466403e80370a761044204802f01f21cb43758e9108263a1450f8137167d018e17b8062804300841288253052601d201bd1150f0a08d40408005182600dc0068a8700e63aaa040c00d0f0a08d44828083005e2a1c0428005010219540bc4081801a02043c28235120a020c0178085150e00e40448c03182204245dd4089801a02043c28235120a020c0178a8704f210440008ac2810b003411a8785150e01cc75740838ba60012040c00d010200bc6c280050ba6362404c812d13a232246ae83b11b0211dc4ed4081801a2a1c5ec8d830822001203ecc1708223aba03bc289008e112409785e280e3103c5dd4063a08e00146c48eb300c600bc4178c17026e2d142b183fd0e5a3a5c3758413143e3a2a031c00d208e001475985d313a20f5409b8b4480ab00345374053801a033a027c00d119e0ad41434043868e0a8a01cd0b5007100fe0068a86806f10240174027804e00ba002c0371cf642d40024037874a00e2002c039000a00dc6c38b431d6201c40008e88800b361c0028ccd05ee07341878eb4800b003401f8ccd006e2d0c72d8d8705d60864758820700e20f54744802f150e3054756809f000a058c7538eb501b60aca01fcccd006e2d0c72d8d8705d608644764037801a00dc006838b026e396c53b81330856010c25589068073003401bcf27190e009e28d80ce804b061412e8dfa8037128428d83ad1b2e005436585ee801b00e401f8027001a083400d88e701ca05cc0278680803717740129199216a009c8c1826917ee0004006820d0d7e014c01b801b012615dc0d588ea809f02241fe8462804b009c006820d007e14aa006c04f001a0a24141803f004e03943ac84310b7e359443286950bce0adc02c84af0706077c1a4802521a6018c28181f4809f00fc0278cab004e031c02c8053807e00041ec404f807e014c0c5803f00a61f9c01c820b009e03942188027044a3fec03b83cd07a6029c26282bf073a055423c4053a16a000401c803f0b7e0fc2027d183007e00e40278d59015a2c82027c03f007202ac0138ca923322e54483865515d2116c042403f807e013c12a807c809f359402a805301ca105c02790b1210a41b435e88011a75013e040803f00720154072802700b21774372804f1c463b9c813404f8862013a029c03f00720204029808100720394209849d004e23ea040c03f007201f409d8d6500fa05f485a803f0072025c3e3407d807e00e43c28d6500fa16fc34a850680fb009c03980e5082623ec01c83c10cdd00fe2df918d004e0cd40728417082600fc6b2804901220eac25385310c4a2ac201fc03f010224f404080e5082600e4135803f00f902060728413082e0a0c00581cf0072127400c8c8680fb00341df406987d20e3c21d894c80a701a4206403f81ca2fdc01f825720ea002c20b8d6b02ae012201fc03f04ae41d40058157082e219401c83210c52049c1cd403f81ae104c01f803915a6302443281bd079a304a01fc257001641d40ab841701ae012460140398b9a019c01f8039008204dc02980bb18c632ac06c84131552030c2078f190a5a409a029c1371aca2194082803f007201040138849037a014c4f58903065200b2029c0670866014c023894705f60efc165405380a601f4013852b0506168479483170f6501f605b852b190e0a0c2d0849e80a716fc013854700b100e6013808100a6015c49485171bbe03943f08d65061a00e447d9115004e016462c858505560324141403f801a00fa027ce2300ed009e03e804f004e038c295407d809e020c11a402780fa000401340ad872e2b3a013c137004e020e0238083169e00340ca402781be03bc041802703fe466485a80b71ac60f6466084a901e20f346048d7b1d16281c396879921fa02b425f804881e3020c5a783fb001a03c2077c0270b9a041c5a14083804e1734027808301de03fc5a18001020f3a241e6818e81ff041c06f802701fe020c027810b021e0f341fe8e7e821f0ff459c410b800203ba083c0df01de020c027802715a60f340008c0881ff0394077841300fa020c02785cd2332177472386e50dc2105c07f8b31124e25244a3861512fd03fe14191cd1c1a0122064c0c9239903be027808301de038e072841301c503be041852a81c71734711818e818f396c60183fd1ca5020e432804701ca01f406380828193055c00540c785120a0c8e68349082e0122041cde701061f9c03e86951aca00342834083809e053403e832f008e020c06f8a610002066c043d133005901f611a804f826e445406f8193008e013c01f83b518b1006e008801b1aa5014602888cc80db014445d404d837e01f201bcdcd06aa1162013c0e5009a01b401b8027082a1a542918506804f00340134037810e041c026806d01ca17340c78027008a105c01b807900923d341c34087809a17340c7802700da103402280e50a36105409a81250d2a0f9c376404d809a04dc013404d8b9a063c026808700aa29fa043d199216a)) (q (ReplayFast.packedGroup 6 0x2c001800d005a0124194804f018e020402889cf088601ac01c81dd044e1cfc3878bde809f0034005804f088a0322027c00d005a000c02483290156013415a8dbf0f7e0c6406f404d8016014a024c00d0016000c4f589d308820154123400d848a02ac01680030652002c15e800d008a030a006c00306520224005824d091a0a1c0e98b8f014d002e00180010092002c00f800d00d608e414e8287094a0914016801b065203dc069812f05890036252800113aa272400f88c909e6006415e804913a6015c006802c8017129402683a50156002a026c003009a04dc25280bb015644546e382131cf10136024800300ae091c026805d0b020f743ca878f0e221f8c02f85ad09ea0f0c00f804e80bf012402b8001000608e41ac80c508220f0a02ec00113aa13bc4e44057886a017a026c51b175612940554049894a000403a80df01c60124044800300d6020c05586d30c2634dc3c887fd230e128403e4049886e022201cc7e10005002e71b851b0819000e01c864f0606036c47d80ab0886012448480011206114c6df88e90f7e1eec01087f90ed6239c00588ff000622a4026873904b61ad419087b303ae0aec02b8079067a0de447c405786be440c0bd404d805a00e430b88fc8017036c01c864f01560124484800112060c0c22988e90b9602dc24382a1057e002a024c0490606036c47d84430072193c05580730b5a1ac2024c30301b623ec22180390c9e02ac2d680551fb900e6483830311f600244848039009222a404f802d01720c0a024c3030012242406d8445019600b447c8fa111f900e648384a5120500be0178a60806b061406b400f8c9e003a019c08b011d00be34f855d0b960be2012c2eb0725008e0128daf013a3cea00dc0010931005e081802c802b1e3417983ce80271854016400d86e22e5c2d6880f1f45002e02a914e8003002c28d80010512000405f86e301aa1aac6c6845f0aba08c46194001894a1b8c00986a50d6641840068125037e248400b83ad002a279c000800b10ba1b8c06a846f0092105c00d808711a9005e011800a8027003409b800b2332004c0fc801900c1004e8cc8064801b00bc00690a3100e0344830400d801a1b8c00580130942129405487e7082e02342c2805d09821db442e400d8016005c00986e3094206fc252804d212a382c006869901a2057c3568033082a03bc1d040338dc6128402684a50f55003600b80130dc61284006804d094a0c9461140138dc612842529115216a466400083ad0182013470586b300260174217402f807200cc37186a50cf619fc25580350ae607a435980d5005e0dfa019c03905321b8c34c8edf0066015c0f381bf13f500ce37180330d323b7c0fe81490d321b8c0424039806600e434c86e31e063b7c0a480858b9615d4897832a80731b8c352867b10ba03f4019c113006500d6371855f089500ce019831b01a21b8c35280b10dc61a9433c867b037e04e401a80ed222a157a01ac85d0dc621242a880e880674184322864b0066466401a400f8b06003a01ac017009a145c3c48c2314c610340568039001d00ce364864b03ca07ac0198531029e018401780988067418432286470c6100be1418093041d0036352818d0625002e01a84a500161b8c06a84a121ae005c0068993005e0e9c0cc800104ce0a9c07b8437086a0212017c0e3003200cc146400d8dc6435c27b8017094200d400580d501360064006802e81370e9c04d819900020a9c133843701f203dc042409b874e10d42be82a72332068c2274035894a002c37180d501be03d421a80350942435c14e809b11b615f471b8001033103d606f84b301aa00d408d82c080171b8c88a90d70942071410a8137002e243c2c78c63001606144c340d7993a0bbc6fc40d38afe0c4201ccdc508da086c1d7402784fe3452010c0f50072035c01080d3105e009c08040d381ea18bc01c8ac501ea008413486a30d0611ec8cc8bcc80432fdc069826904ae0d6c1a1803901ae03fc01081051b1a15cc2b880370996393c10f8e3d19c60ce2010c03904ae08d40918021221e35ac56287470b4620ba082c0d7007209a412b835b068603fc1a5834904f61eb409981b70f0a0e1c6b58ac511de033c71540ff845a428c3f082051e9623ba069c26904ae0d6c1a4834301be00e406b8135024a04dc0248005158a1d1c7fa85ab01fe034c417910f020a08bc056403981ae00e2083ca9300c1034e06f85af01a503d625280f4820b0a4c1c640ff81ae03fa080cac508fe2f3207fcd7304f2300207ac0d700a5033e16a82e705d635dc0688d7280d300fc0904061804e321a014c029005d003e14f80da801701840a4869d0d464124005803f099a183c07f806907e618dc1fa8275006a003c06788b5092211a42be81b3214101a620f8a7301ea01a401740ff8d460a22030c00b073d0036006806081f3003412c40f1801a0b32077c00d023d039600681c681c700344e840df801a276a06dc00d1209036600681a8819f00344a240c9801a1152063c00d0721030e0068322815b003408b40ab801a15aa053c00d0fd9027e0068100813300341804097801a0d12048c00d12f102260068296810b00341404083801a27ba040c00d13d101fe00688be80fb00344f14075801a27c2005c0d50d4613dc0a4803f0016443c61580748017002c1424075801a) (ReplayFast.packedGroup 6 0xa000400f802d0012000c00380148007000c1c340098006011a003c00307c50016001804700a5000e0018039000a001c0048289001629dc008400b800e00b40048019006e04dc003c235000a010480c8235000a0104141822d002e00cc099804908ba00f2002c043001600b4144800500120064003822f001e00da005c02d051200140048019000e00c420987e7152600da003c137000b00b41418289046a019c00280a5001200fc0e88023002e00d430685d50096037a002c00500360152002c02d045a00240178347050608d400c855f002e3774005803b000a00d413b85a3000d002e0198573083603ac2bd82c7009e0092004c02700560034010801d0052004c026822f079a1574144800b0012298420c915d0d3e0372015c02d0aee1124006801d005608ba00ec137001b00b400e9047001a033c317802f8006009c199802e806f00e4144822f0056429c6b78e07006e104c1fe8044805f08d488a84a300b6015a003c3c5000d00260178008800b0014230404f85160842026c00502b1012e002876280932b1c0044045800a3252021c0050b1d00f61458f28807700146d24037800a20da018c0050cbd009688f8008804300146c2401d800a322200ac0051aed004e0028b0c801b00146ba400b800a35ea003cc93000b00e40068007008a1e1406d802d000a004c00585d50385004e0028024801b011411a8007805a00340038005025e283a008c22f001f19ac5308043002900360168007051200e400280b3001e0364006400f85b20582006c0051d8a0bc46704007805a001c0088039001a2a4c01c802d0fce101c209800f0031004601c81070019001e01c802d23320014003400f800a01140ea400d800a014470387d90ace0b842078bbc800b003c00e802d000a003c0088037041a01641418ddd0482003489b810d0239004601680050042003c022803900263fd4184853700921cb480b801122520162008c2ff008a0dcc5ce887b06990016002800f0022157401d4011800a01dc0164005801e00e400e8021008a08d40ff8ff500921cb43a0802d045e0c24015835b00220cdc023800500c632bc5648bba80570c24810819b0a4a0a0a00ec603002b04c40a480a0802712ec19a40118686253a007c003001e00440098015008a3e745259103025e00b40238031004d0056007802d002a00e402282f3089202f403c888b0baa036a00ac0210022003c02281ff1f3a00e4016802b005a013c1d481ba802300b400a8059002600142aa800f003a004401c8021008a00c401e82f1034232fa01ec021008a04ac0258e00803b00e4010801500b200b4009800f008a1124018806f0b12007430d4031808a34b4178807a802b004c0078045006208bc008c02d01e60c241b0803b002a039c17e801101f500ee8a680bf204900c601c8045006200840ff802d0026003c11789a917ea3afc593872f07521bbc01d82f1197e0a6c6858d1702ba3452015c04505e600ac29a403b80420114095807920663d1c0ae8f3c8027003c0108039008a00b40098095043e0bc4779807907a62c4c612847508f61d8477d803d171600ec77a400f8072003c0268a930c0605c40688b0103bd0136007802d0c06034402282350f0a13441a0826f11f601ec1758df4804f00640718053000a0004026400f801e00b40138019000a018c0384027801e00b401383d307a2150c01f840c804f011402e400f80be00b47c8801900c2009c03283d5054e0064022800f045e0c248108326801f003c04f4065808a0332030c04515f20bdc5c2405f805a0614011821f05ee2e040f7405d80d2051482240458072011453b805c808b04dc01680450026087c1788e4d003214247108ef9007e052a02ec039008a00b417991150376222c2058d0307260bdc200803f1ea9001e70380510fb20b845de802d05c2001a028c2f70f9d011688a81370072014401681c3008a002c2ea805d008a00641d380de80bb00b403381f70175014601c805080af0d7410a405180a20344317860302e2134406881df0d16032c0db828314960c743198033092501460168067030a008c10f80bb05ee2e02022c02d004b3d2c16982eb1971004e17280248017093c5e84009801625ec004800101ca25f4287802d12de004c03684f51f45004e005897b001200044be861501ca024436a80450591002e252800992ee015c1af82c90122017c36e800900260df41bc88bb0eca25b2004c2c9001625f4004896e801725dc02f80570d1201441bb88bb005a01744bb82c90122111402f80570d1201441bb88bb005a002c6d3405d81ee25c202bc28900bd01464be82c9012206d44b6867521f202d2022c80d0fca202c3fc857d088620e2009c97d059225ec0288013036a02bc0488445008a015c001805d12d60384016405f8042249202ec0af036e044c2c88f88808b01144b740578146382c033827c80a3024402b87bf0ff20aa40284057888a06d43da4051888a1b5c3448dbf0f821f9407886890cae1adc07285da802706d402888c100fe111445e857d0026296435b8cb280a306d421d87b50f7a1f740288091012e16b42768fa30059014605c802c809f00b4393903f002901362d689d48093069c75f403982ce000a006c18502d5000e00184b70099002e85c82c88007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26945 : (runProg 6 (evenMask 217) (s26945,get4 s26945 0) p26945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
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
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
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
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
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
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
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
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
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
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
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
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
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
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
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
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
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
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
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
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h70 h76 h82 h88 h90 h96 h100 h102 h103 h106 h108 h116 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u103 (R u79 Z2447 79) 103) 127)
  have good : Claims4 f s26945 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z971,(R Z5788 u100 100),Z971,Z971⟩,⟨(R u38 Z1936 38),(R (R Z6946 u70 70) u88 88),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2946 113),(R Z7309 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z4827 u32 32) u96 96),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),Z6298,(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R Z2158 u44 44),(R (R Z7035 u70 70) u116 116),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3162 127),(R Z7532 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z484,(R (R Z5263 u32 32) u96 96),Z484,Z484⟩,⟨Z1343,Z6744,Z1343,Z1343⟩,⟨(R (R Z2396 u102 102) u106 106),Z7122,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3352,(R Z7641 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R Z718 u70 70),(R (R (R Z5510 u32 32) u90 90) u96 96),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6845 u116 116),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2666,(R (R Z7209 u82 82) u88 88),Z2666,Z2666⟩,⟨Z3641,(R Z7751 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4190,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z988,Z5998,Z988,Z988⟩,⟨(R u103 Z2016 103),(R Z6971 u70 70),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2989,(R (R Z7408 u88 88) u116 116),Z2989,Z2989⟩⟩,⟨⟨Z268,Z4898,Z268,Z268⟩,⟨(R Z1180 u88 88),Z6410,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z7052 u82 82),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3219,(R Z7551 u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z5312,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1394,(R (R Z6762 u82 82) u118 118),Z1394,Z1394⟩,⟨(R u108 Z2498 108),(R Z7142 u116 116),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3452,(R Z7665 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5569 u90 90) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6868,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2745 113),(R Z7227 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3706,(R Z7779 u116 116),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4532 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1052,(R Z6086 u70 70),Z1052,Z1052⟩,⟨Z2048,(R Z6991 u70 70),Z2048,Z2048⟩,⟨(R u127 Z3049 127),(R Z7491 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z372,Z5100,Z372,Z372⟩,⟨Z1260,(R Z6622 u118 118),Z1260,Z1260⟩,⟨Z2341,(R Z7086 u88 88),Z2341,Z2341⟩,⟨(R u127 Z3252 127),Z7578,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5368 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1473,(R (R Z6803 u88 88) u116 116),Z1473,Z1473⟩,⟨(R u113 Z2537 113),Z7162,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3517,Z7691,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5661 u32 32) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1815 u100 100),(R Z6890 u70 70),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2841 127),(R Z7250 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3761,(R Z7806 u118 118),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4774 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1082,(R Z6182 u82 82),Z1082,Z1082⟩,⟨Z2109,(R (R Z7013 u70 70) u116 116),Z2109,Z2109⟩,⟨(R u108 Z3100 108),(R Z7513 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u1 Z426 1),Z5186,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1297,(R Z6725 u70 70),Z1297,Z1297⟩,⟨Z2358,(R Z7105 u118 118),Z2358,Z2358⟩,⟨(R u127 Z3292 127),Z7606,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z688,Z5413,Z688,Z688⟩,⟨Z1505,Z6825,Z1505,Z1505⟩,⟨Z2594,(R Z7187 u82 82),Z2594,Z2594⟩,⟨Z3578,Z7729,Z3578,Z3578⟩⟩,⟨⟨Z940,(R (R Z5739 u32 32) u96 96),Z940,Z940⟩,⟨(R u38 Z1879 38),(R (R Z6907 u70 70) u82 82),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2884,(R Z7272 u82 82),Z2884,Z2884⟩,⟨Z3827,(R Z7832 u118 118),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3875,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z975,Z5862,Z975,Z975⟩,⟨(R u38 Z1940 38),(R (R Z6950 u70 70) u88 88),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2955 113),Z7322,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4853 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R Z6338 u116 116),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118)⟩,⟨Z2203,(R (R Z7039 u82 82) u88 88),Z2203,Z2203⟩,⟨Z3177,(R (R Z7537 u88 88) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z5267 u32 32) u96 96),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1369,(R Z6748 u82 82),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7127,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3378,Z7645,Z3378,Z3378⟩⟩,⟨⟨(R Z723 u70 70),(R (R (R (R Z5535 u32 32) u90 90) u96 96) u106 106),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6850,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2671,(R (R Z7214 u82 82) u88 88),Z2671,Z2671⟩,⟨Z3649,(R Z7756 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z35,Z4254,Z35,Z35⟩,⟨Z1004,Z6025,Z1004,Z1004⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z6975 u70 70),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z3002,Z7422,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z5062 u32 32) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1188,Z6454,Z1188,Z1188⟩,⟨Z2295,(R Z7065 u116 116),Z2295,Z2295⟩,⟨(R Z3227 u118 118),(R Z7556 u88 88),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R Z5330 u90 90) u100 100),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1409,(R Z6776 u116 116),Z1409,Z1409⟩,⟨(R u49 Z2515 49),Z7148,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3458,(R Z7671 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z751 79),(R Z5581 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1736,Z6873,Z1736,Z1736⟩,⟨Z2762,(R Z7231 u82 82),Z2762,Z2762⟩,⟨Z3719,(R Z7791 u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4544 u32 32) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1063,(R Z6102 u82 82),Z1063,Z1063⟩,⟨(R u103 Z2065 103),(R Z6997 u70 70),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u127 Z3062 127),(R (R Z7499 u88 88) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z378,(R (R (R Z5138 u32 32) u96 96) u100 100),Z378,Z378⟩,⟨(R Z1283 u90 90),(R Z6706 u116 116),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2345 u111 111),(R Z7091 u88 88),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3257 127),Z7588,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5372 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1481,Z6809,Z1481,Z1481⟩,⟨(R u49 Z2542 49),(R (R Z7170 u116 116) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3531,Z7696,Z3531,Z3531⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R (R Z5710 u32 32) u96 96) u100 100) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1824,(R Z6894 u70 70),Z1824,Z1824⟩,⟨(R u127 Z2850 127),(R (R Z7255 u82 82) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3765,(R (R Z7815 u116 116) u118 118),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z148,(R Z4785 u90 90),Z148,Z148⟩,⟨Z1087,(R Z6202 u82 82),Z1087,Z1087⟩,⟨(R Z2133 u106 106),(R Z7018 u70 70),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3110,(R (R Z7519 u88 88) u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5211 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1301,(R Z6730 u70 70),Z1301,Z1301⟩,⟨(R u38 Z2362 38),Z7109,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3317,Z7617,Z3317,Z3317⟩⟩,⟨⟨Z693,(R (R (R Z5420 u32 32) u90 90) u96 96),Z693,Z693⟩,⟨Z1509,Z6829,Z1509,Z1509⟩,⟨(R u49 Z2598 49),(R Z7191 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3587,Z7733,Z3587,Z3587⟩⟩,⟨⟨Z950,(R (R Z5747 u32 32) u96 96),Z950,Z950⟩,⟨(R u103 Z1912 103),(R (R Z6911 u70 70) u82 82),(R u103 Z1912 103),(R u103 Z1912 103)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z7277 u82 82),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,⟨Z3831,(R (R Z7840 u116 116) u118 118),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z980,(R Z5954 u70 70),Z980,Z980⟩,⟨(R u38 Z1944 38),(R (R Z6955 u70 70) u88 88),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2968,Z7361,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4857 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1154,(R Z6362 u88 88),Z1154,Z1154⟩,⟨(R u108 Z2217 108),(R Z7043 u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3201,(R Z7542 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5294 u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1376,(R Z6752 u82 82),Z1376,Z1376⟩,⟨(R Z2475 u44 44),Z7131,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3399,(R Z7650 u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5539 u32 32) u90 90) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6857,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2705 49),(R Z7218 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3656,Z7765,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4377 u32 32) u90 90) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1020 u82 82) u116 116),(R (R Z6034 u70 70) u82 82),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2030,(R Z6981 u70 70),Z2030,Z2030⟩,⟨(R (R Z3015 u90 90) u106 106),Z7467,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z5069,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1195,(R Z6558 u116 116),Z1195,Z1195⟩,⟨Z2319,Z7069,Z2319,Z2319⟩,⟨(R u63 Z3233 63),(R (R (R Z7564 u88 88) u116 116) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u76 Z608 76),(R Z5337 u90 90),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u76 Z1430 76),(R Z6794 u88 88),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2526 113),Z7152,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3491,(R Z7682 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5604 u32 32) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z6881 u116 116) u118 118),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u38 Z2769 38),(R Z7237 u82 82),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3733,(R Z7795 u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4751,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1072,Z6138,Z1072,Z1072⟩,⟨Z2084,(R Z7002 u70 70),Z2084,Z2084⟩,⟨Z3073,(R Z7503 u88 88),Z3073,Z3073⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z5147 u32 32) u96 96),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1289,(R Z6716 u70 70),Z1289,Z1289⟩,⟨(R u38 Z2350 38),Z7095,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3264,(R Z7594 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z657 79),(R Z5398 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1492,(R Z6815 u116 116),Z1492,Z1492⟩,⟨(R u49 Z2546 49),(R (R Z7174 u82 82) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3553,(R Z7715 u116 116),Z3553,Z3553⟩⟩,⟨⟨Z875,(R (R (R Z5714 u32 32) u96 96) u100 100),Z875,Z875⟩,⟨Z1831,(R (R Z6899 u70 70) u118 118),Z1831,Z1831⟩,⟨Z2870,(R Z7261 u82 82),Z2870,Z2870⟩,⟨Z3774,(R Z7820 u116 116),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4796,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1091,(R Z6238 u88 88),Z1091,Z1091⟩,⟨Z2143,(R Z7023 u70 70),Z2143,Z2143⟩,⟨Z3124,(R Z7523 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z450 65),(R Z5229 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1305,(R Z6734 u88 88),Z1305,Z1305⟩,⟨(R u38 Z2366 38),Z7114,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3323,(R Z7632 u118 118),Z3323,Z3323⟩⟩,⟨⟨Z697,(R (R (R Z5457 u32 32) u96 96) u106 106),Z697,Z697⟩,⟨Z1519,Z6835,Z1519,Z1519⟩,⟨(R u113 Z2635 113),(R Z7201 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3595,(R Z7739 u118 118),Z3595,Z3595⟩⟩,⟨⟨Z960,(R (R Z5751 u32 32) u96 96),Z960,Z960⟩,⟨(R u38 Z1928 38),(R (R Z6916 u70 70) u82 82),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2912,(R (R Z7287 u82 82) u116 116),Z2912,Z2912⟩,⟨Z3849,(R Z7851 u118 118),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z984,Z5970,Z984,Z984⟩,⟨(R u103 Z2009 103),(R Z6959 u70 70),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2984,(R Z7396 u116 116),Z2984,Z2984⟩⟩,⟨⟨Z261,(R Z4865 u100 100),Z261,Z261⟩,⟨Z1174,(R Z6386 u88 88),Z1174,Z1174⟩,⟨Z2230,(R Z7047 u82 82),Z2230,Z2230⟩,⟨Z3210,(R Z7546 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z555 79),Z5307,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1389,(R Z6756 u82 82),Z1389,Z1389⟩,⟨(R Z2479 u44 44),Z7136,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3417,(R Z7658 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5548 u90 90) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6863,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2738 113),(R Z7223 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3697,(R Z7773 u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4470 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1025,(R Z6054 u70 70),Z1025,Z1025⟩,⟨(R u38 Z2044 38),(R Z6986 u70 70),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z3024 63),(R Z7487 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z353,Z5084,Z353,Z353⟩,⟨Z1205,Z6578,Z1205,Z1205⟩,⟨Z2329,(R Z7082 u88 88),Z2329,Z2329⟩,⟨(R u63 Z3247 63),Z7571,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z5352 u32 32) u96 96),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1452,(R Z6798 u88 88),Z1452,Z1452⟩,⟨(R u113 Z2531 113),Z7157,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3498,(R Z7686 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5656 u32 32) u96 96) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1788 u39 39),(R Z6886 u70 70),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u63 Z2815 63),(R (R Z7246 u82 82) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3756,(R Z7801 u118 118),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4765,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1077,(R Z6163 u118 118),Z1077,Z1077⟩,⟨Z2104,(R Z7008 u70 70),Z2104,Z2104⟩,⟨(R Z3094 u44 44),(R (R Z7509 u88 88) u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z5174 u106 106),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1293,(R Z6721 u70 70),Z1293,Z1293⟩,⟨Z2354,Z7099,Z2354,Z2354⟩,⟨(R u63 Z3269 63),Z7599,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z669,(R Z5402 u106 106),Z669,Z669⟩,⟨Z1496,Z6820,Z1496,Z1496⟩,⟨(R u49 Z2550 49),(R Z7178 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3569,(R Z7721 u118 118),Z3569,Z3569⟩⟩,⟨⟨Z888,(R (R (R Z5734 u32 32) u96 96) u106 106),Z888,Z888⟩,⟨(R Z1840 u44 44),(R (R (R Z6903 u70 70) u82 82) u88 88),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2878,(R Z7266 u82 82),Z2878,Z2878⟩,⟨Z3799,(R Z7828 u118 118),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4816 u90 90) u100 100),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1095,(R Z6282 u116 116),Z1095,Z1095⟩,⟨Z2153,(R (R Z7031 u70 70) u116 116),Z2153,Z2153⟩,⟨(R u127 Z3151 127),(R (R Z7528 u88 88) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z5247 u32 32) u96 96),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1310,Z6738,Z1310,Z1310⟩,⟨Z2378,Z7118,Z2378,Z2378⟩,⟨Z3328,Z7636,Z3328,Z3328⟩⟩,⟨⟨Z709,(R (R Z5461 u32 32) u96 96),Z709,Z709⟩,⟨Z1535,Z6839,Z1535,Z1535⟩,⟨Z2655,(R (R Z7205 u82 82) u88 88),Z2655,Z2655⟩,⟨Z3620,(R Z7745 u116 116),Z3620,Z3620⟩⟩,⟨⟨Z966,(R (R Z5772 u100 100) u106 106),Z966,Z966⟩,⟨(R u38 Z1932 38),(R Z6937 u70 70),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2929 49),(R (R Z7291 u82 82) u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z972,(R Z5849 u106 106),Z972,Z972⟩,⟨(R u38 Z1937 38),(R (R Z6947 u70 70) u88 88),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2947 113),(R Z7310 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4838 u32 32) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),Z6302,(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118)⟩,⟨(R Z2159 u44 44),(R (R Z7036 u70 70) u118 118),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3164 127),(R Z7533 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z5264 u32 32) u96 96),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1363,(R Z6745 u116 116),Z1363,Z1363⟩,⟨(R Z2398 u102 102),Z7124,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3357,Z7642,Z3357,Z3357⟩⟩,⟨⟨(R Z719 u70 70),(R (R (R Z5521 u32 32) u90 90) u96 96),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6846 u118 118),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2667,(R (R Z7211 u82 82) u88 88),Z2667,Z2667⟩,⟨Z3642,(R Z7752 u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4210 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z989,Z6006,Z989,Z989⟩,⟨(R u103 Z2019 103),(R Z6972 u70 70),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2990,(R (R Z7409 u88 88) u118 118),Z2990,Z2990⟩⟩,⟨⟨Z300,Z4901,Z300,Z300⟩,⟨Z1183,Z6414,Z1183,Z1183⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z7054 u88 88),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3222,(R Z7553 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z5313 u90 90),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1396,(R Z6763 u82 82),Z1396,Z1396⟩,⟨(R Z2504 u111 111),(R Z7143 u118 118),(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3454,Z7666,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5571 u90 90) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6870,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2750 u118 118),(R Z7228 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3710,(R Z7780 u118 118),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4536 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1053,(R (R Z6090 u70 70) u116 116),Z1053,Z1053⟩,⟨Z2049,(R Z6992 u70 70),Z2049,Z2049⟩,⟨(R u127 Z3050 127),(R Z7494 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z375,(R (R (R Z5104 u32 32) u90 90) u96 96),Z375,Z375⟩,⟨Z1273,(R Z6666 u118 118),Z1273,Z1273⟩,⟨(R Z2342 u111 111),(R Z7087 u88 88),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3253 127),(R Z7585 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5369 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1478,(R (R Z6804 u88 88) u118 118),Z1478,Z1478⟩,⟨(R u113 Z2538 113),(R Z7167 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3521,Z7693,Z3521,Z3521⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5662 u32 32) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1819,(R Z6891 u70 70),Z1819,Z1819⟩,⟨(R u127 (R u103 Z2846 103) 127),(R Z7251 u82 82),(R u127 (R u103 Z2846 103) 127),(R u127 (R u103 Z2846 103) 127)⟩,⟨Z3762,Z7807,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4779,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1083,(R Z6186 u82 82),Z1083,Z1083⟩,⟨Z2128,(R (R Z7014 u70 70) u118 118),Z2128,Z2128⟩,⟨Z3101,(R Z7515 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z434 65),Z5189,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1298,(R Z6727 u70 70),Z1298,Z1298⟩,⟨(R u38 Z2359 38),Z7106,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3293 127),(R Z7609 u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z689,Z5414,Z689,Z689⟩,⟨Z1506,(R Z6826 u116 116),Z1506,Z1506⟩,⟨(R u49 Z2595 49),(R (R Z7188 u82 82) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3579,(R (R Z7730 u116 116) u118 118),Z3579,Z3579⟩⟩,⟨⟨Z941,(R (R Z5740 u32 32) u96 96),Z941,Z941⟩,⟨(R u38 Z1880 38),(R (R Z6908 u70 70) u82 82),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2885,(R Z7274 u82 82),Z2885,Z2885⟩,⟨Z3828,(R Z7837 u116 116),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3876,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z976,Z5865,Z976,Z976⟩,⟨(R u38 Z1941 38),(R (R Z6951 u70 70) u88 88),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2956 113),(R Z7340 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4854 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1129,(R Z6342 u118 118),Z1129,Z1129⟩,⟨Z2204,(R Z7040 u82 82),Z2204,Z2204⟩,⟨Z3194,(R Z7538 u88 88),Z3194,Z3194⟩⟩,⟨⟨Z512,(R (R Z5270 u100 100) u106 106),Z512,Z512⟩,⟨Z1370,(R Z6749 u82 82),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7128,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3393,Z7646,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5536 u32 32) u90 90) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6853 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2673,(R Z7215 u82 82),Z2673,Z2673⟩,⟨Z3651,Z7758,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4270 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z6026,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z6978 u70 70),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R Z3012 u106 106),(R Z7442 u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z334 79),(R Z5063 u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1189,(R Z6486 u118 118),Z1189,Z1189⟩,⟨Z2300,(R Z7066 u118 118),Z2300,Z2300⟩,⟨(R Z3228 u118 118),(R (R Z7561 u88 88) u116 116),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z5333 u90 90) u106 106),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1418 u12 12),Z6778,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u49 Z2518 49),(R Z7149 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3465,Z7672,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z752 79),(R Z5583 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z6878 u116 116),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨Z2766,(R Z7234 u82 82),Z2766,Z2766⟩,⟨Z3721,(R Z7792 u118 118),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4550 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1064,Z6106,Z1064,Z1064⟩,⟨(R u103 Z2066 103),(R (R Z6998 u70 70) u116 116),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u127 Z3063 127),(R Z7500 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z379,(R (R (R Z5141 u32 32) u96 96) u106 106),Z379,Z379⟩,⟨(R Z1285 u90 90),(R Z6710 u118 118),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2347 u111 111),(R (R Z7092 u88 88) u116 116),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3259 127),Z7589,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5375 u100 100) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1482,Z6810,Z1482,Z1482⟩,⟨(R u49 Z2543 49),(R Z7171 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3536,(R Z7702 u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5711 u32 32) u96 96) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1825,(R Z6895 u70 70),Z1825,Z1825⟩,⟨(R u127 (R u103 Z2852 103) 127),(R Z7256 u82 82),(R u127 (R u103 Z2852 103) 127),(R u127 (R u103 Z2852 103) 127)⟩,⟨Z3767,(R Z7816 u116 116),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4788 u32 32) u96 96),Z160,Z160⟩,⟨Z1088,(R Z6210 u82 82),Z1088,Z1088⟩,⟨(R Z2134 u106 106),(R (R Z7019 u70 70) u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u108 Z3113 108),(R (R Z7520 u88 88) u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5224 u32 32) u90 90) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1302,(R Z6731 u82 82),Z1302,Z1302⟩,⟨(R u38 Z2363 38),Z7110,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3318,(R Z7620 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z694,(R (R Z5432 u32 32) u96 96),Z694,Z694⟩,⟨Z1510,Z6830,Z1510,Z1510⟩,⟨(R u113 Z2632 113),(R Z7193 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3589,Z7734,Z3589,Z3589⟩⟩,⟨⟨Z951,(R (R Z5748 u32 32) u96 96),Z951,Z951⟩,⟨(R Z1922 u102 102),(R (R Z6913 u70 70) u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7279 u82 82),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3842,(R Z7841 u116 116),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z981,Z5958,Z981,Z981⟩,⟨(R u103 Z2004 103),(R (R (R Z6956 u70 70) u88 88) u116 116),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2977,Z7369,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4858 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1167,(R Z6366 u88 88),Z1167,Z1167⟩,⟨(R u108 Z2219 108),(R Z7044 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3202,(R (R Z7543 u88 88) u116 116),Z3202,Z3202⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5295 u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1381,(R Z6753 u82 82),Z1381,Z1381⟩,⟨(R Z2476 u44 44),Z7133,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3412,Z7651,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5540 u32 32) u90 90) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6860 u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2706 49),(R Z7219 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3658,(R (R Z7766 u116 116) u118 118),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4378 u32 32) u90 90) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z6042 u70 70),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u38 Z2041 38),(R Z6982 u70 70),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7477 u118 118),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z343 79),Z5072,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1198,(R Z6562 u118 118),Z1198,Z1198⟩,⟨Z2326,(R Z7079 u116 116),Z2326,Z2326⟩,⟨(R u63 Z3234 63),(R (R Z7565 u88 88) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z5339 u90 90),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨(R u76 Z1440 76),(R Z6795 u88 88),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u113 Z2527 113),Z7154,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3493,(R Z7683 u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5605 u32 32) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1765,(R Z6882 u116 116),Z1765,Z1765⟩,⟨(R u38 Z2773 38),(R Z7238 u82 82),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3735,(R Z7796 u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4753,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1074,Z6139,Z1074,Z1074⟩,⟨Z2086,(R Z7005 u70 70),Z2086,Z2086⟩,⟨Z3082,(R Z7504 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z5150 u100 100) u106 106),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1290,(R (R Z6717 u70 70) u88 88),Z1290,Z1290⟩,⟨Z2351,Z7096,Z2351,Z2351⟩,⟨(R u63 Z3265 63),(R Z7595 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5399 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1493,Z6817,Z1493,Z1493⟩,⟨(R u49 Z2547 49),(R Z7175 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3557,(R Z7716 u118 118),Z3557,Z3557⟩⟩,⟨⟨Z885,(R (R (R Z5715 u32 32) u96 96) u100 100),Z885,Z885⟩,⟨Z1834,(R Z6900 u70 70),Z1834,Z1834⟩,⟨Z2871,(R (R Z7262 u82 82) u116 116),Z2871,Z2871⟩,⟨Z3793,(R Z7821 u118 118),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4797,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1092,Z6242,Z1092,Z1092⟩,⟨Z2144,(R (R Z7024 u70 70) u116 116),Z2144,Z2144⟩,⟨(R u63 Z3127 63),(R Z7524 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z5231 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1306,Z6735,Z1306,Z1306⟩,⟨Z2367,(R Z7115 u116 116),Z2367,Z2367⟩,⟨Z3324,Z7633,Z3324,Z3324⟩⟩,⟨⟨Z703,(R (R Z5458 u32 32) u96 96),Z703,Z703⟩,⟨Z1520,(R Z6836 u116 116),Z1520,Z1520⟩,⟨(R u113 Z2636 113),(R (R Z7202 u82 82) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3596,Z7740,Z3596,Z3596⟩⟩,⟨⟨Z961,(R (R Z5752 u32 32) u96 96),Z961,Z961⟩,⟨(R u38 Z1929 38),(R Z6925 u70 70),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2920 49),(R (R Z7288 u82 82) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3854,(R (R Z7852 u116 116) u118 118),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4008 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z985,Z5978,Z985,Z985⟩,⟨(R u103 Z2010 103),(R Z6961 u70 70),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2986,(R Z7397 u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u38 Z262 38),(R Z4866 u100 100),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1176 u88 88),(R (R Z6390 u88 88) u116 116),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2235,(R Z7049 u82 82),Z2235,Z2235⟩,⟨Z3213,(R Z7548 u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z557 79),Z5308,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1390,(R Z6757 u82 82),Z1390,Z1390⟩,⟨(R u108 Z2491 108),Z7137,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3418,Z7659,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5550 u90 90) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6865,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2739 113),(R (R Z7224 u82 82) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3699,Z7775,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4472 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1046,(R Z6062 u70 70),Z1046,Z1046⟩,⟨(R u38 Z2045 38),(R Z6988 u70 70),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u63 Z3025 63),(R Z7488 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z365,(R (R Z5091 u32 32) u96 96),Z365,Z365⟩,⟨Z1235,(R Z6594 u118 118),Z1235,Z1235⟩,⟨Z2330,(R Z7083 u88 88),Z2330,Z2330⟩,⟨(R u127 Z3248 127),(R Z7575 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z618,Z5359,Z618,Z618⟩,⟨Z1468,(R Z6799 u88 88),Z1468,Z1468⟩,⟨(R u113 Z2533 113),Z7159,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3500,(R Z7687 u118 118),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5658 u32 32) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1789,(R (R Z6887 u70 70) u88 88),Z1789,Z1789⟩,⟨(R u127 Z2834 127),(R Z7247 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3758,Z7802,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4766,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1079,(R Z6170 u82 82),Z1079,Z1079⟩,⟨Z2105,(R Z7009 u70 70),Z2105,Z2105⟩,⟨(R Z3095 u44 44),(R (R Z7510 u88 88) u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z406,(R Z5176 u106 106),Z406,Z406⟩,⟨Z1294,(R Z6722 u70 70),Z1294,Z1294⟩,⟨Z2355,Z7100,Z2355,Z2355⟩,⟨(R u63 Z3270 63),Z7601,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z671,Z5408,Z671,Z671⟩,⟨Z1497,Z6821,Z1497,Z1497⟩,⟨(R u49 Z2551 49),(R Z7180 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3572,Z7722,Z3572,Z3572⟩⟩,⟨⟨Z889,(R (R (R Z5735 u32 32) u96 96) u106 106),Z889,Z889⟩,⟨(R Z1843 u44 44),(R (R Z6904 u70 70) u82 82),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2880,(R (R Z7269 u82 82) u116 116),Z2880,Z2880⟩,⟨Z3813,Z7829,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4819 u90 90) u106 106),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1096,(R Z6286 u118 118),Z1096,Z1096⟩,⟨Z2154,(R (R Z7032 u70 70) u118 118),Z2154,Z2154⟩,⟨(R u127 Z3152 127),(R (R Z7529 u88 88) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z481 u12 12),(R (R (R Z5258 u32 32) u96 96) u100 100),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1311,Z6739,Z1311,Z1311⟩,⟨Z2384,Z7119,Z2384,Z2384⟩,⟨Z3335,Z7637,Z3335,Z3335⟩⟩,⟨⟨Z710,(R (R Z5462 u32 32) u96 96),Z710,Z710⟩,⟨Z1536,Z6840,Z1536,Z1536⟩,⟨Z2656,(R (R Z7206 u82 82) u88 88),Z2656,Z2656⟩,⟨Z3632,(R Z7746 u118 118),Z3632,Z3632⟩⟩,⟨⟨Z967,(R (R Z5773 u100 100) u106 106),Z967,Z967⟩,⟨(R u38 Z1933 38),(R (R Z6943 u70 70) u116 116),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2932 49),(R (R Z7292 u82 82) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z973,(R Z5850 u106 106),Z973,Z973⟩,⟨(R u38 Z1938 38),(R (R Z6948 u70 70) u88 88),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2952 113),(R (R Z7317 u88 88) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4849 u32 32) u96 96) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),Z6310,(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨(R Z2162 u44 44),(R Z7037 u82 82),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3166 127),(R Z7535 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z5265 u32 32) u96 96),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1364,(R Z6746 u118 118),Z1364,Z1364⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z7125 u116 116),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3359,Z7643,Z3359,Z3359⟩⟩,⟨⟨(R Z721 u70 70),(R Z5528 u90 90),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R Z1550 u96 96),Z6847,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2669,(R (R (R Z7212 u82 82) u88 88) u116 116),Z2669,Z2669⟩,⟨Z3644,Z7753,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4212 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z990,Z6014,Z990,Z990⟩,⟨(R u103 Z2022 103),(R Z6973 u70 70),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2991,(R Z7410 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u15 Z308 15),Z4902,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1185,(R Z6438 u116 116),Z1185,Z1185⟩,⟨(R u108 (R u76 Z2287 76) 108),Z7058,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R Z3224 u118 118),(R (R Z7554 u88 88) u116 116),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z5316 u32 32) u96 96),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1398,(R Z6765 u88 88),Z1398,Z1398⟩,⟨(R u49 Z2511 49),Z7144,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3455,Z7669,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z748 79),(R Z5577 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1712,(R Z6871 u116 116),Z1712,Z1712⟩,⟨(R u38 Z2756 38),(R Z7229 u82 82),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3716,Z7781,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z4540 u32 32) u96 96),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1057,(R (R Z6094 u70 70) u118 118),Z1057,Z1057⟩,⟨Z2050,(R Z6993 u70 70),Z2050,Z2050⟩,⟨(R u127 Z3051 127),(R Z7497 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z376,(R Z5111 u90 90),Z376,Z376⟩,⟨Z1274,(R Z6694 u118 118),Z1274,Z1274⟩,⟨(R Z2343 u111 111),(R Z7088 u88 88),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3254 127),(R Z7586 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5370 u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1479,(R Z6805 u88 88),Z1479,Z1479⟩,⟨(R u113 Z2540 113),(R Z7168 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3524,(R Z7694 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5665 u100 100) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1821,(R Z6892 u70 70),Z1821,Z1821⟩,⟨(R u127 Z2847 127),(R Z7253 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3763,(R Z7813 u118 118),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z139,Z4780,Z139,Z139⟩,⟨Z1085,(R Z6194 u82 82),Z1085,Z1085⟩,⟨(R Z2130 u106 106),(R Z7015 u70 70),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u108 Z3107 108),(R Z7516 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z437 65),(R Z5194 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1299,(R (R Z6728 u70 70) u116 116),Z1299,Z1299⟩,⟨Z2360,Z7107,Z2360,Z2360⟩,⟨(R u127 Z3295 127),Z7611,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z690,Z5415,Z690,Z690⟩,⟨Z1507,(R Z6827 u118 118),Z1507,Z1507⟩,⟨(R u49 Z2596 49),(R Z7189 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3582,(R Z7731 u116 116),Z3582,Z3582⟩⟩,⟨⟨Z948,(R (R Z5743 u32 32) u96 96),Z948,Z948⟩,⟨(R Z1897 u39 39),(R (R Z6909 u70 70) u82 82),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R (R Z2906 u116 116) u118 118),(R (R Z7275 u82 82) u116 116),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩,⟨Z3829,(R Z7838 u118 118),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3877,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z977,Z5868,Z977,Z977⟩,⟨(R u38 Z1942 38),(R (R Z6952 u70 70) u88 88),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2958 113),Z7356,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4855 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1130,(R Z6350 u88 88),Z1130,Z1130⟩,⟨(R Z2212 u44 44),(R Z7041 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3195,(R Z7539 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z531 15),(R Z5273 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1371,(R (R Z6750 u82 82) u88 88),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7129,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3395,Z7648,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5537 u32 32) u90 90) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6854 u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2700,(R Z7216 u82 82),Z2700,Z2700⟩,⟨Z3652,(R Z7763 u116 116),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4272 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z6027,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R Z6979 u70 70) u116 116),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R Z3013 u90 90),(R Z7459 u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),(R Z5066 u106 106),(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,⟨Z1192,Z6534,Z1192,Z1192⟩,⟨Z2312,Z7067,Z2312,Z2312⟩,⟨(R Z3229 u118 118),(R (R Z7562 u88 88) u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z5335 u90 90),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R (R Z1420 u12 12) u32 32),(R Z6791 u118 118),(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,⟨(R u49 Z2524 49),(R Z7150 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3488,Z7674,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5598 u32 32) u96 96) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z6879 u118 118),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u38 Z2767 38),(R (R Z7235 u82 82) u116 116),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3722,Z7793,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4552 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1070,(R Z6114 u88 88),Z1070,Z1070⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z6999 u70 70) u118 118),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z3068,(R Z7501 u88 88),Z3068,Z3068⟩⟩,⟨⟨Z386,(R (R Z5144 u32 32) u96 96),Z386,Z386⟩,⟨(R Z1286 u90 90),(R Z6713 u70 70),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2348,(R (R Z7093 u88 88) u118 118),Z2348,Z2348⟩,⟨(R u127 Z3261 127),Z7590,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z5378 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1490,Z6812,Z1490,Z1490⟩,⟨(R u49 Z2544 49),(R Z7172 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3542,Z7704,Z3542,Z3542⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5712 u32 32) u96 96) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1828,(R Z6897 u70 70),Z1828,Z1828⟩,⟨Z2859,(R Z7257 u82 82),Z2859,Z2859⟩,⟨Z3771,(R Z7817 u118 118),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4789 u100 100),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1089,(R (R Z6222 u82 82) u116 116),Z1089,Z1089⟩,⟨Z2141,(R (R Z7020 u70 70) u118 118),Z2141,Z2141⟩,⟨(R u108 Z3116 108),(R Z7521 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5225 u90 90) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1303,Z6732,Z1303,Z1303⟩,⟨Z2364,Z7111,Z2364,Z2364⟩,⟨Z3319,(R Z7627 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z695,(R (R Z5443 u32 32) u96 96),Z695,Z695⟩,⟨Z1517,Z6831,Z1517,Z1517⟩,⟨(R u113 Z2633 113),(R (R Z7199 u82 82) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3591,Z7737,Z3591,Z3591⟩⟩,⟨⟨Z952,(R (R Z5749 u32 32) u96 96),Z952,Z952⟩,⟨(R u38 Z1925 38),(R (R (R Z6914 u70 70) u82 82) u116 116),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R Z7281 u82 82) u118 118),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,⟨Z3847,(R Z7842 u118 118),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,(R Z5962 u82 82),Z982,Z982⟩,⟨(R u103 Z2006 103),(R (R (R Z6957 u70 70) u88 88) u118 118),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2978,Z7376,Z2978,Z2978⟩⟩,⟨⟨(R u38 Z251 38),(R (R Z4861 u100 100) u106 106),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1168,(R Z6370 u88 88),Z1168,Z1168⟩,⟨(R u108 Z2223 108),(R Z7045 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3203,(R (R Z7544 u88 88) u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5296 u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1382,(R Z6754 u82 82),Z1382,Z1382⟩,⟨(R Z2477 u44 44),(R Z7134 u116 116),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3413,Z7653,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5541 u32 32) u90 90) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6861 u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2707 49),(R Z7220 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3660,(R Z7767 u116 116),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4379 u32 32) u90 90) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R Z6046 u70 70) u88 88),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R u38 Z2042 38),(R Z6984 u70 70),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7484 u118 118),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R (R Z5077 u32 32) u96 96),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1201,Z6566,Z1201,Z1201⟩,⟨Z2327,(R Z7080 u118 118),Z2327,Z2327⟩,⟨(R u63 Z3237 63),(R (R Z7566 u88 88) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z5341 u32 32) u96 96),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z6796 u88 88),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u113 Z2529 113),(R Z7155 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3495,Z7684,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5606 u32 32) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1774,(R Z6883 u118 118),Z1774,Z1774⟩,⟨Z2775,(R Z7244 u82 82),Z2775,Z2775⟩,⟨Z3739,Z7797,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4757 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1075,(R Z6161 u118 118),Z1075,Z1075⟩,⟨Z2089,(R (R Z7006 u70 70) u116 116),Z2089,Z2089⟩,⟨Z3086,(R Z7505 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R Z5152 u100 100),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1291,(R Z6719 u70 70),Z1291,Z1291⟩,⟨Z2352,Z7097,Z2352,Z2352⟩,⟨(R u63 Z3266 63),Z7596,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z5400 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1494,Z6818,Z1494,Z1494⟩,⟨(R u49 Z2548 49),(R Z7176 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3563,Z7717,Z3563,Z3563⟩⟩,⟨⟨Z886,(R (R (R Z5716 u32 32) u96 96) u100 100),Z886,Z886⟩,⟨Z1837,(R (R Z6901 u70 70) u82 82),Z1837,Z1837⟩,⟨Z2872,(R (R Z7263 u82 82) u118 118),Z2872,Z2872⟩,⟨Z3794,Z7822,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4802 u32 32) u96 96),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1093,Z6246,Z1093,Z1093⟩,⟨Z2145,(R (R Z7025 u70 70) u118 118),Z2145,Z2145⟩,⟨(R u63 Z3128 63),(R Z7525 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z459,(R Z5232 u90 90),Z459,Z459⟩,⟨Z1307,Z6736,Z1307,Z1307⟩,⟨(R u38 Z2368 38),(R Z7116 u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3325,Z7634,Z3325,Z3325⟩⟩,⟨⟨Z704,(R (R Z5459 u32 32) u96 96),Z704,Z704⟩,⟨(R Z1526 u32 32),(R Z6837 u118 118),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R Z2645 u116 116),(R (R Z7203 u82 82) u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3602,Z7741,Z3602,Z3602⟩⟩,⟨⟨Z964,(R (R Z5769 u100 100) u106 106),Z964,Z964⟩,⟨(R u38 Z1930 38),(R Z6931 u70 70),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2921 49),(R Z7289 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4146 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z986,Z5990,Z986,Z986⟩,⟨(R u103 Z2013 103),(R Z6964 u70 70),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2987,(R Z7400 u88 88),Z2987,Z2987⟩⟩,⟨⟨(R u38 Z263 38),(R Z4886 u106 106),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1177 u88 88),(R (R Z6394 u88 88) u118 118),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2241 u111 111),(R (R Z7050 u82 82) u116 116),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3215,(R (R Z7549 u88 88) u116 116),Z3215,Z3215⟩⟩,⟨⟨(R u76 Z593 76),Z5309,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1392,(R Z6760 u82 82),Z1392,Z1392⟩,⟨(R u108 Z2492 108),Z7138,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3420,Z7660,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5567 u90 90) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6866 u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2743 113),(R (R Z7225 u82 82) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3703,Z7776,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4516 u32 32) u96 96) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1048,(R Z6070 u70 70),Z1048,Z1048⟩,⟨(R u38 Z2046 38),(R (R Z6989 u70 70) u116 116),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z3037 63),(R Z7489 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z366,(R Z5092 u100 100),Z366,Z366⟩,⟨Z1236,Z6598,Z1236,Z1236⟩,⟨Z2331,(R Z7084 u88 88),Z2331,Z2331⟩,⟨(R u127 Z3249 127),(R Z7576 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z5363 u32 32) u96 96) u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1470,(R Z6800 u88 88),Z1470,Z1470⟩,⟨(R u113 Z2534 113),(R Z7160 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3506,Z7688,Z3506,Z3506⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5659 u32 32) u96 96),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1791 u39 39),(R Z6888 u70 70),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u127 Z2837 127),(R Z7248 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3759,Z7804,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4768,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1080,(R Z6174 u82 82),Z1080,Z1080⟩,⟨Z2107,(R Z7010 u70 70),Z2107,Z2107⟩,⟨(R Z3096 u44 44),(R Z7511 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z414 1),(R Z5177 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1295,(R Z6723 u70 70),Z1295,Z1295⟩,⟨(R u38 Z2356 38),Z7103,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3272 63),(R Z7602 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z676,Z5411,Z676,Z676⟩,⟨Z1499,Z6822,Z1499,Z1499⟩,⟨(R u113 Z2575 113),(R (R Z7185 u82 82) u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3574,(R Z7727 u116 116),Z3574,Z3574⟩⟩,⟨⟨Z917,(R (R (R Z5736 u32 32) u96 96) u106 106),Z917,Z917⟩,⟨(R Z1844 u44 44),(R (R Z6905 u70 70) u82 82),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2882,(R (R Z7270 u82 82) u118 118),Z2882,Z2882⟩,⟨Z3823,(R (R Z7830 u116 116) u118 118),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4822 u90 90),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1102,Z6290,Z1102,Z1102⟩,⟨Z2155,(R Z7033 u70 70),Z2155,Z2155⟩,⟨(R u127 Z3153 127),(R Z7530 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z482 u12 12),(R (R (R Z5261 u32 32) u96 96) u106 106),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1312,Z6740,Z1312,Z1312⟩,⟨Z2390,Z7120,Z2390,Z2390⟩,⟨Z3341,Z7639,Z3341,Z3341⟩⟩,⟨⟨Z713,(R (R Z5463 u32 32) u96 96),Z713,Z713⟩,⟨Z1546,Z6841,Z1546,Z1546⟩,⟨Z2664,(R (R Z7207 u82 82) u88 88),Z2664,Z2664⟩,⟨Z3637,Z7747,Z3637,Z3637⟩⟩,⟨⟨Z969,(R Z5783 u100 100),Z969,Z969⟩,⟨(R u38 Z1934 38),(R (R Z6944 u70 70) u118 118),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2940 113),(R Z7307 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z974,(R Z5851 u106 106),Z974,Z974⟩,⟨(R u38 Z1939 38),(R (R Z6949 u70 70) u88 88),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2953 113),(R Z7319 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4852 u32 32) u96 96) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R Z1127 u70 70) u82 82) u118 118),Z6314,(R (R (R Z1127 u70 70) u82 82) u118 118),(R (R (R Z1127 u70 70) u82 82) u118 118)⟩,⟨Z2189,(R Z7038 u82 82),Z2189,Z2189⟩,⟨Z3175,(R (R Z7536 u88 88) u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z5266 u32 32) u96 96),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1366,Z6747,Z1366,Z1366⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z7126 u118 118),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3375,Z7644,Z3375,Z3375⟩⟩,⟨⟨(R Z722 u70 70),(R (R (R (R Z5532 u32 32) u90 90) u96 96) u100 100),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R (R Z1552 u90 90) u96 96),Z6849,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2670,(R (R (R Z7213 u82 82) u88 88) u118 118),Z2670,Z2670⟩,⟨Z3647,Z7755,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4226 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z995,(R Z6022 u118 118),Z995,Z995⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z6974 u70 70),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2992,Z7413,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z328 79),(R Z5059 u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1186,(R Z6442 u118 118),Z1186,Z1186⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),Z7062,(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨(R Z3225 u118 118),(R (R Z7555 u88 88) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u76 Z602 76),(R (R (R Z5329 u32 32) u90 90) u96 96),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1403,Z6767,Z1403,Z1403⟩,⟨(R u49 Z2514 49),Z7145,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3456,(R Z7670 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z749 79),(R Z5580 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1723 38),(R Z6872 u118 118),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u38 Z2761 38),(R Z7230 u82 82),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3718,(R Z7784 u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4542 u32 32) u96 96),Z88,Z88⟩,⟨Z1058,(R Z6098 u70 70),Z1058,Z1058⟩,⟨(R u103 Z2064 103),(R Z6994 u70 70),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u127 Z3057 127),(R (R Z7498 u88 88) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z377,(R (R Z5127 u32 32) u96 96),Z377,Z377⟩,⟨(R Z1282 u90 90),(R (R Z6702 u116 116) u118 118),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2344 u111 111),(R Z7089 u88 88),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3256 127),Z7587,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5371 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1480,Z6808,Z1480,Z1480⟩,⟨Z2541,Z7169,Z2541,Z2541⟩,⟨Z3525,(R Z7695 u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5699,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1822,(R Z6893 u70 70),Z1822,Z1822⟩,⟨(R u127 (R u103 Z2849 103) 127),(R (R Z7254 u82 82) u116 116),(R u127 (R u103 Z2849 103) 127),(R u127 (R u103 Z2849 103) 127)⟩,⟨Z3764,Z7814,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z141,Z4781,Z141,Z141⟩,⟨Z1086,(R Z6198 u82 82),Z1086,Z1086⟩,⟨(R Z2131 u106 106),(R Z7016 u70 70),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u108 Z3109 108),(R Z7518 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5197 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1300,(R (R Z6729 u70 70) u118 118),Z1300,Z1300⟩,⟨Z2361,Z7108,Z2361,Z2361⟩,⟨(R u127 Z3298 127),Z7612,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z691,Z5417,Z691,Z691⟩,⟨Z1508,Z6828,Z1508,Z1508⟩,⟨(R u49 Z2597 49),(R Z7190 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3585,(R Z7732 u118 118),Z3585,Z3585⟩⟩,⟨⟨Z949,(R (R Z5746 u32 32) u96 96),Z949,Z949⟩,⟨(R u103 Z1911 103),(R (R Z6910 u70 70) u82 82),(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R Z7276 u82 82) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,⟨Z3830,Z7839,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3878,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z979,Z5872,Z979,Z979⟩,⟨(R u38 Z1943 38),(R (R Z6953 u70 70) u88 88),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2965,(R Z7359 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4856 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1153,(R Z6354 u88 88),Z1153,Z1153⟩,⟨(R Z2214 u44 44),(R Z7042 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3200,(R Z7540 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5274 u100 100),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1375,(R Z6751 u82 82),Z1375,Z1375⟩,⟨Z2454,Z7130,Z2454,Z2454⟩,⟨Z3397,(R Z7649 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5538 u32 32) u90 90) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6855,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2701 49),(R Z7217 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3654,(R Z7764 u118 118),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4328 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z6030 u70 70),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z6980 u70 70) u118 118),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R (R Z3014 u90 90) u106 106),Z7460,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z340 79),Z5068,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1194,Z6538,Z1194,Z1194⟩,⟨Z2318,(R Z7068 u88 88),Z2318,Z2318⟩,⟨(R u63 Z3232 63),(R Z7563 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z5336 u90 90),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u76 Z1428 76),Z6792,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u113 Z2525 113),Z7151,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3489,Z7677,Z3489,Z3489⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R (R Z5601 u32 32) u96 96) u106 106),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6880,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2768,(R (R Z7236 u82 82) u118 118),Z2768,Z2768⟩,⟨Z3724,(R (R Z7794 u116 116) u118 118),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4561 u100 100) u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1071,Z6137,Z1071,Z1071⟩,⟨Z2083,(R Z7000 u70 70),Z2083,Z2083⟩,⟨Z3071,(R Z7502 u88 88),Z3071,Z3071⟩⟩,⟨⟨Z397,(R (R Z5145 u32 32) u96 96),Z397,Z397⟩,⟨Z1287,(R (R Z6714 u70 70) u82 82),Z1287,Z1287⟩,⟨Z2349,(R Z7094 u88 88),Z2349,Z2349⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7593,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z5379 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1491,Z6814,Z1491,Z1491⟩,⟨(R u49 Z2545 49),(R Z7173 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3547,(R Z7710 u118 118),Z3547,Z3547⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5713 u32 32) u96 96) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1830,(R (R Z6898 u70 70) u116 116),Z1830,Z1830⟩,⟨Z2860,(R Z7258 u82 82),Z2860,Z2860⟩,⟨Z3773,Z7819,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z164,Z4795,Z164,Z164⟩,⟨Z1090,(R (R Z6226 u82 82) u118 118),Z1090,Z1090⟩,⟨Z2142,(R Z7021 u70 70),Z2142,Z2142⟩,⟨(R Z3119 u116 116),(R Z7522 u88 88),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5228 u90 90) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1304,Z6733,Z1304,Z1304⟩,⟨(R u38 Z2365 38),Z7112,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3320,(R Z7631 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z696,(R (R (R Z5454 u32 32) u96 96) u100 100),Z696,Z696⟩,⟨Z1518,Z6832,Z1518,Z1518⟩,⟨(R u113 Z2634 113),(R (R Z7200 u82 82) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3593,(R Z7738 u116 116),Z3593,Z3593⟩⟩,⟨⟨Z953,(R (R Z5750 u32 32) u96 96),Z953,Z953⟩,⟨(R u38 Z1927 38),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z7282 u82 82),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩,⟨Z3848,(R (R Z7849 u116 116) u118 118),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z983,Z5966,Z983,Z983⟩,⟨(R u103 Z2007 103),(R (R Z6958 u70 70) u88 88),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2981,Z7387,Z2981,Z2981⟩⟩,⟨⟨(R u38 Z256 38),(R Z4864 u100 100),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1171,(R Z6378 u88 88),Z1171,Z1171⟩,⟨(R u108 Z2224 108),(R Z7046 u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3209,(R Z7545 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z550 79),(R Z5297 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1388,(R Z6755 u82 82),Z1388,Z1388⟩,⟨Z2478,(R Z7135 u118 118),Z2478,Z2478⟩,⟨Z3415,(R Z7657 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5544 u90 90) u100 100) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6862,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2719 49),(R Z7221 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3661,(R Z7768 u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4380 u32 32) u90 90) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,(R Z6050 u70 70),Z1023,Z1023⟩,⟨(R u38 Z2043 38),(R Z6985 u70 70),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z3018,(R (R Z7486 u116 116) u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R Z5078 u100 100),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R Z1204 u32 32),Z6570,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2328,Z7081,Z2328,Z2328⟩,⟨(R u63 Z3241 63),Z7567,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z5348,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1447,(R Z6797 u88 88),Z1447,Z1447⟩,⟨(R u113 Z2530 113),(R Z7156 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3496,(R (R Z7685 u116 116) u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R (R Z5653 u32 32) u96 96) u100 100),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1787 u39 39),(R (R Z6884 u70 70) u82 82),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2806,(R (R Z7245 u82 82) u116 116),Z2806,Z2806⟩,⟨Z3741,(R Z7800 u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4758 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1076,(R Z6162 u118 118),Z1076,Z1076⟩,⟨Z2090,(R (R Z7007 u70 70) u118 118),Z2090,Z2090⟩,⟨(R Z3092 u44 44),(R Z7508 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z404 u88 88),(R Z5173 u106 106),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1292,(R Z6720 u70 70),Z1292,Z1292⟩,⟨(R u38 Z2353 38),Z7098,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3267 63),Z7597,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5401 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1495,Z6819,Z1495,Z1495⟩,⟨(R u49 Z2549 49),(R Z7177 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3566,(R Z7720 u116 116),Z3566,Z3566⟩⟩,⟨⟨Z887,(R (R (R Z5733 u32 32) u96 96) u106 106),Z887,Z887⟩,⟨(R Z1839 u44 44),(R (R Z6902 u70 70) u82 82),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2875,(R Z7264 u82 82),Z2875,Z2875⟩,⟨Z3797,(R Z7827 u116 116),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R (R Z4815 u32 32) u90 90) u96 96),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1094,Z6270,Z1094,Z1094⟩,⟨Z2146,(R Z7026 u70 70),Z2146,Z2146⟩,⟨(R u63 Z3140 63),(R Z7527 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z478,(R (R Z5236 u32 32) u96 96),Z478,Z478⟩,⟨Z1308,Z6737,Z1308,Z1308⟩,⟨Z2377,Z7117,Z2377,Z2377⟩,⟨Z3327,Z7635,Z3327,Z3327⟩⟩,⟨⟨Z707,(R (R Z5460 u32 32) u96 96),Z707,Z707⟩,⟨Z1534,Z6838,Z1534,Z1534⟩,⟨Z2652,(R (R Z7204 u82 82) u88 88),Z2652,Z2652⟩,⟨Z3613,Z7744,Z3613,Z3613⟩⟩,⟨⟨Z965,(R (R Z5771 u100 100) u106 106),Z965,Z965⟩,⟨(R u38 Z1931 38),(R (R Z6932 u70 70) u88 88),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2926 49),(R (R (R Z7290 u82 82) u116 116) u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4148 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z987,Z5994,Z987,Z987⟩,⟨(R u103 Z2015 103),(R Z6970 u70 70),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2988,(R Z7407 u88 88),Z2988,Z2988⟩⟩,⟨⟨(R u38 Z267 38),(R Z4888 u106 106),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1179 u88 88),(R Z6398 u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2274 108),(R (R Z7051 u82 82) u118 118),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3216,(R (R Z7550 u88 88) u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u76 Z594 76),Z5310,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1393,(R (R Z6761 u82 82) u116 116),Z1393,Z1393⟩,⟨(R u108 Z2497 108),Z7141,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3451,Z7663,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5568 u90 90) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6867 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2744 113),(R Z7226 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3704,Z7778,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4528 u32 32) u96 96) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1051,(R Z6078 u70 70),Z1051,Z1051⟩,⟨Z2047,(R (R Z6990 u70 70) u118 118),Z2047,Z2047⟩,⟨(R u127 Z3045 127),(R Z7490 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z369,Z5099,Z369,Z369⟩,⟨Z1259,(R Z6618 u116 116),Z1259,Z1259⟩,⟨Z2339,(R Z7085 u88 88),Z2339,Z2339⟩,⟨(R u127 Z3250 127),Z7577,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z5366 u32 32) u96 96) u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1471,(R Z6802 u88 88),Z1471,Z1471⟩,⟨(R u113 Z2535 113),(R Z7161 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3514,Z7689,Z3514,Z3514⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5660 u32 32) u96 96),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u103 Z1808 103),(R Z6889 u70 70),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u127 (R u103 Z2840 103) 127),(R Z7249 u82 82),(R u127 (R u103 Z2840 103) 127),(R u127 (R u103 Z2840 103) 127)⟩,⟨Z3760,(R Z7805 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4773 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1081,(R (R Z6178 u82 82) u88 88),Z1081,Z1081⟩,⟨Z2108,(R Z7012 u70 70),Z2108,Z2108⟩,⟨(R Z3097 u44 44),(R Z7512 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),Z5183,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1296,(R Z6724 u70 70),Z1296,Z1296⟩,⟨(R u38 Z2357 38),(R Z7104 u116 116),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3291 127),Z7604,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z682,Z5412,Z682,Z682⟩,⟨Z1500,Z6823,Z1500,Z1500⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R Z7186 u82 82) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3575,(R Z7728 u118 118),Z3575,Z3575⟩⟩,⟨⟨Z922,(R (R (R Z5737 u32 32) u96 96) u106 106),Z922,Z922⟩,⟨Z1871,(R (R Z6906 u70 70) u82 82),Z1871,Z1871⟩,⟨Z2883,(R Z7271 u82 82),Z2883,Z2883⟩,⟨Z3826,(R Z7831 u116 116),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4823 u90 90),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R Z6294 u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2156,(R (R (R Z7034 u70 70) u116 116) u118 118),Z2156,Z2156⟩,⟨(R u127 Z3154 127),(R Z7531 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z5262 u32 32) u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1341,Z6741,Z1341,Z1341⟩,⟨(R (R Z2395 u102 102) u106 106),Z7121,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3351,(R Z7640 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z716,(R (R Z5466 u100 100) u106 106),Z716,Z716⟩,⟨(R (R Z1547 u90 90) u96 96),Z6844,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2665,(R (R Z7208 u82 82) u88 88),Z2665,Z2665⟩,⟨Z3639,Z7750,Z3639,Z3639⟩⟩,⟨⟨Z970,(R Z5786 u100 100),Z970,Z970⟩,⟨(R u38 Z1935 38),(R Z6945 u70 70),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2943 113),(R Z7308 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26945 ok26945)
