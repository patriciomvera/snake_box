import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s29874 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212048171024) (lf 747678906030800916) (lf 57349)) (node (lf 57728185999399) (lf 117653516222488) (lf 990907373722501202) (lf 57728185999399)) (node (lf 8781650092016033906830) (lf 8855401038958056620110) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 1062957271447494724) (lf 16846315699) (lf 16846315699))) (node (node (lf 110510650499207) (lf 878304193596047406) (lf 91266444738596) (lf 110510650499207)) (node (lf 101716973740181) (lf 9298239962830412316700) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415303) (lf 1004423672310235144) (lf 135804250415303) (lf 135804250415303)) (node (lf 114852675792889672121417788) (lf 134148204068927) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 99516339626131) (lf 131954482479200) (lf 972868784883204134) (lf 99516339626131)) (node (lf 1423205656265465884) (lf 864786792409727022) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 138553297944732) (lf 972858889748545556) (lf 138553297944732) (lf 138553297944732)) (node (lf 3424537) (lf 972852292208787464) (lf 3424537) (lf 3424537))) (node (node (lf 778273) (lf 981863889644453904) (lf 972878681561825336) (lf 778273)) (node (lf 5973286981) (lf 927841584434233398) (lf 5973286981) (lf 5973286981)) (node (lf 13282160193960349040712) (lf 1062972118746890278) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3178841) (lf 1062940778772611084) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597575) (lf 117660831105048) (lf 7748461254658811691028) (lf 1597575)) (node (lf 15772016811) (lf 85767544438812) (lf 15772016811) (lf 15772016811)) (node (lf 925713) (lf 8855419057754612645974) (lf 925713) (lf 925713)) (node (lf 1135041812513980596) (lf 108858631249990) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13624270987) (lf 138550545711171) (lf 118753161871396) (lf 13624270987)) (node (lf 93696104730989123407855638) (lf 900819985864507432) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287332425) (lf 122606686879756) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007727) (lf 1062924286097981448) (lf 1007727) (lf 1007727))) (node (node (lf 14429905047) (lf 702640712344371216) (lf 9002956955159259398182) (lf 14429905047)) (node (lf 11806492703664705568800) (lf 900822192135667770) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942181) (lf 12818284580) (lf 942181) (lf 942181)) (node (lf 3309863) (lf 909801898499457032) (lf 3309863) (lf 3309863))) (node (node (lf 1564823) (lf 85768349646872) (lf 1062958370958917692) (lf 1564823)) (node (lf 110514207752328) (lf 963872580610719802) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040943819) (lf 1004411580500721714) (lf 16040943819) (lf 16040943819)) (node (lf 3195235) (lf 1098979471933243404) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4630814725) (lf 89620667334684) (lf 8117450179329202356244) (lf 4630814725)) (node (lf 16040452263) (lf 6863008536317934354460) (lf 16040452263) (lf 16040452263)) (node (lf 1089990970954113218) (lf 105012487356424) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16443449529) (lf 1062972121162809418) (lf 16443449529) (lf 16443449529))) (node (node (lf 13892722831) (lf 1080966176089964602) (lf 111057654333476) (lf 13892722831)) (node (lf 35737953558553) (lf 105559559241768) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733373595) (lf 115461539381260) (lf 121510733373595) (lf 121510733373595)) (node (lf 1958079) (lf 828737101985251336) (lf 1958079) (lf 1958079))) (node (node (lf 10537361555) (lf 8855220860888101011472) (lf 1098971775352242218) (lf 10537361555)) (node (lf 125357748953282) (lf 963880283500363848) (lf 125357748953282) (lf 125357748953282)) (node (lf 1925283) (lf 120959097602084) (lf 1925283) (lf 1925283)) (node (lf 3277113) (lf 81366276538380) (lf 3277113) (lf 3277113))) (node (node (lf 12953329821) (lf 100067638165528) (lf 1099008059235991612) (lf 12953329821)) (node (lf 1053962173196812426) (lf 981890277923520576) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1957999) (lf 1004421476508172344) (lf 1957999) (lf 1957999)) (node (lf 3342709) (lf 108858631045132) (lf 3342709) (lf 3342709)))) (node (node (node (lf 13355901063) (lf 102265520603176) (lf 972858890352525332) (lf 13355901063)) (node (lf 63225878470707) (lf 8855337961075482624028) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327672078421) (lf 122604673794056) (lf 64327672078421) (lf 64327672078421)) (node (lf 16980598971) (lf 118760074444888) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570256915) (lf 1080977173353726030) (lf 6789167522324991524902) (lf 5570256915)) (node (lf 94905178124558541550600218) (lf 117654187327528) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369947) (lf 134148203995148) (lf 8389369947) (lf 8389369947)) (node (lf 3285391) (lf 747672311913824264) (lf 3285391) (lf 3285391))) (node (node (lf 51131384569869) (lf 864770298930003984) (lf 1062950674377441336) (lf 51131384569869)) (node (lf 127008023109831) (lf 138550545711200) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443613413) (lf 122606687060006) (lf 16443613413) (lf 16443613413)) (node (lf 3342661) (lf 111055640756236) (lf 3342661) (lf 3342661))) (node (node (lf 30239724216359) (lf 102260219002904) (lf 8707854102468317904964) (lf 30239724216359)) (node (lf 761869) (lf 109957605916744) (lf 761869) (lf 761869)) (node (lf 7584194665) (lf 891820484734795844) (lf 7584194665) (lf 7584194665)) (node (lf 734172510832263184) (lf 120953259130892) (lf 734172510832263184) (lf 734172510832263184))))) (node (node (node (node (lf 90119) (lf 107212852920344) (lf 7969741118750436147220) (lf 90119)) (node (lf 57727112224777) (lf 138546787287064) (lf 1098993765584797778) (lf 57727112224777)) (node (lf 647185) (lf 9298239990318203011150) (lf 647185) (lf 647185)) (node (lf 1675407238955417700) (lf 1099000917779185732) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 900799099506311300) (lf 1080959579020197934) (lf 93462515236900) (lf 900799099506311300)) (node (lf 101167217918100) (lf 100067638165544) (lf 101167217918100) (lf 101167217918100)) (node (lf 9076798002144061571270) (lf 1062924286098661384) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224719085) (lf 666607512983797768) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 98966516703378) (lf 79167521751056) (lf 1098969576328626214) (lf 98966516703378)) (node (lf 516151) (lf 981880382318870574) (lf 516151) (lf 516151)) (node (lf 1826911) (lf 81370840555540) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 7305793433487435923464) (lf 3490077) (lf 3490077))) (node (node (lf 778263) (lf 8043744265628499492880) (lf 9003002001051137835064) (lf 778263)) (node (lf 48933166948361) (lf 8855401025763917086774) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282160193960348811304) (lf 882810541734133802) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3359067) (lf 93465468026892) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597587) (lf 131954482479128) (lf 9002839851673342902292) (lf 1597587)) (node (lf 8633913991695749628042) (lf 810743600907665436) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7584096273) (lf 1135026961187078234) (lf 7584096273) (lf 7584096273)) (node (lf 2023655) (lf 1098987173548294214) (lf 2023655) (lf 2023655))) (node (node (lf 909820593553129611) (lf 900827140072210486) (lf 134148203708452) (lf 909820593553129611)) (node (lf 135802102669491) (lf 1080963973643681832) (lf 135802102669491) (lf 135802102669491)) (node (lf 12691792317210438565960) (lf 105015708942348) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2105595) (lf 6789068426640514777096) (lf 2105595) (lf 2105595))) (node (node (lf 48929945329673) (lf 9297861653864642740240) (lf 990883184466690086) (lf 48929945329673)) (node (lf 565315) (lf 102266661765178) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 122608700391460) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359023) (lf 8707809033486695284744) (lf 3359023) (lf 3359023))) (node (node (lf 8191210140627507527822) (lf 102258474024984) (lf 990907372917112892) (lf 8191210140627507527822)) (node (lf 6107553867) (lf 963872581281824826) (lf 6107553867) (lf 6107553867)) (node (lf 15772246187) (lf 1062954527366152242) (lf 15772246187) (lf 15772246187)) (node (lf 3211625) (lf 118753161871372) (lf 3211625) (lf 3211625)))) (node (node (node (lf 107762072748165) (lf 981891931620196380) (lf 8117459186528457113620) (lf 107762072748165)) (node (lf 1581231) (lf 7379535384781250838556) (lf 1581231) (lf 1581231)) (node (lf 8929206034056095482002) (lf 666607518017028104) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153056760913395896) (lf 1004421478253002834) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 13892706439) (lf 1080969474624847936) (lf 1062964968028782628) (lf 13892706439)) (node (lf 1405158271937216536) (lf 109956800512040) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 8191345281055680184474) (lf 118753631862796) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658067521) (lf 972852292208590856) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550627475) (lf 927840488949137424) (lf 1098976173398392882) (lf 12550627475)) (node (lf 125357547602052) (lf 113261777944654) (lf 125357547602052) (lf 125357547602052)) (node (lf 8929278100447367282850) (lf 6980100132) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277117) (lf 882786895388639244) (lf 3277117) (lf 3277117))) (node (node (lf 319523) (lf 113261777895448) (lf 8117477227315245695044) (lf 319523)) (node (lf 893003) (lf 963875879816708160) (lf 893003) (lf 893003)) (node (lf 7449731119) (lf 107764957872188) (lf 7449731119) (lf 7449731119)) (node (lf 3219847) (lf 990902974870536204) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13745036271623) (lf 113262784528424) (lf 8707854076080038838292) (lf 13745036271623)) (node (lf 11289920815357025861650) (lf 8855364982673246896156) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327403610133) (lf 891817738707189768) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846250171) (lf 1062972122102333528) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013707411) (lf 10939531348) (lf 801731997163995174) (lf 12013707411)) (node (lf 855786745484361882) (lf 1080983764853276712) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 68725987057749) (lf 860278798225293332) (lf 68725987057749) (lf 68725987057749)) (node (lf 3211529) (lf 8117333079141820743688) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663780156267462668) (lf 7600959357463881646096) (lf 7969876246530466807864) (lf 85837127663780156267462668)) (node (lf 8486430125394151096454) (lf 7896044233139708969014) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 891817740720455718) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 6979616780) (lf 3293511) (lf 3293511))) (node (node (lf 88859811120682653817520134) (lf 900825483422728216) (lf 9003074065242245660740) (lf 88859811120682653817520134)) (node (lf 7315431437) (lf 963880277863219272) (lf 7315431437) (lf 7315431437)) (node (lf 140753663541484) (lf 1004413780731969604) (lf 140753663541484) (lf 140753663541484)) (node (lf 783715955024183312) (lf 1099008059235991564) (lf 783715955024183312) (lf 783715955024183312))))) (node (node (node (node (lf 1106053) (lf 13087703064) (lf 9002758786880050085908) (lf 1106053)) (node (lf 58827831894059) (lf 1135024762163740696) (lf 1098997064119681112) (lf 58827831894059)) (node (lf 7584096335) (lf 1135024762163740756) (lf 7584096335) (lf 7584096335)) (node (lf 1675407238955302996) (lf 945864779774967878) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 1138699) (lf 109964250480712) (lf 882806686598234148) (lf 1138699)) (node (lf 1499191) (lf 113261777895464) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 1099000913752653832) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513900345131228) (lf 74770817318920) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3691192343) (lf 79170474541072) (lf 8117450189224807006246) (lf 3691192343)) (node (lf 1564855) (lf 1080959575597514798) (lf 1564855) (lf 1564855)) (node (lf 778319) (lf 1099000914557960212) (lf 778319) (lf 778319)) (node (lf 3490079) (lf 8117450172732132589576) (lf 3490079) (lf 3490079))) (node (node (lf 1319055) (lf 1080943082923098128) (lf 945863679390810172) (lf 1319055)) (node (lf 7047028745) (lf 864793388674187322) (lf 7047028745) (lf 7047028745)) (node (lf 7449960491) (lf 1004411579963850794) (lf 7449960491) (lf 7449960491)) (node (lf 3318163) (lf 101159096745996) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 878297595318222876) (lf 945837291111677972) (lf 1409359877)) (node (lf 25841409253391) (lf 837768497206870044) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438020456222141603906) (lf 105013293342740) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781975) (lf 972888583004946506) (lf 16577781975) (lf 16577781975))) (node (node (lf 9887580933094851559428) (lf 100066497658934) (lf 972885277557686308) (lf 9887580933094851559428)) (node (lf 135801968418983) (lf 102260219002920) (lf 135801968418983) (lf 135801968418983)) (node (lf 1794139) (lf 107758515421196) (lf 1794139) (lf 1794139)) (node (lf 2105535) (lf 7748299118475156291592) (lf 2105535) (lf 2105535))) (node (node (lf 84628054252200188107210772) (lf 864770297587630096) (lf 9002812842170206535722) (lf 84628054252200188107210772)) (node (lf 1614019) (lf 927847088434823232) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 111063492804644) (lf 1876163) (lf 1876163)) (node (lf 3522863) (lf 8707836055084459556872) (lf 3522863) (lf 3522863))) (node (node (lf 6509830173) (lf 5637472280) (lf 118754235842620) (lf 6509830173)) (node (lf 58829174300683) (lf 7600959383852160712768) (lf 58829174300683) (lf 58829174300683)) (node (lf 139104396091627) (lf 122607895019576) (lf 139104396091627) (lf 139104396091627)) (node (lf 3244397) (lf 134148203708428) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4765048839) (lf 1080971123422527516) (lf 8707773011286746021908) (lf 4765048839)) (node (lf 16174669969) (lf 7379562406379015110684) (lf 16174669969) (lf 16174669969)) (node (lf 48933972369429) (lf 860278797419986952) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056315) (lf 115455701016658) (lf 2056315) (lf 2056315))) (node (node (lf 1140957193) (lf 109962102210632) (lf 1062968266563715108) (lf 1140957193)) (node (lf 12953526453) (lf 963883575726948392) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 122610311200780) (lf 1810525) (lf 1810525)) (node (lf 2105597) (lf 1098953083654012936) (lf 2105597) (lf 2105597))) (node (node (lf 14698373275) (lf 1080962876280012816) (lf 9002902918560800620594) (lf 14698373275)) (node (lf 98530627489893313900199942) (lf 117659824472148) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047258181) (lf 134153237332004) (lf 7047258181) (lf 7047258181)) (node (lf 3440961) (lf 81370839941132) (lf 3440961) (lf 3440961))) (node (node (lf 1400995) (lf 131953475846168) (lf 8117513256112264724548) (lf 1400995)) (node (lf 5033730061) (lf 1135012667535917120) (lf 5033730061) (lf 5033730061)) (node (lf 16175194287) (lf 122608834625596) (lf 16175194287) (lf 16175194287)) (node (lf 3441021) (lf 972892974139195404) (lf 3441021) (lf 3441021)))) (node (node (node (lf 40133852274697) (lf 119859854393384) (lf 9003074038853966594068) (lf 40133852274697)) (node (lf 102816485367955) (lf 1080949679992766492) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327135043605) (lf 1004413776705437704) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926889558077) (lf 120953259155548) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12013756563) (lf 117658683703382) (lf 7231952430489609371686) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 837768498414829614) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057693) (lf 882786897200971796) (lf 68725987057693) (lf 68725987057693)) (node (lf 3178765) (lf 7231952413996934955016) (lf 3178765) (lf 3178765))) (node (node (lf 87971467575444) (lf 8855337954478412857360) (lf 9002893914660080746552) (lf 87971467575444)) (node (lf 4899528773) (lf 864791189650931766) (lf 4899528773) (lf 4899528773)) (node (lf 16040911047) (lf 1004418176765280294) (lf 16040911047) (lf 16040911047)) (node (lf 3162451) (lf 801731996492808204) (lf 3162451) (lf 3162451))) (node (node (lf 1035927981531652258) (lf 1080969471201902616) (lf 8117540281008563880010) (lf 1035927981531652258)) (node (lf 131405532717255) (lf 1135017065582428232) (lf 131405532717255) (lf 131405532717255)) (node (lf 7718199347) (lf 972885284470063172) (lf 7718199347) (lf 7718199347)) (node (lf 837759150552727568) (lf 882786895388770324) (lf 837759150552727568) (lf 837759150552727568))))) (node (node (node (node (lf 1597573) (lf 109964249595928) (lf 9002812830075578630164) (lf 1597573)) (node (lf 10994736874783047434250) (lf 98966515810332) (lf 1099008059235991656) (lf 10994736874783047434250)) (node (lf 925769) (lf 131948912312404) (lf 925769) (lf 925769)) (node (lf 16980549861) (lf 1004421477447696454) (lf 16980549861) (lf 16980549861))) (node (node (lf 5033271307) (lf 13087703136) (lf 1062950674377408548) (lf 5033271307)) (node (lf 65424767508519) (lf 131953475846184) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106603545) (lf 12818087948) (lf 48934106603545) (lf 48934106603545)) (node (lf 1139548161054703836) (lf 945830694041518088) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12282159251) (lf 810733704497561616) (lf 891803992664358950) (lf 12282159251)) (node (lf 11806208975238779568160) (lf 900819993112412214) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6510321753) (lf 105015306240036) (lf 6510321753) (lf 6510321753)) (node (lf 3260709) (lf 7969885227341442498568) (lf 3260709) (lf 3260709))) (node (node (lf 1269903) (lf 837755296490422296) (lf 1062957271447273532) (lf 1269903)) (node (lf 119310502125705) (lf 900822185693216826) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040960235) (lf 882810542271004722) (lf 16040960235) (lf 16040960235)) (node (lf 3490145) (lf 972878680487821324) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483134469) (lf 878301993364799516) (lf 1062930883168141332) (lf 2483134469)) (node (lf 11745452199) (lf 963869286773473308) (lf 11745452199) (lf 11745452199)) (node (lf 102158438020456222074355730) (lf 107764958093380) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577896633) (lf 111063493050442) (lf 16577896633) (lf 16577896633))) (node (node (lf 5301985295) (lf 1135007172595253302) (lf 1098986069003108388) (lf 5301985295)) (node (lf 9076653869361651826838) (lf 900825483422728232) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825607806998102042) (lf 122608834625548) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2023663) (lf 8707529810309797806088) (lf 2023663) (lf 2023663))) (node (node (lf 1269787) (lf 79171279978512) (lf 882798992432857130) (lf 1269787)) (node (lf 1613893) (lf 1080969475765698624) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 115455096930340) (lf 1892547) (lf 1892547)) (node (lf 3309875) (lf 9003001974662858768392) (lf 3309875) (lf 3309875))) (node (node (lf 4362346513) (lf 131948911853592) (lf 1062970465587003452) (lf 4362346513)) (node (lf 129207314768011) (lf 9298059838636526469184) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175177957) (lf 891817741928415288) (lf 16175177957) (lf 16175177957)) (node (lf 3178869) (lf 107759119400972) (lf 3178869) (lf 3178869)))) (node (node (node (lf 13355786375) (lf 12080930856) (lf 945837292588253204) (lf 13355786375)) (node (lf 16174817425) (lf 9298023790048298139676) (lf 16174817425) (lf 16174817425)) (node (lf 64327135158341) (lf 1004400582565707784) (lf 64327135158341) (lf 64327135158341)) (node (lf 8255135803) (lf 1099000918718709842) (lf 8255135803) (lf 8255135803))) (node (node (lf 1204243) (lf 1135017068199903304) (lf 1098999263142838308) (lf 1204243)) (node (lf 33539064487963) (lf 119852807913512) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332555816989) (lf 129755190755340) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105537) (lf 7231871349203642138632) (lf 2105537) (lf 2105537))) (node (node (lf 33537319477261) (lf 837748701971038224) (lf 9003074055346641010738) (lf 33537319477261)) (node (lf 127007486189767) (lf 117659824554070) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315693605) (lf 1004400584578973734) (lf 7315693605) (lf 7315693605)) (node (lf 3178821) (lf 101158828146700) (lf 3178821) (lf 3178821))) (node (node (lf 10773348921001831055364) (lf 100061195714584) (lf 972885278631592004) (lf 10773348921001831055364)) (node (lf 761925) (lf 927851480844189768) (lf 761925) (lf 761925)) (node (lf 16040911023) (lf 120959097602108) (lf 16040911023) (lf 16040911023)) (node (lf 3383707) (lf 990910671452045324) (lf 3383707) (lf 3383707)))) (node (node (node (lf 79791760605864921497911300) (lf 131954482479144) (lf 882796790993436708) (lf 79791760605864921497911300)) (node (lf 8929061901273753084066) (lf 8855419025868775440412) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 103367511432038939215151126) (lf 972882532000006152) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68726792364093) (lf 1099000919389798492) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 46731190542357) (lf 119859854442586) (lf 8707691956389057855526) (lf 46731190542357)) (node (lf 68723839311901) (lf 6863008546213539004462) (lf 68723839311901) (lf 68723839311901)) (node (lf 8389369885) (lf 909808494965243924) (lf 8389369885) (lf 8389369885)) (node (lf 3277077) (lf 8117396129536604045320) (lf 3277077) (lf 3277077))) (node (node (lf 120956816408724) (lf 8043708236831480463376) (lf 8707773031077955321912) (lf 120956816408724)) (node (lf 7047028807) (lf 900819986669961270) (lf 7047028807) (lf 7047028807)) (node (lf 15503777959) (lf 1004423674323501094) (lf 15503777959) (lf 15503777959)) (node (lf 3342675) (lf 909818389160312844) (lf 3342675) (lf 3342675))) (node (node (lf 31338833174565) (lf 109957605818392) (lf 1062960569982451786) (lf 31338833174565)) (node (lf 1071978770998051014) (lf 113256140800078) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662515) (lf 1004423676336767044) (lf 16443662515) (lf 16443662515)) (node (lf 927831143100301328) (lf 81370840072212) (lf 927831143100301328) (lf 927831143100301328)))))) (node (node (node (node (node (lf 90117) (lf 1080953530431176720) (lf 7231871355800711905300) (lf 90117)) (node (lf 57727112241161) (lf 119852807913496) (lf 8707854110164899299410) (lf 57727112241161)) (node (lf 647241) (lf 981897974907617358) (lf 647241) (lf 647241)) (node (lf 16309182643) (lf 1062972120760156228) (lf 16309182643) (lf 16309182643))) (node (node (lf 110510650499205) (lf 900827139535339566) (lf 1062940778772611108) (lf 110510650499205)) (node (lf 134702591025331) (lf 98967723819048) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311441649815) (lf 105012488110088) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067245805) (lf 134148204068959) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 99516339626117) (lf 138549404860512) (lf 990883183661121574) (lf 99516339626117)) (node (lf 1564735) (lf 8855301942174068244526) (lf 1564735) (lf 1564735)) (node (lf 138553297944732) (lf 990873288258060308) (lf 138553297944732) (lf 138553297944732)) (node (lf 3490073) (lf 990866690986704904) (lf 3490073) (lf 3490073))) (node (node (lf 221207) (lf 79171280338960) (lf 8707836081472738623544) (lf 221207)) (node (lf 7047028805) (lf 927841585239539766) (lf 7047028805) (lf 7047028805)) (node (lf 13282160193960349040680) (lf 1098983323579875366) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3211609) (lf 1098969576328445964) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1204363) (lf 10939531288) (lf 8117396136133673811988) (lf 1204363)) (node (lf 12550758539) (lf 85768349745180) (lf 12550758539) (lf 12550758539)) (node (lf 7584096329) (lf 1080981565830070358) (lf 7584096329) (lf 7584096329)) (node (lf 2023543) (lf 1062958376529264710) (lf 2023543) (lf 2023543))) (node (node (lf 11476885643) (lf 138551552802940) (lf 120952453562404) (lf 11476885643)) (node (lf 93696104730989123407757334) (lf 927841584031383592) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287332377) (lf 105014769303564) (lf 53332287332377) (lf 53332287332377)) (node (lf 1007711) (lf 1098953083653816328) (lf 1007711) (lf 1007711))) (node (node (lf 963870385950048390) (lf 8043483056850111528976) (lf 972868785957175334) (lf 963870385950048390)) (node (lf 12953526433) (lf 927843789899939898) (lf 12953526433) (lf 12953526433)) (node (lf 876647) (lf 14965768228) (lf 876647) (lf 876647)) (node (lf 3162411) (lf 8707773004689676255240) (lf 3162411) (lf 3162411))) (node (node (lf 1826967) (lf 1080949679992307736) (lf 972888576092618812) (lf 1826967)) (node (lf 972888033719779464) (lf 102261024522298) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040943787) (lf 1004418177570586674) (lf 16040943787) (lf 16040943787)) (node (lf 3260771) (lf 107756703416332) (lf 3260771) (lf 3260771)))) (node (node (node (lf 10000343173) (lf 107212853379100) (lf 882786897804951572) (lf 10000343173)) (node (lf 96218744414351) (lf 819740899725983772) (lf 96218744414351) (lf 96218744414351)) (node (lf 981902380672499858) (lf 74773166129160) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17248755897) (lf 1098989367538212938) (lf 17248755897) (lf 17248755897))) (node (node (lf 11745222795) (lf 927848738507571264) (lf 1062960569982205988) (lf 11745222795)) (node (lf 31339772715033) (lf 1080969471201902632) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003407855819) (lf 115455096930316) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445859000902036996286) (lf 74770817515528) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361547) (lf 837768496401563664) (lf 828760194950823986) (lf 10537361547)) (node (lf 109964384813188) (lf 109963243159624) (lf 109964384813188) (lf 109964384813188)) (node (lf 1990851) (lf 120952655151140) (lf 1990851) (lf 1990851)) (node (lf 3359035) (lf 747678904554258444) (lf 3359035) (lf 3359035))) (node (node (lf 12953329809) (lf 102266661453848) (lf 7969885260326791331908) (lf 12953329809)) (node (lf 8634058124478159274122) (lf 105559559405632) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 1004423675531460664) (lf 7584210991) (lf 7584210991)) (node (lf 3252619) (lf 1062958370958917644) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13356032135) (lf 107214866432040) (lf 8707836061681529323540) (lf 13356032135)) (node (lf 11289668611578869858322) (lf 9298059818845317169180) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 51133264076821) (lf 882810539452432392) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846315739) (lf 118754235899992) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570453523) (lf 117660831105108) (lf 765703200144965670) (lf 5570453523)) (node (lf 102816351084699) (lf 1080981565829988392) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241869853) (lf 134155384815628) (lf 6241869853) (lf 6241869853)) (node (lf 3293443) (lf 8707610875103090622472) (lf 3293443) (lf 3293443))) (node (node (lf 85837127537679366701088780) (lf 864770299735310352) (lf 7305793459875714990136) (lf 85837127537679366701088780)) (node (lf 118211393151111) (lf 1135039059573309552) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906676933) (lf 882810541465698342) (lf 15906676933) (lf 15906676933)) (node (lf 3162439) (lf 115454224138252) (lf 3162439) (lf 3162439))) (node (node (lf 30239724199943) (lf 963872580610506776) (lf 9003002007648207601732) (lf 30239724199943)) (node (lf 892941) (lf 1080973869248577608) (lf 892941) (lf 892941)) (node (lf 13577380161132323242088) (lf 1004411581708681284) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 878287698908119056) (lf 1062970465587003404) (lf 878287698908119056) (lf 878287698908119056))))) (node (node (node (node (lf 155655) (lf 13086556184) (lf 8117315071340380995604) (lf 155655)) (node (lf 57728185999369) (lf 981902372551442456) (lf 8707854113463434182744) (lf 57728185999369)) (node (lf 6510207049) (lf 981902372551442516) (lf 6510207049) (lf 6510207049)) (node (lf 1675407238955417684) (lf 909835989198389318) (lf 1675407238955417684) (lf 1675407238955417684))) (node (node (lf 109960357789828) (lf 1080971124630487086) (lf 828760191729549348) (lf 109960357789828)) (node (lf 134152768102578) (lf 102266661453864) (lf 134152768102578) (lf 134152768102578)) (node (lf 8191327264458147414166) (lf 1062972116733624328) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304224719069) (lf 74769206706184) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 98966046916740) (lf 98965710372880) (lf 7453367402570055188518) (lf 98966046916740)) (node (lf 516143) (lf 95663954755630) (lf 516143) (lf 516143)) (node (lf 794719) (lf 1062930883168428052) (lf 794719) (lf 794719)) (node (lf 3522845) (lf 7453367386077380771848) (lf 3522845) (lf 3522845))) (node (node (lf 86441664369572614215221262) (lf 963849491537641488) (lf 1062950674377801784) (lf 86441664369572614215221262)) (node (lf 57729259970569) (lf 981884780768084022) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960214593576) (lf 882798991828877354) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3391835) (lf 828760191729549324) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7158066364012550996100) (lf 138551552344088) (lf 882786895388966932) (lf 7158066364012550996100)) (node (lf 1941675) (lf 6862972507520915324956) (lf 1941675) (lf 1941675)) (node (lf 12396716473472877395984) (lf 9298239996915272777818) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 2023639) (lf 1098987168514957382) (lf 2023639) (lf 2023639))) (node (node (lf 1140957195) (lf 107214598209590) (lf 891820483057057828) (lf 1140957195)) (node (lf 101717107859607) (lf 1135007169977434152) (lf 101717107859607) (lf 101717107859607)) (node (lf 103971162662587912732344344) (lf 122607894986764) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2105591) (lf 666607515668217864) (lf 2105591) (lf 2105591))) (node (node (lf 48932092846101) (lf 98965710503952) (lf 1062940778773151782) (lf 48932092846101)) (node (lf 581699) (lf 1080966177230815290) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 108864469516324) (lf 1892581) (lf 1892581)) (node (lf 3440943) (lf 9002956938666584981512) (lf 3440943) (lf 3440943))) (node (node (lf 1318945) (lf 105557411561496) (lf 115455700910140) (lf 1318945)) (node (lf 7181295691) (lf 1080966172667281466) (lf 7181295691) (lf 7181295691)) (node (lf 1941613) (lf 1062972119552196658) (lf 1941613) (lf 1941613)) (node (lf 3309929) (lf 120952453562380) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1105927) (lf 89620667432988) (lf 8707754996888236507156) (lf 1105927)) (node (lf 1433745) (lf 837755298235498524) (lf 1433745) (lf 1433745)) (node (lf 51133264076883) (lf 1004384089891045384) (lf 51133264076883) (lf 51133264076883)) (node (lf 135256306548920) (lf 990907373118521426) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 13892968591) (lf 1080971125838446656) (lf 1098993765584617508) (lf 13892968591)) (node (lf 106115288719541) (lf 109957605818408) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956933029675162) (lf 122610042732556) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8657969249) (lf 990866690986508296) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698111123) (lf 98965710864400) (lf 7969876243231931924530) (lf 14698111123)) (node (lf 1630279) (lf 981897980544761934) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 129755190755364) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 891794094777597964) (lf 3350935) (lf 3350935))) (node (node (lf 352291) (lf 12080283672) (lf 909834883848290372) (lf 352291)) (node (lf 614413) (lf 8855401031261475225664) (lf 614413) (lf 614413)) (node (lf 16175194347) (lf 107758515421244) (lf 16175194347) (lf 16175194347)) (node (lf 3375485) (lf 111057654333452) (lf 3375485) (lf 3375485)))) (node (node (node (lf 22541666164743) (lf 13086916648) (lf 9003001981259928535060) (lf 22541666164743)) (node (lf 102816619602099) (lf 963856087936303132) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327672045637) (lf 891787499385962504) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846119099) (lf 1098997069152944216) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161191059) (lf 13087014996) (lf 7453286337776762372134) (lf 14161191059)) (node (lf 1126004372998078634) (lf 131948912312360) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332555767837) (lf 1004393986301149204) (lf 53332555767837) (lf 53332555767837)) (node (lf 3293449) (lf 8117369107938839773192) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663781805736230924) (lf 900799095949033488) (lf 8117450199120411656248) (lf 85837127663781805736230924)) (node (lf 8486466154191170060422) (lf 837769592691966006) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 1004411579695415334) (lf 7047274567) (lf 7047274567)) (node (lf 3342663) (lf 129749620129804) (lf 3342663) (lf 3342663))) (node (node (lf 127005875364007) (lf 105558753935384) (lf 972886378143219782) (lf 127005875364007)) (node (lf 7315628045) (lf 981894676372734024) (lf 7315628045) (lf 7315628045)) (node (lf 1990771) (lf 945863686705791044) (lf 1990771) (lf 1990771)) (node (lf 878297594512916496) (lf 747678904554389524) (lf 878297594512916496) (lf 878297594512916496))))) (node (node (node (node (lf 1138821) (lf 107214597963800) (lf 9002776801278559600660) (lf 1138821)) (node (lf 58827831861259) (lf 119853210615832) (lf 9003074076237361938520) (lf 58827831861259)) (node (lf 6510206993) (lf 119853210615892) (lf 6510206993) (lf 6510206993)) (node (lf 16980549875) (lf 1004418178912763974) (lf 16980549875) (lf 16980549875))) (node (node (lf 1006739467) (lf 117660831875158) (lf 972878680487821348) (lf 1006739467)) (node (lf 31339772796967) (lf 12080283688) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 105013292728332) (lf 1777753) (lf 1777753)) (node (lf 1153060609606975724) (lf 882780298318807048) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5838675991) (lf 79171279847440) (lf 882796793409601574) (lf 5838675991)) (node (lf 1564847) (lf 1135002771931267118) (lf 1564847) (lf 1564847)) (node (lf 1827035) (lf 105014500835364) (lf 1827035) (lf 1827035)) (node (lf 3178789) (lf 882780300735184904) (lf 3178789) (lf 3178789))) (node (node (lf 1564833) (lf 1134986279256850448) (lf 972885277557686332) (lf 1564833)) (node (lf 57730333745161) (lf 864793389479493690) (lf 57730333745161) (lf 57730333745161)) (node (lf 8255266859) (lf 972882534281707562) (lf 8255266859) (lf 8255266859)) (node (lf 3375457) (lf 882806686598234124) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483101701) (lf 98966986522652) (lf 972858889278554132) (lf 2483101701)) (node (lf 61026049810471) (lf 864790094971142172) (lf 61026049810471) (lf 61026049810471)) (node (lf 102157552558725185994768402) (lf 105014769737770) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781943) (lf 972888576562495562) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140973575) (lf 107214598307894) (lf 990899676335603748) (lf 1140973575)) (node (lf 7010591510958326464662) (lf 102261024309288) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398278219) (lf 122608700391436) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056439) (lf 7969660047360073564168) (lf 2056439) (lf 2056439))) (node (node (lf 84628054252196339615170568) (lf 900799095143464976) (lf 828755796904312874) (lf 84628054252196339615170568)) (node (lf 1630403) (lf 105565196550208) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 111057050353700) (lf 1876131) (lf 1876131)) (node (lf 3162419) (lf 9002983960264349253640) (lf 3162419) (lf 3162419))) (node (node (lf 2214797329) (lf 117653515862040) (lf 1062968266563715132) (lf 2214797329)) (node (lf 99740291233317385788735498) (lf 900825484228100160) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177963) (lf 882810542673657912) (lf 16175177963) (lf 16175177963)) (node (lf 3285391) (lf 909834881834975244) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597689991) (lf 1134996726765027356) (lf 9002920916466635718676) (lf 9597689991)) (node (lf 1581201) (lf 864776895999770652) (lf 1581201) (lf 1581201)) (node (lf 51132995625029) (lf 1004393985495842824) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615707) (lf 1062964968028889170) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956873) (lf 109962102308936) (lf 1098997064119549988) (lf 9731956873)) (node (lf 105565532897460) (lf 113256140750888) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332555817045) (lf 12818645004) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249050865) (lf 6272640657369000624136) (lf 17249050865) (lf 17249050865))) (node (node (lf 8043618171440365453450) (lf 1135006071808557072) (lf 9002956961756329164850) (lf 8043618171440365453450)) (node (lf 98531217785703672605851654) (lf 12080382036) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258149) (lf 134148203995172) (lf 7047258149) (lf 7047258149)) (node (lf 3506497) (lf 1062930883167813644) (lf 3506497) (lf 3506497))) (node (node (lf 1466531) (lf 138550545711128) (lf 945863680867319876) (lf 1466531)) (node (lf 7315628107) (lf 9298239982621621616704) (lf 7315628107) (lf 7315628107)) (node (lf 16040943823) (lf 122609103093820) (lf 16040943823) (lf 16040943823)) (node (lf 3506557) (lf 115455700910092) (lf 3506557) (lf 3506557)))) (node (node (node (lf 40134926016521) (lf 10939531304) (lf 765703198936973348) (lf 40134926016521)) (node (lf 133603213615283) (lf 1134992876326518812) (lf 133603213615283) (lf 133603213615283)) (node (lf 1761367) (lf 945860934235734024) (lf 1761367) (lf 1761367)) (node (lf 70926889492541) (lf 1062970465587028060) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14161240211) (lf 117660831187030) (lf 7305739406784581795878) (lf 14161240211)) (node (lf 35738222026781) (lf 864790096179101742) (lf 35738222026781) (lf 35738222026781)) (node (lf 8389369941) (lf 1004410478975811604) (lf 8389369941) (lf 8389369941)) (node (lf 3244301) (lf 7305739390291907379208) (lf 3244301) (lf 3244301))) (node (node (lf 990879889489084564) (lf 9298059812248247402512) (lf 7969885253729721565240) (lf 990879889489084564)) (node (lf 57729259987013) (lf 864791190456238134) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 972882534013272102) (lf 16040911015) (lf 16040911015)) (node (lf 3195219) (lf 828753594659684364) (lf 3195219) (lf 3195219))) (node (node (lf 1035923583015338118) (lf 1135012667535654936) (lf 972888577166475338) (lf 1035923583015338118)) (node (lf 113813078204559) (lf 9298239987019668127816) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 972885278027612228) (lf 16577896691) (lf 16577896691)) (node (lf 864780748316999696) (lf 945837291111481364) (lf 864780748316999696) (lf 864780748316999696))))) (node (node (node (node (lf 1138823) (lf 113262784528408) (lf 7231952420594004721684) (lf 1138823)) (node (lf 10994736881380117200906) (lf 837755296490520604) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 598033) (lf 138546787385428) (lf 598033) (lf 598033)) (node (lf 16980549813) (lf 990900776048754758) (lf 16980549813) (lf 16980549813))) (node (node (lf 5033517067) (lf 131953476264048) (lf 1098979471933243428) (lf 5033517067)) (node (lf 65424633258023) (lf 138550545711144) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287348809) (lf 6375637004) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153060609204256988) (lf 972852292208394248) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 14429642899) (lf 6862891436130552741904) (lf 7748542329347709157414) (lf 14429642899)) (node (lf 11806492703664705601592) (lf 100067638411318) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 106390194929471084095537184) (lf 122607492284452) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3309861) (lf 891787499989942280) (lf 3309861) (lf 3309861))) (node (node (lf 1564827) (lf 864776894657298456) (lf 1098986069003108412) (lf 1564827)) (node (lf 119310502109321) (lf 8855337977568157040698) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846266603) (lf 882803389875388466) (lf 16846266603) (lf 16846266603)) (node (lf 3514795) (lf 990893079265738764) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 864780749122306076) (lf 1098959680723976212) (lf 4630618117)) (node (lf 11745452175) (lf 98966516269084) (lf 11745452175) (lf 11745452175)) (node (lf 133605361377491) (lf 122608834625599) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577667257) (lf 111057654505546) (lf 16577667257) (lf 16577667257))) (node (node (lf 9731956875) (lf 864793393975787578) (lf 108858631045156) (lf 9731956875)) (node (lf 9076653868811560468630) (lf 927847081589604392) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439179) (lf 111063492804620) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023647) (lf 9002677715489687502856) (lf 2023647) (lf 2023647))) (node (node (lf 3959660571) (lf 1080943082922639376) (lf 9002893906963499352106) (lf 3959660571)) (node (lf 5704851525) (lf 1135012671294242880) (lf 5704851525) (lf 5704851525)) (node (lf 1892515) (lf 122609640030244) (lf 1892515) (lf 1892515)) (node (lf 3359031) (lf 1062924286098735112) (lf 3359031) (lf 3359031))) (node (node (lf 6509830161) (lf 138546786926616) (lf 1098999263142838332) (lf 6509830161)) (node (lf 1053962173398212802) (lf 927847082797678656) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16980517101) (lf 1004411580903374904) (lf 16980517101) (lf 16980517101)) (node (lf 3195253) (lf 1062957271447273484) (lf 3195253) (lf 3195253)))) (node (node (node (lf 11208351879) (lf 13087703080) (lf 8707809040083765051412) (lf 11208351879)) (node (lf 131954281660560) (lf 7600959364060951412764) (lf 131954281660560) (lf 131954281660560)) (node (lf 46734814781461) (lf 860288693024784392) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599027) (lf 990910678095855704) (lf 16980599027) (lf 16980599027))) (node (node (lf 3422724115) (lf 113260637192270) (lf 129749620686884) (lf 3422724115)) (node (lf 32439015923739) (lf 6443139112) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869909) (lf 129749620613132) (lf 6241869909) (lf 6241869909)) (node (lf 3162371) (lf 7305658325498614562824) (lf 3162371) (lf 3162371))) (node (node (lf 33537050976269) (lf 9297996761853464100880) (lf 882806686598266936) (lf 33537050976269)) (node (lf 113812943986823) (lf 1080981570393604182) (lf 113812943986823) (lf 113812943986823)) (node (lf 7852564549) (lf 860288695038050342) (lf 7852564549) (lf 7852564549)) (node (lf 3195205) (lf 4026826764) (lf 3195205) (lf 3195205))) (node (node (lf 10773348921001831055364) (lf 100062001020952) (lf 8707836088069808390212) (lf 10773348921001831055364)) (node (lf 892997) (lf 8855365006862502707272) (lf 892997) (lf 892997)) (node (lf 16040714415) (lf 122610311200828) (lf 16040714415) (lf 16040714415)) (node (lf 3473791) (lf 118754235842572) (lf 3473791) (lf 3473791)))) (node (node (node (lf 79791760605869319544422404) (lf 138549404860456) (lf 909818389160312868) (lf 79791760605869319544422404)) (node (lf 8929043885775664726162) (lf 9298140883638609985564) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215052822) (lf 972852292678778888) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792889672658419804) (lf 129755190755432) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10182728842672787832836) (lf 1080983770423492698) (lf 9002839861568947552294) (lf 10182728842672787832836)) (node (lf 1423172670715281436) (lf 7084387489496965791790) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 139103053766813) (lf 1004413777510744084) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293461) (lf 828737105206640648) (lf 3293461) (lf 3293461))) (node (node (lf 120957017759892) (lf 927820694518611984) (lf 8117513249515194957880) (lf 120957017759892)) (node (lf 4899528713) (lf 7896107283534492270646) (lf 4899528713) (lf 4899528713)) (node (lf 1108016365720617126) (lf 105014501376038) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359063) (lf 972868784883023884) (lf 3359063) (lf 3359063))) (node (node (lf 22542605918217) (lf 1080973869248479256) (lf 1098989367538286666) (lf 22542605918217)) (node (lf 999912930287337614) (lf 1080977167783460942) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880275) (lf 107764958167108) (lf 16577880275) (lf 16577880275)) (node (lf 963877532305375248) (lf 1062930883167944724) (lf 963877532305375248) (lf 963877532305375248)))))) (node (node (node (node (node (lf 155653) (lf 1080971122617221136) (lf 7453232284685629177876) (lf 155653)) (node (lf 31338833158153) (lf 6443139096) (lf 9003002015344788996178) (lf 31338833158153)) (node (lf 794703) (lf 1080977167783559246) (lf 794703) (lf 794703)) (node (lf 9224480056519836713138) (lf 1098986074036666436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79174032212100) (lf 95668451147822) (lf 1098969576328445988) (lf 79174032212100)) (node (lf 134702322573461) (lf 837765192095219752) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116164807) (lf 74773770788872) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067245789) (lf 1099008059235991647) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 810733704834072708) (lf 1135039058432458864) (lf 91266444918822) (lf 810733704834072708)) (node (lf 532543) (lf 9298023799943902789678) (lf 532543) (lf 532543)) (node (lf 138553297944732) (lf 1004423673115541524) (lf 138553297944732) (lf 138553297944732)) (node (lf 3375389) (lf 74773770502152) (lf 3375389) (lf 3375389))) (node (node (lf 778267) (lf 1080943082922999824) (lf 990893080071340088) (lf 778267)) (node (lf 4899512329) (lf 100062001266742) (lf 4899512329) (lf 4899512329)) (node (lf 108807456308923179341512744) (lf 1099000915765919782) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293529) (lf 828755793682972684) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1335435) (lf 13087014936) (lf 828743702276407316) (lf 1335435)) (node (lf 15772115115) (lf 1080949679992406044) (lf 15772115115) (lf 15772115115)) (node (lf 6510157841) (lf 1135024762163822678) (lf 6510157841) (lf 6510157841)) (node (lf 7986667575) (lf 1062958370959122502) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624369291) (lf 878304194132918326) (lf 6979813412) (lf 13624369291)) (node (lf 101717107957927) (lf 100061195714600) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972287513) (lf 105015306240012) (lf 48933972287513) (lf 48933972287513)) (node (lf 974959) (lf 666607514057605128) (lf 974959) (lf 974959))) (node (node (lf 13745439023113) (lf 702640713149677584) (lf 8707836071577133973542) (lf 13745439023113)) (node (lf 17248559289) (lf 102266661666874) (lf 17248559289) (lf 17248559289)) (node (lf 942183) (lf 107764957872164) (lf 942183) (lf 942183)) (node (lf 3244331) (lf 7969939270536971042824) (lf 3244331) (lf 3244331))) (node (node (lf 1564815) (lf 1134992876326060056) (lf 990902974870536252) (lf 1564815)) (node (lf 118760746303624) (lf 1080966172667183162) (lf 118760746303624) (lf 118760746303624)) (node (lf 16846250187) (lf 972882534818578482) (lf 16846250187) (lf 16846250187)) (node (lf 3342691) (lf 108856349261836) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13221568645) (lf 963877533110681628) (lf 8707745989688981749780) (lf 13221568645)) (node (lf 131403384971431) (lf 819740900531290140) (lf 131403384971431) (lf 131403384971431)) (node (lf 1089988771729391762) (lf 122604673400840) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 140753999134936) (lf 1099000918181838922) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 13892706443) (lf 105564055797824) (lf 972892974139195428) (lf 13892706443)) (node (lf 35737953443865) (lf 1135012667535654952) (lf 35737953443865) (lf 35737953443865)) (node (lf 138003407855771) (lf 122609640030220) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105473) (lf 882780298319003656) (lf 2105473) (lf 2105473))) (node (node (lf 12550643867) (lf 864790094165835792) (lf 9002839868166017318962) (lf 12550643867)) (node (lf 1026930679425286276) (lf 1080973873812209736) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990819) (lf 122610311200804) (lf 1990819) (lf 1990819)) (node (lf 3391803) (lf 828743699054886924) (lf 3391803) (lf 3391803))) (node (node (lf 105563922071696) (lf 105565196386328) (lf 891820485338775620) (lf 105563922071696)) (node (lf 614469) (lf 1080969471202066496) (lf 614469) (lf 614469)) (node (lf 7449960527) (lf 105015709335608) (lf 7449960527) (lf 7449960527)) (node (lf 3449251) (lf 1098987168514752524) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7305658333200028598407) (lf 105564055535656) (lf 9002983966861419020308) (lf 7305658333200028598407)) (node (lf 11289920815357227327522) (lf 7896134290838605381660) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 64327403610181) (lf 882780300131205128) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846315707) (lf 1062968272133914712) (lf 16846315707) (lf 16846315707))) (node (node (lf 10134659219) (lf 119857706909780) (lf 7231889380094826070054) (lf 10134659219)) (node (lf 138001260109979) (lf 1135024762163740712) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718605853) (lf 105013292859412) (lf 68725718605853) (lf 68725718605853)) (node (lf 3318163) (lf 9002758780282980319240) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736280084) (lf 8855301925681393827856) (lf 7453367412465659838520) (lf 85837127663781805736280084)) (node (lf 8486466157489772093634) (lf 7084387493895012302902) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16443547845) (lf 882796792805621798) (lf 16443547845) (lf 16443547845)) (node (lf 3211591) (lf 118753161674764) (lf 3211591) (lf 3211591))) (node (node (lf 56628540203047) (lf 102261024309272) (lf 1062957271447568452) (lf 56628540203047)) (node (lf 7315628101) (lf 1135017065582329928) (lf 7315628101) (lf 7315628101)) (node (lf 16175194349) (lf 909834889686761540) (lf 16175194349) (lf 16175194349)) (node (lf 89619861667856) (lf 129749620686860) (lf 89619861667856) (lf 89619861667856))))) (node (node (node (node (lf 155659) (lf 107214061027352) (lf 747678908983590932) (lf 155659)) (node (lf 1400875) (lf 117654187327512) (lf 9003002018643323879512) (lf 1400875)) (node (lf 7583948873) (lf 117654187327572) (lf 7583948873) (lf 7583948873)) (node (lf 1675403390463279188) (lf 909835982755938374) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 109960827576454) (lf 100067639058486) (lf 1098976173398310948) (lf 109960827576454)) (node (lf 134152566751380) (lf 105565196386344) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076798002144061571222) (lf 1098983321566609416) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224653533) (lf 747672307484426248) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 98966516703364) (lf 900799095143333904) (lf 7748515307749944885286) (lf 98966516703364)) (node (lf 1581247) (lf 963865984212058158) (lf 1581247) (lf 1581247)) (node (lf 778331) (lf 1062972117538930708) (lf 778331) (lf 778331)) (node (lf 3359007) (lf 7748515291257270468616) (lf 3359007) (lf 3359007))) (node (node (lf 1319067) (lf 981863890047156240) (lf 1098979471933636664) (lf 1319067)) (node (lf 7047159881) (lf 1135007169977778230) (lf 7047159881) (lf 7047159881)) (node (lf 1925227) (lf 1004410480452206634) (lf 1925227) (lf 1925227)) (node (lf 3490139) (lf 97863514603532) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1089541) (lf 89620666974236) (lf 891794094777925652) (lf 1089541)) (node (lf 1933482) (lf 783712102706954268) (lf 1933482) (lf 1933482)) (node (lf 1728595) (lf 1135039055815114848) (lf 1728595) (lf 1728595)) (node (lf 2023607) (lf 1099000917913403462) (lf 2023607) (lf 2023607))) (node (node (lf 1946263563) (lf 963877534855512118) (lf 909834881834975268) (lf 1946263563)) (node (lf 135802102669479) (lf 864793387331960872) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384969) (lf 12818284556) (lf 14564384969) (lf 14564384969)) (node (lf 2105583) (lf 7231790284410349322248) (lf 2105583) (lf 2105583))) (node (node (lf 84626873552489231146975240) (lf 819734300642836496) (lf 1098969576328986662) (lf 84626873552489231146975240)) (node (lf 614467) (lf 1135009372759359546) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 108858027065380) (lf 1925349) (lf 1925349)) (node (lf 3457327) (lf 8117540244724680163336) (lf 3457327) (lf 3457327))) (node (node (lf 2214830105) (lf 109955994943512) (lf 1062964968028782652) (lf 2214830105)) (node (lf 7181393995) (lf 1135009369001033786) (lf 7181393995) (lf 7181393995)) (node (lf 8389533805) (lf 1099000916571226162) (lf 8389533805) (lf 8389533805)) (node (lf 3342697) (lf 6979813388) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2617319431) (lf 107212853477404) (lf 9002902902068126203924) (lf 2617319431)) (node (lf 1974447) (lf 837755299040804892) (lf 1974447) (lf 1974447)) (node (lf 48933972369477) (lf 105012487553032) (lf 48933972369477) (lf 48933972369477)) (node (lf 140753998905528) (lf 1004423677276291154) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 7600842263877932630150) (lf 1135012670153392192) (lf 990910671452045348) (lf 7600842263877932630150)) (node (lf 12416639157) (lf 1080973869248479272) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029609626) (lf 120959097602060) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657969217) (lf 74773770305544) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550627467) (lf 963869285968166928) (lf 882803390479368242) (lf 12550627467)) (node (lf 47834058006599) (lf 113261778042958) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315726437) (lf 129749620613156) (lf 7315726437) (lf 7315726437)) (node (lf 3375425) (lf 909808493555515404) (lf 3375425) (lf 3375425))) (node (node (lf 417827) (lf 117659824472088) (lf 8707773037675025088580) (lf 417827)) (node (lf 6241738821) (lf 981890278326222912) (lf 6241738821) (lf 6241738821)) (node (lf 16175194343) (lf 122608700391484) (lf 16175194343) (lf 16175194343)) (node (lf 3391869) (lf 1062960569982205964) (lf 3391869) (lf 3391869)))) (node (node (node (lf 40133852209159) (lf 117660831105064) (lf 1062930883168501780) (lf 40133852209159)) (node (lf 100617462112403) (lf 981870486714220572) (lf 100617462112403) (lf 100617462112403)) (node (lf 51132995510293) (lf 1004411577682149384) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298289549712696230074) (lf 1098997064119607384) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013723795) (lf 131954482479188) (lf 9002812839971183280166) (lf 12013723795)) (node (lf 1126004372998078618) (lf 138546787385384) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8389402717) (lf 1004396185324437524) (lf 8389402717) (lf 8389402717)) (node (lf 3326217) (lf 9002812823478508863496) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230805) (lf 8043681215233716191248) (lf 882806689014251576) (lf 121506572230805)) (node (lf 8486466157489704943750) (lf 8855274924974350483510) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274535) (lf 1004413778718703654) (lf 7047274535) (lf 7047274535)) (node (lf 3162443) (lf 134148203511820) (lf 3162443) (lf 3162443))) (node (node (lf 127005338427527) (lf 963875879145439256) (lf 1062958370959196230) (lf 127005338427527)) (node (lf 1695823) (lf 8855419050058031251528) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 945863680263340100) (lf 7852679251) (lf 7852679251)) (node (lf 98966986424336) (lf 828743699055018004) (lf 98966986424336) (lf 98966986424336))))) (node (node (node (node (lf 1204357) (lf 107214866432024) (lf 7231925398996240449556) (lf 1204357)) (node (lf 10994520702000933650442) (lf 131948912312344) (lf 1062970465587101788) (lf 10994520702000933650442)) (node (lf 7583948817) (lf 1080983764853276756) (lf 7583948817) (lf 7583948817)) (node (lf 16443662517) (lf 972886383981690950) (lf 16443662517) (lf 16443662517))) (node (node (lf 1812045835) (lf 119859855130714) (lf 990893079265738788) (lf 1812045835)) (node (lf 31339772796951) (lf 119858847760424) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332287348821) (lf 81370235961356) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153060609606975708) (lf 891787497707765768) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3691175955) (lf 1080943082922508304) (lf 8707745999584586399782) (lf 3691175955)) (node (lf 1581121) (lf 837769598329110582) (lf 1581121) (lf 1581121)) (node (lf 1827031) (lf 122606686879780) (lf 1827031) (lf 1827031)) (node (lf 3195173) (lf 8707745983091911983112) (lf 3195173) (lf 3195173))) (node (node (lf 1826977) (lf 9298239956233342550032) (lf 990899676335603772) (lf 1826977)) (node (lf 119310502125765) (lf 8855301948771138011194) (lf 119310502125765) (lf 119310502125765)) (node (lf 7181262891) (lf 105014769811498) (lf 7181262891) (lf 7181262891)) (node (lf 3408225) (lf 891813885987192844) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630585349) (lf 107214464581660) (lf 990873288056471572) (lf 4630585349)) (node (lf 61026049810447) (lf 900818891990171676) (lf 61026049810447) (lf 61026049810447)) (node (lf 102158438002440724053245970) (lf 105015306608690) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577650871) (lf 1004421477716131914) (lf 16577650871) (lf 16577650871))) (node (node (lf 3154255887) (lf 1080963977066709046) (lf 107759119400996) (lf 3154255887)) (node (lf 9076653869361651925158) (lf 1080966172666970152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961242) (lf 108864469516300) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056431) (lf 8117233999950018412552) (lf 2056431) (lf 2056431))) (node (node (lf 84628054252200188107210760) (lf 927820693310341136) (lf 93465468174378) (lf 84628054252200188107210760)) (node (lf 1663171) (lf 963875885453852736) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 122609103093796) (lf 1925351) (lf 1925351)) (node (lf 3227955) (lf 990866691792273416) (lf 3227955) (lf 3227955))) (node (node (lf 4362346521) (lf 119852807553048) (lf 1098997064119550012) (lf 4362346521)) (node (lf 129207314800843) (lf 900825485033406528) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980484331) (lf 882806688410271800) (lf 16980484331) (lf 16980484331)) (node (lf 3482023) (lf 972885277557686284) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134560903) (lf 1135014318951071772) (lf 7969939277134040809492) (lf 10134560903)) (node (lf 1974465) (lf 864776896805077020) (lf 1974465) (lf 1974465)) (node (lf 64327672045651) (lf 860280996443275272) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615675) (lf 1062972121699680338) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805715081) (lf 109964249792584) (lf 120953259130916) (lf 10805715081)) (node (lf 1531963) (lf 1080977167783411752) (lf 1531963) (lf 1531963)) (node (lf 6510321755) (lf 6980100108) (lf 6510321755) (lf 6510321755)) (node (lf 17249050817) (lf 6789149491433807593480) (lf 17249050817) (lf 17249050817))) (node (node (lf 1286173) (lf 7084369458605781860368) (lf 8117540267814424346674) (lf 1286173)) (node (lf 98531217821732469624815622) (lf 131953475846228) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852630117) (lf 134155384815652) (lf 7852630117) (lf 7852630117)) (node (lf 3522881) (lf 1098959680723648524) (lf 3522881) (lf 3522881))) (node (node (lf 1315073083908046852) (lf 837769590141796376) (lf 9002956971651933814852) (lf 1315073083908046852)) (node (lf 6241738765) (lf 927851480038883400) (lf 6241738765) (lf 6241738765)) (node (lf 16040943791) (lf 118760074313788) (lf 16040943791) (lf 16040943791)) (node (lf 3539325) (lf 1062964968028782604) (lf 3539325) (lf 3539325)))) (node (node (node (lf 40134926082057) (lf 13087014952) (lf 828753594659684388) (lf 40134926082057)) (node (lf 102816619585683) (lf 963856088607408156) (lf 102816619585683) (lf 102816619585683)) (node (lf 48934106587207) (lf 945830694914506760) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727329366077) (lf 1062972122370768988) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161436819) (lf 1080981571400237142) (lf 7969822193439333613606) (lf 14161436819)) (node (lf 68723839311931) (lf 98967724130350) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241820701) (lf 891794096455729172) (lf 6241820701) (lf 6241820701)) (node (lf 3293453) (lf 7453313342881852227592) (lf 3293453) (lf 3293453))) (node (node (lf 990879889489084564) (lf 927820693713305616) (lf 891813888269008952) (lf 990879889489084564)) (node (lf 40136939708425) (lf 8855301946572114755638) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 972868785353195558) (lf 16577781959) (lf 16577781959)) (node (lf 3277139) (lf 91263491948556) (lf 3277139) (lf 3277139))) (node (node (lf 1035927981061849222) (lf 109956800512024) (lf 8707836091368343273546) (lf 1035927981061849222)) (node (lf 131405532717199) (lf 963883575726997582) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846332147) (lf 1004421477313478724) (lf 16846332147) (lf 16846332147)) (node (lf 878307490117713936) (lf 972858889278357524) (lf 878307490117713936) (lf 878307490117713936))))) (node (node (node (node (lf 1204359) (lf 13086916632) (lf 7305739396888977145876) (lf 1204359)) (node (lf 12550791339) (lf 864776894657396764) (lf 12550791339) (lf 12550791339)) (node (lf 925793) (lf 1135039055815114836) (lf 925793) (lf 925793)) (node (lf 16443547829) (lf 1004423676470984774) (lf 16443547829) (lf 16443547829))) (node (node (lf 80396297311661228071944203) (lf 131954483036272) (lf 107756703416356) (lf 80396297311661228071944203)) (node (lf 65424633258007) (lf 837769590141796392) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287348761) (lf 14965571596) (lf 53332287348761) (lf 53332287348761)) (node (lf 1056863) (lf 990866690986311688) (lf 1056863) (lf 1056863))) (node (node (lf 12282159239) (lf 7084252365015470014480) (lf 945847188192903206) (lf 12282159239)) (node (lf 96718788228421268288241696) (lf 1135007173736103990) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 843877) (lf 105015708942372) (lf 843877) (lf 843877)) (node (lf 3326245) (lf 7748542312855034740744) (lf 3326245) (lf 3326245))) (node (node (lf 1826971) (lf 900805692213133336) (lf 972886377069330492) (lf 1826971)) (node (lf 118760746303684) (lf 9298059835337991585850) (lf 118760746303684) (lf 118760746303684)) (node (lf 15906726091) (lf 1004410480989077554) (lf 15906726091) (lf 15906726091)) (node (lf 3539297) (lf 101162049536012) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2483200005) (lf 900827138327379996) (lf 7748515297854340235284) (lf 2483200005)) (node (lf 16040452267) (lf 1080962877085319196) (lf 16040452267) (lf 16040452267)) (node (lf 120410953375891) (lf 12818645087) (lf 120410953375891) (lf 120410953375891)) (node (lf 17248985305) (lf 122609103339594) (lf 17248985305) (lf 17248985305))) (node (node (lf 9731956871) (lf 927843788759089210) (lf 1062958370958917668) (lf 9731956871)) (node (lf 1515577) (lf 105558753935400) (lf 1515577) (lf 1515577)) (node (lf 138003542139091) (lf 111057050353676) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023615) (lf 747672307484622856) (lf 2023615) (lf 2023615))) (node (node (lf 6107144219) (lf 1134986279256391696) (lf 8707809052178392956970) (lf 6107144219)) (node (lf 97926681115941660810297348) (lf 927851486481334344) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 118760074313764) (lf 1990891) (lf 1990891)) (node (lf 3424567) (lf 1098953083654569992) (lf 3424567) (lf 3424567))) (node (node (lf 6510092321) (lf 837765192095219736) (lf 129749620686908) (lf 6510092321)) (node (lf 981897982089117834) (lf 8855365002464456196160) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16980484325) (lf 1004418177973239864) (lf 16980484325) (lf 16980484325)) (node (lf 3277173) (lf 1098986069003108364) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13355835527) (lf 100066497314856) (lf 9002956945263654748180) (lf 13355835527)) (node (lf 1466419) (lf 900805693018800156) (lf 1466419) (lf 1466419)) (node (lf 64327135158293) (lf 1004403881100640264) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599019) (lf 990910671653404760) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570207763) (lf 113262784675918) (lf 134148204068900) (lf 5570207763)) (node (lf 67623924949035) (lf 131948912214056) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718605909) (lf 129757338238988) (lf 68725718605909) (lf 68725718605909)) (node (lf 3187075) (lf 7969741112153366380552) (lf 3187075) (lf 3187075))) (node (node (lf 51129237020685) (lf 7379562399781945344016) (lf 990893079265771576) (lf 51129237020685)) (node (lf 127008023060679) (lf 119858847809626) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564517) (lf 1004403883113906214) (lf 7852564517) (lf 7852564517)) (node (lf 3260741) (lf 107756703219724) (lf 3260741) (lf 3260741))) (node (node (lf 1315106069256880132) (lf 1135007169977434136) (lf 9002983993249698086980) (lf 1315106069256880132)) (node (lf 565261) (lf 9298086864632337252424) (lf 565261) (lf 565261)) (node (lf 8855513644349823500462) (lf 12818645052) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3506559) (lf 1062968266563715084) (lf 3506559) (lf 3506559)))) (node (node (node (lf 79791760605869320014209030) (lf 138551552344104) (lf 972868784883023908) (lf 79791760605869320014209030)) (node (lf 8929061900174174208146) (lf 1080949679992864796) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 119311441748167) (lf 1004421473286946824) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672658419772) (lf 129749620686943) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10182981044251920580612) (lf 1135026963804553306) (lf 882796790993616934) (lf 10182981044251920580612)) (node (lf 1423205656265465914) (lf 837765194645454894) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16913244378) (lf 945837291984273428) (lf 16913244378) (lf 16913244378)) (node (lf 3326229) (lf 8707691939896383438856) (lf 3326229) (lf 3326229))) (node (node (lf 270363) (lf 8855364976076177129488) (lf 9002956965054864048184) (lf 270363)) (node (lf 57730333745223) (lf 900819987475267638) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731273269289) (lf 91266445205542) (lf 57731273269289) (lf 57731273269289)) (node (lf 3424599) (lf 990883183660941324) (lf 3424599) (lf 3424599))) (node (node (lf 57727112241189) (lf 113256140750872) (lf 8117540285406610391122) (lf 57727112241189)) (node (lf 1071978770998050958) (lf 8043744299713359953998) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880243) (lf 107759119622212) (lf 16577880243) (lf 16577880243)) (node (lf 981874338628845584) (lf 1098959680723779604) (lf 981874338628845584) (lf 981874338628845584)))))) (node (node (node (node (node (lf 286725) (lf 1134996725959720976) (lf 7748380189865518874644) (lf 286725)) (node (lf 57728185999397) (lf 131948912214040) (lf 1062964968028962898) (lf 57728185999397)) (node (lf 925775) (lf 1135020364117311566) (lf 925775) (lf 925775)) (node (lf 2007157) (lf 1098986069003329604) (lf 2007157) (lf 2007157))) (node (node (lf 900799099506311300) (lf 107214061436974) (lf 828755793682972708) (lf 900799099506311300)) (node (lf 134702591025301) (lf 864786790262095912) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211661586583) (lf 1062954524547579912) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067180253) (lf 1099008066416705644) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85771907383428) (lf 702640708586242064) (lf 1062940778772791334) (lf 85771907383428)) (node (lf 516155) (lf 900815589428756526) (lf 516155) (lf 516155)) (node (lf 16913244316) (lf 105013293416468) (lf 16913244316) (lf 16913244316)) (node (lf 3391773) (lf 1062924286098374664) (lf 3391773) (lf 3391773))) (node (node (lf 188431) (lf 1134986279256752144) (lf 8707854095871248138296) (lf 188431)) (node (lf 57730333745221) (lf 963870382258569270) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282128667113555558440) (lf 93464864194602) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3342681) (lf 93462515236876) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1335443) (lf 131952334995480) (lf 8707691946493453205524) (lf 1335443)) (node (lf 15771984011) (lf 1134992876326158364) (lf 15771984011) (lf 15771984011)) (node (lf 7583899665) (lf 1080983764853325914) (lf 7583899665) (lf 7583899665)) (node (lf 2023667) (lf 1062972120894373958) (lf 2023667) (lf 2023667))) (node (node (lf 13624500363) (lf 864791194952532022) (lf 129749620326436) (lf 13624500363)) (node (lf 101717107957911) (lf 100062001020968) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287234073) (lf 122607492284428) (lf 53332287234073) (lf 53332287234073)) (node (lf 115457138689183988937637950) (lf 6124985639985762959368) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 31337759285257) (lf 8855139796094808195088) (lf 9002983976757023670310) (lf 31337759285257)) (node (lf 1153027620231119008) (lf 963872586918969402) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 942187) (lf 107758515421220) (lf 942187) (lf 942187)) (node (lf 3260715) (lf 8117513223126915891208) (lf 3260715) (lf 3260715))) (node (node (lf 1826959) (lf 12079923224) (lf 1062960569982206012) (lf 1826959)) (node (lf 118760746287240) (lf 1135009369000935482) (lf 118760746287240) (lf 118760746287240)) (node (lf 16846250155) (lf 105015306682418) (lf 16846250155) (lf 16846250155)) (node (lf 3178857) (lf 115454224334860) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13221666949) (lf 981874339434151964) (lf 9002893894868871446548) (lf 13221666949)) (node (lf 8781505959233624260750) (lf 9297978754052024352796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089990970752647314) (lf 860268901815189512) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 140753999134904) (lf 972892981051457618) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 11745222791) (lf 107215269396544) (lf 990907372917112868) (lf 11745222791)) (node (lf 1405158271937331240) (lf 927851479636181032) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 9224371956933029675210) (lf 118760074313740) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658067553) (lf 909801896485879816) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698127515) (lf 900818891184865296) (lf 882803388063383602) (lf 14698127515)) (node (lf 1026930679425286276) (lf 1135017069340753992) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1597603) (lf 12818645028) (lf 1597603) (lf 1597603)) (node (lf 3244349) (lf 81367887151116) (lf 3244349) (lf 3244349))) (node (node (lf 303139) (lf 109963242962968) (lf 7969903274725300846660) (lf 303139)) (node (lf 761931) (lf 1135012667535818816) (lf 761931) (lf 761931)) (node (lf 7449960495) (lf 101162049855544) (lf 7449960495) (lf 7449960495)) (node (lf 3187075) (lf 972888576092618764) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 109964249595944) (lf 990873288862040084) (lf 1122313)) (node (lf 11289920813158002606098) (lf 927827291588378652) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 48933972254741) (lf 1004410478170505224) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846250203) (lf 1062968266563772504) (lf 16846250203) (lf 16846250203))) (node (node (lf 10403094675) (lf 119859854393428) (lf 7453250308979743342630) (lf 10403094675)) (node (lf 138001260044443) (lf 119853210615848) (lf 138001260044443) (lf 138001260044443)) (node (lf 6510321749) (lf 81370236092436) (lf 6510321749) (lf 6510321749)) (node (lf 3178761) (lf 6789167505832317108232) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736280076) (lf 9298023783451228373008) (lf 7748515317645549535288) (lf 85837127663781805736280076)) (node (lf 7896134315035445444742) (lf 837769591886659638) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134156258156740) (lf 1004410480183771174) (lf 134156258156740) (lf 134156258156740)) (node (lf 3260743) (lf 120952453365772) (lf 3260743) (lf 3260743))) (node (node (lf 88859811084653856798556166) (lf 1135009369000722456) (lf 1098986069003403332) (lf 88859811084653856798556166)) (node (lf 6241689613) (lf 8043744296414825070664) (lf 6241689613) (lf 6241689613)) (node (lf 17248952557) (lf 909834883244310596) (lf 17248952557) (lf 17248952557)) (node (lf 107212047712272) (lf 134148204068876) (lf 107212047712272) (lf 107212047712272))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12080930840) (lf 8707610881700160389140) (lf 77978150488493595035746308)) (node (lf 32438747488267) (lf 1080981565829988376) (lf 1062968266563846232) (lf 32438747488267)) (node (lf 5302198289) (lf 1080981565829988436) (lf 5302198289) (lf 5302198289)) (node (lf 13724936101522781798484) (lf 1004413780866187334) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 109960827576452) (lf 107214598996022) (lf 101159096746020) (lf 109960827576452)) (node (lf 134152768102548) (lf 109963242962984) (lf 134152768102548) (lf 134152768102548)) (node (lf 9076798002144061472918) (lf 1098953083654496264) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664527069) (lf 828737101985054728) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1237015) (lf 927820693310210064) (lf 7969876236634862157862) (lf 1237015)) (node (lf 1564859) (lf 981880382721572910) (lf 1564859) (lf 1564859)) (node (lf 778327) (lf 1098959680724262932) (lf 778327) (lf 778327)) (node (lf 3440927) (lf 7969876220142187741192) (lf 3440927) (lf 3440927))) (node (node (lf 1319063) (lf 9298140877041540218896) (lf 909834881834975292) (lf 1319063)) (node (lf 5973286921) (lf 7379562422871689527354) (lf 5973286921) (lf 5973286921)) (node (lf 7315742763) (lf 891817740988891178) (lf 7315742763) (lf 7315742763)) (node (lf 3539291) (lf 1098976173398310924) (lf 3539291) (lf 3539291)))) (node (node (node (lf 872488965) (lf 107212853018652) (lf 909808493555843092) (lf 872488965)) (node (lf 1433647) (lf 819754098697355292) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 12818571276) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880247) (lf 1004418179181199434) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946296333) (lf 981884785264377910) (lf 945863679390810148) (lf 1946296333)) (node (lf 100617327796375) (lf 900822184887795752) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564376776) (lf 107764957872140) (lf 14564376776) (lf 14564376776)) (node (lf 2105567) (lf 7453151213295266594824) (lf 2105567) (lf 2105567))) (node (node (lf 84628054144109948558278664) (lf 837748699420753936) (lf 801734196187250730) (lf 84628054144109948558278664)) (node (lf 680003) (lf 900825490670551104) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 122608834625572) (lf 1990885) (lf 1990885)) (node (lf 3506479) (lf 972852293282758664) (lf 3506479) (lf 3506479))) (node (node (lf 4362346525) (lf 113254932480024) (lf 990910671452045372) (lf 4362346525)) (node (lf 6107521035) (lf 9298239979323086733370) (lf 6107521035) (lf 6107521035)) (node (lf 13429788193594314408036) (lf 105015708975160) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3539307) (lf 129749620326412) (lf 3539307) (lf 3539307)))) (node (node (node (lf 4764803079) (lf 1080953531236483100) (lf 7969903248337021779988) (lf 4764803079)) (node (lf 12953444497) (lf 8855274910680699322396) (lf 12953444497) (lf 12953444497)) (node (lf 64327403610195) (lf 122604673597448) (lf 64327403610195) (lf 64327403610195)) (node (lf 140753864687800) (lf 115461539561554) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 1187857) (lf 927851487487967304) (lf 118754235842596) (lf 1187857)) (node (lf 12953526455) (lf 1135017065582231592) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956382669815962) (lf 120952655151116) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657838145) (lf 1062924286098178056) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698111115) (lf 98965710962704) (lf 9002893911361545863218) (lf 14698111115)) (node (lf 98531217821735768226848834) (lf 1080977172347093070) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852597349) (lf 129757338239012) (lf 7852597349) (lf 7852597349)) (node (lf 3408193) (lf 990873288056143884) (lf 3408193) (lf 3408193))) (node (node (lf 1368227) (lf 12080381976) (lf 7969939303522319876164) (lf 1368227)) (node (lf 7315480645) (lf 1080969471202164800) (lf 7315480645) (lf 7315480645)) (node (lf 16175194319) (lf 108864469516348) (lf 16175194319) (lf 16175194319)) (node (lf 3416479) (lf 1098989367538040844) (lf 3416479) (lf 3416479)))) (node (node (node (lf 22541666230281) (lf 119857706909736) (lf 1098959680724336660) (lf 22541666230281)) (node (lf 133602945179827) (lf 85768350105628) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327672045589) (lf 909832137216704520) (lf 64327672045589) (lf 64327672045589)) (node (lf 2072701) (lf 1099000919121363032) (lf 2072701) (lf 2072701))) (node (node (lf 14161207443) (lf 138551552344148) (lf 828753594928267302) (lf 14161207443)) (node (lf 1126004372998013082) (lf 1135039055815114792) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510321693) (lf 882810540257738772) (lf 6510321693) (lf 6510321693)) (node (lf 3522827) (lf 828737102253850632) (lf 3522827) (lf 3522827))) (node (node (lf 121506840682645) (lf 900799096754339856) (lf 8707746009480191049784) (lf 121506840682645)) (node (lf 1646665) (lf 7379562420672666271798) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 945860936248999974) (lf 6912794663) (lf 6912794663)) (node (lf 3293521) (lf 765703198936973324) (lf 3293521) (lf 3293521))) (node (node (lf 819750800901554310) (lf 105559559241752) (lf 1098987168515031110) (lf 819750800901554310)) (node (lf 5302214727) (lf 1080973869248675912) (lf 5302214727) (lf 5302214727)) (node (lf 7852679219) (lf 1004418178778546244) (lf 7852679219) (lf 7852679219)) (node (lf 878301992559493136) (lf 81367887282196) (lf 878301992559493136) (lf 878301992559493136))))) (node (node (node (node (lf 1335429) (lf 105564055535640) (lf 7748434233061047418900) (lf 1335429)) (node (lf 10994736881380318601250) (lf 138546787385368) (lf 1098999263142936668) (lf 10994736881380318601250)) (node (lf 794697) (lf 1135026961187029076) (lf 794697) (lf 794697)) (node (lf 139104664576181) (lf 972886377539240006) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 2885787659) (lf 12080930912) (lf 101162049536036) (lf 2885787659)) (node (lf 31339772698647) (lf 12080381992) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106603593) (lf 122605478772748) (lf 48934106603593) (lf 48934106603593)) (node (lf 1153060609606910172) (lf 909801896485683208) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 5838921751) (lf 702640709391581200) (lf 9002893904764476096550) (lf 5838921751)) (node (lf 70922862567481) (lf 864791196093382710) (lf 70922862567481) (lf 70922862567481)) (node (lf 1827023) (lf 105014769303588) (lf 1827023) (lf 1827023)) (node (lf 3227941) (lf 9002893888271801679880) (lf 3227941) (lf 3227941))) (node (node (lf 1269911) (lf 85764591550488) (lf 107759119401020) (lf 1269911)) (node (lf 110514274869385) (lf 9298023806540972556346) (lf 110514274869385) (lf 110514274869385)) (node (lf 109412288176133265261412394) (lf 1062972119015325738) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3440993) (lf 909828284765110284) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1409392645) (lf 819744752848519196) (lf 81370840268820) (lf 1409392645)) (node (lf 11142328850567594819598) (lf 98966516170780) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438020455122562727954) (lf 12818571324) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577896665) (lf 1004423676739420234) (lf 16577896665) (lf 16577896665))) (node (node (lf 5301739535) (lf 1080971125167358006) (lf 1062957271447273508) (lf 5301739535)) (node (lf 9076653869361651925142) (lf 1135009369000722472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357895706) (lf 108858027065356) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056383) (lf 666607518621007880) (lf 2056383) (lf 2056383))) (node (node (lf 84628054252200188107194376) (lf 79170474672144) (lf 7969876238833885413418) (lf 84628054252200188107194376)) (node (lf 1728707) (lf 105565196648512) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 115461539381284) (lf 1990887) (lf 1990887)) (node (lf 3277107) (lf 8707854069482969071624) (lf 3277107) (lf 3277107))) (node (node (lf 6509830169) (lf 6442778648) (lf 120953259130940) (lf 6509830169)) (node (lf 120410416439435) (lf 8855337980866691924032) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104396091621) (lf 1004410481391730744) (lf 139104396091621) (lf 139104396091621)) (node (lf 3539313) (lf 990899676335603724) (lf 3539313) (lf 3539313)))) (node (node (node (lf 11208302727) (lf 107214061027368) (lf 8117513229723985657876) (lf 11208302727)) (node (lf 1974417) (lf 8855301932278463594524) (lf 1974417) (lf 1974417)) (node (lf 51132995624981) (lf 860285394489851912) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255266875) (lf 1098993765584724050) (lf 8255266875) (lf 8255266875))) (node (node (lf 87970662170760) (lf 1080973874818842696) (lf 1062970465587003428) (lf 87970662170760)) (node (lf 33539064487979) (lf 117653516222504) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057755) (lf 14966128652) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105585) (lf 747672308961034248) (lf 2105585) (lf 2105585))) (node (node (lf 33537051025421) (lf 7084387473004291375120) (lf 1098976173398753330) (lf 33537051025421)) (node (lf 118211393167559) (lf 138550545711188) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315693637) (lf 860285396503117862) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 91262015537164) (lf 3547567) (lf 3547567))) (node (node (lf 1315106069458231330) (lf 900819985864507416) (lf 8117540277710028996676) (lf 1315106069458231330)) (node (lf 7315480589) (lf 8043708267617806041160) (lf 7315480589) (lf 7315480589)) (node (lf 16040911055) (lf 122610042732604) (lf 16040911055) (lf 16040911055)) (node (lf 3359103) (lf 1098993765584617484) (lf 3359103) (lf 3359103)))) (node (node (node (lf 79790579942186610048679940) (lf 131952334995496) (lf 91263491948580) (lf 79790579942186610048679940)) (node (lf 6863008549520194945170) (lf 981870487116922908) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103366625961301253300994070) (lf 1004418174752014344) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329235005) (lf 1098999263142862940) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1220629) (lf 119857706958938) (lf 828753597881057318) (lf 1220629)) (node (lf 68723570860061) (lf 1135006073821823022) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718556701) (lf 1004411578487455764) (lf 68725718556701) (lf 68725718556701)) (node (lf 3178773) (lf 7969822176946659196936) (lf 3178773) (lf 3178773))) (node (node (lf 120957017759898) (lf 7896134284241535614992) (lf 7969903268128231079992) (lf 120957017759898)) (node (lf 5973286983) (lf 9298023804341949300790) (lf 5973286983) (lf 5973286983)) (node (lf 16577781927) (lf 1004421475300212774) (lf 16577781927) (lf 16577781927)) (node (lf 3293523) (lf 882796790993436684) (lf 3293523) (lf 3293523))) (node (node (lf 8486322024707295297670) (lf 963880277192015896) (lf 8707854105766852788298) (lf 8486322024707295297670)) (node (lf 131405532684431) (lf 981897974504915022) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662547) (lf 990899676537126980) (lf 16443662547) (lf 16443662547)) (node (lf 900827137522073616) (lf 990873288056274964) (lf 900827137522073616) (lf 900827137522073616))))) (node (node (node (node (lf 1335431) (lf 117658683621400) (lf 7453313349478921994260) (lf 1335431)) (node (lf 11745452171) (lf 900805692213231644) (lf 11745452171) (lf 11745452171)) (node (lf 794641) (lf 981902372954128470) (lf 794641) (lf 794641)) (node (lf 139104664461493) (lf 108864469794886) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11476787339) (lf 138550546030716) (lf 111055640952868) (lf 11476787339)) (node (lf 93694038668630720082395158) (lf 864791188308672552) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106505241) (lf 105014500835340) (lf 48934106505241) (lf 48934106505241)) (node (lf 1007735) (lf 74773770108936) (lf 1007735) (lf 1007735))) (node (node (lf 14429642887) (lf 7379400270195359711248) (lf 8707809049979369701414) (lf 14429642887)) (node (lf 11806492703664705601568) (lf 864793395116638266) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 876645) (lf 122607894986788) (lf 876645) (lf 876645)) (node (lf 3162407) (lf 7969903241739952013320) (lf 3162407) (lf 3162407))) (node (node (lf 1237135) (lf 85767544340504) (lf 990900775847247932) (lf 1237135)) (node (lf 972888033719779464) (lf 927843784262795322) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906726059) (lf 891817741525762098) (lf 15906726059) (lf 15906726059)) (node (lf 3162467) (lf 1062950674377408524) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4630683653) (lf 927831143905607708) (lf 7969876226739257507860) (lf 4630683653)) (node (lf 11745419407) (lf 1135006072613863452) (lf 11745419407) (lf 11745419407)) (node (lf 133605361344659) (lf 129755190755423) (lf 133605361344659) (lf 133605361344659)) (node (lf 17248985273) (lf 1062960569982378058) (lf 17248985273) (lf 17248985273))) (node (node (lf 11745239183) (lf 102265520914490) (lf 972888576092618788) (lf 11745239183)) (node (lf 35737953558569) (lf 963875879145439272) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003542139083) (lf 122609103093772) (lf 138003542139083) (lf 138003542139083)) (node (lf 1958111) (lf 765686706262540296) (lf 1958111) (lf 1958111))) (node (node (lf 6107389979) (lf 783705506442493968) (lf 8117540263416377835562) (lf 6107389979)) (node (lf 125907571875973) (lf 109963243061320) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925315) (lf 122610042732580) (lf 1925315) (lf 1925315)) (node (lf 3506487) (lf 9003074032256896827400) (lf 3506487) (lf 3506487))) (node (node (lf 10805813393) (lf 95663954444312) (lf 134148204068924) (lf 10805813393)) (node (lf 1053955576127045770) (lf 963875879145603136) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1135039063399416036) (lf 972882535221231672) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3309941) (lf 990900775847247884) (lf 3309941) (lf 3309941)))) (node (node (node (lf 11208417415) (lf 107214597963816) (lf 8117540251321749930004) (lf 11208417415)) (node (lf 32439284424723) (lf 900805693824106524) (lf 32439284424723) (lf 32439284424723)) (node (lf 51133264076869) (lf 105012487749640) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980599003) (lf 1004423677678944344) (lf 16980599003) (lf 16980599003))) (node (node (lf 3422773267) (lf 1080977171206242382) (lf 1099008059235991588) (lf 3422773267)) (node (lf 94905178124558541550665754) (lf 138546787287080) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294557) (lf 134153237331980) (lf 51133398294557) (lf 51133398294557)) (node (lf 3219847) (lf 8117315064743311228936) (lf 3219847) (lf 3219847))) (node (node (lf 51131384569877) (lf 7600923328666862616592) (lf 101162049568824) (lf 51131384569877)) (node (lf 118210990497927) (lf 131953475846240) (lf 118210990497927) (lf 118210990497927)) (node (lf 6778560549) (lf 105014501015590) (lf 6778560549) (lf 6778560549)) (node (lf 3293509) (lf 108856349065228) (lf 3293509) (lf 3293509))) (node (node (lf 1368103) (lf 864793387331960856) (lf 990899677141106756) (lf 1368103)) (node (lf 893021) (lf 963880277192114248) (lf 893021) (lf 893021)) (node (lf 1974385) (lf 891820491177246788) (lf 1974385) (lf 1974385)) (node (lf 107212047581200) (lf 1098997064119549964) (lf 107212047581200) (lf 107212047581200)))) (node (node (node (lf 79791760605869320014209028) (lf 878301994572759086) (lf 990883183660941348) (lf 79791760605869320014209028)) (node (lf 8929061901273685835922) (lf 1134992876326617116) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441748119) (lf 990896930509520904) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852675792889672658288700) (lf 129757338239080) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10182981046450943836164) (lf 131952334995552) (lf 909818389160493094) (lf 10182981046450943836164)) (node (lf 1423205656064114716) (lf 8855274920576303972398) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 14832844956) (lf 972882532805312532) (lf 14832844956) (lf 14832844956)) (node (lf 3375385) (lf 882780298319200264) (lf 3375385) (lf 3375385))) (node (node (lf 270359) (lf 963849490866536464) (lf 8117540271112959230008) (lf 270359)) (node (lf 57729259986953) (lf 8855337975369133785142) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129453998121) (lf 1062954526560845862) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490135) (lf 91266444738572) (lf 3490135) (lf 3490135))) (node (node (lf 31338833174537) (lf 1080977167783411736) (lf 9002984000946279481426) (lf 31338833174537)) (node (lf 1071978770998018190) (lf 963883576398102606) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315731) (lf 1062957277017636932) (lf 16846315731) (lf 16846315731)) (node (lf 89619862126608) (lf 6789149498030877360148) (lf 89619862126608) (lf 89619862126608)))))))
set_option maxRecDepth 524288 in
private def p29874 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x122e28a848a899f144c26744cb8a26132a264c5130991133628984cca45b0cd491652f586664ca2972c33725c9151e2a392f4a49b145492652598622496299fc0470ee94cf6098933b8f2e1c063e28700a24f4244238909a83e715e40f95009a01240448938467222d4ce627492f8a56703fc959833c8eff1cfc3cd877e8e7b1f1439e5337843a0ba299ac14502e14cce3069331867a1d7c3df512181b64c0a886d10d22414cbe0b8814709f94cb62b18348a65716c42db85488213053c084532980c615e41b6532783a6198432d827e8187031c061802a867b0ca419e53258a72008494252d78a161b3c28d5227829a489a945c6cf094613ac07c931125164c82887d3130bd12a86550844f08d2119481e4aa19542117422c903e9543415423891ce93d327a488789ad05822a82887c2c525ad2dbe32f84fb0d2927a64f48b6f05862ae2222c33708894026992910f08e24022992c46908ca400a886d325200e11c4886532588ba1164801532389d64be2990c1af05e64c7e09d8164a63b11748e8531b88e211748e95319829e02ec0d4470b8eae1c2a97cc1bd25f14c5e09f8659085e12d298ac66105d54b6e96d90af1fe2115c8594347808a0d1a989c5cd0b961522988c50b036213ac28d530f835e2ac456d82f325f14c36986930f02be0584744530f9d6a056c74e530d9d563a440ae8f02a617015c984c04301094c1e82391dd08a24752982d06b23c6116c9025303865200fc07e92b3067911163018444a603050c0b852ff8da616ec34952fd8a2a18c41ae848ea2434044890845b222d4bee6888e5908b63822222c0f508894be628586cf0a3649ec18f52f7866a16a42a452f58a7200840fa42ed861e0bb2979c05701094bc60758446a5df00640108084a5db4b8c97352eb8086041c974c01d01094b9e02b81f4a5cb144c28a8440a5c715dc2b986c284cf073413352e188a2116c78752df866e03ac22252dd8cc20bb296dd2db1fe6114c7fb52db88da116c86352738da649ca193c6d5064d4b6619b8444a5af275c15f89e8a5ab15ac027858700f64b4e3d586eb8f221baa968c86910360b1446152cf8086022a966c0b5046d0bbe18782eea5970c3c33082eea59305140bb52c78aa2161a2eac5d90baa1522962c1cb012e086a960d2c123b20dfc8e152c187160dd48f543d3a5820f4c7db83cf1fc50f4e96083d3079a3eea961c38b0aa20cf21e9c3d325833f347e483e51f654afe1f083dd0796472295ec6b30d52193295dc30f0bea17e417852b987aa0f448f052b7861e17d42fc82eaa56b072c04d821a8ebf1e443af46fb8f221bea959c7610dfb1d2c37e4f399e4e3ce422c8f10a5630f941f38ea0a46b15e491a52af8d6e1ad435981eb0576067c12341ed8d6e1ad40f68246a55b1b5434b52ab8d920c72954c5550066495a953c5590b1e072c04b925f04324a963918712a5474a2436886c2a5430ccc28b851506d94a7e094846901f94a7604d82188e671f1c399529b8182035a94cc5490c2616fa94bc0f508910a8618482a0a4ef0c1493b529586660174065836c83e7073c031824103e54a4e1529234a523125424e8a08a51f1d34394c7d90e514a360c981a501ad4a2e3ca87078f9e1c1a944c65d0cb61522943c5a10bb94a160e781f2a46b073c91a5283861a0c9a940c65f09f61a5a93fc5c303c208da1fec51701960ff293ec4fb0d3149ee3a987998f361e6293cc309057e49de0de8320830f0c240f085c3046e061c1515275861e19a4939c5cb0d850d16289830f0cd61b0a0bdc047068905e60bc818d02f549c623880db01fd076e2a981daa4df15bc0288354a4db028c29d85390a6a08a40a4802aa4d707ec934c1d924cf01e4932c7150dd31f2437447a98f4e161a327c6610d85192e32786ab0c951a4636986908dbf1c5436f87a90b15498e1048078a4c308240ec518387c6460a92ac5310a5e49528b4c3dd22d1075e0e381d6a4bf071c01c81dc8f631f0c3d8525d8cea183a92dc5e10b09496631a8121056d495e0e381dca4ab12ec22352538c0219ac13e525188ba037407f524f8aba0772926c63502421232925c1b10316146c38687d90f25492607f86f98e3204363d986f88213197c265408f821a0054084408d811e00440465247866a491a082c0e70209491e2d480a7077d1b962a786e90dd61b7c37287bb0f5618342928586a47b148c2c240e781ce03940d4471f8b0e48f438f43fd8bb60ff234dc5170bb610021a1c33106851a6634c86a90d3548c60e982852461490628b83fc8ed31e443b4476d8f8e1db23b1c33106911b7636e8762800f001c0029240a47b1f1c3d34775866248f2391c7c70e451b863708774a48b15ac1a952438dbe1ea2920c2d70bde09a239bc6e10e6d1d9636f8764a47f0cc41a3523d8aca0d2239ac7c70e3d1c9639a87c30e4948ee08d811f005548e608e8119005548de32f8147099548d603181f48f971d0c3ec87ca863f0c1418f5233813e08ec114523181d217e413d522f831e065c0bb522d8286051c1e0522b839e008429c81f6a45306440cc817683b3071c0ec52278d621aa411182eea2c3457c2f09160a44b2fbc20f8970a447105c20d840312f5488620c841d080e2f6290fc44d08be415a90ed21d243e00bc0198f40a43f487475280391d1148760188037007a3a2a90dc1bd0639) (ReplayFast.packedGroup 6 0xb4a9fcc6b106221af418682d30c8d4fde1698d5aa7eb0c4418993f380ae07ba9f8c3070caa1e7a9f7cb2f05ea2c824b8c97127de2f6420a896ea7df10a4208896892e325c45ed841317dd4d869b081d88bfb18042fe53ed928a107c59b53eb8caa1a029f4c06f15594f9e0cb84cea6ab49041ff83b526a94f961c392c6a7c701ec9f0d26503b14f7e0a8866b09954f7605d80bd00550b7e09d865505bd4f6e3128117054509b691c802b04da0ada9ecc4e509be306a8fbc121092147260db813481e70f4c3e391c907d247da077c0f301de06a29ebd1f51fba0f448ed53d589da13bc26a8a7aa7a7039c0218106a7a313b427784e714e54f3e364865309c24d9a9e6c30f028a06a29c8c0c90b9e4e429e5c14505dd4f260389380a78f176c06583fe8543045c15053c5824606a23a2c7450e9d4cde0de9336a787101420f841712d14f060a292dca70b05149c253bf843a0bba377c6ef277b1c0409653bb809a07a29dcc6530d014ede381873ea76b09f4929860309954ece0218086a76303a413b53af8242123a9d6c337066a1322150c62505414eae0cc9240a7531c04377470b8e1619fa9d3c58724861d6a9d1c179245205dc9d180d6a74b128c96b53a3808602049c153a18086042a334c669044a0bba9cfc043257200aa819d1b5206611c48c9539da57202129cdd2c30a354e660228342a72f1c043a88320a72b16ec2f453938086039c085538784464e1a9c8c35b07fd4e3e1ab839c8f171e2c3ca538d8e9612da0b3c31f02ce4e2e3848752a7134d8419e538784ea00aa9c2c21d25954e0e0a0814300554e060888134a6ff17dc96f537d83520abc123537b828a4b2a9bcc6ab0d661a5a9bbc22904594dd633086968bfb17f436153738b0e4dc69218714a6df169c114534d85f24d329abc2f726ad4db635c8246a6d7159491f53698d924d9e18f93658d024d8e3d2874ea6c31c743b0535fa62e04d29aed23905714d6e33584cea6b316e42a45357827613c40d887950e0e02bc0b3470b8e161f5209fc13f0cb20b829aac3590a914d4e02b92848ba317442f453518ac60d029a7c11302694d36364831ea697051c26653498332035a9a3c653096d4d1607c8164a6870d5c1ff86b9091d4d06366831ea66f1b3c18f53198cbe13323dbc7550f6d4c5e3818752a60f04f432984b5885e12d2976c25301194b562e48236a59b1b843ae52c38f4a1e5295cc05300aa06a2955c18b0f414a7e2e783fea53b156c99952998b9e17a293cc357091d49ce36384f10a3549c607a860304f949ae2ad87a8a49f158494c524b8a16492a922c37f25a9486e0e792ec8fbb00cc93547db95424c1a3ecc031253d1f5e2ae925c8f9f0c3c99b47cd8a264c623e4c50d262d1f1e1eb92b88f8b00d496147c38cba49ca1a4c33506911ef618592cc860b0c1495547b58b2a4a723d9c32b24891ebe01e924e8f37157492b41db838e076a3c8c6cf24f11e3601f927084c7073413141d5838e0752190c3050641085e0e582168437072c10d4219839608621d9c32d07650d3e195834e86ab0cac1aa42a386120a8a0f4c1c903d1079e0e481e6846f0c2c11b429f86120a7a10ac1cb042909a60e6826884cb07341324757860a486a18ec30506390c6e182831a86330c1418c4435865e10d21a8c32b06a10d4e195835288630cbc2184439865e10e2219c32f086512de28684b6813b1d5c04e47558eae1d52398c7570e61062e3cd818a8e131e6c384474b8f361e32381c79b0e051c763a5871c8ddb1d2c376400f8f22003a3c2c7910f091dbe3c8876e8deb1e4437a47778f221dda396c7b50e591df63e2877c8f4b1f3c3e6478b8f9e1e2a3a2c7cf0e891e7e3ec879e8dc71f6437147898fb21e223bdc7d90ef51d0e3ec87428e771f6439d47a38f661ef23a4c7b30e911d063d987408e8f1f0c3a346f38f861bca3c1c7c90f051c3e3e3870e8db71f1c36d47718f8e1dc2353c7db0d4d1e863ee86a68f3f1f5c35345978f5e165a294c7a30a511c463d085288e1f1e7c294470d8f4a14a20c5c71103151bbe387818a8dc71c340c5409d8dde0272007c6e3001d1b6e36d800e83bb071c2aa81dca65b011c3b142df860e0b7a170c30705c112e628684b8896b143425a44798a1e11e223bc50f08ed11ee287847a886f0cbc21b451b8a16146a90fc467243d4c56198932c8213144c08452d7837a4b5a97bc30f26290d1e1988346864f0c3419352e7839e4b9a978c1d125ed4b7618792dca56b0cdc97852938af24a4a93bc6cf24ed07b62ca92b4818f031c0f652978c064a5a994c55924bd494e0e99252a4df0cac937417b866205ea91bc4fb246d091e18982468803145c20044c78a26131a1a0c33106810f0e19a83c2877b0cd41de43bb866a0eea1fdc51707f50fe628b83f887ff145c1ff42b586220ad215cc31105710aee18882ba88830cdc22042f1861e0bc2175c30f05d50ba618782e883eb073c0fa41f1839e07c20fbc1cf03ed48ce0e8923284ef074c13b427b83a609ea224c3370891110e19b844283df073c0f7436b86660daa248c5150921123e28a848e891b145424642b386220aca15bc311056d09fe0e9827e84f3074c13c427d83a609f2114c1d104510db6199836c86d30ccc1b4436586660d921b3c33306cd0efe19a83be87830cd41e04447866e111a244c5150911)) (q (ReplayFast.packedGroup 6 0x318a2e2d37328750d56674804106aa165e0ec8d9f0e2a31a4921838b258d0d560208329038e0c3c1888313041207bc0f893f51c52511c00d853518ae08a42f78c5524ae1c4c36e870f0b2a1eca16ccce91bbe15ac0eb85bf0e2a177c9218582842731446748d731bbe15ac0e6d37303ad02de1878311015703a413f409d8e222c646928ce91a56351c1888313013a4fd462681ef03e238a400d801d0a6a14dc68c830f062608a468b81cd009e0dcc2b5832901561d6436e835306aa0fb423983bf25b234c469b85951af502ae19487c501563544143864119ca119c69e40ab88d611646a08d37088e12ec69883d1193102766748d2b1a8e16ac35886bd1a3a191c30a8e2306e615ac1948035009e082c922940d024e1e9c3d58ce50dba1ccc375828506a60d5403c8d191a4202dc23981cd25be34dc2f880e30e1e09a436d85c504260ec432b82d9015602742cb4b198e222c8469293f919d234ac6a3837316324fd473d8641189a339469e83a30252271a58ccb2119d24fd46958d251a8e0dcc68e83a11631341e9fe8a8896432c849fc4c7f88e24482639c04f00f52c866748c73164200f43038ce9065231fc6838e1f1a9608240ec871b0ebe1f14a2784671b1e38543208db89a9733a4a224d079a0e0dcc1ba944c9a0f181c63f8d07289a367c10393f527f6316a683c0db009e36bc5a08dc51a964c0c2338d069a9704a4683c6411cc12d0601e8127040a4f8a590c6070e2233a4a258c7f1a96019c59083751b5e341c5a086411b8a373c1158d949683068435e848f074639845a0847526fe393a6e7d4511bb936be02094409643019c3038c7f0ac233a41878e1f04120e2ca278d8f1b720af43208dd91b5e0e8c5904db999d236e46e79451861e0c4418682d7163e2c5416089c2a89f50fc705ccb507a2382a6a5cce9289a352ca22544da7ea320a6a5c607289631fc674830f06220c4c1b98d9f040e352c0f781f127ea316c00d85350c8208a41d18c5516430b5c590544b99d231ce6ef8dfb18e651262b59361841200cc9b054418ad608249b0c37f27851bc637880b09cf715846748d2b27ea313402780351a8e0dcc2b581a10d7a19042478d3d1bb21a3c6a0845f067a1d6436e835508ea4dfc69b4dd986220c4c73d86209b5f0104674868f1bba373c6d78dd906e619046ea845f067a4d849fa8c5e9a974fd46ee820918bd31fe6a58ce918fe369c6cf820927ea315aa0fd38903b138a618783110626507c0f74d9f8082076438a924328191c46187831106261c446cf8e29283f007413f8e7b8a6e07c2714c311062607ba6d4c04f024e01ea6cfcd9907b636a26a5c30f06220c4c13c82770a6e00740fb4c87861e0c44702941f1b3131fe18783111b3e507c71447118e2237ec73d83e919a51c466a5871118e74fd463147118e224fd46434711879e31fca1f87110b1e5102388c3cf18fe1c442f88c7298ff4fd46374c7386220c4c0f781f127ea006c29a8c73078212ec1f28c7e8e230f3c1949447039a1c443b287b399d20c4418981ef03e24fd4025801b0a6a31a463783bf06e60fb43d9544799d20c4418985690ad607dc02b8c68a88b4fd46345441a7ea3152711d3f51899352e71182091a95388e67494411bbe0f6c7115441a882352e69283db1a95510e3d98079082a16129b0c03326c1510601987a986fe013c3d486dd0f66076438d86eb081201e23d4c56b06fe1ea2a1fc30f062650f62d480a7045135ce6288311062635cc29581f0a87700cc0ed5439802248faa1bc0150ec550d600887629ae735cc6284d838a9e360aa19c6e10ecd4fde2a993c3a6e6076a911c5110172062a6c1c5ef0e7d02b6389871b0db61bec05680fe9aff1ddc38d4d7b8be21c3a6b9c311062635be3b1801103dd358e007871a9a274f0c9118bd9081225ba674c311062615e403181f68df300f409386f8993f01640454c5198a2358c1ee8c9e98a331446748047262a344a6b4d38924ad355e2b5834e98a350d46ab8d8308e2358c62885631a2735fc1f18c9e98a350d46ab8d8308e2358ca19871b1af61bac2348d731a2600f4a038c9f18a208241a0836f072a35a402780d100f1357e23e8d5b80b20daa6abcd571ab6344c01e94330e361bec6af80fa9ab750d46ad8d7308ce04a46b1943118a1356e320943501ee4fdc6ad8127025631446b994091ac6116c6b79429051150d66ab94331a2600f438d86fb1abe03fa5d3c2f305f22e9aa19cd13007a50cc2a98d7aa867495c68954318aca50be02287628e7f11a430647038e7e1c0c098542d8d621af43234d5f993e056c6af4d5781ba036c6b794291aad50ae22e860ca8530c3c188942781ea180c13f54258b3a16faa11c7190f461822a10c7b10b5d000e001800504361c94134541f8bf209e2a0ec2f31659506e16b858f25891bce3798716a83350140ec477f8efe4f6aa0bc5f70d1e1882518ca3314620bd451f46f981fa1be40ed541586fe15ac0278354a82715941a35411807a503e07e86f903b150361b9856b258d502e23e92dea8131594a03c39b068d2c66188830d1632271c1608b2ea80b18349ffc7a30e314fde68993ff06220c345448d7b040e4fdaa01c7b90c194ffe188830d05a64ffaa00c60d0f821c7492b447b8efe11ea9ffc30d1ab64ff69fe82bf058627129fec9a705822a329fdc311061a) (ReplayFast.packedGroup 6 0x1b6a6bfc77707db1b5c361406d80da3ae41f18e8880db14b42a5852b00da0f2c1f183ec99b313f40a3850698af13f428387d7828e133a3bbc62b095d0fb68388ffb20a217b4104926107820efc389871b09620fb436e87710dd61efc825836b08e610e41c880d1001601e2036c54b1ea63d0462b8715248608241c885e10b1501ae296852b005a004c008806b00da1ddc3eb8f531e823d542f68c570e261b743b88cd907923d3266cc3c1077e12c41f684310f7e11cc1b58f4a98af08242a581d88faf14b42a5852b065e0f8c8388ffb0bda071c10487d72096315c38981d898af15ac36e870f0f7e0eac1f683bf20a11f5e10485ed06d611cc0ec83cb0e2641443b883c1096210c23bbceb91d4a3aec74485ed26521c643d187d71d5501b62a5802d00260044036877719b23a2c1f18ece8fb319bc0aa85048eef17b42a587d91afe14b42a5852b07c61dda3dfc56b06fe013c1a947778bda1ddc3df860c8eef17b406e87690eee10d421b847309620dac1e090bd218615ac1bf8c569a6f34dc0ad87bf0df649423ecc5ed0fb235fe10494188fb33dac3ec8d7e9b4f0a940fa4d7f8f8234dc7ad47d99ed617b406e86fd0fb23d947ad8d370f721dc421a8473095d33063308692815b15b49dd406d80da02b475143af8722496a056cf6d04120e44564406d81ba152c016832f07c6437c79f820921be071c79f81d90e361bec07e80ad00da2b22035cccd00d648641f18fe680d714b42a5852b005a004c008806b21b63cec7f281c7198217b406e802d0026004421a843708e612c41b583c123da47e402780991afd01ae2f680dd0a5a152c29583e31ed23a7c0358d7f1b2a10dc25883c1075e3f2a6cac1c7198101ae06e804f1f820dac23984350ef21bf438e80fd00d607626bfc1c70bda037419786db280533662f681c7280a1eba666d06d07c63d42660cd7f0f5d187e30f86929977029405382ee996b18d48fb4cad86ca0db402c83a68e8f495c17f87470e2d329601c80331d25324e111814d05d12d9e07182691926495a001c0030a42075c38987230e662d9a001c26500061cdc38c81d4988f00f416b80db04361c9c39187370e2609a4290925684c309846524af38abe01040ec4261995a157c02092570e261c8c39982611976311c65a82870c82331c22f844d199a33042fb8af515e532d6020855f24ae1c4c3998735013a1ac435e8ca9052607e466c82670a4a17ac2f881e91982014465a940b0c99336604e800b03d215b46694cbb813a0b5c0f68cbb16ce0a4c6548641198e117c2268ccd198217dc651c4bb25692d9e13282630a4e003410d42618082157c92b871306520274187831119460b5c1308b67050e0a4c6544ca39946311c1e7822b19b1363e2af8d2b8082495a66fc55d0bde07641338c938e661c4a58dc6e30e992c161cc808682cf06bc0b3478d8f1a32b257ac68f15e315843104261813a0724187831106262c6c5928af504c234aa3c6cc991a2e02740c9819b195e329464981710082157c06d92570e261c6c38a871d0e661bec921878d05120a3457882690a4a19046638cd303fa4f92578c0db15e203fc2338d8e95e70f3c66c4af185ae311c65180db06520c44189830d02be0bdc1798ccd079e33643478b77160a0984386c09d03920c3c189870c8f1b036c194809d145e0a4c654878d15e20b5c5798ca295e302741878af095e702740e4830f06260c3413082f315e61c360f281e30e1a1b6c2c6809104511e3651b878d08ce337c6c7c641198d2c562b0941695e30c4c57881e11515290652081e1143528be1878311061a2c5458b82f3145d35ee23e836a97230bdc5c84d179a2e32626a8c1271aa135ce39a81e69aa30e2c9814d178426345a6a5c33d259a10d268bcd1719a5350618783110bf20a0c13c4d3788ba17b492e4d3185ea1822695c1e504221c3a68bd429013a0c440fe8caf0082345c91880b70bd6076c38c87a31982337c22c860c9a2f324c68b8cae9a3317b43064d17808202740fe81db0e361d7ca148cc108b60e0c19e4ce986260c3412d4c8d872215ac027944298af013c62b4c798ad617841bc858498d301e4969858498bf0e9491f4c5787de0d4a62ac12b01f9314616b8002989b313401a802f195d3136631803b1881311e651943f19752c862b5858496330c4c186928d0e2317a412d465783e214aca1c81ee8b2f0c4c186928d04b50dd62fb92d886ab14f411442d9812e02646c4943f1bc902766b9809d0427084c2a985511a49084e6fd855f1a8d02766b98c51013a084c9fa8ce91c3e37ec6418375009e0104188831303de07c4714801b0a6a15a46d3830f062608a46ca92571bba1c4c16b87230dba07b41a98e3907da0efa109cc511ae6027458c871119d21ac418886bd06260d5432385610c36185432b85971bbe084c16c837f0a6a318c02b81f68b2f195c6748311062648ac0e7804103b2367c38a92431642019c2cb85690a9216747054b2199d20c44189944718d2160c02b85df03ee1ece29a85be8caf081c10493f518b50d566288d7306aa33a4187831106264fd40f781f11c52006c29a85690452195c2cb8209191a31a462b8c550c820a1c1b98c790746311c62f846705ae2e622cbc0410b2d195e62893f51ae633a46ef8c6304120dfc109435599d20c4418993f503e215a41aa8ddf26c2))) (q (q (ReplayFast.packedGroup 6 0xd9495091411ab2314c1b78395003a036c09393e32606116c2218d7081673d34675856d0ad6374c28e85690a2a145c10381d90e361bac05992f52282314c093804a816715b42b58dd3040e14740ec871524861c643a0871b0dd61bec38987331e9a33ac0d186bb056e149428a85091876368406d826904ce0a54a0f93e5024e03ec257813b06de162c164807f16821b3417981af01662c6c18f541f8ada15ac6b5856925cd012e28a851706ca4a841b7804b00f54f9628a851718da4bd46294f4d81ee39fe1d68e418d5e1aec3234dd38a2a145c6dd92f51ab936ae28a85171e99365e0fe820918a53606020941e9a9f145428b94409a1b1bb43b543ad992e07741d681dd19c52d2e99f8c96875b4cfc65943ab8a26145c1d683ab1695325e0ee8c968b031e9c2c04ced86fa0dcc6fa41dd83ba3d2c1f18d4f0b1b07744bc8dd319da0f8c6868d810b1a448472a4d818a2a145c2b6856b1b0116362898517038e154c6d58d970b1a0eea6d5c7131ea5365e19787230e1e4b142f885ed05aa36ac71e8e868fbb01343ee4ced83ba496c6e98ced24b6365c92d85130a2e0eec296932d07d236326e9cf4b03b934163998264865b39fc3ad41dd9a0a0cb472083d703b90ebe02192e902150776a238e411a6a0774994897927ca153438a9243075e31c402183e91bd2159491f836f0bc216021d7c71524864f942a68209075d07764bc8e451ba6448471785ed0a9a19d4a1181dc83cf15b4026820303cd511e01c8d3507ae3902a21c55324c139061e58e409b03389c97a8d8099ef0ae413d432d99ee3414196925d28850cb689083dd12f2154c0e3944724ba37a46f793e31b3a0cb42f88f530e261c3c2ca822b1b19511e92e897923f6505c1159443038e154c7a9871307ba37a47048def27c6363419685ed0b2a1c3aa22c36f095d510e69483d11a6951062b6856b2873345497a8d2ea82f17e41428af4a80b06f4367832124f64b5a9fed43906cd341667b8cfb832a06740b8851309fd33de6828cfa99d7145428b856d0ad633ac97a8cf6a7f31454257497787de03444bb4d0587c234129f2c5150a2e15b42b58d6d25ea383a9d4d3a9025d450628a851722814f8e28a85170ada15ac6b392f51bc54eee8908dee9c33145428b8d7725ea38629bfc04326e7015c0454e2d8a2a145c6c292f51c59497e074827c9a0b38dc92f925d1a09497e1eb8e749bf3145428b856d0ad635e497a8e1c9a0b0f446fc4cfb9a0a0f5467d4f538aa6497a73fd2430b0138f62fc80e9050a09f266bc195033a144c99f8f52954b2af41608aa492f3335c1e583e31c7a3d2c73f49778a2a144c28b8977085e25e29b3c113036e1274363933d0a354d8e02c92a0a6c3145428b8059072e0d9a9a4c195033a144c07b815d02e612cc22b8a6ca4bb158c996525b8a26145c05385a9078549262fc827ca48b0344490490f81a20fbc487522b8a26145c1de83bb002614b43b149ff883a27fa8fdc5150a2641428f7c5f90c4145061cc8e809f9f1b3418d4e89a6c619fa73dd3e100fd338e6718ccb228247dc19c91ef19ae3a242a88e7b0f561d7c7e7833ca3ef11348908cc4a3df335c28a8517193a07f41048ca1188a015c97a804323db0e740455141992e335c6718ccb08ce00fc7448551067a1d8438e8d2b1939448628a85132241338e6718fcf80823272671ccd719c63f3c66b50bd8bee4b927e7c551193a076438a92431cf53d4e0b884fe99c73a242a885150a263d4c6558fcf193a010485e8c97050e0a046718ca70bde4ccc22c8cc5224303ac22150bd993a010485e828319c611c419e87610e3a1e6a85ec0f70c820a327e7cfcf188a082464e4fcf993a01047a98cab1d12154428a85131f9e325c3208ce308e24ccc2f685ef198a329c828c337252d3f3e7a98cab1d121544021864119c6042c0758cc50bda11649994fc58522099a7a9c20719393d3665c92f519413d2e28985171d4716741dd4e898a2a145c1b7838b06e6311465c8e8180b20d9a73dc5510a2a145ca068cb925ea32842b6858706de0e2c1b380591889398653984d714d9393e335815105dd38e617c82f713bd388e364865326cd387e36b864c8c9f1b4c3274e15870e154410085869c1703bc96c4dfb831a4d226ecc0ff086e373e3b886f69b731b5c3228daf8d7217a2666c3cb1d8d31e60ad92508ce7197c263433f82b6492492b40e18b3a0efa049c1c70f5d01b62d483c080d7153463c937103b101a60228047005a004c00885650ac60cfc035806d08ba01a479f83e31d4501a60088013005a01b422e809300d23fa422e854b1eda082429681d90e2a490c29580e10a4a0eba070c20903b21c4c36e871b0dd61c549218c8d1f8a0dac239877101ba10e425883c107923f3a034c011002600b4036845d00d20f8c86f40698022004c016806d08ba024c2a5820903b21c6c37586f50722034403f8079001203e403480b0812714b4295921921ba3f9c79e8011199a4ca438c87490e361bec38987710e6a071c06e802d00260cbc070912d009a025436d80970132024c8a091fb078212c4339822f03ce14942b7843923de11cc1b546739d063a04016801304520b548df815b05f603ec17f81b5024a049c339818b0ea60c82070c01101c133360fd912d01c34a141178239254e4502036c06d1999025619780e1012a) (ReplayFast.packedGroup 6 0x110c9728d9d01b2008c00e85370bd614f41e18de90762319c9738291250a099c39b8529047216546c643ab88f6154c0e3803101ee02cc195804b0a2a144c28b847125f6361419b929708864b946d680d90046007429b85eb0a7a0f0c72283ab04ce0a440fa43b18aa6071c195804f24c21c4c36e86db0e1e0ec43df43ab8e6e14a414683aa88f700c423d8d2908e2355223dc47b217a34ea23dc03108b634a223bc3a1095d00c6018852f25ca15942b1922b08ee117414a40318062501c0229315245611ec234845108ee42f414a447b9c6a0f2473444779c5e0f2472a42959c8a0f247434031816614542898031052a50dc2214295852a31dc22e8cd719210a5607b921d2456069c0ca8295193a34d469d80d712ed0a561bf82090aa6012c9e14031852a11dc23d803108ae34ec63b820900660dfc02786e700f6049c3208dbc8dcf1b9c36e87bf07de48ac7174031852a11ec0258d451902154c104837f00621b9c37686dd0f5a1efc2c6c4070b0900c6320803088f711ec73c845d1c9911ee23784571cb111de28a85130a2e42f422192e5004614f41e1847b08de355464884771c8911ee6a28c811c6e11de10483ef28761efc21ac7690e350a5614a90bd086a39e42348e5e886b11bc2318e6e852b0a5423184571c910a5672684511cbd00c66e18c81006236a2059c0b305290b2609489f4852b145428b9438816702cc65c4125872a4fe2059c2c927ca00cc10485150a2e163470c812501660a5422e845b08ae38b421a92f51ace0e542b293fc886b378c66b8e1c816726cc28a8513066e4a5c85e844325ca02cc7168015003a14dc66f847125420a446f18d6b03ee4c546d5822f0472389c9538d90824b26cc2c68e1905924f9401982090aa6076438987190e661dc43d186f9281e1cfc6e981250e7202cc21a829508f611dc66f90bd1c5911ee28a8ad688ef1dfc23b44358be2099c21a93db0c4a11ea39cc2a50a8e1ce24d9c0dd01b6315414a860301651cfe6b5833305924f9410480330aa6076438c87a30df2374c39cc6411c5a1ce430646f78066510a2c6c2c927ca04a410485150afb26dc4d9849513610b2639f8dd10e7e36ac697873f0dee15f429b85530b1a315401e833f217a0a5422d84511bc6386432082c898ab145428980d901ba112414a473f8a2a145c97a8d150dee42f439f8c97052a037428b851525ea4d846b391411c32119c2a8803f1b560cfc6b0473f8dee03dc1d646f78afa14e435786bb1c5a1ce437b91410c891ce628a85130bda17bc14a929701651bde65c86af0d76191c6b580571c5a34bc62a873318da07bc2a7857d0a6a012c11c8d9118be378c37b8e190e7e1f0438e873898bf071c289851706521c3c2ca83bb1c1d31566b5854f0f7232e439f8e190dee378c238860c8e73071c3d78cb88afb1ce4059857d26c631546f186af0d760b243264c55a6c636ac1e883e91c1e3d2c7134c3b81ba114462a4739a6c635ac02b81a30d76097439c82b703e91ce69b18d6b25ce4d4c6978cb9007a154c1178d6b1b5608e46c8809724ae1c4c39187330432149c636457da6c61ce2059c5150a2e30ea025c56b0ada15a40258e190afa4f8c62f8d6b0dee4f940598cb88def0e6c0229372816715ac2b686f71c5a15a40258e190afa4f8c62f8d6b0166147429285150a2600c46a792610e261c6439987a318da50ac14a8ceb0885317e28a8517072a0d9237bc56b0ada012c70c8641016515f62b5856d18be15f4238845b0dee38b22bec0b30ad615b40258e190afa19047164ceb803a07d2636c291054a368406d82668afb317c01f8d4f0a3a14942be4c5f8ad615b40258e19016614742928c971a9e44843208041052a38b422c857da6661474292857d2831012e35d84930d5e012c32247399ad6015c6d3404b8ad615b402586f7a17a0a52025cc6d0a2a1bdc0258b53093a2d42025cd5118da1ce46a7856d0ad64f941c9856518da124c28e8569006608240ec871b0df61bac03d804b001603f464b804718bd1ce6059856b0ada14942b493611ad64b9c02b8da7052236846a780e304ce1ce437d8b4b01fb00f407e46f79aa231b4059856b0ada14742928569050e0a0c6a78ceb007a03746fc80fd0dee0434399871903b208249f293611ad636847e292e69bf300f409493e526c2374419f8daa9aa34f8c1c38c6d0ad615b428e85251aa237e465c851d0a4a037401f9303067a1d643b087710dfa10d421b80ff093a2d4c30d93d89aa3144c65c80dd007e4c0c19e87590ec21dc437e843501fe12740aa8b530c361402636c56b0ada31b46a88e2c98db15ac2b6844f08d231b414a4d518ad615b485e829508a232e60ee8daa98db448464b4c3b9b424bd46ac40b3816603ee35d86af0c9902ce2b6856b1ba6147428a80b323f603ec9f2820b1cfe049c14a84af18764f8c1ca836f0ada15ac9f280310a3a353c0ec8cb90e360344375807e9877037422d8d50852b145428b8d7125ea384a07dc0b323f615ac8a08e131e9a33ac14a80fb0ada374c28e851505924f8c61d871b0ebe511419e4c3b81f614746a78b1b840e0762164c6af0d76502432342958ad615b422d845d27c6502471640fb807a353a059c56d0ad6374c2b481a30d760adc7a68ceb01f635ac059803125ce31b2059c0b31a9d03ee2b6851d0ad21454289851725ea)) (q (ReplayFast.packedGroup 6 0x373693882ba9b8742dc7b583d1218536c602a84909b5b26e456e84a315d535c66b890b707ba3daa5decbcf080a2ef26d5c15105e136a603192849b3b2ef42058bce9323017c6ce497d92fa10144c84b89822604445c44da780c2120c1b54da3a0862d2c8374da18026006c0454d9f8c82159a3b4c05700aa0aea390c7210ed249ba6cec2ab03e91d5e96b927b0ead364696980789b0b05141764d79848a17726bbcd77215a0f5c7ae4d7787d20f3c7b04d7187b60f8c7ae4d6d837e05c26b5c05906d101de019807687631b241d84b678be22d9a6b3d0bd1c15098668b82609abb00e4035433f80720cfa69bc5551a6d35662a88d9e9aa306cc9e44d4fa7ea486a4d9c3851365352e01c81d89a8b00f40ec464f861e193a69fc56d1c2931e601b8c789a570c2c9114d2389b24f6268cc4df260d3456185927e815b080c0564ca58082329216fc2f705bd1f160d7934c86530ca43e247578d9e1d5a675c0c1253d3316289923699730de41c190aa994f12ec1e04ca189a64e92640c1bf274531c602c8399259d31b631a93ae98a70874727497198a625c2630c1470995317e030836698ab4b0478c83711e1d314e6298c55081e109c6024c5598a625ec206899098a71094211840b12f9017602e81a897eb105c20d841913212e060df80bd03512d2e235847120cd28e651c8b4b13660de47894b4b969628e61c28a38969726cc7844a65859a07c251cc39106f647124d9c38306e23c6a4bbc09d03fa07e46e2407783f64f8403b426184c232ba410c5fd04f9207e28b80c103511f4e0da81308f6b073c199857925111ebe40f88210a911dfe5198b3301f227123b0c2f314751d6e1798a388e7f16a405384fb07811be62e985488dcf1ad49204529814a13041e044758da219121d8c4e10ca64ee49e787d302fa4e32164c1c1250503fe228846908ce0ec4704403181fe0b240188ccb19ae397c1ea8e351e960fac7344031859242f4018847519ae393223ac0b3059200c423a8515032a067428b8cd7267e334464b81730a521b9c2028a648dcf33440ad8dda8a531454289851717fe307c1d48e37075b3d2c1f18e74806302cc018844b08ea145428c8c0c8063134485e8195033a33140ee815d01ee00c40b98528859303fc37381dd19960b243738c97224207741d6855101fe02cc6768ca7198a32748fb85f101c611d40208d4a859303fc3738c97059248c415280fa8dcf0eb42a880ff016633b41648031007e0cf43b0871d0dce1be48fd85f90e7e036406e8d3b03b6081c6de82a50eb30a0c13d473f8062154498146f9816603fc37383ad006233b42a8930301b21be406e80db1b451be628a85130bee1122373c2c90dce03fc059834b0a2a144c37c85f70892005402b91ec8df303fc37c8e4901ba0eb401f80310aa203fc6658d3f067e375a37cc03101fe02cc676834b073a145439f46e7875a00c407f80b319da154401f833d0eb6490c3b086ed0eb20d2c28a83a30dce1be439fcbdf093a2f8237cc6dd007e154407f80b318fa323407f82091a7d1b9e07f80b306960e8c0188ced13e90eb61d683b1a17a37ba1d6c6e7016603fc6fa8475006233b428a8bdf01660d2c1ce40ff875a0ec407f8d290aa642f46f7803101ba00f4659833f1b991b9e0ee8cb287632d2c37c9409076200c405981a7032a035c39f83ef24561b9c65f473f86fe012c28b87bf17f225d436e80d108521e9c64e85530b091be6a0486f90e73077462246f9a17a502463b8c4519ae48ac640934918e11b9e068893688f7398453743b181fe0ec423d81dd0c8232aa23dc0ff006211ec2a98209007a42f437394091bde373465980dd067d1b9e63b80dd0dcd11ee0ca819d01ee05c40d38d291a463274a04815b189e035c92243b1840e082c6949409189d03fe059855106e60ec423d80ff040e348c64e81dd006e056c01880dd256503fe1d883ad01660dcc2a88031007e037419e87610dfa1c740ec8d2301fe327223dc64108f51b9e630833f188911ee68f8cab03ba00dc2a880310762037419f8db081ff056c07f43b181660dcc2a890bd198a077401b8031067a1d8438e8551217a34ac69d437d97f63064209898485931ce41be8d85006202cc1d88d6706e61be42a8833d0eb6490c1648d770c8250346ae82071a290df601880b30762359c1b986f90aa20cf43ae87a306fa34646b843b186fa35c401880f70166144c28b922b1ada0fbc5fb84b319f635e21bec031059202cc0d185150d76144c28b8337085a4a5c15d90bd25ca110c720853d00460af41e18d6d07de2fd45c08625022e1dfc23c42c981660df41d886e71ace1ce4018847b0592314a373c6e70e73077465046e78df215441d880b306fa1454018833d0eba1e8c3738d7108ea2f7a373c5150a261b9a37cc0411a291b9e19b9297217a35646c18d84876332843738d6d0166077401886f9076235e237cc1dd01ee33ea373c0b309260d2c915839c8a531464537447b808a124c35786bb26d619121d8c51707de14645fc4267838e1ebc95287b48063099c85e847b0aa602cc018846708b639243208dbd040e367a1d5c40715a500c613390bd08f600f42a98031016637bc2288df50c8236dc10381d90e2a490c2a9804b06f2161a133c47b007a154c0e3803101660cac02585150a26145c1d58d671c1211746f78337252e) (ReplayFast.packedGroup 6 0x4ff493d53a5a75e4e92a23d44724464432a39c01728e5042608480e092cf1ad43568695051a259c27f4f2b88d6114c7954edf9dbe3b2c0fe8f34a91b3da40fd8f7e9d1b3a340fe8e9ea9173da41018f56a8ab4354101907ea713363c2af804127114c0e2ad90dc980312746005219a182080c83d5097a106080c86d5021a03640a422c9020a103037422d93029d830a3ca2a828a92cf393c4b34ebd8aa648620ffc1ff1daa3b3475e82011d813b5676a820703f23b8276aced51df507fe84b820b03fe0814840548983e60e8284bd48720ea080c84b5487841207ec87b45578aae154486d54858aa615642af91e4a90715cc94254818ae609049424ed583fa3b52a3fc56d254b07f49fb517d8b324a942ee5171a2e211c422d917ca2e345c422e9166a8fb51f47568eb108b23aeaa3ed47d08e2116c795547d9e2e1174786546f88b6432a987ca21261e2af28fcd46f23f213faa3dc5ed0c1d3b5ea3d8f051d8607f476b547ba8f642941019076a8f707ec1049104a8f342bc7f8845d21712f565f18bd508222f82a3bc41d17c551d62a987dca8e7009c0e99471820e0a32a37c68f09fe133c07580f5051951b65668407158d51ae77b909303f643d2a34cbe9093227e29dcc2f32771519e5608a2305e62acaa32c417083223faa31caeb25f22b0aa30c41908062b525edc40517b5517e30d8474a8bb517478283831dfd51761c88385232d4a1e1f89286a5ff074c97f46098bda1822a15c6032855516e01e8eaca81b15640ec534b895e4d2c27f538da81a4e32a28c6b50d5a1a5a5dad451083a10645da4a698832100c53453b98276059a93dc10124f545e67cf83cb22f1458e1c1837922c54e369dc938ca8a703bc221539ba4422fba411c1b51045415e36086bf02d5389e82b84592081295e4f8939b14ad36766ce8bb528a62eda6cecd9d0846389a1f7c3ef119d51663668320975729f41798baaa8af06d4097545581d2041aa29c411176151465db8417179d178e36685e2a89f1ab435c944d8c36191a324c61b0c914d0636685e30f6e4d02a25c18f033e035a3ccc7990e12146c4f293211341463ea2583d9078e463aa25d1a5078a46521cfc33306620e7aa06d3b9036a06bc4d04a4da81a0bd417c8a4ca81b2eb41798a7ea68b08749e54967a83209fa4abc91b12cd1f1e36086bf0b4608a4a06809f03510f4e1f884ce81e70f4c07987c707d60f9c8e641e980a207a248ec4f72689246e48d891d05ee255aa23c61705191bf637e87ac92370bd417c891aa88b102460254418b3216faa1dc107051150e62de8548a86f1e9433d4965883a259297fd419005505fe35a92ff0b7605fc989542b81ea111a9a4c26b26920bb2a10c6b50d5a1a4aa0fc10102e147de35a86b923ed47b627891eca8331b0435f80ed1c31503e11180a8a81b028c9d153fd8a7615042ee53c986664f229f2ca5517260bdc5e853e381d6041a9f0cfa923460f448c953d982220a7a524c2f514914f3e2b8836ca7930cd496093c381820fea595cb2b167149a60199268a69b017c9a64f19a7860e441bc8f18a7873cbc1bd91eaa77306f40d881b713354ebe9d7838707263bfa9d7d19707123c129d2d1b123260e2c78053a38b4608a205ec57106c9019605e811d00c92d8e2958b62a73703e45e24b9597a6295c17b8b9496f7044c0888b7aa5ff185c97f442da46e10b29c6c9ef035a29525decbbd083a101c5dd4b638a5a177251ecb6305f228f29b1cbc927b62dca595ca3d05e62caa960c53925814d3636086b50d7e1ab49a653618b420efa49ac41f080a24d29a6d2e303ed4d2e21d8490a693065c15b48c7918e1014461527f8046041a925c0f909ee1b1c251927e9b0b136409e924a9527286407c8a9284e709cc6c24cad995a0e72381c1e10e054cee99d93daa67b07849ed533ba76e4722999c43b0c094c1e72784fea5f714dc29e85dc830706b40c1831c9c8b044472252e781f206d417c84f7060a060e3a887530e021c240c152e5856e0ad408e9284a5a7044490d52c18a7e1772959d33b0a354a962b883a0a54309ac1765297839e074c15a527f835a146c3cb87950e021c1c0c1c183026149ee36086bf02da040c9ee81a8a4cf00cc93386f68df3175c37c526184e60bb2922c6c10d7e039c0835237866e0ccc244522383a60cdc30185488543189408b86b50d721df439e82a0a437128c0db80f9267a4c42216d23b091d0a8623c82a1085a09743024e55891e395424451f9a5b2133a8fbc4cf032e12428f6d39b27d542ae27d934a9f8b09ac92c4f4d82420aea78dc11708f13a1e51e80f916a939fe16786469a1b013ca0a8d0d00f139ee02c83fa9cf30dc485a4e758d8e13a428d4e6f885e11e240fc1bf103d397e27882f90ead395608d84469c9b065c15d4e49899a131c0a592d88e071c0c9ed4e45a62e1f4a5e6c4db179938be2b593f6981f12746074d91809e36445904e2d81ce048a713c40d177538760198e7a9c3303c40d44e1582a205242234e1380661bdc1bf804f24cd383e09082b89ae735cc3894e0ba8421c5a30fd1f91fca0f448f2417da41e3f6c1f491d882d703bc223416982d205f40b5417f8d6a1ab430f41378e0204440964133826e05fc0994183830605926fccb4f12a2104c5af4ddb927624d46ebc4111271374602f81f4955326e456182c11551)))) (q (q (q (ReplayFast.packedGroup 6 0x38ae287839b072a323ca0a8e2aa98703ac01554c199c2341470383e324ba3a12682c3dd19c101de0fd803303b21c6c375804d00f6109c03b45af8ed61c7437b45558cea15542d7400383f20a4c0ea80030e26149c68254bf885210545a654bd8c26186437c54bb862218b436153598b664d62036c0a700d915e60318578a97318ac32345798af20da2a5bc631091d50062ae94008bf717fc2fd86c2a96b115485750c788b2431a3e5c7cb0cfd52ce2fa85f30d8552c6080810301854b5661282f51751370605c92d49b7f37046df81a8a95f18a431385489aa306e416093971aa150e62da9438a95b1b6416882c8a6571b5c99586270c26191aa55c62b29530d5c93c819f07fd529e98b9458a94b197c32d86b3095a11d430c8e5506ba4a22012c0250781528e3098474887f18ac247407f887e133a03ec07f000201f21e1c59d078552862ba86c2a937114c2359208a913073c123536da6da0aeaa39c46d20c951be0dc831ea8c7477c22b91d2a007400c8f354578bf209faa2ac08900a601641ff544f832206646b6941f02064f72a23c04706854ff635a86a90bd137360908c6d249a36a46e653e5883a26326b1c03112f1071e0e381fb009a358c0ea53c985ea286a9e2ccd91ada141a97fc33325fd276e16282bf13b54ede50e8ac505ee2ab2540c2f51501293652693e4a75f09145344bd38d961b1c5e94a7d984e30b42728a7c94f313ac2698a78a2c7458c8b6837122e934de01b8d369edb088c7b64d798b4635e22abc55f0aad09ce3328272a157197c8554e0f8c6a383a6d4c5791b514df6189937c9b6301646d85363a302424c0fe90f4a6974d2c103820120f94d2e86781f922454c3e1f183c91f2d4bfe2b88548a3e347c41ed92c187c63e4a8f8d16f07ba3e7a05fc0bf289d43ee8eb8fd907a247c284dd0fb03fa426a05fc257017d473600a801d011502fe35a86ad017e4ff28dfc41d080e236a7e6d2c11f9944062d083ba9f9b3f341e583dd23993f367dd83c51f99303e566841d15952df600b801f01152dd60fe9002817f02fc35c945e960f0d5c6364b018fb62a84233844d20b91e663cc8c1892cf46c488081fd214102fe30d80be8d7f443460783dd17122c0205fc5bd04a602fc35a86ad0d2a45f41258a690d7e36842cc82bd095e0b344b384fb07824f2458386b50d5a1a542688493017e2ed4a329405248a525c20185d70df24f0c638847d181e4bfca234b07a79202fc53486b50d5a1a548be84d1092616645da940511a62c1c5be8be115964e6c0f085d70df24f0c638944692cf02fc35f82cd22fa092c24982bd017e019c35a86ad0d2a134412991bf0b7a29a42cc822b04a61ad4356869509a22ed4a0292450d6a1ab434a84ff04a6134405f8e4f01a60354888828d12ce180c29b944716ea519c60792ff870647e65c4900296eb2dd48fc5245883230628fcc41928c546fe9c68bb5280a27e452f8b7d17c22fbc07c811128b24c5ca2b517d808a4c52888c0432489100e20c841708063012884c563068d42a62b883f11ad529a602b94829487138c2778c1287a729a41e94a2d948607845165031878a3d82801d20908b641ba35fc61b017e035406983990106020435a86ad04961a549e486bf05024bfc980900307f60edc27f50038d6a08ac05f824b2792020c06a808101a61ab434a86bf25fe3db4a0c92fb059a09fa6b4c0411ad13db60a682ee971311642388b891dbf07f482c4c0fa21a51e45e5cb0d03fa4c6c8f34bab971251bc7fe4b8988b211c47f94b75971244345ba845908e240c25bacb7528f12e268df910903fa42a25c3d0fd213a2dd60fe91968d7f1b0435f828d01ce491425682cd02da4f125b9d1e703fa445a586cff1200607f48214b019f063db40fe8fe694af3ddc7ae81fd1f71295688890b303fa477a1d5d3af083a0eaa05fc257017d0f4e52d840714c10a8676f9455041207ec89440bf8d6a1ab49fe86b928be513c15e86b50d5a0a8430d869509a2124c2de859904a6512c6fd824b017e4f245da94050d6a1ae41a084af09fe51cc52a86f9269610ec1e94a558bba4e6c2b88a3885430a84a4d4a458ae607c2150c6b90542124ca2f47998f32281c507c495141d1e662518c0e85430a8415e944e8e072dcc16189ee85431ae4a2f944f059a12b412593c904561ad4356861b0d2a13442de930f04a637ec05f948905de4e34a398ed70e06295c37c82a117862dcc4f78a551602044407c81e102624edc9b142a1948a2eaca2c86cd0ea21d4c380873d0f3203dc146825d05422c345068b0383c24f62522ca4505e62daa3ccc799026204440898b8694af1ad48be92fb0ec647e400980e08e07501420e8b0316ea27c452b8bcb17121c0aa4fd1831f31527626a8ad8a61f4c3ca27549b8d5a1ad49fe549984d64bdaa4bc41915d5525624c8ae0a61f1ad4356930f27fb186c349530f857a1ad435686b90456186c23a86950926134412986b51bf602fc177930f29262b045118aeb28ce26dc36693fca9275014a48c41d1585523e2b883a4a91316f4a449435290535e62b98d78a7fb03e40c14edd9e5e3b740fe8ec8a75f2b542028aeaa5830f241f183db1f65425e1f183c91f8d3b8e771912b21b607ec79d4ee3a12e3b3c0fe8ee2a12f082484b527b9dee0e448c040bf837e512c6fd80d7253635b40bb80bf2582) (ReplayFast.packedGroup 6 0x2ca0844a980f212a4215942e895301e421c925d0c1201e421c8443095210ac219876326a21dac287850b0eda1dbe1ab8c0c8edb14442858bf88ed70f2c009876b01a21db40708e3308d233e23b6c76b0a1e142c1ab898b253628340df8a7501f2339c1048ae08ed731ec2348c488ddb340c2348e5c8b5f11842378d00895716742a444a9888610ac1d28340888710ac21984430ec64d4492e9407005a0e5421a84ab08ba11bc2544435988632dc64d84350ded12a69a8839508561d8c009925d095210ca255c50f1892339c67a820901a23432254c4ab0b5e0f2c6ab876b0e3a024c6818cfd299233e2221c42b086612a43b18013005a011c0229351072a110c21884ab1aae1dac376871d0b5e024c64a8c4901a2013c93145af993634e46a183cb299234ca255ce1b196e38441e594c91c19110e3bc87730e3a1d946ab84430dee34b2254c42b0ec601141f08c9b18861bdc38993510dba0e546ab8cb688870d041ca8c6a887301e4304842b0866143c285932d1a1610e4733846909521e043c386dd0e3a355c712876306820e5c0168d4d2886322221cc341280e35346b48cdb01a2322203cc07907ba182403c8cdb08660f741ec83c5087216742a78ccf0886330c6d380411935110e25d8ca70026008c05080a5088633242328dce888730bc2848dcf088611c423f84ab192910e61ee8cbc8767179436140eb8732357a03cc6091c0210e4658843300f237846ab876b0e3a349c01c879a80f332c421980eb074e32c4632802f0a1a143c2858d270dee082403c83cb07c237b46f38df708fa12ec60f40eb873237cc1158d271b1616bc7a98cf10e261c6c3b6878507661dbc6f38461089e16746fb8ded01d612ec221835707750ece288850d013616541d947678a221434287850b183e0d5c60144399c021824693876718ca1e0c37b40798e361bac38987710a1a143c2f68439001601e40688cb08f071c4c36e8d571bc21c5492187231a4e0824219854f0b0e148c2b68d65045636a46588d8b045e025c10c47678866182469387671be616bc67880430a9e4dfc6b2856d03fa161c3d386dd1aae327c6f045af8a9e11a401e876f0f021e1c3c186dd0e3a1eec6ab941503b2360c6f08db503fa16ba3b3c4330ece37b458d8cf101261c4c36e8d570f72378258dc7b91bc2355c3b5871d163600e46584b1b8a9e07640fe937f1ac91d9e219854f0a1a143c2f68c7519e231c46f08d570ed61d9c38e86e10872001406c80e327422c6c6cd82811b6931d62f6854f08ba343a304c42b08660dbc1c1837907220e341a08de118ca37cc3dc8ded0c12117468247b988fa12ba304c4310ee21ee42f6854f0c1910ae304842b18ea354c731838f190a0dbc9cc4d5398ea0dbc2978d531ca201a41a14d5386de0d0c9cc8015190a4b641bd847d1c4131d61c6839106f20dbc2958d5306864e640088c6b18f635ec63a4d5380d20dbc1a1442b8c1210cc2158d529d0b173c741c6d70bd1395e36b862b0c89372e00e81069ad3143c1cd83951912389401982091a191dbe287850b095110ae21585e11ad210ac2f0856319b635343b78e251aae1dac38e8f528edf158c21585e119b63534287850b072e0e546448e6701a208241f083cb1ce638fc7a9871b0dd61e1403e84a90252113c6858e5301d64952215c5630a96372c21583e30dbf1b7c64d442b8a22142c6a68cdb1ea61c4c38d86dd0ede355c2158e2501a20e5c6444dcb9ad214b41f183df0792333c65e8343002601a46538cc29ad3158c66d83e1079639cc71f8d6906851b7e6e58c430066082436f940c9b970e5c65b85818ad6355c36e85809ad3158c296801300d2329c7294d538c1233542b183e31cf933861cb83428c1310cc6a98e570c123804651c3e319611826670852f1bfa349c65883cb1bce372c7a987130e361b7437d87851aae328c6f08df31ad237b463c8cf10c12033c0688c6500b20e649d946098a1e17b46938dfd1b963d4c38987710a1a10e40718d9b0e361bec63c8cf101b2003438c87a30dea1c8c67080390a5e152c304866f0162055417b822b0a0a362c72792c504fa148c14093f7040e36d2651c50f0a1612a4234844f19e2328c6f64e7780260212736c3df1c01395e6a98df707c232c221ac4351aad390e1ed8e729c570f647394d5387ba354a6b4c4bb08fa11026a9cc9b1aa610cc67083dd0a9601046d3852f1b1e35a4389846508e21b746ab8cc3192a32dca058cc89c0f12ec1e28e3a9b9f14342858c129b4f116419e92cd0863143428785ed0861338667083831aa70f7466a4ce186de37f41c88c65011a0dbc6fe83791bc20e44632838d1be614ac6ad847d1bda35ac02c8da70a96030467080d5187214246a9845d27a633c26a9c5ed1a1f143428784310ee2500a682cc7119e133862f68c390a6614c428685090a1e05540df81a9270600b40218cf108ba10c46e79250991f473408345af9b364a4c6b244ab835205bc9f1443388660dbc68284ab1c0d10ce2198d051c0d10ce21984aba98a0d02219d4c7191e3a0ca608d0f19c2395c2198e6d1c5616bc6a944338a1e142c0948451095610cc3b8878099c3531467083e307960f847428e431cee167465394cb80261d8aa64c59d194d531e0228763298b158c74283e319c1355e288850f1aad50561038d448867143428780dd0865)) (q (ReplayFast.packedGroup 6 0x380221ac6b90dc23212219c0170ec6173c285938f0ed510c6210897488570f241ed8de686bf1ab435594a8869f14dc29d83611979002e5f38bfd1bcd0006000800b08660d3c3ae835f086a143c285876f08560d7c000850f0a161d92215c35f0a4a0004215850f0a160cdc218835f086a143c285876e869f0d7c21a8525000210ac287850b0dda0d3c3b783310a1e142c218cc0d087623a465e434f80020d7c21a800b0dda10cc1a784308ecb321460644318a1e142c3b783a4869f0dbc288850f072e4f1c7108e5108621dcc3b2834f24de15a49a98d7c8ddb10cc215800100164cb473184691a110d7e288850b001600044c4835f17f210cc7318e3b08d2342492e8cd507ae39f21afc5110a160d7c5fc43b9829600aa1afc9890f72144428588dd11b6143c5ff84350a4a0004005842b0866398c1d2844f06be0d741dc8e508b5f18ac24443b9887a10ec25d8549077200ac02385af0dd9262600087b9074e10d23dcc4330856002c000942f0a22142c5fc875d8f72398a21ac50b0a2210d44c48bd8886b1494000842b0a12142c21a83370eba10ec4c488d30df232f424283610dca15241da9241034a0304361896f0dae330e2108bee997b1be41fc83ff076a067ca5b8548996f0d0464fcc9f1be60dc470b4c9f86ee0e046f0498988560d044c4475d8a1e142c3ae44358a1e142c21a875d97d2106420d8c2304ae262a373c197033e1b9c26744358a4a000464284350d721b8635a83f127ce123221ac525193e067c92083b70236000464283630666002c21584331ca210d421886e10eba0d0400584330a1626246fe88d30ab60cf4016802a993f00045874c9b83320fcc2674c85891612240cf86b907fd31d60df929a986f4d9418e4b8ba7160c72012c0250a912c3e315848c931300040058e63070237f23dcc4651bf91d9e35686448a4b142c286852517d600040058a131826129473145258a161434609850b0a1a14446018767278e2c3c000850f183e31b45c5842b086614946138421131a4f0c06083ff0d72168424783c1269a004c3b18ae703c235d42328d648a4b1444286850b1806143c60f85cf29550006288850d0a1e142c0008989183e300c292847d07f24f0c2e7898d0842309a292c0010a22143428589891806143c60f8c350ece2fac3dc9241018214923dcc50b13121434000850f183e14446018c350ece1ee261ac3f907f61ae4617c19f09212626000800b086630dc6178c3513120fe41fd86b50332133a61acc37000230d41fc8001186e30d49e183370856142c2e78c75087631ee37c88ff08421ffa63ac50f0a1631d46114c35985e30d40058433072a37f42358e071ce131d6287850b278610844c54c6b8cbe133a632c8d308361ffa263c4c709921ad49d54c3d82a24d6a61bc50b0a22143c5ff84ad185f00046174c218682308261ac50d0a16304c288850b17f210ac0008c330a1630d41fc833311d22c6a61ac5cf085600046198c350a1649145f04c358a2214342858bf911d2304c4758357163647dc21d86f89867143c2858c0c985f10ac1a0800b184338ec1e28dfc97fb0f247004be787ba0f1465e4b1b87f2490423e836103321b942674b05a3ee0fe2372c6630cce1522304c5cf248100060058cd50002002c1f08e70877738841b88dfc86a303041ff40018c1210cc215800b077612ec4c4836f0a22143c7108e510dca0e6c6fe855b08b2369c218800106a11b9672889891c420dbc288850f07423214372804f08620d46a19835093130dbc1ca8399190a37f472880350ab6369a1ddc3bb0dbf1434287850b183d18261dd85110a1a143c30486df17fa2f9c20c841b184233ac4c446df8776182425d842b0682002c219850f1ca238846fe845906e22f7a304c3bb066a1444287850b0c1212fc36f8bff17d20fc45828b1b0832308a58dc50f0a1623c42158509295e0fb2582c00b18791b7e29a83b506c918261dd850d0a1e2f9c20c841b1842095c4c443bb801610ac30486df07760f0400984ad247e37f23ddc50d0a161ee62e7878797d61de620c8c2687771b7c304877907761e1605283c08ef31b7c19a842b0866144428685090a16063c0c8819311ee300c3bc878307fe12041b08c1308e2116467e816f254614023c1c6b907e212423bcc6df0a2214342858c03032211f41ff85cf184e13fc21081bf27c90eee36f860907761de423e8783034a1b041ff47838ef211fc30485090352028465347798dbe10cc286850b0f06116460946df8866002c36f84bb0ef21164728478387ba330a3bcc43300161b7c25d8e5108621de438e8d8f1a911e066198c3517460b5c61b4771802e009c083476d802649fa3b5d46511a51b969968e5108ba342236fc00b085612b41a08dfc8c131674304800b1cf9182600583e319a916061ed8ca2886b39441a084591bf9002e00583db086a328a292c41b131912a611c8da88873092c6d44435886a10e42158395068110d621c800b07b610ac21a837907223784a038c6a886b10e400583db085612a46f083e3086912a600585e10866153c2c04435a80e10d2221c5250c1910e600583db07c632c400583e30bc210e41c684330a9e10ac36f83408873002c1f18cc880f3033c582400b8866153c215860900f210e422184a90ec6497401680451936332464a8c43041211a409486e500f6) (ReplayFast.packedGroup 6 0x14f431094ad1776143c5ff862b0cce0d8c2848c39087a25ec2108c050b960fb221ec5110a1a142c601814713fa2b4c1628db5050e35b2215c5110a16002c2158d132442095c602442b8a22142c005850f076b12b45ff436380161444285850f17fe00043b984ad060a002c288850d0a16300c1af8763008a004c000933f0ee613ec60388dd11b60ed437289fd085616ac07087d70bee2c542a494ad1776167c7278363173d10ae3b7842b07c6310c0948cc88857399c0948c88876b1444285850f17fe0d74263435f80020d7c99f817886bf000400585110a1a142c60188f7028e0c1446e88db0a1e2ffc3dd835f02ee48bc0df8d13095a4bf21b1c0010c0e1a8c0c0869d05ea0d8c33e435f8dca12ac266434f84aa2eea182c0010ac2159418280010ac2159448e430599b60f6c658400b8be612141a78ba9000215842b283050afe0d7c21e850b17de002c376875d17c1002e005834f890a0c14355857f246e0d7c21e842b0d5a142c1a785f30ed615241da924101822fd424045f38dae0c122bfc57f0a1e142c47888f3087a10ac18286ad0dae308c210841913162fa406093548aff143c2858305000215842b2843d090a1eec3458c25001630343ae85ad0dae308a242c0010c7a0c1221ec3050dbe1ab4000850d0a1618f436b94ab0f0d10ae285842b0a1a0c1435586ad000217dc2878c1f07ea0d5c5f584190dae309a215c0010bee0c1435486ab0a1e142c21584cb18c2065c21e848d090a303453a84f51c9611442268d03267e37da21ec3050d521ab400085f70856132c0cc83ff0a7a10d43dd86890bce262221ac3950ee510ae18280010d161aa421586d70c7a143c2858c23184a30342fb852f0a7a33642df85ad099e10ce3ae8e671ca64cfc2288d0a88570c1400085f70d5a1aa435583f506ae326c920863d00021dcc34585450a8614f429b850b0dae493c3708be117de2fc42d6875c87eb30bc1ff43058002142c182898d07ea17d42fb842b186a0d5c6e78c9b2482173c5f08c19086615fc56d442b860a14342858c1300020fd42fb898d060a142c21585cf086a306420c84ad17c110ae2f985f90a12142ca598345287e1e021fac98d060a142c5f38b05085623a421e86f916360ed42a4863107ea1de221ec50b060a00044748be7131a15942b092991832002c210841913062f84060835707420ffc0408083087910ae4c683050002142c215856517524e3c5f0442b931a2f9c58283050a12142c474842a960b0cdc19a8333160910ae37c834f197a1b942a483b52482069421586c297cf0c146e74ba980021594370498d860a30ca4c4c5610b7d24761f183dd1c0123de2fa85f718c11dbe68583e319290cee0a8866b05d90c16285833b0a1e0c1450643638faa1d5418f43058676142c287800116b2143c285876f14ea23c447986070d46060434e861d0c361854a568c250df22f241b188f70faa1d5418282c515c123de279867e86c7143c28588f111e6143460f836325a91dbe287850b11e223cc2868c1f0c0e1a8c0c281810d3a2d6430e861b0c2a309437c870b05ee2ea41b1ce4f044a52bc1a2433b8676067c06083630a1a142c4c6876508362faa3b2c62b095a49e2263c39d285e0e92242ce5d07c233221b1c363067618ac1fa4481998625ba215c6b3090a326a1fac0c1034a067c28486c307ea0ccc1b083f306ae142c632800b0dc90fd624884c307f10d8e19d80c1033e000435c83f707ea124419b85f70b9e142c0058c7a86771d943bc833b095a0d8c1fd891d07fd0d8e00087730eca0d8c19d847d09021dbc1f8842b098e1a3c47b476f8cbe000428492410ede1b0c347819b09950d8e19d84ad06c5234e0c781708f77234c3dd452592721084575443d876e0cd491d802b087a1e0a1b1c7650ef20cec24980010d3a142c3b98525076a190431b891d07fe0d8c3b785610b7e09541268257250a023470781ff154e2b2c4db89391aa22b0248ec3b5066a00043b9850b0b9e0fc43b583bb249e2fbc37688f68edf234c3b748f79c020f7466d4525a48210ac00585cf28821492385c4f70e162472469c3d91cd91dbe3b785090d8612fc3ddce431bed1dbe61c83db187d1d963b2924107f60d5c3dd4765867612b43b2876e8ef3175c1b083fe87770eec1c183791bc11dbe000850d0a1623dc5f5876f07fe0d8425585e90ef11ee66e383831b691dbe47b83350df218745ae476580021434285861516b910ce2978c2086770004286850b08660cec2e787650bee32141ab87868ecb1ae491b8e5507e2234c00586f8867710cc000850924820ffc3b7835706c20cea370c6e10f7237ca19dc0010ee61d94286850b17d60cec65148d38a1a142c47b47738aca0d023b2c33500021d942b0859d00491d967008e6708ce113468592b51ca512ae19a8561095510ce00085090a1610cc92083ff066a0ed41ab83610eca0d043b785490ee637cc46987b9871a37f23b9c50b0676234a3b7d4b30bee17cc0d0848c8ecb000428585650ac217a43ae87651be637f41c685e117dd1d9600085650ac20f6c3aece011cce113422f8e53097639ca219c0010a16173c21a84330aca158400584bb07e2327c1ce8bef0dda38ac70046ed87b617846fe4433800210d42fb86b9246e174c2eb84330a911b861c183811cc5002e00085610aca002a292ce3f078a))) (q (q (ReplayFast.packedGroup 6 0x17640028e6b0aba0c3c0018311276236942f786b70d620c4c92e8e650d26331c33a8b2d00721e6c2c988a1163a2bdc12f87130e3a1c346c940039baa036473580031b4a50a472385d9000a331c05b8e6524ba33fc01b8c79021a1c643cd8d3c816f036473580031b4a50a472385d9000a34dc67f80b70a5e4cb206cc0031b4a1764002830f062215942fc827f002a4c541a48e65079238c2001cd3d1baa097421b8d930006057c67f828d007a331c04b80d90a3e311a0afc5d9000a497411640038006396c0c98dd5086e364c16b830f03360c4c67f817502be086a001c5d9000a4cfc001803301ee396c3588dd5086e364c16b825d0d6e0c3c1868e6b05161a5433b82bd172e2eb44f386cf0531000e72d81930d62375421b8d9305ae02740d086b7061e06940cd80031b7e0a1c73586950bde1e6c2ae86770e322eb43d187490c1e13ac17f443786260c3ca1e8e31045639941eb8cc6843710dc51540d9a4ae1c4c3998723012e0b5c10d8b6703da149c7238e3104d217dc25d80d9088d17661ee8cc68b27506c3918713265116462fe827e8b0314bc2df457f847e4a1219fc0dd067e14846ec450d8086530a284c509142a101c4fe4509880a27fa242c19705d9059e364813d09ca059a215c42b140a094c2148910887b1994930442b84aa281a1f6c52b0a6e188218bc6d9059105ae06585fb02d50c0e167862d0c990bf625e844085f745c4810426584ca3fa41ed8fbc85b350ac65a42c787364e6214cc133036a4e5a14bc3e107be3eea13cc3cb07ba42b2132c3dd07c647a2131c3dd07c64792130c59d078108ce1308c98843338b40d4421384263e4c1e28f9684270f741e5916484230f6c1f641e587d242620f1c5512605075622684651fad071e01c92570de602c20acc3e307b63ed208ad0971fba0f2c8fa40df8a8214cc2df409583a2522203ccc6d1b52383a03bc31102323864007c62d056d00369c18170800b37241878313000a3624a1e822b1bca37fc1eb8cae800b349404e81c9061e0c4400282d71b32509c68b8deb05b200e4197800d1c0a350471e85f91b6633bc13f81f902b6037400a801d03aa071c389871b18c61b6c37d86f500a230ec0588ddf00f237c2006c00505ae366468b8d2500720c4418794271bd609e404e855d0f3617b438d87190df61e8c3a08c7919de0a046d981f9001a34c4163400d9a4a001416b8d991a2e0c4418794271bd600e43cd871b0df631e46778279050236cc04e81f90e321e8c38987230bda157419782d9039234c4006870f03ca0862006c313061a0844543400584f234941878311000a3664a138d171bd600e400782811a8200346778e050e361bec63c400f86220c3c0028d99284e37ac1978d251a2e00e416c809d039230e41818db303f20754389871b0e321c8c37a8749042a086c11982310b2601dc0f18299052e003c04a80d904fe17e470280df02b2062c3d083170ce20bf206fc2ff01620bec33881b9255501de692809d1b6607e41878311153900160028d25001a00e4657400d9a4a084c92b40059a4a027438987230e6600146d980df00ee149c1348265001a078410a40058526000c002826280ef1c4c06f851f00ed037e399872304f24b1410d878d001a0a1c215826880ef0af438987330e4630e404e830f06060c3429385910b2609a4132800d022a036c06f829b042a08c45568077135206d43774077861a0c3c5568caf1a4a30e404e830300ee2ad412b80d1125d01de36687a1031606d403b427984f2349404e831127f636cc0fc8293151109e6692830f0622366464394271a2e4ec413c8deb007233bc2f5845d280110de04e830f06222902219c56d0b0910ae2f78e0487db0f741ec8fe2877706d40dc89128397072c04b86da8773006c73b43b588522b4a1d6ccd1075a0f2c71b436381ba11742f68436869f0d3c80c8459202d0d3e238845b22a50c762b19424860b154ca2441899ae607620c2c4d319421e2c3e4418186261764361400b837e05da000c50b0a22002c00081810c2a2d320c0c5110a16002c5fc831d0a1e2ffc256862b069e0d740c48a67060a237446d850d1806000430386a30a1206140c0869d0a9227f407c8363186234241da8c0725461f0c2cc8c050bc2342a1dac70b05ee2e7c1128e4e86c727f45fc8a670c0e023c30d8287180e193438586d905f22eea1afc14f07710c761a7800b06be142c2888bd90dc215e42878bff0002190470787b913fa0c745c1435f8ee600021a7c3050a22142c005834f17b232dc285800b0a2227f4285800b0a220d3c5ec818914ce0c140008bf9077603e4a04923f008e33d41bd8c48869f002c18284c70a1e142c28883b4863b0b0c56941898a1e142c288800b17fe0d8c21586e117b206241ae83ec8313062421583630a22142c005850d18060d7c27d8c0717f213440a3830511ba236c2878bff0002181c351869d0dca15242fb87d7249a491c5c189fd0b024aec33d8433173e1f544c48755069e060434e82c105ea0c720c4c50b001614441b1842b0dc22f640c483a687db1444285800b06c610ac370839d17b1062603385110a16002c000850d18060d7c27d83050a7a1884a568bbb180e2fe426886070d4606040c4869d07da0f6c33d87d10e0227f456982c5026a119c09643ed8a22142c00580010a1a300c1af84fb060a) (ReplayFast.packedGroup 6 0x1b8c37f8705025e03440b1408788f24c940108019010e0af40ff80210032021c1988333059111e65ca88cb062a0b1496887e7081e219a217c6b50d2900a601482c1058a217c01482c5057a10bc42d8a9d04d6065c3e7442f80520b1416a88ef10b50b2651c886680530af446587f50db24a0c0e1842f059200a43f380b510ad0b2636c818da506063c992834e805310bc15e88cb0fea063436c82c90052210c5f488ab022221d419b8335187a21f433f8c2110e110be15e88cb0fea1b6416480292506063c161932511560d3e31682b883ef1b1c28d4029857a06343fa86d911960cdc19a8c3d00520084198853900320ccc083834f250623e4280818f085e03e4820904917062a740fb900b040235647fb442f8cfe00a400c8107031a0cdc19a8c3d0fea140425986d92506070c0d588cb10aa20c4424884d10121f8c73a84ad0f2e1e4c422877d0e5210bc08984790d4a18943de883903be12121a7c2bd031a0cdc19a8c3d06660d3c65a88a3106a2254449878b11310d3e2a182bd031a14c431080290032041c4658021066214e419b827b03ee44344478293106a0d3c07c9014831b1fd436c88cb0cfe150c0148661250606340c782ef05da08ac53693250d2618dc30d8cf691f323e426984eb109123e642684df11f120260148019020e2022477d32510c609ac4774c63a32a11648d44c4994524b0c96b4c4385ea4be261fc1b528b130e62178f1a91c31fdc2098429119e2f6446b48818816108c4704307860e0c2c44041ad835a06cc3f14c35811628e2619c1130fa530c61358288985f0bdc98f4c2784a61fd2612c18d05dd300ea1b8794973f09644004b1b88a2474257bc44b2079238e199833508224f0c467416785f2059a134c5f104d11d161c691c48cff1d1433f8493173d19fe47988e30a8614c429f85390cfd1d163a288eb15ee20723a2c4950932209233fc4a30f5d05960d7813d02c9194e32986c90cfd0b7e3a282de8ce7067436144b386620cdc2598b1b08ae11b48e744b386620cd419b903f209e415482f84b308a619ca477c2bd0e4b18b415a426981c60b5c134872503d9239e0a282e8907b0dc41c191ea8ce7239c3398b15107a23ba536c331066a17cc8e383cb1f69299e5368a668adf4f5c2b78c03238d0f3687d83cd238e0f547da4c218d8e36122b7c3cf0add300e1eb8fb4879b0f341f38fc68adf0fa47e3454790da0d34434439f86620ccc62a839e890b09ac15a82b30d6612121cfc39f0ade151c6018c2110ce308e89181fb219d30864338c1f8412080c83e4c03873e3b74433456f8ade300c166839f183e219c199833522ee45cca359325172a0fba60fc867040a082c8674c0584ae235a601c39f11212ffe26b93668c931b44324456f86620cd47878f1f07a23a6a0f4c56f03d12ff6832845b23fd2fae359869297d30c24185887e918f065c0858d6c8feb1fd44638be786660cd49e147f591961fd412d4b01866a0cdc63548c389262c023facbd90fea230a3c5c4f103621b1c24a8d190f16146a5ecc333066a2c12465c24b11952eeea45820929192ebe19983370222044c4598cb511e52eb60c69282864f070419348cb8492232a339c335066e19ca41ec83d09ee13c4475483d908613a442648099086202441e47f588121fd25d4c4ad173f18ac91b48cb849a232a5cbd1ab236e114c8cb48cb972a230c46584150fe92e562ed8333066a032c2004b83a402116c8334b2d86660cd42e78400963b47f48eb845924192c6e198833723fa475c22d905e901320241b78021066200643f1808700e22c6c58e8f1108b63ad258ec45708a63ab258dc331066e3ac4793846d1e192c560a393ac960b173c1fc4af7893a2bdc31588e295ef124c24e923711c51a6e065869a953b09ac0074a8989265012543c6d10d292a062ff844094eb511c0b94a6d85f228c2533d41d1461130e36184c30341293e34686870d85290630e864a945f0534a074a2b88222b1a514c2f527d527fe26a84ef09ce29b24f5c6d1095e19324c6c5750c56356a4c5c4ed09ce2b7a491c40b16bd04de09b8750923b16642cd86c291ef0f641f08fb491e317dc31048db8852248a450ce8713a11f565388bc51832397c60e47d18c5a1f0e368864c8f7f18742b347bb883a1084203897a8f732e543dc8a4f05f22eba3dcc2f315011e866bb8dc28f0f2b542098aea8f030d2407a924c8edf42c4862845b1fe91dae2518c228237046c587475d8bee111a3a0c6b90d5a19322abd4850aae42dc2a690b48e67184c30c85488e1f2d7c20f895086071b64181470da0661c34815846520751c36233846923351c2e36a8cc08de7411c23090408ddf1bbc831846520e11bbe2338471242507560ea8fd108b23f7a219d24308651bb61f18f768dc3200c20488de84c7098c7f2826307b63ee2307d3310c1d1b7e821846923cd1a8e2048bba8d3b1024569467d87ba3e7233dc3dd1eb117ce1e285f28ce308bc6d445f387ba3f1a215c42b13d517662af8d808a4f1a3c4c44069868601a41a0443788222cc21a4c6351e99097e25d942a8437169425f83c0834317ec22341758dba1efa0afc4bb088d0436296853d0c4103661048e128007000c6ea40b78aca0dbc1a040038326066c05b8cff02e2000c0ad8cc68007000c517809d062628a40f08a18816f34f42ec8005267e)) (q (ReplayFast.packedGroup 6 0xbe4116874b0fd61fa47ab47eb83a6073c0e887eb1ee23dbc7bc87e70b2a026c3918c470e263d0c6c7925d1eed1fae17c87e98a6615042df80af04ae1fca3f3c1cf03a23dbc0f68f788fc7073c83f8f7d1ea644a23a5c0190a8a14cc2a0853b004917c62f88c5116cd13de45382f9106d0cce43282f910590c6e3ed809506660c6c0f084f68667074c0e882e9028a0bac32887df04a2229c4578333106d0c6e3ed831b09ef074c0e882e9028a0bac328825110ca21bc4168333835e13943b8936886371f6c12881d303a20bac32882e9028a073c09c853309ee20ec41988470d920afc18d87530e9e1d2c3d287e306661a049a38607079e0a3499690fc8fc7137442044f784a21f8c27b84e511c91f8e0e7910304a2074c0e882e9028a14123efc1d3039e074417582e90d6639323edc2550f9f1f3c3e9c76711351f3e20e878a8ee316ac11646a58d4a1dc23dbc5330a8207443d7c5bf04591e2e3b388968ef74d2c9b14767a95a1d9a3b8c1cf1dad1d9e0e982d10ee20a2239dc2cd03a6073c392467f9452388c33f470591be101447f46ff90960bcc45f46e18fe61fc417987e08bc743e48c581fd2131151e2f187b71f9d14460dc9458812b1444126824b012a151c37046e397763a3474546a5803e005c042467f8ffa09443f845c985ea51ba2a3c40708421fe204ac0cb0bb602522a1c1fd1f5914fe0e885398b7608b2288c51104ae1fa420f88848a6319549b445119112107444244c9859e074c0e782b505661aac0d6425182a2094219ac3350c9618b416944b38d661aac5d682ec890b006436b910e88f31274619444b8c6e18f4361440f88da116c8bd43ef8ada154c0fe8586873f2d4c214894a869b1ae43b3433f8c5215ea19bcaa10fb6230c5fe43338d923a2418d433198aa0e041c783771e110c26232844f23a10c1e230845f08964752178c4df09ee13ac61442a385ee2cea12cd0ff07963dd2128c1d303a219ac178418d899e132432f8506830b2d5c17c8a36826b056c19f402995b6288455e8e5f15bd00866fd817080330084014841d003100a60c287f50cfe00640148825175e23ac0da813510022f9c46e94590ea21d4c38087d301ee03e4426824b110e34ac09c8d6c826b06143fa867f104a06d45d78019005251643a88701026a01bc43a418584a611e2044c6cd053101c60da94a70fa50086352801911aa238c4704019830a0c1c038818d005219fc15180191752008446587f5173e09643f787fb0fd61f7c08b81e1267500865d4833308f233ac12880211166221c0f08088804300a433f81bd24ee1d44380873d004222b49a78812804300a42a185310a7e14e401087af267a2032010c0290cfe4e0200cc2a3030a0c1c038818d003212cc0104089805219fc199833711ba370439587010e7a4f6c479862b0922209408781b50269008619988a90fee33ac12888cf110602e42e481e1046e1ca43a6879111a900663fa801904b21fda00cc7f51196008429c81f50662006419982590fde02243f581e11db63b841b98ed885470a8c46b8185100a121448042a3831a22dc1838071005219fc5d488f510522404312811723921bfc380873b0ea20c241514185819e4bbc0c2430983c2222c3c888ca830b061418480cf11c22352184c0190042033c044839e860f01c40c6887910be0c243f3834d10ce103c183434d831a01c443c885f08f20c2618480290cfe0ccc675825110d2215c28880b9069a2ea4436880b10ea044c31291c9036e21ac37f87010ef61b8c3cb8c39027239d44388b0110f90d3619980210662006461a886680e3019c0c28071180a019c1cf407180e2202c3828818866b1b5c322418d831a0b3419a80190042022c198833314722242038c0710fee01bc433407180ea01c43f34335866a0cc419983a104ae4bba19ac18d059a22720c6c333066e32d4014867f031a0cd441488f5022623b448086cf280a486c26884d310a22c5447d433584ae0d341a79325172a4bbc1998337196a11e42a3833507de01d4382c0730fbd0fbe014833106661c147784335866a20621a6d2ef06660cdc65a80290a8614c429f8539033e2cb423c8547066a1ebc3ef881b103201cc1a64335866a01d403787f6866b00a41988333066a3bc47798ef506e20fba2a3d2ef00520ccc40587e710ce151c0388ef2890b0ccc19a8484869b0d3477947059de60dcc77d418d831a1fd2014c0290d4b0dbc259c021066200641998c34890b4f0c440430797b221a2014c3070052206423cc33106664bbc1d0430780520c1c4058813057e309a183cc270c5a00a415e867f17ce209423c825110224c940438485103a20ac183881488f300a4412881b082220a21cfc331066628e2183c2f526710b2636c81c32505061619883330741058ea5c84af0c9500a60148333066a4f0c12b82530fea4b441628875082221e2014d2ef0cfe00a41cf40878da25132014c087095a00a415e867f066e058c16487f5058a218c436886b10ea4a2c0c2882f10e22c5466284d1188621f2164c315031b1b64465818c835b063c9414163857a06b446587f5062e058a0d6c2c1058a217a0b1c029060e021c256867f035a058c16188a5115a1fbc455887f1072143c089806f016a04ec07c93a882c706b4183867f10c61f9c436886b10ea215c417850f022602d409d84eb01f2) (ReplayFast.packedGroup 6 0x4e401280b5039e096405a81610272009484f83cb1eb5058609c81d1045a16ac06f87cf016a07e40fe809b012a229c45a85c30a8d026e04d81d3004e073c00b862d0e4a0aec16688c681bf058404a81ed041e04e406780b50136055429981cf002e037c0f090771eea071c2af833281bf037c43b41ed8f9e04e40b080b50136001c04a830b03a6073c0e890e3225e361c0f0829b0526219443b8fcf004a170c366874d21561e7c32c886e827307b404d8139295a226a0f6c421013604e4a5687ec82c307b40e881d3000e4bdc11a40b5816a0094003825702c202fc11b91bf0e0908de0609240846b230420e88be82c3226c20e8896804b0064003809b0a8a14cc2a0853b245a009409dc4fb0015037e20e8872816b07b405a81d303a2001c97b87f10842230205ac1390ece02543f680b51136001c04d8139064e0af406f4139812a08bc12d40df90b213244468d150e561cf404a885903c2033c00f8017010a203c06f82d727b1037e04a81cf03a207840378ed28137026c3c5841d013607b43e9409b83da026c464841d1189026e0e981d1000e4bdc04d86ff03da04e417980de8273074c0e8800725ee026c37f81ed0271026e0e8800705c212dc04d8539083a22d204dc4b703a6074400392f7013604ec0b088bb04a6095418c416183a6074400392f7012a05840f0886082c3074c0e8800725ee037c0e981d1000e4bdc04a82570fe202d42a1413b83a6074400392f7012a170c29c88c0813712dc28f850b0276001c04a830b03a6073c0e8831b21d20b6c04d85c3046a058499b87530316044429c882682c307b425c409b83a6073c18d90e902760b7416d8095096e147c285830b0b2a026c11b872f02c2062c27b811104aa205a0b0c72f0e5a062c14e86a6813712dc0038095016a026c2dd8161083a200a0b0c25302c116560e981cf063643a409d82dd012a12dc285830b03a21b3c99b85430e9a02d43cf8623045a001c2dd8139039e358404e800709de10748818803113602fc5274543a66e4a3c11b431b896e02540f08007013616ec18d451f837a06ec0d8883b04a61f8227bc6cf0d9612e63e988c8896f0b8445884b7012a073c7ba81e110e512de04a8533039e005c43981e107ba0cce3b190fc85c314cc0e7801709920b84462884b096e1ffc12b88ff0d9a12e419988728973074c0e8800725ee22fc9dc84f511d112de17081d1000e08b42dd842111fd0b8600381d1083a1cec11685bb113504ee09d825502760b84439887704a610a43f242e18276094c1704319918210a43f842e1803e005c0428095039e07441708ed31d7e07840fc8ee7059e1d9c44642e18ece1fb4037880e827704ec46281ed02c31074464413b82c2074c0e8800725ee04ec179884b05c21b4c12b85bb0dc2104c94c883e85c3058409d82f30272212a09dc161039e07448719089096e212c439813b035e07e40fe83190e9a1d0c0f682e111fe1a849a083e31f0d12de0e89089039e438c0f6831b03fa44d218dc41d10ed07b60e88539000d05860e981d1000e4bdc45f8161012a08bc12d81d303a2001c97b87f10da616ec2099299117905860e981d1000e4bdc12b80df883a2302003c1ed0a6615040e880070f5d026e0e8822c800f001c04d825701be14cc0e7801707960f143b18a5681bf074443d88610fca1b242e4874f0f4a08b42d583c71451026e00380df03da026c48182f5117d026e0f687b704ae058417a809a84a3128ca0241ed8fb614cc2a081d1118a08b412881ec81bf037c3ed8865063614cc0e7801706671d8c1ee8b868637073c7ba85431eb507b620f87f281bf037c48181bd10f602540e8822d02c224142e181ec82c3095c0b041ed8b5614cc0e78905284a4d0487f81fd213d058620f880681bf074411686c902c21d3c3d280df03da14cc2a086a504a3095c2df41ed89da21ca0b0c31f266e208a06fc6c9000e074406f87710d0104e620e884e81bf074432a88bf045a16ac0de86c901be107c12b867e8137107c3f840078fb6074c0e8825105d60ba43ef86510272051418d88cd10f622e447e8853057e001c0b0809b096d05863c7875524ee240a003c1d1000e08b204dc4d91205001e18d887b0fbe22e40e981d105d20514429809503c2073c00381ed1ee9001e18d887b0fbe22e40e981d105d20514429809503c2073c00381ed1edd001e18d87db119a074c0e882e9028a214c44f887b0fbe22e404a81e1057e073c2ca809b000e05840f68f711ee63e0c62382871e8507b629985410b7e095c057880682c3073c7ab9075210a056c1438fea800f0b540f687230e261c9c39b831b03a60744174814510a621ec3ef88b9012a078412881cf000e3d5c0b085050fc5001e0e981cf0f36001c01c8f7086371f6c0e981d105d2051418d83330fbe13dc3f4883b057e025412881e102720bac32882d5045a1d2c41981d3039e074425c8f571ee23dbc7bc87e71ee6165404d87270e46311c39b87131e860a1c7c180070f3512e604a884703a6073c0e887ef0fea00e43f590e721d6025c962851f0b8e2d9c0e384b90f7a1cc6398878e8fd7073c0e881ed0fd60f4487247f5839e074483981ed20f51fbe3f587230e26073c3f78d8f1ea6444a3f7c1cf20f60f4483c47eb802e4c523f4c0950fb6074c0e882e9028a0c6c19987df09ee078412882d5039e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e0631584ad0c99017631a81211b9a1e04015853b029a06a2018c03100b91d9e018939c8d4300c43504173806205ca1d9c0310765112e018844a8e7300c448e44c38062130a0d0c03103411c760188a4e843300c410c4591806216420c0c03103011bf6018939280ef00c403b46db8062514a361c031104117ee01885fa8d7700c4a5946af806252ea082c0310209193e0188b808c1f00c4327460d806235fa2fec0310bf917be01893cc81df00c4077451f8062147a2f6c03126f915f601892b88ab700c497145178062353a27bc03109ed144e018927481cf00c407343ef80621b0a0d4c03103510eb60d782f317164c82197c9ef092a27b2194c57d06522b6c24e8ad68653128ca4a4125806201741b4403180620f7467180308097128c5ac4031824a1abc02586bb0c8a0b1c01841dd82b6071a092c1251bd20f2c65941c984ae344a092ccb31e960f8c70140fb968a026612b894680971f84659804b03b901ee50882f513c5012e03d87e11bea25e43de804b1ac61e6c694407b8fc202640ee803700f5026604c80970f6d01ee85e87e11bde037401891411bc6358c02886411b6e25e40e4832f0db61c4c0de8d28806303ec092803112f2358c03d855307de1eb438e81d680630ca401840fb86de4fe401882bd01f50ca615e8e40834f17b4307412580620af435786bb024a19320cac42b14120bd44f04125989e00c40d381950a2e1f3c0938329024a48ac6978c9d01ae243c69a4329865225e2018c031193a0eb40ee40318ab600cc01889790096082428993f88ab71ce41d6c0f70759144e1b793f6865334a42a8838b210234ec85e91fb1aaa0ca468d40318062332c289851707c60f2c7348ea31c690a5638a9243164100c60188295071a25e214ac2951922313c4bc8d6300f6012c1f793f70f361eb40208c4b0e3a1bf46334295989e0a546258469007a156c2f785ed0fc9156ea008c4e852b313c2ae8607224231dc2f6844f0c1a1f0438e86fd18ce0a542ad46fd989e497462293291915156e6278c6700821f9a14ac3390fc501ee4bc879f1ac500c6018807a81ff08e411640318f561bf41c780ff0062325c1438d55052a1d9a018c0ff02521abc35d89790c8a00c43cf89b081ff1bf407f8d55217a0a1c69d8451192d03fe37e855b050e03fc14ad22b24ba0a522adc38f0d5e1aec64b81290ab619123d5c6af0d76181c3224767a712382207fc0ff0ece3824688844d224239623b3c0ff08ca113c9dd8cf28ebf10444e846fd871e1abc35d89790c8a012c01890bd0f3e1ba469d87cf025211444e546e980664fda28ad4690347125425189f6833b2f845ef849d13e901ee35786bb00f60dbc9fc864c80f706540d1851518ba347c0d3819d0dd21ebc6df86fd1b6e25e403d8e408dfb04944bc8dbb1956034406c46e98dfa1ba438a86f712f11bf601987d31ba631cc10489788ab725e46b187df0ded14560ee8caa8653156c63f40b3939e12544e6407b8062012c85e8515007e154403d8c5d18ee1bf4100845b095e0dbc3ed407b807e012c059838b04064b1c3d586eb0ebe01ec194812708b636f237ec03f18ba31dc63e8d3f0dfa30ea1d6c76719f60eb23f3cc67253a32423f2c5150a2631648288c768fc71ef44bc47e18ece335c1d647bd86de0e1c3de47dfa4ca1f4a3edd3a706791f4e019804d03f601ea3e7c1dd193917c616b85f08f7b33b428a85171bea378c1c98e8118cd1ede6f4925b1b191d2e3a58a628f5f04a40958c5c8f3f077c6cb8203189d1e6e01e92a48f1f2604274898e8f1710545fc47678ece0f1c3c547679e961d9a3c5c3e1197d02ce026804f01651d9e91587671c060fac659476787ca0f9c66e475786860d04008852b06d105ae2ed8517062605aa18cc97706311d2e5248a508e8738e44cc82f5133512ce17a8756835b0b2c2599349056e1aa40d643b38bce0eca39bc61d0c2a0cca399cda918d9183e2af804108b2183a397ce4f04fd1cb627684e116b91cae82f921f2081162608881130b111c9e057816680bb018402e415182a219ac950472182a219ac9ef844505d905ce28f81728e0b19cc0b946ff819200aa37cc4ef28091b96571841115a11b8620a8dd68d4f3cc41c291da8d4b197c349458b8d721ab432345898e4207a228ec58b0a3a1622350c5712941006600c87328d030064a1c450d8032143233fc0190dc90d7e00c835e801b0064006467380324e0a32cc019289d188e00c94a48bab006499545c9803252ba2e3c0192961165600c935c8a930064a5e454780324d620bfc01902fd151600c93868a83006437c453f8032320229dc01927b909b600c826c8a7300642ea451f80324e7a285c019262513de00c92a28993006492744b980324a2225bc01924710eee00c923a80570064015433380321522013c027002e042a18dc6d327290c6604e8d4704023472184c62b095a387a17ecf7303fa3e72170c5e50bce0b760cd867285b71b2462441618362058214ec46106110a6e3648a2885270c5453340b5816a3b5212cc2cd153908d62ff82fc83c7157c0f141bd8aa650520a5c1bd077501fe0a5807e841f189ca5141ed8d9e2f4a061c019045e025406141618d8e47b20a0c403273504e6104926681bf17dc6b340b5840a521a04dc4f5148500960a0941e800f001c29f813901be009404d885c804b) (ReplayFast.packedGroup 6 0x13cc5e1486390c6073c159485b87c20f647d143c7878e216a41cc4571072475233dc67b212100a60148909131620da301c6031c2a49c24c0c0e11d46008c9294595a52e1652496c22706652216442892d07c23e4a078c0f1035123be162874311dd25e655289b092ef0b1415f89d88a77001c29d494b943e2b3c17c8ab892431b5c323491d92422472496c88522d5227e44f89f291df0b1447789e6908321044dd4923912624223b0cb370ec22ca2490d3b705f20bcc55b491d944e4f2450e490589ea13e460d41af835e2412487cb37139e2d8459481b505ea2412484caed136e2b6c56092e7144524163648c3682d34e2c0b4490398362e8c17a8bc2920323dc47fcfd907ba475a47ec6990d4a13fa47dcaed14460be456042a385462c7a0d0c1a11e0523e6a1e843d25e123d61798b9c879f23d474b83cf1d4123d61f483d11e4520de9828837263a1eaa479ca35165e0be45a348f185264eda0d0d1b721460c148cf40ef81de0682477c2f310cd22f69e2817890b722f495f885a82c30bdc0b04277a83209da476c51d26e22bca475c5c910ba1a0c1f748e98bee0a3242cc14710b112f625e84fc91cb36a41d048e39b5207fa470c65f07dd231e463880a8feb06fc069808101061fd246fc101020600aa46ecedd183e308a42cc19b05ba051442c42e585ca1b0a46bd44b069d235646a88d7214a081478248d7840e082c76148d5a2be423c1048eee917322e484790770402429245cc8b9040e07e4882405d86220172467c3db07c63e8a466c6bb15e11f9e0cb87e704320a32465d0932302082477b48c98086323a463c5d50c52021a462d3f3073215ea461c5cb0b9a1cdc2c548c183be07c42adc09d0ab522fe25f84fc8e671ccc1a448bda57e3eda45dceff22b6049c81548b9a1de07f48af48b7800e05dc0bc80430ce522d68518f03041246da1ead1af1f520f548d148b3832e02a425b48b1832e053c30082ba915f02943ff48ad8ce60862455c28d1153111419b48958c722252453c2e501e209fa3f1cb29080a2c8a0a4c2ef02921f8c175423384661e320a7c14f029a19b2452c311096e00ac0d480f10575069e7d18fb11f4e069c7ad48878046038213cc279110e3d72451c3c51f95227e56282c316ed227677c91850412425244dcd231cbe305a44ccbbf178610ac5e38bff1781225e5018a0509ae282244ac7390e6d224e4db8ac105822a9a448c2a107c20f6452b48559bf64a3494d885490bf217c560488f95ca26ec24e8aec878f0f841e383d91f651ffe2be87fe907b2eec74b474589de139c510437786ee20f48e1837923b10dde1c083770e8900fe01f8f408c630114670435d8c620d72446d0f1212207f48b6488b8402081c83c488983f244b2443c279206122161ec83dd1f350bf617e8f589107001c00c8692910300c4424812490ff1ac436085e890fb134c53d47f98aa61fe243cc87907220e148b6487b8d5636ba43ccef107063bea43bc3c91f95150e1cd8644817302e42a148738aa600cc43947f984061fe243ad2191d8d21ce1048d9090e33dac1e590c290df4c3c8bc486d814600aa435c4ff0d4a141a434d0cf04163b22433c7431349219635d85fd0519218e31982b690c318cc15d485f9356127455f4665861e0fbc28986648d4f1a9c1c783811e2921762e4864490b70f147e4466b8cd636aa42cc7390cd9215e65c8e7921752156018836c90a717ec96c479f8db21e7a428d3d514f9017e02f81ee909f18cc1f7484d859a1cdc323484990920e82425c34d0e821cdc1694849874e12b49e748478c5a0b3404348458da21aba421c909058224b2420c2c1155520fe2ad81f490772f0426a8bc2907311b43d548378f5611c498248358b361996332833290670cbc2158bbf093a2f0a418c92112c2260c72f898686bb0d742bd432f865e128c24c8bc88f1f1e3c26984d7130d20be00c858a905b0c4c3509294905719fc999482981de4b62413c46708d2118c8f143698d420da2319c6330c5e0cca410c41d104120960c08018904716941f74821883e25f240ec7750c95206e37791da903318e431f83ee902f18ec32183ee902b001c25c880890271b5c39b88118b92191a407c57b097120369238fcc9017202435980868563077c04e85fd05621ce4199418d831a13fa404c61b100f1b4434948058d661aa4323480390063b141c890b490070e0c1c28ecc868b183c1a284fc873f0e7c5aa480186fe3642138c27100551ffe09181a88ffb172427b47fba14a0e2c76147f9809a15b463447f79c3e192c2b085c88feb19cc0d447f380a639ea3f8c56511e11fbe4a5890b01f224623f6c7ed1ed615347b447ed8aa615647f247eb86be132a3f4c0a900551f9e07681228fcb0b8c11647e38bfa09ea205c40d081630b23f0c7e10fc6103449147e38fc22d3c2118b4c898b131416e44cd8cfe1332173c2e704511f865a28b3d08222d0a3efc14900551f6e29d80d68fa7393ca15451180de06cc162935f0a211f3e1a894548f831f043e7893315960d4451547cf8846103449c835115a51f065668aeb1276102c1a88ad4835b09ac0d647bd86ba0e723dbc0c3048d017e02f805b03511ebe11f81a88f5b008c0854105808604123d5c7ab0f5a4174235903c8f5b114c22a90468f57389c835479f8c5a39fa122c24527451e6e0d486730209)) (q (ReplayFast.packedGroup 6 0x1daa3ccc945129e242ca0246e187320994278805d1b72096c1a686a905a62114318822d0472141c1088a550a4915460fe911489e3092c6d480d504ca0b4c02c808301a601743188269800e08b45d788a484cb017402c82cd04d24c24132448792fe260c488849d12c109961cc8db900b20214016825b067a18c4116828d043a509c13f83370bd60992224c41112e9099613294011ae109a606a80d30c6201740418059000e08b45dd809181ce03b4146405d873209a404882d300ba18fc5688561000e075412b863f15a226220eacaa30ae223aa02ec39901220b4c31684750c8a0d34134808301aa034c12b80070b5618c402c82bd049636a402e88a50046489c3d98cad046e0edca12852f0892042c45e8337035d038e071909c835f2ccc5928b5716a628dc149865509e206ba048c26904ae001c2a8800707320d3404885b515410246134836f0732020c166822b0d5248d406a80d304ae033c003863100b21e64073828100560bac048876d02aa1fd455287e7090e50941ab854b0f7a1b841ee81d48f7b1ef45e49389038e3e8a3dec903083a30745e282f517491b8637081c714ae0eaa370c6e121711e663548257000e0a34076802b1eda160413f46e1a162113c85745f3a22e479c0fe90b884d30e643188059067a4c2413485f304b60b4c00386e10c7e1e62370c62d08ea25241ab83fd284a0e7c2978a7a8be709a41cc86d70bca16ec4668334865b0f74451426984560164042802d26120cf41dc8007073218c4166923504d2096c19685518c360ef63d986e0865b0a341a686a9048e06640cf93bf284e09fc5878537252909a616692350456001c36b85e50b6616e43de886510ba0ccc3ac83750ad20d641de832d0aa24f842f982688aa30ca45ec89f484d3452c8e791c704d244da196c5df06de09e419689f506524fdc2a849f593ea2e7413c4bd98652119c22690071dbe3fca49bcc1b2522304244ac937083e2b6a3dec6d70f7a225472b4bd38ed61f525e8c33306b22032133d1e7239644e4133904297933d6c1ee909c81c746448a3919b170e3e8c071803919bd2efe5399256977700ac5d7c0a71f99295652a83e114ad2eb61ec938907ba3d9a5d4c6890d06213a458c2a701da0aa40d4802b0e7222c41f74b9f8bb64f3a5ceca5703fa0f2c8e5486d854e03b443681a8972b304426b8c0a91a7065c4694b8f882e525a5c5c52f0e5d2e0620e8a4c96ef0d7c26748a58c5a22925b8c63b114a0b4a5b3c67f09952d764498aa908220b025adc5a304512d6635e86b10c8903c613e92fb0d8503b607680f09073121c23f839c906f14b411447ab8d7a1ac4326446f906e1eac2378838969f1a0c2ad84c8969718b43224af387d23dea4a6ca8b15e62a5a3ccc3130ac22b44107810c8ed71dac3cc490b929e242c24e894c93a32d7c4e8849d16b513160f5833e82bf329c29e815e81df13140774b498b420f02596c5610b7e13242b988ea956f0d3c13d4a438da2191a4e4cda3156e290a3afc75f13912c8e9a9852b0a6e156c342862091c31b5447048238c424bec35d45a18b42208a58fca6906a12c562a0835096032d4ca028b328b4b16842d2881695e72a6c0b08a188a4b149420f841d127525266fc94bf129210444a74ae5837e4cd2099c133036e4aca56fcb5f080a2d3a4ccca8f13322cba56bcb4916a610445aa410d821a262241fc057275e1abc41f420f841e14e44754ad5800e13da02ec05d03a60d22025c49900951f1e1fd83f9278e06440cf87c695a7198411445a38b4e168c40c4975885225d2568c3110c5a1ce23d9c52b0f651eee28487bb12fa51142028c00902316f44084a73808229ca55dc655035d2ade6d18b4b08da485a558c6d110212aae319871c909f0c444274aa5804a19cc3f449dd858a0afc4ee4aa3841e1a02550c5bd11d5199e368885c877b4d841df83bd0cce206254ec3bf077a14f43974a7d817e1c7253dd2d9066d283e27d81789083210444f42e385c60d5413f426d8c5a09b23b5c76b141e28523b5c4990ed500fe8ec906108e2484201dc03b007d29ce01c803d1e9129b605f857b09ed29ae99388088d531acc3548644935f01b419d943c858326bc55182c11575299e0ae919494c70bd4559497993520bd44dd497792f225dc5b882c3085529465588abd05ea2b7a510cabd15be0be45104a4f85f22e3a475c6d111d507460e880f5284e088c0154a4b949629cc17a8a52933f29bc535849d133d1e2e1be896108521e2a4b0c961280a260a3c3c19302e11b8631f8894876b376c3c38ddb0dc20ed2524c54107fd290e8f3846f23bd160629e8580867b0054974432da7120cb419e43d18bfa27b219ec33d07a23da22a8d0cf2712476219ed1cb27124302196c551065a0cf2374c2090dd10036003800c920b13bc482487386fe21ca0d8c1b124e51d662fc8758914f1804453407f8cc601fa515c4bb0a5a0f04011852f088d28a600383328ab7077c2ad4135807a04d2504c6351b9915160e985448a7f001c29f426da52e09b24fad10b07963dda4f6c5b9000e151c285857a93b324142798a7e904f4f444828a6e8cfb19f48b6415982b2476c1ee8fdc8de7276441386f293b3475c8ee846f207d27368ed83df23ad1da63b488a489432d8459b82f91475068e25081a29337273c1628a9693330b144e3498797a2) (ReplayFast.packedGroup 6 0x35ac1a6823704c22e2ca12417f94fa4f1205fc0bf05a6124c02e80ef00b2022c021808d049636a431880d501a6095c8e682bd095e04841a4847d03520b9485483c709a22c0413c817f06d32a6420e8a9685cb190c1728816852f2b947278500817f017407780590116010c14682cd0c86023431880d501a612bc24181a9114e0da440b83f1017e33641e341afa80a06bc17a8b8d15da078458941af95662dac0f08afc81df0174884805d239a06bc16693a100ba03bc0d782cd0c5a08ac14b8e4f08ea023412b8377078251dc5f043c18e1a0cd69f78b46852f017407781af18da0b3404680d501a61b6c19b8377167d03be02e808d01a6035412581af059a190c257862d024232d40d4860301de29a415d41af80ba0234169822b1b422df40d786a9069a0d4414b862b0b5e10b421f8043032e0a341779426852f0ddc169805d011a035406991cd0ffe023412b8da117aa22ac464816d028e09961e183c6835f0174046824b27e60b4c11580d501a647346d08b7d0c8618ec39c8265035e14bc2de82971192147c967814710b2415c6d84297851a4f143978261078d099602e84ae835f095c53685be818746cc2f091b081232cac3b09405086d0176048805d0c820e742b284c68123024406181af052e1b5c19a839b0772145c7e6417fa21a09940bf41af80ba030c16984a90c5a024419e83b9052e1b5c19a85e509260e6c1d7866d09861ce41d985ab057a08ac2dd83c10436393c0bc846f035d19b62f283f905a618b41d986510dae16ac15e85bb078e13441a28799121e50142098b30852f030c02e809104b64f1c4a4421184220a5a331c4212889030e06180910772001c02e84ad0c5616bc216843f008a20e2314cba71495189e313841f080a257a313c6a312c516964c982f512b10a5e14b91e107c63eda28bc5e925324d82218cbab28f10f462038430876b113c2348ff284e709cc904845120dd09ce227846920b109a62278469200d099e923822c82ff2f2c88640f38c4e18a42a340c3800e099c36b80c30b7605fc2f440c384ce030c04883b901e60a3498492eb272209a41cd925d1b7109a612686d7000e1b842f4822d0ace172c28582730451099e061809104b6099c368828d26124bac00384f10d321a5411585bd018e12e2133c05d0122096c9e383b904ce0ed41cd82690f7604521dac05d01220ee412d93c704ce030c07983c684cf0efc29685a5098d03ce28384f10519030e1668091067a030c53585bb059a030c3688091067a4c9c28b869514d60a041dc800700ba0af412d822b0b6a16f49e38a9d0b92060491185bd000e16d42e4825b045e08ac268836f22fa517c249878b04f229cc886947f04ce47e41da40c381860174079839b04d236e2079c0c3088a01741ce863b01220b3414086630dae09349f980f30b9e0f4494c40f38dae0ee437085e926c203ca331c33d0772336428384fd02e2064494f8663248e2a72331c7d7187a198c13f40c38122096c166833d0cda01141cd834d010a030c3b180570a5e091c10e827e8cdb0174048866d057a0a04222846f073a124c3b38bd3084220c23b3c28102f11b8607083c68cdb096c9e382cd067a0ee466c84fd088a314c13f853d0c020efc2674645859a29aa224c90308920df2278c04302de05b43b344c58d6a091a04dc09b14dd12ee2038bf8895312b46364487a18a3fd422e90d281c712b421f40918106020406a80d3000e121c04882d30c5a21b425481a9096e029c04882d30106001c06a80d30102121c316886d01c612a60cb82bb047249b49a940e381a6035404882d300ba0fec0718257035204847e6839b022a27440e8c41d080e2d32048c05d0102035406984870106001c048802b014606a416687e7095a18ac0e8800d01ee043c05383fb04ae0af403386450d8a2ef428481b5272e04b20e8c0d501a6121c041808100ba001c048802b014606a416687e7095a16bc0e89470890f038c116426597122dd2071c22b0106020400380d501a6038c00680e700564974339805d01520e749d084ad04c9038e11580e284d30e742b184c6834f3d1c1e5902e81c7020c98a824b01c5041e26284f681c7095c003808301020354069805d06de0e7425686430c76038c08385bd0d2a198432f86b50cb612e422083ff067e231475182ab059a1e6c237918f0fc628dc1798b32820f18ec3218739000e16ac15e85bf0f6614bc9a98829020e0b4c0478b7108de069c35a8b6307f632ec0d741a78e72001c2d582bd07de22c40a78268820f001c166809104ca00ac08383fb145e0a342ee859081c7001c12b850714fa13fc337871d05a6393c1af9481052206a445982a7097608840d383dd01c509a617481ae84cb001c1668091115e00aa110cb2b083a1d820acc80d04590176134833d04ca18fc02e83990c6212a424382d3045a08e4110821d047a492440c86bb069213c4342815889e319b47e684bf02b112a631f825b045a4a644064269849609a20acc1590422295419442699b52121c06980d505a6020c02e863100b209a2243c2650c2a017431887bf000e08b42d18bd084cb01741cc8db90d520994169862d09e2096c3709345090e0484926927109520aea243c05d073236e427886e100b24c2413282d30c5a0af424384a9895208b2243c3990c62234c15d88a902f2134424381590842))) (q (q (ReplayFast.packedGroup 6 0xb3424982bd051a05e412e87d50f1e38a45328dd10496090411f81c5102e229c0d44449a78e1122418c0f70faa20c4125860b03dd20c6418842911d1210e12d861108911e3e0bc8ed7054202fc727889701be1e3c61f824b0ea21cf4421889b1cc1243e6fd800a92172d4c20e8b5491d32f0c60d8983140a1b2414cc06f05310df6308837c919b2b6c4c587e69197117c23090b91e2e07ec88b48c985021f4c23748c591862314463c08f08dd230e461942a918b05e4964925e854f237415382a09187393c938478f854205e43c7806f261a11ea45ec8b3296a22ee76890dd04064212459c46b08a6432a458d2ed00b922be3a4830091570b4402e47858b3a1e12454d3c7246a184234dc611246a1a6a3e9c7d3284d22963508332888f50ac47484469147098427f83c690872e145818b0a905f0174387c2530c070b441e841d58ac218e4086873903a90e7e1cf876b1216012c21489ce87a3180c387437d87a20df23f1ce8b04163da2349d2b11e2a0fac749464d840a082c86a4633951628641798a8c8c1f400c98d905908b2410a2e6c67f099d139625c869283772a5c54884131255037e5298bc109ca2f1a01ac0350dae1734392834f0c5a046432392490bf2037c57881ba8b9b18cc01a8255057d037e06f860e85f74b6417d41bb83fe1b5c12b92990d39037e00385cb0b9a20ba01ac6d70fc6095c2ef803506221c941a7862d1c1e211c1358197031e067c326864701be0a14257928303fe0dbc0b8891d037622ec44a8507172e23b496d41bb935626c44db9323132d00d60dd8005006a0c3412b81ff1126107c421489f813a3774a3f8d20806b027462d8dc5006a080c2b6838b27ee347243ec35906c212ba0ddc1bb10da1da636b800701e703cc32341bb84aa095c00388c711861b5c3f186070c2a21b42d586330a8e1da44bb81ff067e1a842798893108619440dd887c8c6721e4319487d8d8e300c0fb486d800e230c74141b195362a2c54b81b11431210e4218930817b11f405e486987d23c42433ceb308e23cca420c5a512c512ce49c8931127a12cc49741619272245c49e8161125d20e620d841712711fd64e683d907b6482a319c1ff0bbe19f433d85530fea32940ec42b3856a0acc319819f0b3a22ca41bc19f11651e3e3c789828feb1c5492185850ada43c41ee8f72814302840d447e7957a501456d47e38fc6124c00387e58b661fda3f1c4930ecd09c67b6827105d51f5e8b68ef1041242423dec24d1b511eee4bc89aa8f371c9415f40ab851602ac147451580220daa0cec51503390afe15f8d068d3b24d434e89388f33382c0ec47438e86219c4f982f313cd1da644f89dd108110564998ac7082a2b322bcc1f5048d0d962bc83648ecf1d0474147599d1e3e741048f5883634d5c0d8472f9b5243d22bac63305710d96707836518be15d415c46118bb61842395c933083e2b2a370c6e11e5e0e0c78746e187220e148ec46bd919621a410386bc8c23032c123460b8022372a2cfc59f0db24a0c5688591984a164224bc4971409148630885210c151af61028f2e8d47266c56042bf8d46271415f89c08d470b141618b168aef266c59b448b8a8208da244d24d246a122424585771ba1047e03c81ef1b5207c408f94b68cdb26b456584a315911916076827c8c532eb452a4603884210744a745af8b5e141a2f9c54107f117be2c8827f0a5e51022d7d32f02f115f67b5815b1ff5150e8d983e31f51118e5378bc305e62e8a21bc2f109d221f2216cb2905ea2d821a3c3dd233106160c28b3281df03bc5f0405d80ba0c4416983470c3a0a1ca17878d07ba00121a3c05d085a08b45ac805d061e0c4c21b8045068d10dea1f8fcc885b017435886bd085a150c884442d80ba0f0e002835507ba0e0c6694355800a0f7404e8c99008251fc66943478736368441b923e82ff18b40bf433b8c361aa440442e5a43e0b942318af685cb487c58d872a85c740fc82a845320bd0a9e22f84610be505fe29c8106817f18a45258b91178d017602e808d01aa034c8e68da116fa02fc0bf8639054e0b8c021828726fe1da416942e382fe0174a09805d239a023406980d5017e05fc153863f0c72092c6d082e305a60b945ad822c85cb02341258ae50676084459182bb032e4b7428042e380ba473404680d301aa02fc0bf82a70496368430d822d16b62b9419d850104210a9e141875924920a9c3f281a882ff02fc02e808d0496035406991cd1b422df40bf82d30c5a0b8c021810526fe12dc2f7876904fa0d5411642e3817e0174046824b1b420b8c368822d0d26169c56942e380ba02fc0bf82d30c5a0b8c1e0805d117a0232171c08d01aa034c8e68da116fa01141a3802b26e61da4297857d0fca09f20bfc2cd017e01748e6817f11920f0c02e80bf059a0b940bfc08d049603548e68da116fa08b4171851f02da05fa171c17105c60a321e1c64505190f06283821085cb141c0bfd399042103bea028bb2817f017407780bf16fa023412b86390c7e1ce4320856103aa2622077c0bf0c7218fc39c805d011a19042b080d304ae36845be8347165a13242938537067e29249b083c6817f017404680ef131a02fc23a80590116010c115824b239a36840bf82d304ae1ecc6b58d5b069a08dc5048e4f04c105fe4c682cd051a05fc17286d1264e1a52172c2570f66) (ReplayFast.packedGroup 6 0x289a190d4b521710c1e8e9845523cd0bae76b8414854f23d45dc429ba1b2431c85941c7923a06820c3d21723be1164900413198c646ea04dcf2b1e1a115478b407b8d36096a005c00b013601ec098870f05a618b423a8b53030713b45ab416596a613bc51b400b826201ec04d870f04560b4c188816511860a9419b808f01d2060c0c384d309d2071c72781451856002c214898e838f160492f418785a620bc15388cc83071b44543937b0d6a1b0a0b2c1650456060c0a588e709ce0a720c1c62d08e9026e03d81c703060a040bc8827050205e4543865f13fe026a0c1c1c700f604c4387822b057a0a340c188270202040c47382cd11ee0a6c49b88330ed60ca428c86c9140a30345c28ba3187e143c31287510e9a1cf439493f127b6061c2e081df0f6e2c2a14dd22f00f604c4387882f0c56123c91a851915b6240c76b41ed91322e5493b931708f1071e03d8131038e0a04379846b08be51ca0e3c28d03060b34387822b026201ec07b81c70536139c03d81ed06420c1a0f6c0f7026201ec38782bd00e20f342ce81ec853708ac387813100f6071c473922f02ca20bc21f923509ce0a6c22f8461119644ec8a782d715650a6e15e82a700e107b64c384f3079a229c916800a838f059427387d482cb059422f8461233505968da846b232501ee03d81310e1e0af40b282d303572c045a989cb093a129c56b8b51160e2cfa0b2c07b02621c3c417822b057a07b40b2815502f20a044738183032a240c0e3849d059a06ac419893705ea2e820d5c1ed14a248bc21f923505410596417813100f607b4387822b057a059414081ab144202fc099832f05d60eb414d8832875b1224150432f978629bc17c8c1a85d73f64a02905f02b6294a0b2d38d04560af414681ab01ee02fc0b28e4f02660bac17486b3032e123444c9405053724dc17c899e83db46bc78190a3232a0e249c441ab8d522a1a0b2cbc3183229bca2c86cd0ea60eb43848ba31c9e4bdc6098c1b05f2059203dc29b02aa08ac09881ed026606ac387882f057a060c03d88c3053a071c25189c313a60bd44e2429d885a2cda03dc183053605e40aa822b026207b409981ab0e1e20bc15e828108920b340e384a3092a1eec14e807b065d071e7968fd9227e475c866940522aa025c2af82d7038e4fa44ef44498536060c115813103da04cc0d5870f105e0b34224829d08ef2bb45318ac0889305e4190c58125bd0a76917843f246a0a9a14dc22b026207b409981ab0e1e0a6c0c18743094623fa14dc22b026207b409981ab0e1e060c52641339c9e50ac09941ed963a0a748f1844d240906ae8d791bb08ca46520c1c5b50b7a04c400386668297139c27a8a3a82670bac17485ff1c2904c6099922f02f204c42de84490e1e20bc11586430c762a1c5b786b50cb64ad423b8a870cb6001c25c82cd05364abc35b413382621124249870f04560af4099814b0e8a524a0a5cac1144626dc57584f501f21b34038818328ce526454b4133889204cc273813108921c3c115814b0266124c15e940508921c3c41782cd011e1dfc451906682671c3c098882f035604cc1668a87116a19843b0413382621124099865f150d06ae09884490e1e08ac0a5c2d311922a1c146865f0f1d04ce26d84f514ed04c622484930e1e0af4098813302962332099c44909260af419081ab064204c424884490e1e139c16681ed02f203dc24982bd138a2cec9b38133166a01d42568b2e864304c4248858108921c3c417822b059a05e407b8b370536239c190842d11690c86190800b028e1cb45b0432189260af427988a6853748a40bc82a5118a497c0df93cb098a096a098c49102f203dc22484930e1e20bc11582bd05a623240988071029706aca48413182f203dc3d98493045616ac15e814b026206ae2739404826307b431d864302f203dc2c087b309260af427382a114ca092c120885902ee06ac098841d13e104c628d87970e0204cc098806f022225520a5c8e709260af43c8851103be299404e824b0482052c45388170d921944190874f0f4a13cc9b4829b10820a644f245118542136c2798c290a22051c005479193de261c5c982a1116a2994125896300de3bac16b8ee889231ecc22484930e1e20bc11582bd0f2212444848745280a0b345464491845620bc38784490f661e4416684908f23124c15e82d311920a3407b860b03ea1e4448481ed09ce501444d48cd859a2a5a038caa7136e2bac560811100e1229e50b8c2d132601bc0444511971a285c61685111325226e4d58a1d25a62a7a248c493057a023c4e4889b11461244a0248a38efe28cc275930d04123fda44dcb37139e2d849738a3a8f23124c15e82cd1dae0a843ea84eb09d226945238a591c8a1e423eaca4d1c9e0bc426eca7f09ba29da248c4eb09d228fa231c24b11c9112648584930e1e20bc15e82cd0c761124543865f08c62b6ca4e87e688c72a1c32f865b0d6a08ac2318179245e4ad423bc7d5246a124423b4831978630645c28983140a144608885108fab48a412386b7921e096a231c65f0cc2118c35b828d0f1f1db445146b78d6e4c9c00e81ef049608fc0e280ec88c73b5c15089ff08c5112648582cd09261c3c417822b057a1ecc466878f05021f544738831246a299412584491087216c45a48319dae243c42147d5919a20c441382a08f1f)) (q (ReplayFast.packedGroup 6 0x26242cb87388007000c00586830c7e001c2da80190ab61904347882f074e2404448866c8007002c30d86410c7e20bc003800303aa0cc203fc1091d45007622092d9110e3922001c00500060e241c38c82801700741298bf50016062400e8253030900760c4801d05a5002e00e818900160924169400b898a00740c4800b105e190c31d84ad05a60c34191825300fe0e846d480ef0b5e0b4c186850502da00c410c80cd07e607d429240ef8e72001c11585bd0d0e13ec38e837d26f64bfc1fb82770db6181203fc6430c7600740c482d3061a0c8c005882f011e01241d085af0e72001c11585bd0e3a0df427f83f707e215041ad807f06be1fa200ec34901de092c1248125003a0624005882f000e08ac2e0850709a20af435493cb066a08d411f870d035503be16780ef0693049441782eb8dc204ce1c78381071a3c4a077c125003a0c440c4882f0456096c09980ef1bf6512c63a864f06ce18b4354819d08ea4f2c19a91b121423c04182919c81df08ac0c481250266007400584d1057a0674047862d01de1c3423a88f2847f0c4411f82ab052d08d630882ea824b04941258bf504690a5e0b7816d035108d6249801d0016049415e824b049213442404125803a04942574185968a10844a34125859e18d4090801d09260c440c4800b105e096c6fd823508fa049463a808f278a1a1c38e84ff0f06133a092c22b105e002c0c4801d0926190c56882351b520d2423e825b1bf618d418884d1024a35b41a6945d06fa0a5c0c286bf11e10df6343871d0d4217721a6c2bd078a03ba092cdfb011e05bc074812501e24dec3d9423589a20af451c8b2f280a2d0a00ec82f074e0d34125824906de0c440c4800b09a220bc11582bd0926190c31d84ad074200741be86110f16123c1e288c3046a0aec357811d279d123e18883a1095a023c0b6816f0062123a1bec241047e4bd440b88bf24810076417800b069a092c1d0864315a212b41b78189000e08ac2de8687108a20b428885db279e004400e811d02164db4461837d078b1afc1e2434d905e0d341d34133941204cc926434d8312002c268882f04560af424982cf0c8618ec2568b0104b6124c1b7831109a20af41a683a1289636a415d88c3078a03dc04780e918ea03c49bd88cd280a26ac5629367157d0d36067836f06220e84a258da90576230c1a6808f02de03a463a885501e214ac9bd942503e9141600987ac878b4434307947d086215b422a85c4869b4434307947d28ea10c20c4c2d103110cde76c81fd1e2507d64fa83dd078a20f20c4c00b066e14140fa8189105e08ac2af86a90bde0d349e5890317ea51da2f7d3a50bf5157e0fa825b000e0cdc2e041f5866e002c41780070bde07d2282c337098b20bc1d3434d869a141219bc3370312002c4178007057a13142f7855e8bf72f8c210896a8abf124c268855e898b0cdc0c4800b09a220bc11585ab057a13142828e4f017e517452e8bb317ca2aec5cc44c5857a002c0c4833709261344262855f97ea03ba262c00b105e18ec2fd433780160cdc0c4849309a20af44b087e7059a107c418437d874214441be4337905e001c2f78189066e002a1a6ce4f017d0cde125836f092613444178007057a0b3431d87e70a0e16f42da8a7d0bfe02740028c4d0f1a227c516938902b633920c4c00b000e08ac1668189066e131408081030c4a096c18985c10abe1ecc1a689910f6d1896005822b059a062419b84c502de001c0818101105e1f6a2e0c3130b7a16d410744c58312002c00381f58a0e16f42da8666831317040c4863b0c860b34005882f0456189412d822f06261ce42df854b098a487414687d3086251f430792570e261cd40f381f5221913160c4822b105e002c26285c10f66189412d8313000e157c4c8861112e1189600385ef837e196406b45c18016141c0c4c63b098a0b34005882f000e08ac2e081890bde13ec0b681030a1e12bc2fd825b062618442af8ea301520eea0c4c5c1243a0a343e9910d28fa10c430786bf009a1154a3f856d07160624002822f14fa096a2f7c6870b7a18ec3218007050217ec12d81810d0212bc41584fe898b0dbc166882f04560e8491a84c5059a20bc1d092350c4a002c003822b0f66141c66c8101020605bc3ed825b0626184444087b68a533c740fd911a83eb08ac27e8e4f0f660b3400381df132207d404e8529003a17bc1464625800e16f42da85c90c4a517a328c55d2846495a312c00b000e16f42da85c90b820dbc166882f045612b431283a10bf6096c189861106da0184328855f0989194630584c48c4b1b4434381810bf6096a2ffc4ad0b921b44343860b074217ec12d831303022e7c56a45fba51a29f2240cbb5280a120219bc28d0fa60cda2afc16f0abd14a62838cd902de14a22e0c1df013a29f438e824104b5157e0b685298a1e06a2288d23503e6213a287c6590b8e096a262d21d051a1f4c218910d28fe183a248d1cb07963ee2247c3110f660db494a861107fa0aac2ce85290351123600385bd09721a52235c0070b7a11aa23cc4e7179911ae34a86b5101d118632f8a8088ab078c2ae855323cd0eb64b9842117e50c8605f882707590a6e14d88b30641026e104809a88930a8404d8307041222f2216cf39053608240c344158bf64b7a1d6c8b5214617648ca4307a9360c1a197c4f509e6) (ReplayFast.packedGroup 6 0x40140fd8eae830f18fc1698af10bea1aba0b0c6390c7e001c12d84fb0626517c1de4119818e002c2dc8029013b16cc00385e710b900a6063802904aa180a014c0c70c820464063800b0bca16ec12685b90bce01741b780070c760b34014925d0ec60e54146921d002207bc19f89ed0cca18042fe82e10326227c0b8891d149a141c9e882a0805312b408c80c7001617942dd824d0b72017424982bd06de0e846d4809d050211140b0817908de18a401441618742001c28384fd19b205c40c98161102d027625680c7059a18ec00585e50bce124c1b7809d0342031c005824d074236a42ef836f03c606bc44a829b194a495c38a92430a3a0c1c0c341af889218a204ec0c7001609341d08da90bca16cc2dd85b90bce0af41b784fd068a02740d0c3550701027626883a1000e02740b0c67f097e0d640fa869c813b0e841b780070766181404e8c4d0666227c1ac81af0c4d0466063800b0bca16cc2dd824d0b72179c02e8493057a08ac2d582d30c5a12b408c925d072a05840bc814b03424fb4a0284a082c313441a281b3083e0b6a08cc0070bca179c169884f0c5a0c4402e836f074236a408c85fd06660d644c0816082330c4415d819702320ba442981bb245e231c19041bb89fa12fc373816183ea06ea098c9db0e05031e063856102c2001c30d81310bce09342d982550bca1f9440981ed07360e5492e8763067e0044009855b03de30c41238179038e0c6446a41c7912a0cbc0e3424789261344283821b069a182434e88d50c4e091c3ac94050b4a03441e58ef4848f091c13682051ed20f2c860426d9e420f2c74f42478416081c6668e8a83db15a418486150c360dbc26e839907720cf419f92d92616156c9f98057186209b401681ed02f2091c4428279040e0a4c18cca4d083e050a13ccbc925b602fa123c895123a4b6c9fb8b9683db141c10d834d0c121a741098279040e0cb42484131818e15840b0813103da186ca1283fd031107b6144861b1312166c2b09441284a096c18694ad0db2167c24785070f02005419e876303d904c60b080c70c361584a12933f02620c3412494ad0db2123c97585070f0207b62088329079904c60b080c70c364cfc12d8313091e0fc2079c64d1e6a081c76540c7800e133c06385e701e5031e115816105160a3c074831904b6162c402925d000e1ecc2c080c7026209ac9df93cb0332182c2bc413185160a3c07483190c9612b4222836f03da4bac190809b065e247409841ed85160a3c074831904b6192c25684450b16201407b836f000e143c6308247261607b404d852483db22541c788d508aa225c48182c503d9031e145828f0a0e3364063850f02de17b405543198b162014a1686d90f3e164494141b18b9a14020b0c16109c6158400387e5021a16d42e487c282c3124c271863d0c6e14c41e8822b0b5616ec2f28af10bea4adc35d82e103260c640b881b102c114c627186370c7a4cfc04783af062e13ec12684dc89f7001c086825b0b6a1a0c41244ed86b22922271c76907a113761d08da90069133e2da85bd156113165458a9b05ea2a32255c743017e128c526440784ea101a0e6c5530399123e4c4863d0c6e1ce2246c0471d81120626a84ed182d11e627384db09e630a216dc94512a60b6c4a1429d8b6a1a3440841b3929e273c0d98b61166e2ca414e853088071cec23c4141880605020a9c4ef02a50b9624982e48277051c09d426d859a09b2121c05b048511ee18688e088f318b442642b183a60ac2235c6d11105115623c883a888311ec21b84dc86b720dc2ba40c586b60312216ca7909d6134c46d42b7906e0ada04dc29b085a026c1834431883e2592217c60f08620824a3e40a18f0a028413044158a6e18bc972441191c60e8a1c7c42d071d0fc61ce83a700b24c221c7c38f0c9a22721dac83505dd0a4e5cb829285e73efc7f08f67060a3a72107c3cb1ea9054e27c83f08287255c48d895b05e624a2083d351000501ee1da90cb08a23ff2005c00326a2000c03d800b063a096c1fe894880f70b34115800300160c7403d81888153050c054400b8016096a063d3cb260d002e2da822b000e000c2b183130da21724208800b150e123432f86610c46031c107932d0ec60e540bc8013002a11ac08381c502a6048c3d744118006158c2da80070b920c4c38e85db03110fce92e8002830b0fcc0c240c987fa36a40644407a44e00aa1e2cbf507890fde593875b1669090e12181ee83c711540f190b90a9e42d2084c109083a107c4ca40c5818a0ffa1f9c3f312a210945af43f3884e108c4a743858dfa05c213bc27707060e1479e43f189c630a20b2d43d0f8d052e0a58164878b4894210841d12dd0e3e78893891d950e3608188ac842b0b5c10a4381888a1054146437d852e182a0a0c141083a2f6a1b3c5810f6615842559441080103261fd83f90192520a1afc47d088906264108188869b06640c881708693141408584b701d20aea153c74b054e293c16a82f70e950cc679e81fb22590a8e10481fd1dc90a4e8529389232d09de78b839123cd08fe0fe8ea6846b2fcc5f8841117b9086614982a3146107564998acd08522b2a0d5c425084624ea0c4c66312f6101c4be412597021ee2084c993084230b2062c0c50dfd03be9ff8520819b0ffc062826080171ab42174003905e002c00186390c7e)))) (q (q (q (ReplayFast.packedGroup 6 0x20406982570b7e50942cd8763078e4f142838c570152143200ec00704560dcc15e80d30106095c2da85bd053a1b4455884c90f02186c309868309da00741ad82be86e7001c12582bd04ae4d4c2958535096a16fa156c28b051e3b041578355116d075e35986ab0ab60ab209fc6550d8e135c3e5813e837b25ac20f8be0819b0334751407d841206f4093926500f9002e846800b21da455c0eb8eed072201347c7835381a204e20ebc1d706e5085e2b1940683af002c87691570ada42340fe855303ae45440288379042e076c38987150dba490c2c68352842f423401c8f8e83af075c8a79157042e0e443188eec842f18c484680cf001643b48ab94751dd9075e1ee8f8e823b0dec5a0400ba2ae002c846837f1dda08240eb824b072204748ac802905162a3a08ec37f1dda075c11c9131045e423437b87130e46092400582090b1e085c16a91490516131408e8632801742341bf8eed041200cc0eb8239226208bc126824b04921bdc005871322b21c8c2c782172292178456182f508a90dfe0eb824b06e70e148ac8365805202320ebd15706fe0e1c776805726a636a42b4915103ae17848ac41d7a11a154c1b291450516081c0eb871524860e2c0458a8f008a0dcc8a7438b86de161a1c3d157211a0c141c3437fa2ae42341bf9145040e154c6d48f8f22a2352c38a924306f22c821bfd157211a36a48a882951dda0d941c29158852b154c10486f706fe0a521c4c553052a35121c3cda922a1003e166800e870b0f8c7c7436591620f3c0144327864e3cf478b83871e650c9e193838907164842193d1e70726477211dca1905f22a320cfc0bd0336039c8f8411d833611bc52140df8a0a4c0205ec0bd04760c9c15f40bd8476066c00386d10c5a191c30c80bd0cc2197434284b901be07ac22b40dfa45e0d3a05ec6d10c5a191c309861903364a043e883110476039c00383ef0a16150405e89eb01be35e411640df86220d3c0cb818f033e04741c28848817b12b406f80bd06c908ee405819b8922066c2dd80e70006001c6d0808d037e04ec13081410fe608ea25ac6d1169e2ac2248c5bb0922039c0018327030316d42de80070da22ac4341818104b512460df84912452035a248c5bb01ce000c1fec007053900360df80830102003211dc29d116d066e014819b0d1e14fa0cdc0070b7a16d42dd80e700062ac2073c0e724ba039c9a8802922fa0082073c23b01ce1594003817911a6066c3b1868b0d0a08b4009801509220ff425a822527820ccc2ad861b0c822ada25ac19b02f21a2c11684910d0a001c225853927450ff6073823b033605e4345822d0aca1d8c0098007069a1dcc39f83fd141e00543ae804500221a1446983a50d422c3c1b644918bf21aec9e0823d27450ff62b2924107fa15049d185f9278108ee99f80e78d321244996852d008e08b4a10845b01ce067c0d29233278203a41aa823a81cf1a64248804702de12d418680e7295a042a25ad4210d3208b439f924108b61244996852f008e05b40b7846f096a12dc06b82c708e912de0038ce904b6039c0d49385043e042c25b80aa896b05bc02e80d703111246a10846f045a12441a686990e7e490422d818903a2008402e828e89231b540e08249014605c2237c6ab17d508ee11d846e88ff33a4278446fa4661c2c12d419b83361e1a22dc6d30bd1115e0bc822d0a0a08a222ac5590f3111261a083430a5614521b2c365196911160818048832711142338192888b42bc2288ff08883131c1a0413d827a12d2202cbef280a2eda1fcc6e515c10fa6167805c87cf0f3c8f842338dda4452002c00507ba08ca1f2c2570a120b145de42b5a52e0ad42fc8332807729cc01d43cf84a60172097c1b7025e1c043cb851b03ee1b2c57743cd95da2acc51182df85be1f121decaf3224901c6449807081430fe41ff819f014101862418060855b0ab40f843b580fe08243d0438f837e05dc080810306a900860df80208703158c00141238ae24a1a030c06102450cbe907832f1fb50d7623f8828822f2dec4fb811713ad0d5629d8296868f2fec2028c18868b192c3e18620865f0f5c8f9432d82a60a82190c0070ace139203fc3cf00fd0c2631e86370e72132424785d70d06112a173c207040a3c4a14ec68f05390b7633088068147028c16e85a705cd0bc68b181f910ad0b66806911d08b6444a06fc2d924b102e62208d2305e22c2460a8bf71826037c2e180b8860f001c1da42e9a2d6103c81140f381e62272170c00709722a1a16dca61083a297a14dc1f922250a4e1498fb91fca0f947f04293852647941f3921485270fac1f491de83a3074456f42798b1e17c2136cb8f181d091e46783471f5d07d683683e91ea107b680783e91e8501fe78a8f0b07ae3a4a00ec01d00fd06e60da81b91221078e60d84e11825071e39c88a483772514a02894e8367115c8b341af8812107c5a64181803217240c041a18c5a0ada0c9c44d1fe5061e92e828882a7054c220418385d2324c3ef4161823e0d7209ac82727a2276208cc11916a613cc5b0411989ce060a063ceab206e08247f740298052095430180c68053046401480c702c209342dd85b30ac2131c6d485e5000e01741d3925d0ec6004c00a81870e6e18541ae835925b20efc34e86e31dae23741e588750a52064c228813507c212c427e82a08327) (ReplayFast.packedGroup 6 0x4f61f18876818b137c09e401f803e03120c1c4e7090104fe274813e82ff016c2bf40bd857a02f201dc339007505de2dc838082df0c440bf4161a52e0ada0abc1cf0a21009e013834882930c3c0a4414f862a23ba062c0110189053606788388297001c272414385ca0b8a07dcb43083e107407d409996862cf43f08413013104fe0db84a303ed04e62e782570052344a09bc347083a12ea096c12d22ea0dec77d412d86f20e44779410f84762a6a085ca93134d03b6076823481e3095c000814081db102c6048423180d036e168825a817f27e4486842913f502e614d90b4815b050c5268425054d02960d581d48017036c7aa800b1d7601141a1906f00163aec8be90711ffa0e5c1cd904d01724192005d06f1ffa02b40e78f55014a41c400582bd0ac602fc10790530b3a2ac418e400b9ffa40a4056822b0dee40ec8098713012e1c8c00583052099002e6d49293045e085400540bf81da02fc75d8ffd015a41ba076c0bf1d76177c3de904d1ffa0a5483740bf817e3d5206dd04707ba3d5205cc34b092602e41d290110002011497940bf87c641c41ee917d208d02961f18f54809b0e442a980330406013409c80a503b502b61c89011009a0d4c7aa40a58e2a10842194005a5d60294002808d015300a411640058456001499f8210814b001499f8257042200140218001011601649148007033e0d9c0028001037e05dc0a38da1267e0992002d33f000e05b40b780a508fe00048e68da1000a147a052c00704ae02341dc84f106260c3c014822d045214b429e848481070004014408184061c7c056407783261dba028c88b111900061e78000803b0c3406a80d30df9000604180a9262a007433e8001003a0dbc0288f591f260104a3f4051800200741b780df0cf500060008077003a3dcc879863100a100060548077003a033c0008f7321ee41d42a9822b21de4384028809703ba49747ff405187ba43c2000c0a9014a01dc00e80810106019c1b7800105fa3e2c12b82530456001c7c88f8503060b5c55a89a9155a2a2c2c481b5187e0a243a880f727790006052801d06de00048a180df21150006054822b000100363a088ea800300741b78001210e037c8994001803a0dbc000915f01be423a000c05106560d2c03b801d019e0b5c05f800101b60f744464001800e029400080810106092c1298183150a0c2c00640db810602a40528077000e158c159839b003a0204033800704ae092c129818301b603b457d89bd15f206d409b8c3e81db07845b289d5036a30fc3a88701025a043c089843f16d1036e57f81e116d902fe04b803701b6056c0e586f0801b0074033825706de2ad454289a9155a08c42c481b5187e1d443a98701031604b40ab80f7001a286a05cc1fd1ab902960528631017200748f840b9814a18c400e888504ae084c2ce85270732192a052c36f003a01dc05481d301aa034c040808304ae02e417e8f9d1f2a32a47b9856b01da00ac05f888504263e4c2ce80a50a4e3e8493586dd0e6a49bc0f4847305221ffa05cc0a906de007403b80b907ba020c98a90f12122037e01c947e817f020c98a40b9803a020c98a867c8153007404191f100f30e6c40e407780ee14dc125935280ef020c00e824b26a614ac03b822b0ec647c203bc0d504964fcc0e7808300f20684116808101a601dc0158da909524d4c29a852b0c5a0b24a40801d01520d1408580df0296124c1cd8b0105f62ea41f640a984ae211ca1240798106073c04080d501a6092c9f9807700564d4c29584ed0a6a0b24a4093f503be007412b82af03521f340a686730c8a211c1568507029e112c03c80bf149a12ac21b917e80f302e48ae40259ae2081c131401d84a6001c00e80d50496020c04082bd01a60dbc054864b257a1d043d5860700f2290419d861501e213441118673004a00ac0068f6d050a08b410680a7044e122c199856902c220a43ff8b770e4a077c09f832f032a081c0e64195a17e3d941eb90d0827f20cc19482c5027e279450289fd141a26fc50987c90e62370209fc271092a4a444f08a03032a04fa138ca111416278c17a813e844703c40548079003a0cec28340f1803a084404180a9057a01e4520876280f30af4054864b0c0e1d0495e801d01aa092c041808101a60afc03b8079108a1abc01586c501e208443f886310fd60ffc0858705271a08b491380a70432054c1ea82230aee09c441940f1857a02a495e8741057e020c06a80d300ee2114125862d01e2192a138c257058a1d7a111c25710be223c351831f0e9e0fe43d2849d0ca626d2078c10b04e24cd428340a9803a0354125808301020af4069825707320e6c05482bf062218b403b802b0422037c28386d11486184c30c8685149208b441f822301e21c92138c3ed24924b92137c26f082902a600e84ad07360e6404180810152003415e880b078102a606a80d3015244441ff81588153034c05486150c3a29240ac40a9820200ac06a88b7057a034c2c5942d06aa0e34054828a825f0f941d540a984de0abc11687bf067e24b200ec00704560dcc0418081057a03540698257003a160405485610c9620142c5942d09260e641ff812f0f360afc32284070d5d04be00382bd01aa019c138828b051e3b0407480f7116e0d54268810f06b60f9412b87bb025e11da1adc25711720eaa054c0070106)) (q (ReplayFast.packedGroup 6 0x4b8478684671e4908ee07c8a3483a73ab4759844d1d61071e42b8051040e0dc411d405380a6015413340658c8e201431688c080933fd423890d2806700cca2d400384a6071c12b8003045a0a0c2fc861905a60a94125811b011e1b440e3805d03a608d41998049046649243308545041a0192119c02304ea08a20e3c2830da21904169877305520a0c2b2805d0bf2074c13e81570466071c2204233845a523c119427d8bf2198413e80150ee9062e2ad92848237066c08d4145800e142a059c775002a0dd2025c04b0165025611780950a71046e08d8641033d046e15693c126f619840038619023648c499688450a92203208dc6d125020ab49e0942b0c36184c08d937526f61cfc0a286610c32062c0cf823300ba083422083a705d60aba156c2ad033d0abe0ce856e855b18e400386190c360ab434284b9055e092416981eb02f248bc71e82ba855f0ab4342861b02f2141414a42ad8da24a0400382150a9244040738fcc846708d423541bd837a105c20d898283971a0c0e54199833208ca155c4a70936280209ec13d0c3d0a6e77e83e31d1d0a5e9fe8690852b19749bb404fa6f215ec027415d9d720574750423b85e2446205cc01d0172085c02883dd026704cc17e405180a222320ccc3dd07b63e0205cc01d033208ec163805180a202e211dc199003a0b1c4464199803a06641ed85e283330f6c0b8c17103f2081c8954133826607e41038f7e82e3436c100908282673da41008f5681fb00948f8401d80ba094c046839b0052084402e8323064a023401480fd003a05c4320886a81fb0174046839902660c941dc819907f60ffc26086b90475038607080fc832703840c9404f81c2013a0e5c0e103950a1e070881e801b0384006427b81c20e3a050c0e1014109e6070830884ef03841ae41c781c2071a138c0e1091d099e070837c84cb038414b423b81c22d2211ac0e10b4508c60708a6c844f03842d0422381c22b5210ac0e11031084e070881680bf038402f420f81c21ff2082c0e1020900c60708030841b0384350417381c205ca0fbc0e1089507ce070873883d3038438e41e181c21b0a0eac0e10d7506a6070864e82f70384306416181c213da0abc0e107dd053607081a882670234014822d011a0e6c014880c825f0904534401d80ba22ac00e83ae8203067408084a5093e3032080c497141903ee3da8156814b4a0c3208698813b07540528939084e2baa04dcda929060d42030c257025d009e07085bb04ae00a400385e50bce009c0bc834d00c221942a381a70c120ffc45f86a080c3009c1a6816d0bca093412b80290b72095403083ff034d01866d4834102f2134412b8035057a03ec099841b0375009e070816d0bca09341158257005216e42d9800704aa05ec0b085c90766069c30483ff1b5200d403082d3245a141401382610436005472793b5245e2182030c0e104ae00a42dc817b02da09340b085e504aa16cc2dd822b0bce069c1ff8da9006a0af430480070b92040414382cd0502130c04e806111ce124c14b887d066617ac0f0827728ba200c65294010ca2026c33b814d096507860de809b0e55058612b80290b7205ec0b685e5049a08ac2dd85b3032248a40d3816101c216ec27e8257005216e42d980070b9202741d984af097a19fc1b083f482db095c1b2416181c205b42f385e5000e505c35d84fd15ea17242228287076600d425f816100bd072612b80290b720d020d3c1c9028104260bb85be818f0384411409d8b720272005c46508ce002a01ec03d0e8d00e601c8109207100e67a381e10ac6038481b8fef03d23aac37b871524861c6c37587130dba031c2a98f470072001c64683e1034e013481690350b3a400491a81f30f7a2aaca1241e983d245f481541e987ba3d1a0f0c3dd2055047608e802883b7095c51e8315083a1282040c56d0101073ea30946c839b04f48f241a581c21a3c24740e1834a03841a183c2834b06941e180e10d821ac49a885e8834b0f0c022859681c30384033859701c2019c94681a481c30f0c36086b101c20e5c58c83c301c20e5c0e640e181c2310400081db034b00a443f40e1834a1b041ff86b10796073c0f08b190786158ca6580e083c30f0c1cd81db10fe158c22041db800233a20e7c6c10d620c4c1868c6f0002020c38841cda51a00a20e5c5610fee142c22541c19b522c7a0d5c05726fe000498441a18dae17420aec15d1e6d065612b89b8831707040b8415f8002021208ec257000504261f18f4681fb0aac02f40e996fe06b45cd40dd859a0d3a027c33309721ce434b404787c6007e7b4813d07be3f8400f8fd3005728ac3b18013002a057a00fc01f1ea200ac7f38775008a011c7ed84511d3e00f406e80e8808f1dd40228e9f0ab210d47e0804f023a011a074c55924ad037606e871b0df603f409481271fb6011e3208f9c8057007c7a8803d07be3f842ac818b08ba12c4049871b0e321bec3d192510fb251ea00fc3df1fc204f4023933f288e4cb47f38a2b1fa6007c7c685591f5a19d40158f89135e491c9e38395072e3f6c74f819527fe4aa2015c55904f1007e2998fe707be3f8409e85ab01d23eb433a82670ee2029c015801f27221ab4a10810910d6000463a411b8236493413d4195889e51ea0c9c1930a0e13fc36886a48327141c34586850eee0fba0c5cd9506c5) (ReplayFast.packedGroup 6 0x47409281ff04ae20141b482ef0155049604d80e30002235c08ec00104ae032418e846281c716d42de809b000e2ac204dc00104ae05dc04d80e3074a16fca20859b0425038e11d8001013605dc12b9441049636a408e831d046e16fc01083ab04a63b5c6fd86690249026e08e800701c605dc2da809b072a199a04dc00104ae04741158dfb2596092c2da82530336001c0bb925d0ec600442e481c103de026c42381d08383001c12b823104420ada0dec10b0071038e00080e30c820e92071c0e3023a001c3418689072a083455141ab800e1a3c2b08001016617dc3ba832b002600546fd83bf26321d72071c2570c7218fc07141978fc6081c1028e9e803f007c7f240c5866222ea04bc0c5012e13440d58adb09aa065c56c41ab818a025c26884e709b62b9c0cbc65f0336067c93e9451042903163a280c509ea2b6a0b9c0011bf503163a28a228173031434f80b882e318cc48e828f0512185c13f416782360a5a0a3c001074a041621c88d681c31a4c07040eb855a046c23a40e19d3a21a479b40b989320aba020c19701c100ee29580b8806f00ec01b4033808200ca06ac1710bc5034e13d8d6c817314dc276409582ce0eb2044c08900b211c4028408984fa0cd4103827480b300bc02c820704023faa02ccff903f24032029c217010602341258053017207040784053810622c404a858b011a092c12982571b42019c24985ab00a6016414780f7008631c40d582fb0f9e02248b182c1081a2aa2044c9ad159a2ae44f4808880b32014543808d01a603546d080eb259e04140d5805925920c22075c805150e023412b8179151a2a3c4d38a831532286408781b50b8603ac01c93410706299a029c08311620254402858b011a094c1158b7d092616ac268829d00a60a3c15482bf028e10e4182414789260d3c0cb88d305de253202cc01100b2015c17d82bf22c5014e02992ce812b02540b6827081cb0394833904308a64162072d46308da2e0a04ac0070d061584320861303ee072c2a0809514d202e404181ce806306f412b8339034e0b6c0a3813b04ee0d4411b83b70062519446c84f311a100c60df803109a20a1c0b9801501ca0b8a13bc4d10a320ce40de82db0276051c0df8a7504ae1ad463082770b0210ec25787f482e706fc0b98c7484ef06fc0d380c1050e134453a827711ed0b6e0de825709de105c16d41bd89ce06f219cc417083e107426a896d04ae2fb219ac88921b90cbe00080c128964d0a195c35716290c7e0308188862714d411385cc8623069c1a883c4861f08bc9a9430d8326119c017430b90361bbc822846923d10c26547833511710c161a880f0806f29cc7ae80371fe10bfe000929a85fb18b495e934885f718b42ca41f3872615ba084c5370a5e4a1443040e383e60422042cda9148a0ffa03cc0f112e1015603c9399073622ac1cb8001008a021402e805500ae038c12a839f12ce1492123c057011501e69cc804500f103ae7d68f911eb6081c7d1804105f6091c7d885d91c5e4fdc22c8fa50ad203ac7d342fb9f460e0c7d64247a8123e8c7d68f911eb6081c1c182470c6e18f40f9885b1f56149c2ef88ec82bf014c045c15f01150bc6129802912e10b2634182c885d3092411480a8847700a412b83f283cf0d3c15f41b3811e00bc11d8b3e83273e640d98ef7293e064c88491688367019c7cc81b322d1064e0c9802883673e640d9918300524d420d9c24b1dee033c849918124f603642a991730fba1cba0c9d1812126000477b836f019e154c06c87dd22e610e487a418da89603720bdc2e9081e06ca023c36f26a205ec0238bf482cf106c0b3417b86de069a0b3c419132905565d8840912b9048e091896912da25cc48f816707520be41f183b08247102452d8bd70e4e2f72058cf03236e082c8ae409793162bb42798ada80d30a844c880f2805b0e543ab9351005a011e2e793fd02f500b6178804705f60e549a88069240e0b1c79490c90dee1c6c37a8fd50eae0d0c01681e7227a025c1e280cf016205540c98dfb031a176c09141e7872a011c17882fb058e0d0c009806926a20d04296944720b6481c79490c90dee1c643a487130e6a3f540f3822905aa46b40ad82ff0cde4f141e241e7845e08e40f3911e85f70e549a882f1008e0bec17e83e11fa90bf61ca806885f70bc4023839500d2480a178c39508fa1122171c1bf0e090b5e41c872a808f0e5421a8341068601a4163852b0a9600441b5847d05c60bc402382d685e30f8c7b142d785e20b5c2f083e31fae1bdc38b87150f62490c2c285230aaa3e9a178c3e31fa5011e023820905ad0b8e1ca8069058e0d0c00883410a560dac23e804707220b5e1f18e98856f00e476b810a84cf04948dc83c9234905960ca841d136d03ee9e38164809b26ec2d689b8805f3d140178ea9056e0132017c02f204901361f19026805f01341c880d1005e3fb410488730ff240747ff8da90f7a092c49d404d84ce406c06885df0bc2409c2b18fed0796407c18e859d07c2013406c90231ffe407434680fa85931a240ab42b78106442480d826787ba3d120b4c4f902d21f1211dc23b04ce2672098c13111250ace0038a43039611ba157c1131cdd0ab60cd9378839717542d885b70a6e072c55841e98b9207a2154ca8d280a2a5a13ed09b231909d6100908484cf03e44e341d383a6))) (q (q (ReplayFast.packedGroup 6 0x2e44f48423026100d60008057006a005401040358002015c0c680230496094ca258dfb01a608b40ff806301e2187401a40f184ae02e44058007066623e42458669123a2d748b04063800237ec3df88f91f99015e000824b04a6512c6fd80d304ae033c21c81f1250a096400d8063045a091407d936f10120044058805703ee3b02058c7c101da2352031c257002a06541884035891a0a3a012c2570755008e29b8001049603c413781f1004637ec21e852f0a7a094ca2580d304ae001c30a828f05160b8412e922316ce018c00a803503fe02c4211802480c7092c031822c81e3008c0008dfb087a14bc29b824b04a6512c0698257000e016c116943d099a20540a98266804714dc000824b0a7a37ec21e802300b608b4114944b287a14bc0698007102a18543b6828d244606c2011c52f0a7a095c011822d07fa16fa011c001049637ec21e853d2896034c1148013004650ec2fc8ec0801b0414000c001079e00343258053020100961e68ac0800300049cc400d801a053402980f1004a000408640f1801a014c0a683e6801b03c40a683cf02be04040008b7d079e095c2b0859d001a50920afc741046d05360009412826f22fc0fb41018002095c8f882631ae2081c13640cd9eb602141f190a6817f02fc8de8085232e0f747d640bf87c63eb2057c2bf257a1aba055c0270ecd0286013887a8137040409b82ab0339025e0139299034d0226013822c8087010c0af40418082028c0a64035854e22e450f8aaf159e0b7c55c402782da009c01a80850741009e0448035010a01e42dd825704aa026c115802701420a9c72780968137095401a808500f216ec12b85df00b6014c01388d515722b3c4998a1f179202bc0b48fad07123e9204bc0350b9e033458240358112014c3de805b039200d2044c5b300b6001c3fb407b815602fa014c029078901262ae809a807f257449982c5121900be03d8486801700bc024803f0412002a01fc0971e2e3ab42348f0e805f00bc00e9009007e0fa491a403f803a0e74458400b807e002c36f402f83be00bc0b8808916e6066c0fe904308d200fa0cdc1fd03f600747894171805e022402d817107b60c2a0b8c05b03f600740b8847107b63ae20b8c3db1e7d02260ef8088812f002c433402f805e012400e8097040642d402d817107b6437a0b8c05b08e20f6c7fd402fa24e00ba024c171009242c204bc0971d8906660ff82d30c720aea097c08f005e04bc5a9419797de128c20241958d5a16645228573080502c605c88510f7202c20c5cf6b04123f920c3c1ff0496195a0c0c3b5027905ee2a6923d08a9018e3b6822880af015c03183a482ef011412341758dae145a0b9c17307c60f848c341739f3e0f7c7cd417180163fc423490b882cf03cc1f0815082c32c8440087a7081205d20aac55308861ba20a8c1970eb1022e021860b011500ce0199256828f006c009808a827715240b04139800e292209bc1a3020104be4e780f9147504960bd802e823b04744c14123883a041a08ec421020f3064083841f1309041e08e8107037e0bfc09b4107820e048c538812518321dac37c412594e230642778a89023a0cbc09b4107820e048e1298bc4823b2f8c20b8c188227023c450802e820f02e41628a06815b0b1405c40a1854e05547278122810b038c9a8405b81c6043402d81070119016e08383c50b7604e412a802726a209342f3822b0b66069c0bb8007038a0214064805b0f7a0a9442780a10cd612fc0568842810b3b5c0568e4f010903b66ce83d305f203b2083c01504ae041a086c2d701d7095c13640bd800e06042da85bd1562003413c82f0814f0f1400381a70b9e029c0b385b70b6203ac914820f0ef212ba053c1a70b9e001c22d85b70b6207a204fc09f014e1002042c5030659016e0f7805b010902e657580b9083e24ea05cc0b904a62b0a05ccadd15d60c540ca86cf0946043415e8aa9153202f4512928b26222ad43cb87931f8a1df43c480b915c502f60ca810d15320c5408e8aa9057a128c0da8007037e02f45778e750f3a1d5432c80d7266e000417a84af1f8a2ad2086c11309d213ac269810c822709440ca40b9832a044c3678315251602e490d8a99156a2ba40a88aa8823b0c5415e8aa9153218b43248aef023a13a456e411d9b5a0c540c992f915520bd454c82fd156904365778a2502762ba203cc36f1472023451c836f04ae0f3c03c8a3906ee014c51c836f16fa47341a885d30bae04bc35c916304a6162c39b93a1057e0ad401b854b10ae071c0ec87152486098c0cc856d0832160a071c015005102ae0558425084e2852055c9150846244a04dc5591d79025e75284711da1008612b81ff04d9005600a80ab0002095c1d083a7000e09c434486830b6a083400c401581360004129800701564cfc2b0822b049637eca2580210eea0044009801501c60ff434486830b6a4b2c0c581ab0aea07fc265809702e209847d583cb2349038e0558775002a095c0008dfb0ac2026c11587b30b0204341388307030e051c13f40ab8136000412b80ab04a6038c2b1824b0f6608ac92e876300420a3c0088dfb250a0c1c10c82b68157000404d80ab04ae038c3d983a1023a04941b692f50022006c17d412580020e8421c8e0e823b02ac12b800101360e8491a81ff075502ae12b80e30b02026c000822b02e6) (ReplayFast.packedGroup 6 0x29e00080a681f3001c08440f180020ba2023c001008d02a600080a8809f001c02740db8002036a076c001037103ae00081ba81d300041f840df800210c206bc0010309034e00083d0812b000404a40cf80021a72064c00702dd031e00081888187000419e40c1800e212a05dc0010fdd02e600085248167001c31140ad800e172204cc0070b8d024600385488103001c2a0406d800e12e2030c0070775017e000825a80af00040e2404d8002245201dc001127d00d6000896e8047000448c401b8002244a00cc001124d00560008924801b00044a0400392c6000600080031bf6008c6b680070002512c0018dfb035206fc06b80bb04ae000c46f81d08007003400a800300361904000801904a6023c02d82570172043c0438039018604a40b24019801a00d400a8003003619042b280012896013401d8019074a10e48f78198809b006c00685650002095c0e1824f064a4a6c0634035802a00d4320800c802b006c00a40358002018200ac015006a10e405f8001010e015c066808f041206f200ac003000237ec0068035009a0b4c152821908720bb435a83510029013600681c3049e0b3c02f40358006094c01d800d05a60a4401a804d094100d6000800d00b6095c04380bf00da178401a406da382441c2a78080809b000c129841d009900ee01d804d08461282030c3a705d6006200ac25703a1000e368801504a6092c006805b00360b4c03080032842201c0f0865d046608b2030c001001a094c00d82d30c5a0054125944b00b60aec21c80610d325084403835109a2003415e80010d52015c24982a900da021c05f8209019901b600682bd04ae0242030c00d0002190439983a50032026c78c4015800237ec006805b002a4b7202bc00100f20e8400cc00d04ae006402b404d84ae076c59c403b8002021c1c880be8033107400d8b42802b19840018806801b094c00a8019001a000443c400d84a600541b78001021a061c129801500320004006812c8033095c12980150832105c50a836f01322ed200ac04d0032005411640198002512c00d8019009a00ec15f806103ce1d940068023019203ec03685070e4100ee00c804d002a05cc43792470a0e008e0008c748033013405680151016067c3688015057e018431692970046030401d80c9044e006447e40ad809a02b400a880a815b067c12b812f083a044a04cc2c504d901360008007009a06fc63a80d70cb20262026c04d003606ca03ec50701e5013600d899880470004a2582b8802f008c28380230ee61dd400b8013015a159401684fd19b218dc31e84ad0c8202cc189807d0c2a21b4a56804d0be60c7c437407d8ee612b4059863d0046336427e8775002e004c0568565280e18841f681d50b9a4d840ba8c7507a101361df8541026d008e99f8179015a1594a0386410046013403e40b788f2060c0f140238aca4cfca0380ad004605e409a40ad804e09c2011c02302e60f8c83481271e6d01f605689a104ae107c483404d920a02dc2838173267e01f402683e30045013699f850702e601f4067804d005a1d02026c507267e05cc03e80f31d060132067c3e305e502b64d1841d134101f60ae906921ae3f8c90a80d100f90236000808c810f021c77f83dd1d21021e04380851e0d028e02d80410459015611c81d704b60c8c36c82cf00be291405140418472075c12d82cb06460c941218a45008100ae1f1808506de154c02a8f07041203440568e1d01b21c648d087a3072a0f841e585432372469c094802b007246b499f91c1089e0552056c5530dee352c748409d804e0692043c3e31d21018e01393fc8063018c5f78057020e27ec25181930eee00c404e8113015a021c5f940ad80ae018c5f789fb006202740898a61020e1b1c925921b05ee0444074409d80ae0c5a018c063020e2fbc01889fa80c727ec0318bef00ae1b6404e8bf3168a186c0b1409d93f6041c04e8a6101f213ac0db813f0f2a1c1c6178b9b168a06b45bf82c30171027602b831713f6018e0568bb680af018c5f989fb168a016c15e810705a2186c02b40318062065a031c9fb168a0af40838bef094613a4168840480af1a642688196806b3b5c05c40239e9e3e6c0938e9c8043006c07180270139006e0008dfb0496008c010805b045a00d421c805700c614ac296817f03e24a14152801b04520bb435a83ff1019018e21c805b000e2c540ac40578042092c01a805700c502c60c58ea080c71d8c00882cd03dd015e01a8021049614ac53240358042016c0008035004a095c05c805b0002015c05f85e11e0e429c8838faf0722037a02bc25701720b3402d82530002512c6fd80d3000e015c334873705ba0eac0758765065210744914057883a519a01ac02104ae001c01a83ab01d6030401d403580b60004012cee307c61b8a010c035004600840318257000207fc05c852b0a6a001ca25857504a637ec069802500ae4584405894b084623ea012c007000207fc29580b106b20092058cb150049018e01a8257087215cc1a883ab0002512c6fd824b006a14ac010822d0ae610e41a880d311aa018c0588d6f074102c629a852b10c609ac11480130ec62392031c25304ae202c0764021806a0004129944b1bf6034c00a8021087215cc03180b107fa059a058c3510002095c06780b080c700540754021802a0004010405784ae)) (q (ReplayFast.packedGroup 6 0x10c02e8023007b000401240238032010c0148507062e020401340198032009c02e803d0206026413284af00c2048410f8022807b00a428340198052006418b85068033134402e849301ee0af416882cd000650140268019006227e401a86cd0079006615e84d1092601741688003280a03dc166804d00c600a425780430032069c06593c71152120c10e82650211004e0098ed6812b0c5c0134081815201d611c81fe80e70254040401b80e601d400d405f85ce1f5a001c05f000500b610d8212800700b42108002812b515c0434091804e08e411792a72271002e0058080811f03fc013408985160172043c28900b9020e91a83a100450206147805c805f06b402e401b805e107400d407f803a023203ec057008a023203dc01d0c950116033804500fa0dbc03d938880fb3d64033804501c6079203dc067008a00740c9807f08ca117c03d8043231101ee033801d000a01fa029d2db01ca081c092401d80720074029839b01f901ae1178026800f001c0354023800e008a000c0070001010600380408063001c0184077800e01ea038c007020d01a6003810080c7001c06d405f800e037a02ec00701a501360038070808f001c04a4039800e02e2017c007009900b60038bce801b001c006402b800e2c42013c00700bd0056008801511b9005e1759388802b09a4249802f03fa09ca009cee30cea004645d82a30189001e03e8007010e0b3445582d10dae00542498063074a02941068016800f0954060808f010e0b4c31686d70026144c00a84931696001c02e80810fe230f400384fd09261fc4926832907da02dc0348565145217e43b18011008d004e00a8493010e0b4c36b8b4b004e08b411a8229002600ac3ba8087002a124c01c402b810e1b5c00a849305a62d2c02e8081004e4dac0c0802b151d005604382bd0dae022403e8015011e0e6c03180c1019e020c4608077059e00a408c802c811f02040138fcc811302040138114810f02040138fcd015602840048920810300540404083804e0092040d2470111015602a829280ff0c34022407d8dae025a03bc6d7059a230200cc01900db021c10480be801f0a14007404580ae01140468083258245ba035c0b907c604ca022c057058e015c022881c80af015c77880850535015e1ee8e8e80ab03841058884809f04d403e404b8412444a015c02b027900e602e83a680170af40054029800e012c01482b3017a202a014c04b000e016ca108039063600a445583a10da20c841ac80c68053039c014404b815e00e400380e3100e018c003803901c6201c402846f08ea00a407380cd000e017c01c80e3100e2014237847505a6196c368814b019221f40634029800e00a201cc007014e00a6368806a800f00e4003802900ae013c00380390c36023c014801f01f20364075811b0da218e4a28869708f602cc025805502162a5454b8a1909b2417a02ac04b11ba01540544057a57a02c2027c0d90c36035a014c0070072184c30c863701020b24111807f032200a443e8138800f001c014c0d90c360742003c01f0072184c30c86d1012200a431b81f7000e198402b887d009e027c11c936e80af00a404881f701b2184c30c805f019618443da81388053007c01c86d10d2e007c01c86130c321b44330865f0052015c03680a3003e0364047803901d6186c08d80ff04da0a8476b81050ec101b6036866106b2013c07f80a280af004c3ba4029a57a1864036865f01f20364047803901d6186c08d86d100ae017c169816b005201dc0858142811f023c31b80810592502401c8210811f007c01c9451003e00e430986190da2023c3188177009d023e08d861b015a023c10a808d003e00e407580b308c20b943fa40ad8c32184c30d83450072007c9bc40398c26186406880ad0c36046c04780391142023c01c8421017502b605680818c2618640a28081018d02b630d80ad015f095406940ad8c321a14368861b015a1a1436881570c5607dc10a80eb0c36046c1fb8761092a02bc0c940f98c36046c04740ad8d5e055c0a48225015903ae30d8b5302460366309861901a3051418d40198ff60062003c619000d033602d8d9e8183009c0d040b1803e4ab2052c0270bd1028e341829480ff1b44052406b803e23f2023c53d01f100f61628298805b06bc075402b83e601fa014c1eb00bd008e4548140803f009c0144019819a427200bc5cb018100560138e8480130214004801f267e02140168565280e002400a921d002e011c00c8e951d1600ac03540198fda0064011802b8c820542011cf5f0bc2058200cc5e10cde082437b937102f500563f6921d1ed63f0c7f28ea101621ea2004c7750026005c3378565280e00b4042933f07c6006400480871d723b3c0ad8553007a0b541e5822d01f63c8c2d483be801300641f180470ee600b4042933f01a20054104802b0aa649a406c800903ba412a00cc3e30aca501c00b8085267e02fc79d906d01a2056c086861b0045005604280d10eea004c0518017010a4cfc066857d021a0f8486b868b002a145c20e8018821b039c00b40a390e20f8c1e48f60809f5144027407780ee074c10481fb05b1000600080a280ab000402a404180020102002c001000900a6000802880f7000403d403f800200fa003c007027504260008318820b000421641018002047205ec0010179) (q (ReplayFast.packedGroup 5 0xc03580a9000a030c0058017001a01cc011814e8043038c003803900d600840ff4011845e0042006c0370019008e021805c801f003c02e402181fe003200cc22f27e5005e11c800c8003000484c4013845e07ba005c21d0019001e01c805d115600f402e400180ba000402d8085000e008402683dd02a1000601c80130002002c99f800703fe03fc00b8019000e002c009933f00a9005e00386bd03fe104408f809a8003002c00080868027002c0008088801700e4116805d0082001c012400180ba001c0058315003e009c140828300024874024803924ae008c00b80130dc61c640ad88ae804f002c00380390052005618b804e80231b64032400b800e002c140921d0506016c02492570e321e8c013822d043e087411e808f0072008c00880171dc6004c3718d3707d60f5c15080070506004414082cd0a42509c00a802d0a51002e013800b0072001c0ff808501fd002e005805c8047001c0364017800e008a005c03900a6015c00b82810506002c02f82490006001c02d855700661c643d182bd04ba019c03880ed28b21d4439e80612712012c0ef929309120e8c08b829f16f1018619380610a41015e00b8007050200e4029805f0506015c033842f00c5019e07a844718a6509a031c0072712012c020808280af0a0414180070036018c02b807880c701c4211806880a7001c00b805b054a3b8c1ed804a802f01740038063050a014c01c804d002e001c35e830d08ce081c1028eb680a7018c142805f000e019c01c8075009a02d491a89b30fa601349c48053013a08b2033c03900c6001c02f80b503d6090431e861d056203fa031c64b051e006401c8007009a0f640794061a74a0c9c33a86a680bf017c02e404b80c207ec0254061800e0cda011c023041208fa02fc063012a001c01c8029009d015e1af947c809b001c02f404391a60372003c007007100de07f88b8800f0174455808d006e05dc071800701a900de01b808d00fe03a201bc05d011a00dc147806100fe0234071804d006e002c5b98b87161a010c33a80ef012500de026805d006e22ac0284037811a01fc0718557009a00dc02e8067177e1c6c38c86fb0e92015c05f904323ca47647dc809102b60c54180867923be01bc03e80871876474c12f81cc80df0a0c020914d0b2644e202bc05d011a019c037404d80ba023403f80e306de019c02b804d00df081c03e8061808202a202bd389009a07f40f68467077901369c481f508ce05f2021c55123c900d6124800c805702344fc8035159601bc1628056801b0034210841f005500ee168805c801b00ec20e800c80473fe480681fb1d6d006601c801901c6) (ReplayFast.packedGroup 3 0x39000a02340038029002a0014014800b008e00c40018007003e00ac00485ad000100260028008801700e40018007003601f4162800500ed00260188429007d001e02d8006800b0014004800b062d0026004808b000a1b64004803b006a4a0c01c860b031e07fc008800f00250026005800900f60014022801d062a00e400680590ef604ac215846728620142006c035001a00bc00c4009801600e40ff8005006a19c41d08017000a008400483028043005c2b28005006a50d40094017800a002c0088034801b051c187853501e1002e0718006800b038c0038021003a192c02280290072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29874 : (runProg 6 (evenMask 217) (s29874,get4 s29874 0) p29874).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h40 h70 h76 h82 h84 h86 h88 h94 h104 h106 h112 h116 h124
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29874 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4036 u112 112),(R Z7057 u94 94),(R u1 Z3 1)⟩,⟨Z979,(R (R Z5036 u76 76) u106 106),(R Z7837 u116 116),Z979⟩,⟨Z2029,Z5825,Z2029,Z2029⟩,⟨(R u113 Z2956 113),Z6563,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z174,Z4324,(R (R Z7185 u82 82) u116 116),Z174⟩,⟨Z1317,Z5191,Z1317,Z1317⟩,⟨Z2223,Z6016,Z2223,Z2223⟩,⟨Z3201,(R Z6705 u116 116),Z3201,Z3201⟩⟩,⟨⟨Z491,(R Z4712 u112 112),(R Z7348 u94 94),Z491⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5460 u112 112),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6151,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3434,(R Z6834 u94 94),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z730 15),(R Z4884 u106 106),(R Z7679 u116 116),(R u15 Z730 15)⟩,⟨(R u40 Z1829 40),(R Z5625 u106 106),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2668 u60 60),Z6288,(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3725,(R Z6930 u70 70),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4100 u76 76),Z7112,(R u65 Z27 65)⟩,⟨(R u86 Z1053 86),(R (R Z5066 u84 84) u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u40 (R u38 Z2046 38) 40),Z5854,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R Z3016 u106 106),(R Z6591 u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4419 u26 26),(R (R Z7243 u82 82) u94 94),(R u65 Z233 65)⟩,⟨Z1364,(R Z5237 u84 84),Z1364,Z1364⟩,⟨Z2253,(R Z6040 u70 70),Z2253,Z2253⟩,⟨(R u63 Z3238 63),(R Z6729 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4761 u106 106),Z7387,(R u79 Z557 79)⟩,⟨(R Z1631 u24 24),(R Z5522 u26 26),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2511 49),(R (R Z6190 u82 82) u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3505,(R Z6860 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4917 u76 76) u112 112),(R Z7703 u94 94),(R u79 Z752 79)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5687 u106 106),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u113 Z2738 113),Z6416,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3767,(R Z6981 u70 70),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4162 u106 106),Z7133,(R u1 Z45 1)⟩,⟨(R u88 Z1162 88),Z5115,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2130 u106 106),(R Z5954 u70 70),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u124 Z3113 124),Z6624,(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R u79 Z335 79),Z4502,(R (R Z7269 u82 82) u116 116),(R u79 Z335 79)⟩,⟨Z1400,(R (R Z5264 u84 84) u112 112),Z1400,Z1400⟩,⟨Z2330,(R Z6078 u70 70),Z2330,Z2330⟩,⟨(R u127 Z3261 127),(R Z6752 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4810,(R Z7487 u116 116),(R u79 Z645 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5545 u26 26),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2536 113),(R Z6218 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3585,(R (R Z6884 u70 70) u82 82),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4966 u26 26) u76 76),(R Z7732 u94 94),(R u79 Z787 79)⟩,⟨(R Z1922 u102 102),(R Z5733 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2806,Z6476,Z2806,Z2806⟩,⟨Z3849,(R (R Z7006 u70 70) u116 116),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4206 u84 84),(R Z7164 u116 116),(R u65 Z129 65)⟩,⟨Z1248,Z5154,Z1248,Z1248⟩,⟨Z2148,(R Z5988 u94 94),Z2148,Z2148⟩,⟨(R u127 Z3154 127),(R Z6678 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4640,Z7295,(R u1 Z424 1)⟩,⟨Z1471,(R (R Z5299 u84 84) u112 112),Z1471,Z1471⟩,⟨(R u38 Z2356 38),(R Z6099 u70 70),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3324,(R Z6776 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z691,(R Z4852 u106 106),(R Z7641 u94 94),Z691⟩,⟨Z1808,(R (R Z5583 u26 26) u112 112),Z1808,Z1808⟩,⟨(R u113 Z2572 113),(R Z6252 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3641,(R (R Z6909 u70 70) u82 82),Z3641,Z3641⟩⟩,⟨⟨Z922,(R (R Z4995 u76 76) u106 106),Z7764,Z922⟩,⟨(R u40 (R u38 Z1939 38) 40),(R (R Z5770 u106 106) u112 112),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u40 Z2871 40),Z6535,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3978,(R (R Z7031 u70 70) u116 116),Z3978,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4052 u76 76),Z7063,(R u1 Z8 1)⟩,⟨Z986,(R (R Z5041 u76 76) u106 106),(R Z7841 u116 116),Z986⟩,⟨(R u40 (R u38 Z2034 38) 40),Z5836,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R (R Z2987 u26 26) u60 60),Z6568,(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨(R Z190 u84 84),Z4358,(R (R Z7191 u82 82) u94 94),(R Z190 u84 84)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5222 u26 26) u84 84),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2236,Z6023,Z2236,Z2236⟩,⟨Z3214,(R Z6713 u70 70),Z3214,Z3214⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4734 u76 76) u84 84),(R Z7352 u94 94),(R (R Z508 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5489 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2401,(R Z6159 u116 116),Z2401,Z2401⟩,⟨Z3456,Z6839,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z737 15),Z4889,Z7684,(R u15 Z737 15)⟩,⟨Z1833,Z5640,Z1833,Z1833⟩,⟨(R Z2672 u60 60),Z6310,(R Z2672 u60 60),(R Z2672 u60 60)⟩,⟨Z3733,(R (R Z6943 u70 70) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4112 u76 76),Z7117,(R u65 Z32 65)⟩,⟨Z1075,(R Z5088 u26 26),Z1075,Z1075⟩,⟨(R u40 Z2050 40),(R Z5865 u112 112),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6598,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R Z244 u70 70),Z4432,(R (R Z7247 u82 82) u94 94),(R Z244 u70 70)⟩,⟨Z1371,(R Z5244 u84 84),Z1371,Z1371⟩,⟨(R Z2263 u60 60),(R Z6054 u70 70),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u127 Z3248 127),Z6736,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z580,Z4767,(R Z7392 u116 116),Z580⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5528 u26 26) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6196 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3536,Z6872,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4925 u76 76) u84 84),(R Z7719 u94 94),(R u79 Z757 79)⟩,⟨(R u38 Z1873 38),(R Z5694 u112 112),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2745 113),Z6442,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3794,(R (R Z6987 u70 70) u94 94),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4172,Z7141,(R (R Z87 u70 70) u82 82)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5128,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2135,Z5959,Z2135,Z2135⟩,⟨(R u124 Z3120 124),Z6656,(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u79 Z344 79),Z4542,(R Z7281 u82 82),(R u79 Z344 79)⟩,⟨(R (R Z1420 u26 26) u60 60),(R (R Z5270 u84 84) u106 106),(R (R Z1420 u26 26) u60 60),(R (R Z1420 u26 26) u60 60)⟩,⟨Z2343,(R Z6083 u70 70),Z2343,Z2343⟩,⟨(R u63 Z3268 63),(R Z6759 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4818 u26 26),(R Z7587 u94 94),(R u79 Z656 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5559 u26 26) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2540 113),(R (R Z6223 u82 82) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3602,(R Z6891 u70 70),Z3602,Z3602⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4971 u26 26) u76 76),Z7744,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 (R u38 Z1927 38) 40),(R Z5739 u112 112),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u63 Z2826 63),(R Z6494 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3868,(R Z7012 u70 70),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z146,(R Z4224 u84 84),Z7168,Z146⟩,⟨(R Z1260 u26 26),Z5169,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2152,Z5994,Z2152,Z2152⟩,⟨(R u127 Z3165 127),Z6684,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4658 u106 106) u112 112),(R Z7321 u94 94),(R u65 Z440 65)⟩,⟨(R Z1494 u94 94),(R Z5304 u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2360,Z6106,Z2360,Z2360⟩,⟨Z3352,Z6789,Z3352,Z3352⟩⟩,⟨⟨Z696,Z4860,Z7647,Z696⟩,⟨Z1814,Z5592,Z1814,Z1814⟩,⟨Z2594,Z6258,Z2594,Z2594⟩,⟨Z3649,(R (R (R Z6914 u70 70) u82 82) u116 116),Z3649,Z3649⟩⟩,⟨⟨Z941,(R Z5002 u76 76),Z7768,Z941⟩,⟨(R u38 Z1943 38),(R Z5775 u112 112),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6540,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3990,(R Z7036 u70 70),Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4068 u26 26) u76 76),Z7067,(R u65 Z19 65)⟩,⟨Z1038,(R Z5046 u76 76),(R Z7847 u116 116),Z1038⟩,⟨(R u40 Z2038 40),(R Z5842 u106 106),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R (R Z2991 u26 26) u60 60),Z6579,(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩,⟨⟨Z194,(R Z4384 u26 26),(R Z7228 u82 82),Z194⟩,⟨Z1341,(R (R Z5227 u26 26) u84 84),Z1341,Z1341⟩,⟨Z2241,Z6028,Z2241,Z2241⟩,⟨Z3224,(R (R Z6720 u70 70) u94 94),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4744 u76 76) u106 106),Z7358,(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5503 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6168,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3465,Z6844,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z744 79),(R Z4898 u112 112),(R Z7691 u94 94),(R u79 Z744 79)⟩,⟨(R u40 Z1837 40),(R Z5656 u106 106),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2713 49),Z6316,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3756,(R (R Z6971 u70 70) u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4132,(R Z7122 u94 94),(R u1 Z37 1)⟩,⟨Z1141,(R Z5103 u26 26),Z1141,Z1141⟩,⟨Z2104,Z5883,Z2104,Z2104⟩,⟨(R u127 Z3061 127),Z6610,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4454 u112 112),(R Z7252 u82 82),(R Z268 u22 22)⟩,⟨Z1382,(R (R Z5251 u84 84) u106 106),Z1382,Z1382⟩,⟨Z2295,(R Z6063 u70 70),Z2295,Z2295⟩,⟨(R u127 Z3252 127),Z6742,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z588,(R Z4773 u84 84),Z7422,Z588⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5534 u26 26),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2528 113),(R Z6202 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3543,Z6876,Z3543,Z3543⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4930 u76 76) u84 84) u106 106),(R (R Z7724 u94 94) u116 116),(R u15 Z762 15)⟩,⟨Z1887,Z5709,Z1887,Z1887⟩,⟨Z2781,(R Z6452 u94 94),Z2781,Z2781⟩,⟨Z3813,(R (R Z6991 u70 70) u94 94),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4180,Z7150,(R u1 Z104 1)⟩,⟨(R u88 Z1218 88),Z5138,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2140,Z5966,Z2140,Z2140⟩,⟨Z3124,(R Z6663 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u40 Z366 40),(R Z4562 u106 106),(R Z7285 u82 82),(R u40 Z366 40)⟩,⟨(R u124 Z1433 124),(R Z5286 u84 84),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2348,(R Z6088 u70 70),Z2348,Z2348⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z6763 u82 82),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4823 u26 26),Z7604,(R u79 Z660 79)⟩,⟨Z1787,(R (R Z5566 u26 26) u106 106),Z1787,Z1787⟩,⟨(R u49 Z2544 49),(R Z6230 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3616,(R (R Z6898 u70 70) u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4976 u26 26) u76 76),Z7755,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1931 38),(R Z5749 u112 112),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2841 127),(R Z6500 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3876,(R Z7022 u70 70),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z159,(R Z4236 u84 84),Z7172,Z159⟩,⟨Z1267,(R Z5175 u106 106),Z1267,Z1267⟩,⟨Z2156,Z6000,Z2156,Z2156⟩,⟨Z3190,(R Z6691 u116 116),Z3190,Z3190⟩⟩,⟨⟨(R u65 Z449 65),(R Z4678 u112 112),Z7333,(R u65 Z449 65)⟩,⟨Z1499,(R Z5419 u26 26),Z1499,Z1499⟩,⟨Z2364,Z6131,Z2364,Z2364⟩,⟨Z3372,Z6819,Z3372,Z3372⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4865,Z7651,(R (R Z718 u70 70) u94 94)⟩,⟨(R u40 Z1819 40),(R Z5601 u106 106),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2632 113),Z6272,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3697,(R Z6919 u70 70),Z3697,Z3697⟩⟩,⟨⟨(R Z965 u84 84),(R Z5009 u76 76),Z7808,(R Z965 u84 84)⟩,⟨Z2015,(R Z5785 u112 112),Z2015,Z2015⟩,⟨(R u49 Z2932 49),Z6550,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z4002,(R Z7043 u82 82),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4084 u76 76),Z7106,(R u65 Z23 65)⟩,⟨(R Z1046 u22 22),(R (R Z5059 u26 26) u84 84),(R Z7852 u116 116),(R Z1046 u22 22)⟩,⟨(R u40 (R u38 Z2042 38) 40),(R (R Z5847 u106 106) u112 112),(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨(R u124 Z3002 124),Z6584,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4408 u26 26) u112 112),(R Z7236 u82 82),(R u1 Z201 1)⟩,⟨Z1350,(R (R Z5232 u26 26) u84 84),Z1350,Z1350⟩,⟨Z2246,(R (R Z6034 u70 70) u82 82),Z2246,Z2246⟩,⟨(R Z3228 u94 94),(R Z6725 u70 70),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4754 u26 26),(R Z7367 u116 116),(R u79 Z550 79)⟩,⟨(R Z1627 u24 24),(R Z5511 u26 26),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u40 Z2465 40),(R Z6182 u82 82),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3493,Z6851,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z748 79),(R Z4909 u76 76),(R Z7695 u94 94),(R u79 Z748 79)⟩,⟨Z1853,(R Z5665 u106 106),Z1853,Z1853⟩,⟨(R u113 Z2727 113),Z6410,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3762,(R Z6977 u70 70),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4140,(R Z7126 u94 94),(R u1 Z41 1)⟩,⟨(R u88 Z1156 88),(R Z5109 u26 26),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2109,Z5915,Z2109,Z2109⟩,⟨(R u124 Z3101 124),(R Z6618 u116 116),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u15 Z320 15),Z4466,(R Z7256 u82 82),(R u15 Z320 15)⟩,⟨Z1392,(R Z5258 u84 84),Z1392,Z1392⟩,⟨Z2321,(R Z6068 u70 70),Z2321,Z2321⟩,⟨(R u127 Z3257 127),Z6746,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z618,(R (R Z4780 u84 84) u112 112),(R Z7450 u116 116),Z618⟩,⟨Z1712,(R Z5539 u26 26),Z1712,Z1712⟩,⟨(R u113 Z2532 113),(R Z6211 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3560,Z6880,Z3560,Z3560⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4934 u76 76) u84 84),(R Z7728 u94 94),(R u15 Z766 15)⟩,⟨Z1917,Z5716,Z1917,Z1917⟩,⟨(R u86 Z2792 86),Z6458,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3842,(R (R Z6998 u70 70) u116 116),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4198 u26 26) u84 84),(R Z7160 u116 116),(R u65 Z118 65)⟩,⟨(R u88 Z1228 88),Z5147,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2144,Z5980,Z2144,Z2144⟩,⟨(R u63 Z3140 63),Z6672,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z406,Z4586,(R Z7289 u82 82),Z406⟩,⟨Z1453,(R (R Z5293 u84 84) u106 106),Z1453,Z1453⟩,⟨Z2352,(R Z6094 u70 70),Z2352,Z2352⟩,⟨(R u127 (R u124 Z3297 124) 127),Z6769,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨Z685,(R Z4845 u112 112),Z7632,Z685⟩,⟨Z1797,(R (R Z5573 u26 26) u112 112),Z1797,Z1797⟩,⟨(R u49 Z2548 49),Z6244,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3632,(R (R Z6905 u70 70) u82 82),Z3632,Z3632⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4984 u76 76) u106 106),(R Z7760 u116 116),(R Z887 u22 22)⟩,⟨(R u40 (R u38 Z1935 38) 40),(R Z5764 u112 112),(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u127 Z2850 127),(R Z6518 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3881,(R Z7027 u70 70),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z164,(R Z4244 u84 84),(R Z7178 u82 82),Z164⟩,⟨Z1283,Z5184,Z1283,Z1283⟩,⟨Z2212,Z6010,Z2212,Z2212⟩,⟨Z3197,Z6700,Z3197,Z3197⟩⟩,⟨⟨Z472,(R Z4696 u112 112),Z7341,Z472⟩,⟨Z1516,Z5431,Z1516,Z1516⟩,⟨(R u38 Z2368 38),Z6139,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3417,Z6825,Z3417,Z3417⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4878,Z7665,(R (R Z722 u70 70) u94 94)⟩,⟨(R u40 Z1824 40),(R Z5610 u106 106),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2636 113),Z6280,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3706,(R Z6924 u70 70),Z3706,Z3706⟩⟩,⟨⟨Z972,(R (R Z5017 u76 76) u112 112),(R Z7815 u116 116),Z972⟩,⟨(R Z2024 u104 104),(R (R Z5819 u106 106) u112 112),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2947 113),Z6556,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z4018,(R (R Z7050 u82 82) u116 116),Z4018,Z4018⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4038,Z7058,(R u1 Z4 1)⟩,⟨Z980,(R (R Z5037 u76 76) u106 106),Z7838,Z980⟩,⟨(R u40 (R u38 Z2031 38) 40),(R Z5828 u112 112),(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R u113 Z2958 113),Z6564,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z180,Z4332,(R Z7186 u82 82),Z180⟩,⟨Z1318,(R (R Z5208 u26 26) u84 84),Z1318,Z1318⟩,⟨Z2224,(R Z6018 u116 116),Z2224,Z2224⟩,⟨Z3208,(R Z6707 u116 116),Z3208,Z3208⟩⟩,⟨⟨Z502,(R Z4718 u112 112),(R Z7349 u94 94),Z502⟩,⟨Z1553,Z5461,Z1553,Z1553⟩,⟨(R (R Z2398 u102 102) u112 112),Z6155,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3437,(R Z6835 u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4885 u106 106) u112 112),Z7680,(R u15 Z731 15)⟩,⟨(R u40 Z1830 40),(R Z5628 u112 112),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R Z2669 u60 60),Z6290,(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3726,(R Z6931 u70 70),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4106 u76 76) u112 112),Z7114,(R u65 Z28 65)⟩,⟨(R u86 Z1057 86),(R (R Z5069 u84 84) u112 112),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u40 Z2047 40),(R Z5857 u112 112),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z3018,Z6594,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z237 65),(R Z4420 u26 26),(R (R Z7244 u82 82) u94 94),(R u65 Z237 65)⟩,⟨Z1366,(R Z5239 u84 84),Z1366,Z1366⟩,⟨Z2255,(R Z6042 u70 70),Z2255,Z2255⟩,⟨(R u63 Z3239 63),(R Z6730 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4763,(R Z7389 u116 116),(R Z562 u76 76)⟩,⟨(R u88 Z1649 88),(R Z5524 u26 26),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2514 49),(R (R Z6192 u82 82) u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3517,Z6861,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z753 79),(R Z4918 u76 76),(R Z7707 u94 94),(R u79 Z753 79)⟩,⟨(R Z1868 u116 116),(R (R Z5689 u106 106) u112 112),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2739 113),Z6428,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3771,(R (R Z6982 u70 70) u94 94),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4164 u106 106),(R Z7134 u116 116),(R u65 Z63 65)⟩,⟨Z1167,(R Z5120 u106 106),Z1167,Z1167⟩,⟨(R Z2131 u106 106),(R Z5955 u70 70),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 Z3116 124),Z6627,(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R u79 Z340 79),Z4524,(R Z7270 u82 82),(R u79 Z340 79)⟩,⟨Z1402,(R Z5265 u84 84),Z1402,Z1402⟩,⟨Z2338,(R Z6079 u70 70),Z2338,Z2338⟩,⟨(R u127 Z3263 127),(R (R Z6753 u82 82) u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4814 u26 26),(R Z7575 u116 116),(R u79 Z646 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5547 u26 26) u112 112),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2537 113),(R Z6219 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3589,(R Z6885 u70 70),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4967 u26 26) u76 76),Z7736,(R u79 Z792 79)⟩,⟨Z1923,(R (R Z5734 u106 106) u112 112),Z1923,Z1923⟩,⟨(R u63 Z2815 63),Z6480,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3854,(R Z7007 u70 70),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4208 u84 84),Z7165,(R u65 Z130 65)⟩,⟨(R Z1256 u26 26),Z5156,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2149,Z5990,Z2149,Z2149⟩,⟨(R u127 Z3162 127),(R Z6679 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4652 u106 106),(R Z7296 u94 94),(R u1 Z426 1)⟩,⟨Z1490,(R Z5300 u84 84),Z1490,Z1490⟩,⟨(R u38 Z2357 38),(R Z6100 u70 70),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3325,Z6777,Z3325,Z3325⟩⟩,⟨⟨Z693,(R Z4855 u112 112),Z7643,Z693⟩,⟨Z1809,(R Z5585 u26 26),Z1809,Z1809⟩,⟨(R u113 Z2573 113),Z6254,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3642,(R (R Z6911 u70 70) u82 82),Z3642,Z3642⟩⟩,⟨⟨Z934,(R Z4996 u76 76),Z7765,Z934⟩,⟨(R u40 (R u38 Z1940 38) 40),(R Z5771 u106 106),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R Z2881 u24 24),Z6536,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3980,(R Z7032 u70 70),Z3980,Z3980⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4056 u76 76) u84 84),Z7064,(R u1 Z9 1)⟩,⟨Z990,(R Z5042 u76 76),Z7844,Z990⟩,⟨(R u40 Z2035 40),(R Z5838 u106 106),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R (R Z2988 u26 26) u60 60),Z6570,(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4360,(R Z7215 u82 82),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5223 u26 26) u84 84),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2237,Z6024,Z2237,Z2237⟩,⟨Z3215,(R (R Z6714 u70 70) u82 82),Z3215,Z3215⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4737 u26 26) u76 76),Z7354,(R (R Z509 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5490 u106 106) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6163,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3458,Z6840,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z741 15),(R Z4890 u112 112),(R Z7685 u116 116),(R u15 Z741 15)⟩,⟨Z1834,(R Z5643 u112 112),Z1834,Z1834⟩,⟨(R Z2673 u60 60),Z6311,(R Z2673 u60 60),(R Z2673 u60 60)⟩,⟨Z3735,(R Z6959 u70 70),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4120 u76 76),(R Z7118 u94 94),(R u65 Z34 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5090,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u40 Z2055 40),Z5867,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6599,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u38 Z251 38),(R Z4444 u106 106),(R Z7248 u82 82),(R u38 Z251 38)⟩,⟨Z1375,(R Z5246 u84 84),Z1375,Z1375⟩,⟨Z2264,(R Z6056 u70 70),Z2264,Z2264⟩,⟨(R u127 Z3249 127),(R Z6737 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z581,(R (R Z4770 u26 26) u84 84),(R Z7395 u116 116),Z581⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5529 u26 26),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2525 113),(R Z6198 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3539,Z6873,Z3539,Z3539⟩⟩,⟨⟨Z758,(R (R Z4926 u76 76) u84 84),(R (R Z7720 u94 94) u116 116),Z758⟩,⟨(R u38 Z1874 38),(R Z5702 u112 112),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2753,Z6444,Z2753,Z2753⟩,⟨Z3799,(R (R Z6988 u70 70) u94 94),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z88,(R Z4174 u112 112),Z7143,Z88⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5131 u106 106),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2137,Z5960,Z2137,Z2137⟩,⟨(R u124 (R Z3121 u116 116) 124),Z6659,(R u124 (R Z3121 u116 116) 124),(R u124 (R Z3121 u116 116) 124)⟩⟩,⟨⟨(R u79 Z346 79),Z4544,(R Z7282 u82 82),(R u79 Z346 79)⟩,⟨Z1421,(R (R Z5273 u84 84) u112 112),Z1421,Z1421⟩,⟨Z2344,(R Z6084 u70 70),Z2344,Z2344⟩,⟨(R u63 Z3272 63),(R Z6760 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4819 u26 26) u106 106),Z7592,(R u79 Z657 79)⟩,⟨Z1765,(R Z5561 u26 26),Z1765,Z1765⟩,⟨Z2541,(R Z6226 u82 82),Z2541,Z2541⟩,⟨Z3613,(R Z6892 u70 70),Z3613,Z3613⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4972 u26 26) u76 76) u106 106),(R Z7745 u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 (R u38 Z1928 38) 40),Z5740,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u127 Z2834 127),(R Z6495 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3873,(R (R Z7013 u70 70) u116 116),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z149,(R (R Z4228 u84 84) u106 106),Z7169,Z149⟩,⟨Z1262,(R Z5172 u106 106),Z1262,Z1262⟩,⟨Z2153,Z5995,Z2153,Z2153⟩,⟨(R u127 Z3166 127),Z6686,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4660 u106 106) u112 112),Z7324,(R u65 Z441 65)⟩,⟨(R Z1495 u94 94),(R (R Z5307 u84 84) u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2361,Z6108,Z2361,Z2361⟩,⟨Z3357,Z6814,Z3357,Z3357⟩⟩,⟨⟨Z697,(R Z4861 u106 106),Z7648,Z697⟩,⟨Z1815,(R Z5594 u112 112),Z1815,Z1815⟩,⟨(R u49 Z2597 49),Z6260,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3651,(R (R Z6915 u70 70) u82 82),Z3651,Z3651⟩⟩,⟨⟨Z961,(R (R Z5005 u76 76) u106 106),(R Z7788 u116 116),Z961⟩,⟨(R u38 Z1944 38),(R Z5779 u112 112),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2912,Z6546,Z2912,Z2912⟩,⟨Z3992,(R Z7037 u82 82),Z3992,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4072 u76 76),Z7081,(R u65 Z20 65)⟩,⟨Z1043,(R (R Z5047 u76 76) u112 112),Z7848,Z1043⟩,⟨(R u40 Z2039 40),(R (R Z5843 u106 106) u112 112),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u124 Z2992 124),Z6580,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4400 u26 26),(R Z7233 u82 82),(R u1 Z195 1)⟩,⟨Z1343,(R (R (R Z5228 u26 26) u84 84) u106 106),Z1343,Z1343⟩,⟨Z2242,(R Z6030 u70 70),Z2242,Z2242⟩,⟨(R Z3225 u94 94),(R Z6721 u70 70),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4747 u76 76) u112 112),(R Z7359 u116 116),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5505 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6170 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3488,(R Z6845 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z745 79),(R Z4900 u112 112),(R Z7692 u94 94),(R u79 Z745 79)⟩,⟨Z1838,(R Z5659 u112 112),Z1838,Z1838⟩,⟨(R u49 Z2718 49),Z6330,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3758,(R Z6972 u70 70),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4134 u26 26),(R Z7123 u94 94),(R u1 Z38 1)⟩,⟨Z1142,(R Z5104 u26 26),Z1142,Z1142⟩,⟨Z2105,Z5895,Z2105,Z2105⟩,⟨(R u127 Z3062 127),Z6611,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4456 u112 112),(R Z7253 u82 82),(R u15 Z305 15)⟩,⟨Z1388,(R (R Z5254 u84 84) u112 112),Z1388,Z1388⟩,⟨Z2300,(R Z6064 u70 70),Z2300,Z2300⟩,⟨(R u127 Z3253 127),Z6743,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z589,(R Z4774 u84 84),(R Z7431 u116 116),Z589⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5535 u26 26) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2529 113),(R Z6203 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3553,Z6877,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4931 u76 76) u84 84),(R Z7725 u94 94),(R u15 Z763 15)⟩,⟨Z1897,(R Z5710 u106 106),Z1897,Z1897⟩,⟨(R u86 Z2783 86),Z6454,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3823,(R Z6993 u70 70),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4186,Z7151,(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5141 u106 106),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2141,Z5968,Z2141,Z2141⟩,⟨(R u63 Z3127 63),Z6667,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4574 u112 112),(R Z7286 u82 82),(R u88 Z385 88)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5288 u84 84) u112 112),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2349,(R (R Z6090 u70 70) u116 116),Z2349,Z2349⟩,⟨(R u127 Z3292 127),Z6764,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z669,(R Z4825 u26 26),Z7622,Z669⟩,⟨Z1788,(R (R (R Z5568 u26 26) u106 106) u112 112),Z1788,Z1788⟩,⟨(R u49 Z2545 49),(R Z6231 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3618,(R Z6899 u70 70),Z3618,Z3618⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4978 u26 26) u76 76),(R Z7756 u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1932 38),Z5751,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2846 127),(R Z6504 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3878,(R (R Z7024 u70 70) u116 116),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4238 u84 84) u112 112),(R Z7173 u82 82),Z160⟩,⟨Z1268,(R Z5177 u106 106),Z1268,Z1268⟩,⟨Z2189,Z6006,Z2189,Z2189⟩,⟨Z3192,Z6695,Z3192,Z3192⟩⟩,⟨⟨(R u65 Z450 65),(R Z4680 u112 112),Z7334,(R u65 Z450 65)⟩,⟨Z1503,(R Z5420 u26 26),Z1503,Z1503⟩,⟨(R u38 Z2365 38),Z6132,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3375,Z6820,Z3375,Z3375⟩⟩,⟨⟨(R Z719 u70 70),Z4867,Z7655,(R Z719 u70 70)⟩,⟨Z1821,(R Z5604 u112 112),Z1821,Z1821⟩,⟨(R u113 Z2633 113),Z6274,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3699,(R Z6920 u70 70),Z3699,Z3699⟩⟩,⟨⟨(R Z966 u84 84),(R Z5011 u76 76),(R Z7809 u116 116),(R Z966 u84 84)⟩,⟨Z2016,Z5787,Z2016,Z2016⟩,⟨(R u113 Z2940 113),Z6551,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z4006,(R Z7047 u82 82),Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4092 u76 76),Z7108,(R u65 Z24 65)⟩,⟨(R Z1048 u22 22),(R Z5061 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u40 (R u38 Z2043 38) 40),(R (R Z5849 u106 106) u112 112),(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨(R u124 Z3004 124),Z6587,(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4410 u26 26),(R Z7237 u82 82),(R u1 Z213 1)⟩,⟨Z1356,(R (R Z5234 u26 26) u84 84),Z1356,Z1356⟩,⟨Z2247,(R (R Z6035 u70 70) u82 82),Z2247,Z2247⟩,⟨(R Z3229 u94 94),(R Z6726 u70 70),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z551 79),Z4756,Z7371,(R u79 Z551 79)⟩,⟨(R Z1628 u24 24),(R (R Z5514 u26 26) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2477,(R Z6184 u82 82),Z2477,Z2477⟩,⟨Z3495,(R Z6853 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z749 79),(R Z4910 u76 76),(R Z7696 u94 94),(R u79 Z749 79)⟩,⟨Z1859,Z5669,Z1859,Z1859⟩,⟨(R u113 Z2731 113),Z6411,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3763,(R Z6978 u70 70),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4146,(R Z7127 u94 94),(R u1 Z42 1)⟩,⟨(R u88 Z1158 88),(R (R Z5111 u26 26) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2121,Z5918,Z2121,Z2121⟩,⟨(R u124 Z3107 124),(R Z6619 u116 116),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u79 Z328 79),Z4470,(R (R Z7262 u82 82) u116 116),(R u79 Z328 79)⟩,⟨Z1393,(R Z5260 u84 84),Z1393,Z1393⟩,⟨Z2326,(R Z6070 u70 70),Z2326,Z2326⟩,⟨(R u127 Z3258 127),Z6747,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4781 u84 84),Z7452,(R u15 Z621 15)⟩,⟨(R u38 Z1723 38),(R Z5541 u26 26),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2533 113),(R Z6212 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3572,(R Z6881 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4936 u76 76) u84 84),(R Z7729 u94 94),(R u15 Z767 15)⟩,⟨(R Z1918 u102 102),(R Z5728 u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u86 Z2794 86),Z6460,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3843,(R Z6999 u70 70),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4200 u26 26) u84 84),Z7161,(R u65 Z126 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5149,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2145,Z5982,Z2145,Z2145⟩,⟨(R u127 Z3151 127),Z6674,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4634 u112 112),(R (R Z7290 u82 82) u116 116),(R u1 Z414 1)⟩,⟨Z1464,(R (R (R Z5294 u84 84) u106 106) u112 112),Z1464,Z1464⟩,⟨(R u38 Z2353 38),(R Z6095 u70 70),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3317,Z6770,Z3317,Z3317⟩⟩,⟨⟨Z688,Z4848,(R Z7633 u94 94),Z688⟩,⟨Z1798,(R Z5574 u26 26),Z1798,Z1798⟩,⟨(R u49 Z2549 49),Z6246,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3633,(R (R (R Z6906 u70 70) u82 82) u94 94),Z3633,Z3633⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z4987 u76 76) u112 112),Z7761,(R Z888 u26 26)⟩,⟨(R u40 (R u38 Z1936 38) 40),Z5765,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u127 Z2852 127),(R Z6520 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3884,(R (R Z7028 u70 70) u116 116),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z165,(R Z4250 u84 84),(R Z7180 u82 82),Z165⟩,⟨Z1285,Z5186,Z1285,Z1285⟩,⟨Z2214,Z6011,Z2214,Z2214⟩,⟨Z3198,(R Z6702 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R Z480 u26 26),Z4700,Z7342,(R Z480 u26 26)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5443,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2384,Z6140,Z2384,Z2384⟩,⟨Z3418,(R Z6826 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z4879 u112 112),Z7674,(R (R Z723 u70 70) u94 94)⟩,⟨(R u40 Z1825 40),Z5611,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2645 u116 116),(R Z6282 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3716,(R Z6927 u70 70),Z3716,Z3716⟩⟩,⟨⟨Z973,(R Z5018 u76 76),(R Z7816 u116 116),Z973⟩,⟨(R Z2025 u104 104),(R Z5820 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2952 113),(R Z6558 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z4028,(R Z7051 u82 82),Z4028,Z4028⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4040,Z7060,(R u1 Z5 1)⟩,⟨Z984,(R (R (R Z5038 u76 76) u106 106) u112 112),Z7839,Z984⟩,⟨(R u40 (R u38 Z2032 38) 40),(R Z5832 u112 112),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨Z2961,Z6566,Z2961,Z2961⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4354 u112 112),(R Z7187 u82 82),(R (R Z188 u76 76) u84 84)⟩,⟨Z1324,(R Z5210 u84 84),Z1324,Z1324⟩,⟨Z2229,(R Z6019 u116 116),Z2229,Z2229⟩,⟨Z3209,Z6711,Z3209,Z3209⟩⟩,⟨⟨(R Z506 u76 76),Z4726,(R (R Z7350 u94 94) u116 116),(R Z506 u76 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5463,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6156,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3451,(R (R Z6836 u94 94) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z734 15),(R Z4886 u106 106),(R Z7682 u116 116),(R u15 Z734 15)⟩,⟨(R u40 Z1831 40),(R (R Z5634 u106 106) u112 112),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2670,Z6292,Z2670,Z2670⟩,⟨Z3730,(R Z6934 u70 70),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4108 u76 76) u112 112),(R Z7115 u116 116),(R u65 Z29 65)⟩,⟨(R u86 Z1058 86),(R Z5070 u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u40 Z2048 40),(R Z5859 u112 112),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u63 Z3037 63),Z6595,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4424,(R (R (R Z7245 u82 82) u94 94) u116 116),(R u65 Z238 65)⟩,⟨Z1369,(R (R Z5240 u84 84) u106 106),Z1369,Z1369⟩,⟨Z2257,(R Z6050 u70 70),Z2257,Z2257⟩,⟨(R u63 Z3241 63),(R Z6731 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z567,(R Z4764 u112 112),Z7390,Z567⟩,⟨(R u88 Z1650 88),(R (R Z5525 u26 26) u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2515 49),(R Z6194 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3521,Z6869,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z754 79),(R Z4920 u76 76),(R Z7708 u94 94),(R u79 Z754 79)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5690 u106 106),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u113 Z2743 113),Z6430,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3774,(R (R Z6983 u70 70) u94 94),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4168,Z7135,(R u65 Z65 65)⟩,⟨Z1168,(R Z5123 u112 112),Z1168,Z1168⟩,⟨(R Z2133 u106 106),(R Z5956 u70 70),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 (R Z3118 u116 116) 124),Z6628,(R u124 (R Z3118 u116 116) 124),(R u124 (R Z3118 u116 116) 124)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4538 u112 112),(R Z7278 u82 82),(R u79 Z341 79)⟩,⟨Z1411,(R Z5267 u84 84),Z1411,Z1411⟩,⟨Z2340,(R Z6080 u70 70),Z2340,Z2340⟩,⟨Z3264,(R Z6754 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z647 79),(R Z4815 u26 26),Z7577,(R u79 Z647 79)⟩,⟨(R Z1761 u102 102),(R Z5548 u26 26),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2538 113),(R Z6220 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3591,(R Z6889 u70 70),Z3591,Z3591⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z4968 u26 26) u76 76),(R Z7738 u116 116),(R (R Z810 u76 76) u112 112)⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z5735 u106 106),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u63 Z2820 63),(R Z6482 u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3861,(R Z7008 u70 70),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z139,(R Z4210 u84 84),Z7166,Z139⟩,⟨(R Z1257 u26 26),Z5166,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2150,Z5991,Z2150,Z2150⟩,⟨(R u127 Z3163 127),Z6682,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4654 u106 106),Z7297,(R u65 Z434 65)⟩,⟨Z1492,(R Z5302 u84 84),Z1492,Z1492⟩,⟨Z2358,(R Z6102 u82 82),Z2358,Z2358⟩,⟨Z3326,Z6778,Z3326,Z3326⟩⟩,⟨⟨Z694,Z4856,Z7644,Z694⟩,⟨Z1812,Z5587,Z1812,Z1812⟩,⟨(R u113 Z2575 113),Z6255,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3644,(R (R Z6912 u70 70) u82 82),Z3644,Z3644⟩⟩,⟨⟨Z935,(R (R Z4998 u76 76) u112 112),(R Z7766 u116 116),Z935⟩,⟨(R u38 Z1941 38),(R Z5773 u106 106),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u88 Z2889 88),Z6538,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨(R Z3982 u84 84),(R (R Z7034 u70 70) u116 116),(R Z3982 u84 84),(R Z3982 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4064 u76 76),(R Z7065 u116 116),(R u1 Z12 1)⟩,⟨Z1023,(R (R Z5043 u76 76) u112 112),Z7845,Z1023⟩,⟨(R u40 Z2036 40),(R (R Z5839 u106 106) u112 112),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R (R Z2989 u26 26) u60 60),Z6571,(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4370 u26 26),(R Z7226 u82 82),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5224 u26 26) u84 84),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2238,Z6026,Z2238,Z2238⟩,⟨Z3217,(R Z6715 u70 70),Z3217,Z3217⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4741 u76 76),Z7356,(R (R Z511 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5495 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6164,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3460,Z6842,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z742 79),(R Z4894 u112 112),(R Z7686 u116 116),(R u79 Z742 79)⟩,⟨(R u40 Z1835 40),(R Z5649 u112 112),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2700,Z6312,Z2700,Z2700⟩,⟨Z3739,(R (R Z6968 u70 70) u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z35,(R Z4122 u84 84),(R Z7119 u94 94),Z35⟩,⟨(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u94 94),(R Z5095 u106 106),(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u94 94),(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u94 94)⟩,⟨Z2083,(R Z5870 u112 112),Z2083,Z2083⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6600,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u38 Z256 38),Z4448,(R Z7249 u82 82),(R u38 Z256 38)⟩,⟨Z1376,(R Z5247 u84 84),Z1376,Z1376⟩,⟨(R u124 Z2276 124),(R (R Z6058 u70 70) u94 94),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u127 Z3250 127),Z6738,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z586,(R Z4771 u84 84),(R Z7396 u116 116),Z586⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5531 u26 26),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2526 113),(R Z6199 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3540,Z6874,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4927 u76 76) u84 84),(R Z7721 u94 94),(R u15 Z759 15)⟩,⟨(R u38 Z1879 38),(R Z5704 u112 112),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u38 Z2767 38),Z6448,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3800,(R (R (R Z6989 u70 70) u94 94) u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4176 u112 112),Z7144,(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5134 u112 112),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2138,(R Z5962 u82 82),Z2138,Z2138⟩,⟨(R u124 (R Z3122 u116 116) 124),Z6660,(R u124 (R Z3122 u116 116) 124),(R u124 (R Z3122 u116 116) 124)⟩⟩,⟨⟨Z349,Z4550,(R Z7283 u82 82),Z349⟩,⟨(R u124 Z1424 124),(R Z5274 u84 84),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2345,(R Z6086 u70 70),Z2345,Z2345⟩,⟨(R u63 Z3273 63),(R (R Z6761 u82 82) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4820 u26 26),(R Z7594 u116 116),(R u79 Z658 79)⟩,⟨Z1770,(R (R Z5562 u26 26) u112 112),Z1770,Z1770⟩,⟨(R u49 Z2542 49),(R Z6227 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3614,(R Z6893 u70 70),Z3614,Z3614⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4973 u26 26) u76 76),Z7746,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1929 38),(R Z5743 u112 112),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2837 127),(R Z6496 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3874,(R Z7014 u70 70),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z150,(R Z4232 u84 84),(R Z7170 u116 116),Z150⟩,⟨Z1264,(R Z5173 u106 106),Z1264,Z1264⟩,⟨Z2154,Z5996,Z2154,Z2154⟩,⟨Z3175,Z6687,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z446 65),(R Z4664 u106 106),Z7331,(R u65 Z446 65)⟩,⟨(R Z1496 u94 94),(R (R Z5309 u84 84) u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u38 Z2362 38),Z6112,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3359,Z6817,Z3359,Z3359⟩⟩,⟨⟨Z704,Z4863,(R Z7649 u116 116),Z704⟩,⟨Z1817,Z5595,Z1817,Z1817⟩,⟨(R u49 Z2598 49),Z6264,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3661,(R (R Z6916 u70 70) u82 82),Z3661,Z3661⟩⟩,⟨⟨Z962,(R Z5006 u76 76),(R Z7794 u116 116),Z962⟩,⟨Z1977,Z5780,Z1977,Z1977⟩,⟨(R u49 Z2920 49),Z6547,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨(R Z3994 u26 26),(R Z7041 u82 82),(R Z3994 u26 26),(R Z3994 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4076 u76 76),Z7097,(R u65 Z21 65)⟩,⟨(R Z1044 u22 22),(R (R Z5051 u76 76) u112 112),(R Z7849 u116 116),(R Z1044 u22 22)⟩,⟨(R u40 Z2040 40),(R Z5844 u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u124 Z2995 124),Z6582,(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4404 u26 26),(R Z7234 u82 82),(R u1 Z199 1)⟩,⟨Z1344,(R (R Z5230 u26 26) u84 84),Z1344,Z1344⟩,⟨Z2243,(R Z6031 u70 70),Z2243,Z2243⟩,⟨(R Z3226 u94 94),(R Z6722 u70 70),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4748 u76 76),Z7360,(R u15 Z524 15)⟩,⟨Z1606,(R Z5509 u26 26),Z1606,Z1606⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6172 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3489,Z6846,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z746 79),Z4902,(R Z7693 u94 94),(R u79 Z746 79)⟩,⟨Z1846,Z5660,Z1846,Z1846⟩,⟨(R u49 Z2719 49),(R Z6338 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3759,(R Z6973 u70 70),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4136 u26 26),(R Z7124 u94 94),(R u1 Z39 1)⟩,⟨Z1145,(R Z5105 u26 26),Z1145,Z1145⟩,⟨Z2107,Z5903,Z2107,Z2107⟩,⟨(R u127 Z3063 127),Z6612,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4458,(R (R Z7254 u82 82) u116 116),(R u15 Z308 15)⟩,⟨Z1389,(R Z5255 u84 84),Z1389,Z1389⟩,⟨Z2318,(R Z6066 u70 70),Z2318,Z2318⟩,⟨(R u127 Z3254 127),Z6744,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z590,(R Z4776 u84 84),(R (R Z7441 u94 94) u116 116),Z590⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5536 u26 26),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2530 113),(R Z6204 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3557,(R Z6878 u116 116),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4932 u76 76) u84 84),(R Z7726 u94 94),(R u15 Z764 15)⟩,⟨Z1911,(R Z5713 u112 112),Z1911,Z1911⟩,⟨(R u86 Z2788 86),Z6455,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3830,(R Z6996 u70 70),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4188,Z7158,(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5144 u112 112),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2142,Z5970,Z2142,Z2142⟩,⟨(R u63 Z3128 63),Z6668,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4576 u112 112),(R (R Z7287 u82 82) u116 116),(R u88 Z396 88)⟩,⟨Z1447,(R Z5289 u84 84),Z1447,Z1447⟩,⟨(R u38 Z2350 38),(R (R Z6091 u70 70) u116 116),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3294 127),Z6767,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z671,Z4827,Z7623,Z671⟩,⟨Z1789,(R (R Z5569 u26 26) u106 106),Z1789,Z1789⟩,⟨(R u49 Z2546 49),(R Z6232 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3619,(R Z6900 u70 70),Z3619,Z3619⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z4979 u76 76),Z7758,(R (R Z885 u22 22) u26 26)⟩,⟨(R u38 Z1933 38),(R Z5761 u106 106),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2847 127),(R Z6514 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3879,(R Z7025 u70 70),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4240 u84 84) u112 112),(R Z7176 u82 82),Z161⟩,⟨Z1273,(R Z5179 u112 112),Z1273,Z1273⟩,⟨Z2191,Z6007,Z2191,Z2191⟩,⟨Z3195,Z6696,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z452 65),Z4684,Z7338,(R u65 Z452 65)⟩,⟨Z1504,(R (R Z5424 u26 26) u106 106),Z1504,Z1504⟩,⟨(R u38 Z2366 38),Z6135,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3378,Z6821,Z3378,Z3378⟩⟩,⟨⟨(R Z720 u94 94),(R Z4876 u106 106),(R Z7657 u116 116),(R Z720 u94 94)⟩,⟨Z1822,Z5605,Z1822,Z1822⟩,⟨(R u113 Z2634 113),Z6275,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3703,(R (R Z6921 u70 70) u94 94),Z3703,Z3703⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5014 u76 76) u106 106),Z7810,(R Z967 u84 84)⟩,⟨Z2019,(R Z5817 u106 106),Z2019,Z2019⟩,⟨(R u113 Z2943 113),Z6552,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z4008,(R Z7048 u82 82),Z4008,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4096 u76 76) u106 106),Z7109,(R u65 Z25 65)⟩,⟨(R u86 Z1051 86),(R Z5062 u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u40 (R u38 Z2044 38) 40),(R Z5851 u106 106),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u124 Z3006 124),Z6588,(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨Z218,(R Z4412 u26 26),(R (R Z7238 u82 82) u94 94),Z218⟩,⟨Z1357,(R Z5235 u84 84),Z1357,Z1357⟩,⟨Z2249,(R (R Z6036 u70 70) u82 82),Z2249,Z2249⟩,⟨(R u63 Z3235 63),(R Z6727 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4757,(R Z7385 u116 116),(R u79 Z555 79)⟩,⟨Z1629,(R Z5520 u26 26),Z1629,Z1629⟩,⟨(R u49 Z2509 49),(R Z6186 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3496,Z6857,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z750 79),(R Z4911 u76 76),(R Z7700 u94 94),(R u79 Z750 79)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5671,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2732 113),Z6412,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3764,(R (R Z6979 u70 70) u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4152,Z7131,(R u1 Z43 1)⟩,⟨(R u88 Z1159 88),(R Z5112 u26 26),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2122,(R Z5943 u116 116),Z2122,Z2122⟩,⟨(R u124 Z3109 124),(R Z6620 u116 116),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R u79 Z331 79),Z4482,(R Z7263 u82 82),(R u79 Z331 79)⟩,⟨Z1394,(R (R Z5261 u84 84) u106 106),Z1394,Z1394⟩,⟨Z2327,(R Z6071 u70 70),Z2327,Z2327⟩,⟨(R u127 Z3259 127),(R Z6748 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4783 u84 84),Z7477,(R u15 Z622 15)⟩,⟨Z1736,(R Z5543 u26 26),Z1736,Z1736⟩,⟨(R u113 Z2534 113),(R Z6214 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3575,(R Z6882 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z768 15),(R Z4954 u76 76),(R (R Z7730 u94 94) u116 116),(R u15 Z768 15)⟩,⟨(R Z1919 u102 102),Z5729,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u86 Z2797 86),Z6472,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3847,(R Z7000 u70 70),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4202 u84 84),Z7162,(R u65 Z127 65)⟩,⟨Z1235,(R Z5150 u106 106),Z1235,Z1235⟩,⟨Z2146,Z5984,Z2146,Z2146⟩,⟨(R u127 Z3152 127),Z6675,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4636 u112 112),(R (R Z7291 u82 82) u116 116),(R u1 Z415 1)⟩,⟨Z1465,(R (R Z5295 u84 84) u106 106),Z1465,Z1465⟩,⟨Z2354,(R Z6096 u70 70),Z2354,Z2354⟩,⟨Z3318,Z6774,Z3318,Z3318⟩⟩,⟨⟨Z689,Z4849,(R Z7639 u94 94),Z689⟩,⟨Z1799,(R (R Z5577 u26 26) u112 112),Z1799,Z1799⟩,⟨(R u49 Z2550 49),Z6248,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3637,(R (R Z6907 u70 70) u82 82),Z3637,Z3637⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z4990 u76 76),Z7762,(R (R Z889 u22 22) u26 26)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z5767,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨Z2855,(R (R Z6522 u94 94) u116 116),Z2855,Z2855⟩,⟨Z3885,(R Z7029 u70 70),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z166,(R Z4252 u84 84),(R Z7183 u82 82),Z166⟩,⟨Z1286,(R Z5187 u112 112),Z1286,Z1286⟩,⟨Z2217,Z6012,Z2217,Z2217⟩,⟨Z3199,(R Z6703 u116 116),Z3199,Z3199⟩⟩,⟨⟨(R Z483 u26 26),Z4706,(R Z7343 u94 94),(R Z483 u26 26)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5450 u112 112),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6147,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨Z3420,Z6827,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z726 15),Z4880,Z7677,(R u15 Z726 15)⟩,⟨Z1826,(R Z5613 u112 112),Z1826,Z1826⟩,⟨Z2657,(R Z6283 u116 116),Z2657,Z2657⟩,⟨Z3719,(R Z6928 u70 70),Z3719,Z3719⟩⟩,⟨⟨Z974,(R (R Z5032 u76 76) u112 112),Z7833,Z974⟩,⟨(R Z2027 u104 104),Z5823,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6559 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z4030,(R Z7052 u82 82),Z4030,Z4030⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4046,Z7062,(R u1 Z6 1)⟩,⟨Z985,(R (R Z5039 u76 76) u106 106),(R Z7840 u116 116),Z985⟩,⟨(R u40 (R u38 Z2033 38) 40),(R Z5834 u112 112),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨Z2965,Z6567,Z2965,Z2965⟩⟩,⟨⟨(R Z189 u76 76),(R Z4356 u112 112),(R Z7190 u82 82),(R Z189 u76 76)⟩,⟨Z1330,(R Z5211 u84 84),Z1330,Z1330⟩,⟨Z2230,Z6022,Z2230,Z2230⟩,⟨Z3211,Z6712,Z3211,Z3211⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4733 u76 76),(R Z7351 u94 94),(R (R Z507 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5469 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R Z6158 u116 116),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨Z3452,(R Z6837 u94 94),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z735 15),(R Z4888 u106 106),Z7683,(R u15 Z735 15)⟩,⟨Z1832,(R Z5639 u112 112),Z1832,Z1832⟩,⟨(R Z2671 u60 60),(R Z6307 u94 94),(R Z2671 u60 60),(R Z2671 u60 60)⟩,⟨Z3732,(R (R Z6935 u70 70) u94 94),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4110 u76 76),Z7116,(R u65 Z31 65)⟩,⟨(R u86 Z1059 86),(R Z5072 u84 84),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u40 Z2049 40),(R Z5863 u112 112),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6596,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4426,(R (R Z7246 u82 82) u94 94),(R u65 Z239 65)⟩,⟨Z1370,(R (R Z5243 u84 84) u112 112),Z1370,Z1370⟩,⟨Z2260,(R Z6052 u70 70),Z2260,Z2260⟩,⟨(R u63 Z3247 63),Z6732,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z579,Z4765,Z7391,Z579⟩,⟨(R Z1655 u94 94),(R Z5526 u26 26),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2518 49),(R Z6195 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3522,Z6870,Z3522,Z3522⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4923 u26 26) u76 76) u84 84),(R Z7710 u94 94),(R u79 Z755 79)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5692 u106 106),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u113 Z2744 113),(R Z6438 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3793,(R (R Z6986 u70 70) u94 94),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4170,Z7136,(R u65 Z70 65)⟩,⟨Z1181,Z5126,Z1181,Z1181⟩,⟨(R Z2134 u106 106),Z5958,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u124 (R Z3119 u116 116) 124),Z6654,(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4540 u112 112),(R Z7279 u82 82),(R u79 Z343 79)⟩,⟨(R (R Z1416 u26 26) u60 60),(R Z5269 u84 84),(R (R Z1416 u26 26) u60 60),(R (R Z1416 u26 26) u60 60)⟩,⟨Z2342,(R Z6082 u70 70),Z2342,Z2342⟩,⟨(R u63 Z3267 63),(R Z6756 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4816 u26 26),(R Z7578 u94 94),(R u79 Z648 79)⟩,⟨(R Z1762 u106 106),(R Z5550 u26 26),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2539 113),(R (R Z6222 u82 82) u116 116),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3601,(R (R Z6890 u70 70) u94 94),Z3601,Z3601⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4969 u26 26) u76 76),Z7743,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 (R u38 Z1926 38) 40),(R Z5737 u106 106),(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u63 Z2821 63),(R Z6483 u116 116),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3866,(R Z7011 u70 70),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z141,(R Z4216 u84 84),(R Z7167 u116 116),Z141⟩,⟨(R Z1259 u26 26),(R Z5168 u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2151,Z5992,Z2151,Z2151⟩,⟨(R u127 Z3164 127),Z6683,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4656 u106 106),Z7299,(R u65 Z437 65)⟩,⟨Z1493,(R (R Z5303 u84 84) u112 112),Z1493,Z1493⟩,⟨(R u38 Z2359 38),(R Z6103 u82 82),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3351,Z6781,Z3351,Z3351⟩⟩,⟨⟨Z695,Z4858,Z7646,Z695⟩,⟨Z1813,(R Z5591 u106 106),Z1813,Z1813⟩,⟨(R (R Z2593 u82 82) u116 116),Z6256,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3647,(R (R Z6913 u70 70) u82 82),Z3647,Z3647⟩⟩,⟨⟨Z940,(R Z5001 u76 76),(R Z7767 u116 116),Z940⟩,⟨(R u38 Z1942 38),Z5774,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u88 Z2900 88),Z6539,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨(R Z3984 u84 84),(R (R Z7035 u70 70) u116 116),(R Z3984 u84 84),(R Z3984 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4066 u26 26) u76 76),Z7066,(R u1 Z18 1)⟩,⟨Z1037,(R Z5044 u76 76),(R Z7846 u116 116),Z1037⟩,⟨(R u40 Z2037 40),(R Z5840 u106 106),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R Z2990 u26 26),Z6572,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4372 u26 26),(R (R Z7227 u82 82) u94 94),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5225 u26 26) u84 84),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2240,Z6027,Z2240,Z2240⟩,⟨Z3220,(R Z6719 u70 70),Z3220,Z3220⟩⟩,⟨⟨Z512,(R Z4743 u76 76),Z7357,Z512⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5499 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6167,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3463,Z6843,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z743 79),Z4897,(R Z7689 u94 94),(R u79 Z743 79)⟩,⟨(R u40 Z1836 40),Z5653,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2707 49),Z6314,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3741,(R Z6970 u70 70),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4124 u84 84),(R Z7120 u94 94),(R u1 Z36 1)⟩,⟨Z1129,(R Z5102 u26 26),Z1129,Z1129⟩,⟨Z2084,(R Z5879 u70 70),Z2084,Z2084⟩,⟨(R u127 Z3057 127),Z6608,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u38 Z262 38),Z4450,(R Z7251 u82 82),(R u38 Z262 38)⟩,⟨Z1381,(R Z5248 u84 84),Z1381,Z1381⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6062 u70 70),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3251 127),Z6740,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z587,(R Z4772 u84 84),(R Z7412 u94 94),Z587⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5532 u26 26),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2527 113),(R Z6200 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3542,(R Z6875 u116 116),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4929 u76 76) u84 84),(R Z7723 u94 94),(R u15 Z761 15)⟩,⟨(R u38 Z1880 38),Z5706,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R Z2775 u22 22),(R Z6450 u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3809,(R (R Z6990 u70 70) u94 94),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4178,Z7147,(R u1 Z92 1)⟩,⟨(R u88 Z1216 88),Z5135,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2139,(R Z5964 u82 82),Z2139,Z2139⟩,⟨(R u124 (R Z3123 u116 116) 124),(R Z6662 u116 116),(R u124 (R Z3123 u116 116) 124),(R u124 (R Z3123 u116 116) 124)⟩⟩,⟨⟨Z353,Z4560,(R (R Z7284 u82 82) u116 116),Z353⟩,⟨(R u124 Z1427 124),(R Z5276 u84 84),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2347,(R Z6087 u70 70),Z2347,Z2347⟩,⟨(R u63 Z3274 63),(R Z6762 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4822 u26 26) u112 112),Z7596,(R u79 Z659 79)⟩,⟨Z1786,(R Z5563 u26 26),Z1786,Z1786⟩,⟨(R u49 Z2543 49),(R Z6228 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3615,(R Z6897 u70 70),Z3615,Z3615⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4975 u26 26) u76 76) u112 112),Z7754,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1930 38),(R Z5747 u112 112),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2840 127),(R Z6498 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3875,(R Z7015 u70 70),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z158,(R Z4234 u84 84),(R Z7171 u116 116),Z158⟩,⟨Z1265,(R (R Z5174 u106 106) u112 112),Z1265,Z1265⟩,⟨Z2155,Z5998,Z2155,Z2155⟩,⟨Z3177,Z6688,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z447 65),(R Z4672 u106 106),(R Z7332 u94 94),(R u65 Z447 65)⟩,⟨(R Z1497 u94 94),(R Z5311 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u38 Z2363 38),Z6130,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3370,(R Z6818 u94 94),Z3370,Z3370⟩⟩,⟨⟨Z710,(R Z4864 u112 112),Z7650,Z710⟩,⟨Z1818,Z5598,Z1818,Z1818⟩,⟨(R u49 Z2610 49),Z6270,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3694,(R Z6917 u70 70),Z3694,Z3694⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5008 u76 76) u112 112),(R Z7795 u116 116),(R Z964 u84 84)⟩,⟨(R u40 Z1978 40),(R Z5783 u112 112),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u49 Z2921 49),Z6548,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z4000,(R (R Z7042 u82 82) u94 94),Z4000,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4078 u76 76),Z7101,(R u65 Z22 65)⟩,⟨(R Z1045 u22 22),(R (R Z5053 u76 76) u112 112),(R Z7850 u116 116),(R Z1045 u22 22)⟩,⟨(R u40 (R u38 Z2041 38) 40),(R Z5846 u106 106),(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨Z2998,Z6583,Z2998,Z2998⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4406 u26 26) u112 112),(R (R Z7235 u82 82) u116 116),(R u1 Z200 1)⟩,⟨Z1349,(R (R (R Z5231 u26 26) u84 84) u112 112),Z1349,Z1349⟩,⟨Z2244,(R Z6032 u70 70),Z2244,Z2244⟩,⟨(R Z3227 u94 94),(R Z6723 u70 70),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4751 u84 84),Z7361,(R u15 Z531 15)⟩,⟨Z1619,(R Z5510 u26 26),Z1619,Z1619⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6174 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3491,Z6847,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4904 u76 76) u84 84),(R (R Z7694 u94 94) u116 116),(R u79 Z747 79)⟩,⟨Z1848,Z5662,Z1848,Z1848⟩,⟨Z2724,Z6344,Z2724,Z2724⟩,⟨Z3760,(R Z6974 u70 70),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4138,(R (R Z7125 u94 94) u116 116),(R u1 Z40 1)⟩,⟨(R Z1154 u24 24),(R (R Z5108 u26 26) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2108,(R Z5911 u94 94),Z2108,Z2108⟩,⟨(R u124 Z3100 124),Z6616,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u15 Z309 15),Z4460,(R Z7255 u82 82),(R u15 Z309 15)⟩,⟨Z1390,(R Z5257 u84 84),Z1390,Z1390⟩,⟨Z2319,(R Z6067 u70 70),Z2319,Z2319⟩,⟨(R u127 Z3256 127),(R Z6745 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z591,(R (R Z4777 u84 84) u106 106),Z7448,Z591⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5538 u26 26) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2531 113),(R Z6210 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3559,Z6879,Z3559,Z3559⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z4933 u76 76) u84 84) u112 112),(R (R Z7727 u94 94) u116 116),(R u15 Z765 15)⟩,⟨Z1912,Z5714,Z1912,Z1912⟩,⟨Z2790,Z6456,Z2790,Z2790⟩,⟨Z3832,(R Z6997 u70 70),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4196 u84 84),Z7159,(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5145,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2143,Z5978,Z2143,Z2143⟩,⟨(R u63 Z3139 63),Z6671,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4580,(R Z7288 u82 82),(R (R Z401 u70 70) u104 104)⟩,⟨Z1452,(R (R Z5292 u84 84) u106 106),Z1452,Z1452⟩,⟨Z2351,(R (R Z6092 u70 70) u116 116),Z2351,Z2351⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z6768 u94 94),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨Z679,Z4838,(R Z7631 u116 116),Z679⟩,⟨Z1796,(R (R Z5571 u26 26) u106 106),Z1796,Z1796⟩,⟨(R u49 Z2547 49),Z6242,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3620,(R (R Z6901 u70 70) u82 82),Z3620,Z3620⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z4981 u76 76),Z7759,(R (R Z886 u22 22) u26 26)⟩,⟨(R u38 Z1934 38),Z5763,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2849 127),(R Z6516 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3880,(R Z7026 u70 70),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z162,(R Z4242 u84 84),(R (R Z7177 u82 82) u94 94),Z162⟩,⟨Z1282,(R Z5183 u112 112),Z1282,Z1282⟩,⟨Z2211,Z6008,Z2211,Z2211⟩,⟨Z3196,Z6699,Z3196,Z3196⟩⟩,⟨⟨Z459,(R Z4694 u112 112),(R Z7340 u116 116),Z459⟩,⟨Z1510,(R Z5430 u26 26),Z1510,Z1510⟩,⟨Z2367,Z6136,Z2367,Z2367⟩,⟨Z3412,Z6824,Z3412,Z3412⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4877,Z7662,(R (R Z721 u70 70) u94 94)⟩,⟨(R u40 Z1823 40),Z5607,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2635 113),Z6276,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3704,(R Z6922 u70 70),Z3704,Z3704⟩⟩,⟨⟨Z969,(R Z5015 u76 76),Z7813,Z969⟩,⟨Z2022,(R Z5818 u106 106),Z2022,Z2022⟩,⟨(R u113 Z2946 113),Z6555,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z4012,(R Z7049 u82 82),Z4012,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4098 u76 76),Z7110,(R u65 Z26 65)⟩,⟨(R u86 Z1052 86),(R Z5063 u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u40 (R u38 Z2045 38) 40),(R Z5853 u112 112),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨Z3009,(R Z6590 u116 116),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z232 65),(R Z4418 u26 26),(R (R Z7240 u82 82) u94 94),(R u65 Z232 65)⟩,⟨Z1362,(R Z5236 u84 84),Z1362,Z1362⟩,⟨Z2251,(R Z6038 u70 70),Z2251,Z2251⟩,⟨(R u63 Z3237 63),(R (R Z6728 u70 70) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4758,Z7386,(R u79 Z556 79)⟩,⟨(R Z1630 u24 24),(R Z5521 u26 26),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2510 49),(R Z6188 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3498,Z6858,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4914 u76 76) u106 106),(R Z7701 u94 94),(R u79 Z751 79)⟩,⟨(R Z1866 u104 104),(R Z5683 u112 112),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2733 113),Z6414,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3765,(R Z6980 u70 70),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4158,Z7132,(R u1 Z44 1)⟩,⟨(R u88 Z1161 88),(R Z5114 u26 26),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2128,Z5947,Z2128,Z2128⟩,⟨(R u124 Z3110 124),Z6623,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4498 u112 112),(R Z7267 u82 82),(R u79 Z334 79)⟩,⟨Z1399,(R Z5262 u84 84),Z1399,Z1399⟩,⟨Z2329,(R Z6072 u70 70),Z2329,Z2329⟩,⟨(R u127 Z3260 127),(R Z6749 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4809 u112 112),Z7479,(R u15 Z634 15)⟩,⟨Z1754,(R (R Z5544 u26 26) u106 106),Z1754,Z1754⟩,⟨(R u113 Z2535 113),(R Z6216 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3578,Z6883,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4962 u76 76) u112 112),(R (R Z7731 u94 94) u116 116),(R u79 Z786 79)⟩,⟨(R Z1920 u102 102),(R Z5732 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2800 u102 102),Z6474,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3848,(R Z7005 u70 70),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4204 u84 84),Z7163,(R u65 Z128 65)⟩,⟨Z1247,(R Z5153 u112 112),Z1247,Z1247⟩,⟨Z2147,(R Z5986 u94 94),Z2147,Z2147⟩,⟨(R u127 Z3153 127),Z6676,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4638,(R Z7292 u82 82),(R u1 Z423 1)⟩,⟨Z1470,(R (R Z5297 u84 84) u106 106),Z1470,Z1470⟩,⟨Z2355,(R Z6098 u70 70),Z2355,Z2355⟩,⟨Z3320,Z6775,Z3320,Z3320⟩⟩,⟨⟨Z690,Z4851,(R (R Z7640 u94 94) u116 116),Z690⟩,⟨Z1800,(R (R Z5581 u26 26) u112 112),Z1800,Z1800⟩,⟨(R u49 Z2551 49),(R Z6250 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3639,(R (R Z6908 u70 70) u82 82),Z3639,Z3639⟩⟩,⟨⟨Z917,(R Z4991 u76 76),(R Z7763 u116 116),Z917⟩,⟨(R u40 (R u38 Z1938 38) 40),(R Z5768 u106 106),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨Z2859,Z6534,Z2859,Z2859⟩,⟨(R Z3976 u76 76),(R Z7030 u70 70),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨Z167,Z4320,(R Z7184 u82 82),Z167⟩,⟨Z1287,(R Z5189 u112 112),Z1287,Z1287⟩,⟨Z2219,Z6014,Z2219,Z2219⟩,⟨Z3200,(R Z6704 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R Z484 u26 26),(R Z4710 u112 112),(R Z7345 u94 94),(R Z484 u26 26)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5451,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z6150,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨Z3432,(R Z6829 u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z727 15),(R Z4883 u106 106),Z7678,(R u15 Z727 15)⟩,⟨Z1828,Z5614,Z1828,Z1828⟩,⟨Z2666,Z6286,Z2666,Z2666⟩,⟨Z3722,(R (R Z6929 u70 70) u116 116),Z3722,Z3722⟩⟩,⟨⟨Z978,(R Z5033 u76 76),Z7836,Z978⟩,⟨(R Z2028 u104 104),(R Z5824 u112 112),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2955 113),Z6562,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨(R Z4034 u112 112),Z7056,(R Z4034 u112 112),(R Z4034 u112 112)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29874 ok29874)
