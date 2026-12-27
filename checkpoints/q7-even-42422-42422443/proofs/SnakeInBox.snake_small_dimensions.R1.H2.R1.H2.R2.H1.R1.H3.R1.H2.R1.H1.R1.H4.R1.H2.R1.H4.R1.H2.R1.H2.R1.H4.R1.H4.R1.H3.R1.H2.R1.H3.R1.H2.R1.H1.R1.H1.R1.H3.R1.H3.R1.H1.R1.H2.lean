import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s27400 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 89620667236380) (lf 90117) (lf 90117)) (node (lf 102816082665643) (lf 774704902915325980) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327672045637) (lf 1135026961187029076) (lf 64327672045637) (lf 64327672045637)) (node (lf 2072701) (lf 972888579582279692) (lf 2072701) (lf 2072701))) (node (node (lf 1155085) (lf 864793393975787578) (lf 1155085) (lf 1155085)) (node (lf 64325255864371) (lf 783720898799976492) (lf 64325255864371) (lf 64325255864371)) (node (lf 778327) (lf 120952655151164) (lf 778327) (lf 778327)) (node (lf 3277077) (lf 828755793682972708) (lf 3277077) (lf 3277077))) (node (node (lf 14161207443) (lf 1135026965952036954) (lf 14161207443) (lf 14161207443)) (node (lf 35738222026781) (lf 927837186387722286) (lf 35738222026781) (lf 35738222026781)) (node (lf 8121032777) (lf 120955406614564) (lf 8121032777) (lf 8121032777)) (node (lf 3424585) (lf 882806686598266936) (lf 3424585) (lf 3424585))) (node (node (lf 121506840682637) (lf 1116978477548142616) (lf 121506840682637) (lf 121506840682637)) (node (lf 1035941177349128326) (lf 105558217130048) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8255332403) (lf 1062960571861532746) (lf 8255332403) (lf 8255332403)) (node (lf 3473789) (lf 8707854102468317904964) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1597579) (lf 878307491996762156) (lf 1597579) (lf 1597579)) (node (lf 33538124849165) (lf 810733699934355484) (lf 33538124849165) (lf 33538124849165)) (node (lf 135804116164807) (lf 9127755871) (lf 135804116164807) (lf 135804116164807)) (node (lf 140754468946156) (lf 1062926485658894348) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 95118293049477) (lf 107215269199936) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987297813) (lf 837764096207568940) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990885) (lf 118761349439570) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 111055640952868) (lf 3522847) (lf 3522847))) (node (node (lf 98966046916740) (lf 79172353589264) (lf 98966046916740) (lf 98966046916740)) (node (lf 68723570810909) (lf 864790089602433076) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040943787) (lf 93467615658026) (lf 16040943787) (lf 16040943787)) (node (lf 3359063) (lf 8560280143281303289912) (lf 3359063) (lf 3359063))) (node (node (lf 86441664369572614215221262) (lf 98960878764056) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053955576127045770) (lf 7896134310629814681664) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 112434676557187076642734132) (lf 666609713080860684) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 810737552788455440) (lf 118760812740682) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 13221666949) (lf 1135001675037114412) (lf 13221666949) (lf 13221666949)) (node (lf 11745452175) (lf 9150449837458353291292) (lf 11745452175) (lf 11745452175)) (node (lf 138003542139083) (lf 891794096455729172) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105583) (lf 828743703081713684) (lf 2105583) (lf 2105583))) (node (node (lf 13892722831) (lf 13087146056) (lf 13892722831) (lf 13892722831)) (node (lf 135251876954262) (lf 1135001672419442732) (lf 135251876954262) (lf 135251876954262)) (node (lf 7047258181) (lf 909804099670196236) (lf 7047258181) (lf 7047258181)) (node (lf 3375405) (lf 129756868476964) (lf 3375405) (lf 3375405))) (node (node (lf 1261038684137005076) (lf 810727103401459728) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 17248559289) (lf 963869282075836468) (lf 17248559289) (lf 17248559289)) (node (lf 139104127639725) (lf 891813890416492600) (lf 139104127639725) (lf 139104127639725)) (node (lf 3260771) (lf 1044950569250865212) (lf 3260771) (lf 3260771))) (node (node (lf 1319069) (lf 1116998268757737496) (lf 1319069) (lf 1319069)) (node (lf 12322920488879339946054) (lf 7516815432) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13872528070710259515448) (lf 1062926485121433612) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 1135014318145765392) (lf 1062977069904658536) (lf 1135014318145765392) (lf 1135014318145765392)))) (node (node (node (lf 9195012228) (lf 837768497676632116) (lf 9195012228) (lf 9195012228)) (node (lf 12886311056) (lf 927827290783072284) (lf 12886311056) (lf 12886311056)) (node (lf 51133398229021) (lf 882796792805621798) (lf 51133398229021) (lf 51133398229021)) (node (lf 17249018049) (lf 972888580119150612) (lf 17249018049) (lf 17249018049))) (node (node (lf 9731940489) (lf 117660831105108) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261812) (lf 9298276000423524368428) (lf 136352328261812) (lf 136352328261812)) (node (lf 16577798375) (lf 945837294735736852) (lf 16577798375) (lf 16577798375)) (node (lf 3375425) (lf 1062968270724628522) (lf 3375425) (lf 3375425))) (node (node (lf 15944730714125) (lf 1116971880478769168) (lf 15944730714125) (lf 15944730714125)) (node (lf 15302435010) (lf 102259682246714) (lf 15302435010) (lf 15302435010)) (node (lf 16040911055) (lf 9127755836) (lf 16040911055) (lf 16040911055)) (node (lf 3277173) (lf 7748542345840383574084) (lf 3277173) (lf 3277173))) (node (node (lf 11745419399) (lf 113255335444504) (lf 11745419399) (lf 11745419399)) (node (lf 50033483997203) (lf 113255335444556) (lf 50033483997203) (lf 50033483997203)) (node (lf 1153058409375531192) (lf 8707691942095406694412) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 13086916632)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212853313564) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816082649227) (lf 8043555121041219354652) (lf 102816082649227) (lf 102816082649227)) (node (lf 12544308438262509879364) (lf 76974941528076) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727329366077) (lf 909804098328018956) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 42334217707533) (lf 107214866579514) (lf 42334217707533) (lf 42334217707533)) (node (lf 29140480991253) (lf 7084360466799689891884) (lf 29140480991253) (lf 29140480991253)) (node (lf 2105565) (lf 118760409915460) (lf 2105565) (lf 2105565)) (node (lf 3408153) (lf 828760191729549348) (lf 3408153) (lf 3408153))) (node (node (lf 1220629) (lf 702640708586242064) (lf 1220629) (lf 1220629)) (node (lf 68723570860085) (lf 1116988373153251374) (lf 68723570860085) (lf 68723570860085)) (node (lf 136355080093924) (lf 765703205245239334) (lf 136355080093924) (lf 136355080093924)) (node (lf 3342667) (lf 101162854875192) (lf 3342667) (lf 3342667))) (node (node (lf 990879889489084564) (lf 94562832187416) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 180324806475844) (lf 981890277923422272) (lf 180324806475844) (lf 180324806475844)) (node (lf 16846315731) (lf 1062964969908043858) (lf 16846315731) (lf 16846315731)) (node (lf 3383707) (lf 1062957271984472132) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 107213927055404) (lf 1089541) (lf 1089541)) (node (lf 11068532865973856059428) (lf 9297969746852769595420) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1108003719927611542) (lf 828739303625916428) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140754468831452) (lf 945837291111481364) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 774704907479523466) (lf 107215269298240) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12148162708) (lf 864785691555921964) (lf 12148162708) (lf 12148162708)) (node (lf 1990887) (lf 127557845188703) (lf 1990887) (lf 1990887)) (node (lf 3260709) (lf 129749620326436) (lf 3260709) (lf 3260709))) (node (node (lf 1677910023) (lf 7084252365015470014480) (lf 1677910023) (lf 1677910023)) (node (lf 95509714830349899516968988) (lf 9298023803242437673012) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1941613) (lf 990885385637429290) (lf 1941613) (lf 1941613)) (node (lf 3359067) (lf 1062950674914705464) (lf 3359067) (lf 3359067))) (node (node (lf 1269911) (lf 1116991671687872536) (lf 1269911) (lf 1269911)) (node (lf 59928551710789) (lf 105560633147456) (lf 59928551710789) (lf 59928551710789)) (node (lf 16712130803) (lf 972858892767887372) (lf 16712130803) (lf 16712130803)) (node (lf 107212047974416) (lf 1062960570519355466) (lf 107212047974416) (lf 107212047974416)))) (node (node (node (lf 10134560903) (lf 864786796906020910) (lf 10134560903) (lf 10134560903)) (node (lf 96218744414351) (lf 85767544700956) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410684874907) (lf 990873288258060308) (lf 120410684874907) (lf 120410684874907)) (node (lf 140754267586798) (lf 1044916484390223892) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 13892706439) (lf 117660831105100) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023605) (lf 94565516804140) (lf 66524816023605) (lf 66524816023605)) (node (lf 7315693605) (lf 1044912088491556876) (lf 7315693605) (lf 7315693605)) (node (lf 3522861) (lf 120954064437284) (lf 3522861) (lf 3522861))) (node (node (lf 3959644179) (lf 9297969740255699828752) (lf 3959644179) (lf 3959644179)) (node (lf 581699) (lf 1135006070466052148) (lf 581699) (lf 581699)) (node (lf 130307833233580) (lf 990893082218823736) (lf 130307833233580) (lf 130307833233580)) (node (lf 3244397) (lf 129756868476988) (lf 3244397) (lf 3244397))) (node (node (lf 303139) (lf 117653516124184) (lf 303139) (lf 303139)) (node (lf 13893198023) (lf 113257214492744) (lf 13893198023) (lf 13893198023)) (node (lf 136905775456473) (lf 765688906493804556) (lf 136905775456473) (lf 136905775456473)) (node (lf 95668450738200) (lf 1044956067614490716) (lf 95668450738200) (lf 95668450738200)))) (node (node (node (lf 5033271307) (lf 927848737702264884) (lf 5033271307) (lf 5033271307)) (node (lf 11289920812058490978322) (lf 85769423847452) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 68725718556701) (lf 93464864194602) (lf 68725718556701) (lf 68725718556701)) (node (lf 3285391) (lf 8560235087493820203028) (lf 3285391) (lf 3285391))) (node (node (lf 1187981) (lf 136352529055828) (lf 1187981) (lf 1187981)) (node (lf 94905178124558541550600218) (lf 837765193840148526) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040911015) (lf 1062930885047582740) (lf 16040911015) (lf 16040911015)) (node (lf 3506497) (lf 909824986230259762) (lf 3506497) (lf 3506497))) (node (node (lf 51129237020685) (lf 1134986279256752144) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630279) (lf 102260219150394) (lf 1630279) (lf 1630279)) (node (lf 62129856946281) (lf 990899679288590404) (lf 62129856946281) (lf 62129856946281)) (node (lf 3408249) (lf 8707773037675025088580) (lf 3408249) (lf 3408249))) (node (node (lf 3825524773) (lf 119852807913496) (lf 3825524773) (lf 3825524773)) (node (lf 102158438020455122562727954) (lf 7516880972) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255332411) (lf 990868890009960460) (lf 8255332411) (lf 8255332411)) (lf 10939662360)))) (node (node (node (node (lf 1335429) (lf 89620667564060) (lf 1335429) (lf 1335429)) (node (lf 8633913991695749628042) (lf 783712101901647900) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12617996332616565440534) (lf 9127321660) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 114852675792889672658419772) (lf 1044953870201847820) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 81000834017446539126980612) (lf 963877535123947578) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538930286613) (lf 810742496564248620) (lf 33538930286613) (lf 33538930286613)) (node (lf 140752254075040) (lf 945864779774967878) (lf 140752254075040) (lf 140752254075040)) (node (lf 3522841) (lf 990889780730806308) (lf 3522841) (lf 3522841))) (node (node (lf 46732801155093) (lf 837748699420622864) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738221977645) (lf 7084387492795500675124) (lf 35738221977645) (lf 35738221977645)) (node (lf 7315742795) (lf 909818393321357350) (lf 7315742795) (lf 7315742795)) (node (lf 3440975) (lf 8117450199120411656248) (lf 3440975) (lf 3440975))) (node (node (lf 270363) (lf 963864884028997656) (lf 270363) (lf 270363)) (node (lf 50033081294923) (lf 927847081589702720) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727597867093) (lf 129756868706412) (lf 68727597867093) (lf 68727597867093)) (node (lf 107215269134371) (lf 8707854103567829532742) (lf 107215269134371) (lf 107215269134371)))) (node (node (node (lf 2483200005) (lf 963864889196724268) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125901) (lf 837755298235498524) (lf 130303739125901) (lf 130303739125901)) (node (lf 51133398278219) (lf 909804096918732812) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056863) (lf 81371645378580) (lf 1056863) (lf 1056863))) (node (node (lf 1140973579) (lf 107215269527616) (lf 1140973579) (lf 1140973579)) (node (lf 16577405107) (lf 9298023798844391161900) (lf 16577405107) (lf 16577405107)) (node (lf 1925315) (lf 666609719791747084) (lf 1925315) (lf 1925315)) (node (lf 3211559) (lf 1044942872669356068) (lf 3211559) (lf 3211559))) (node (node (lf 1237127) (lf 6641602564839673528336) (lf 1237127) (lf 1237127)) (node (lf 1581121) (lf 981883680853655604) (lf 1581121) (lf 1581121)) (node (lf 68727060930637) (lf 97865662169138) (lf 68727060930637) (lf 68727060930637)) (node (lf 3539291) (lf 990899676335603772) (lf 3539291) (lf 3539291))) (node (node (lf 2214830105) (lf 102259682131992) (lf 2214830105) (lf 2214830105)) (node (lf 59928551710733) (lf 981890279399964736) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880279) (lf 765688905285795852) (lf 16577880279) (lf 16577880279)) (node (lf 89619862028304) (lf 118761349611602) (lf 89619862028304) (lf 89619862028304)))) (node (node (node (lf 13355835527) (lf 107214061273134) (lf 13355835527) (lf 13355835527)) (node (lf 1071952929991475342) (lf 1116978477548503068) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1126020867820241050) (lf 101161445556260) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 8658067521) (lf 7748515297854340235284) (lf 8658067521) (lf 8658067521))) (node (node (lf 1224996691971784716) (lf 136352529055820) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 4362543129) (lf 927836088755142700) (lf 4362543129) (lf 4362543129)) (node (lf 15906709733) (lf 747678911131074580) (lf 15906709733) (lf 15906709733)) (node (lf 3227955) (lf 765703200144965670) (lf 3227955) (lf 3227955))) (node (node (lf 12550643867) (lf 864770300809052176) (lf 12550643867) (lf 12550643867)) (node (lf 1630403) (lf 1135006070466281524) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 107761266884668) (lf 1957999) (lf 1957999)) (node (lf 3375473) (lf 120954064437308) (lf 3375473) (lf 3375473))) (node (node (lf 1368227) (lf 138546787188760) (lf 1368227) (lf 1368227)) (node (lf 13893165199) (lf 136347495596104) (lf 13893165199) (lf 13893165199)) (node (lf 141303956185273) (lf 801717703512834060) (lf 141303956185273) (lf 141303956185273)) (lf 102265520603160))) (node (node (node (lf 11476770955) (lf 981891933230809140) (lf 11476770955) (lf 11476770955)) (node (lf 16308936883) (lf 981870488190664732) (lf 16308936883) (lf 16308936883)) (node (lf 12839492372788973043740) (lf 882803389875388466) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3293453) (lf 1044953870738718740) (lf 3293453) (lf 3293453))) (node (node (lf 3422724115) (lf 117658683834454) (lf 3422724115) (lf 3422724115)) (node (lf 138001260044443) (lf 95662612480046) (lf 138001260044443) (lf 138001260044443)) (node (lf 9076870068535266164902) (lf 97865662087204) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227973) (lf 97864319991858) (lf 3227973) (lf 3227973))) (node (node (lf 85837127537679366701088780) (lf 864776894657298456) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 98531217821735768226848834) (lf 1116994970222952506) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1657386792662171752) (lf 118760544469062) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3506553) (lf 8560235113882099269700) (lf 3506553) (lf 3506553))) (node (node (lf 162731479318564) (lf 136347495825432) (lf 162731479318564) (lf 162731479318564)) (node (lf 1089988771729391762) (lf 1135024762163740748) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980599003) (lf 7453367388276404027404) (lf 16980599003) (lf 16980599003)) (lf 138551552344088)))) (node (node (node (node (lf 1335431) (lf 783720904101576748) (lf 1335431) (lf 1335431)) (node (lf 59926403964965) (lf 783712104586002460) (lf 59926403964965) (lf 59926403964965)) (node (lf 135804250415315) (lf 14496628831) (lf 135804250415315) (lf 135804250415315)) (node (lf 114852675792886373586534460) (lf 8707854071681992327180) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 86321394720907) (lf 1116994973108994106) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325255864341) (lf 7084387488397454164012) (lf 64325255864341) (lf 64325255864341)) (node (lf 942187) (lf 945866978798223434) (lf 942187) (lf 942187)) (node (lf 3522845) (lf 990893079265738788) (lf 3522845) (lf 3522845))) (node (node (lf 99516339626117) (lf 927820693310210064) (lf 99516339626117) (lf 99516339626117)) (node (lf 68723839311917) (lf 837768494254080052) (lf 68723839311917) (lf 68723839311917)) (node (lf 16846266603) (lf 1044926382142717990) (lf 16846266603) (lf 16846266603)) (node (lf 3277139) (lf 8117477220718175928376) (lf 3277139) (lf 3277139))) (node (node (lf 221207) (lf 95662612267032) (lf 221207) (lf 221207)) (node (lf 99740291179273090748661770) (lf 105560633081920) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 112434676557187077582389300) (lf 120955406811228) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 878287698908119056) (lf 945866980207509578) (lf 878287698908119056) (lf 878287698908119056)))) (node (node (node (lf 10000343173) (lf 94568939651116) (lf 10000343173) (lf 10000343173)) (node (lf 11142112669538808283150) (lf 864776895194464284) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 104576584825608357357895706) (lf 1044912086343999500) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 909407) (lf 828743699323617300) (lf 909407) (lf 909407))) (node (node (lf 5301985295) (lf 113262784528456) (lf 5301985295) (lf 5301985295)) (node (lf 16577355943) (lf 963864884029227052) (lf 16577355943) (lf 16577355943)) (node (lf 8929278100447367282850) (lf 828739306377379852) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522857) (lf 1062960569982205988) (lf 3522857) (lf 3522857))) (node (node (lf 1261025489527685140) (lf 783705505637187600) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 96718788228421268288241696) (lf 98961684267060) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 110016382146554406048989228) (lf 1044932979212484658) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3342685) (lf 1044946171204288572) (lf 3342685) (lf 3342685))) (node (node (lf 4362346521) (lf 105558217064472) (lf 4362346521) (lf 4362346521)) (node (lf 59929625468941) (lf 113254932774984) (lf 59929625468941) (lf 59929625468941)) (node (lf 2023639) (lf 909804095509135372) (lf 2023639) (lf 2023639)) (node (lf 981891930814890000) (lf 1044950570056351826) (lf 981891930814890000) (lf 981891930814890000)))) (node (node (node (lf 7305658333200028598407) (lf 981880387217866798) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12953428113) (lf 963856087936237596) (lf 12953428113) (lf 12953428113)) (node (lf 51133398294605) (lf 111057050353700) (lf 51133398294605) (lf 51133398294605)) (node (lf 17249050873) (lf 882786898610257940) (lf 17249050873) (lf 17249050873))) (node (node (lf 149535729000462) (lf 981897981551394894) (lf 149535729000462) (lf 149535729000462)) (node (lf 12953526453) (lf 963864885774172204) (lf 12953526453) (lf 12953526453)) (node (lf 7047274567) (lf 81372987752468) (lf 7047274567) (lf 7047274567)) (node (lf 3178813) (lf 118758664798250) (lf 3178813) (lf 3178813))) (node (node (lf 12550627467) (lf 79172353982480) (lf 12550627467) (lf 12550627467)) (node (lf 46734412161093) (lf 864793388674187322) (lf 46734412161093) (lf 46734412161093)) (node (lf 7584210991) (lf 14496628796) (lf 7584210991) (lf 7584210991)) (node (lf 3482023) (lf 7453376426261984362564) (lf 3482023) (lf 3482023))) (node (node (lf 88255274414894044026257412) (lf 119852807847960) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1687696) (lf 1117012562409111624) (lf 1687696) (lf 1687696)) (node (lf 1153058410315186360) (lf 7305739392490930634764) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 13086851096))) (node (node (node (lf 11476885643) (lf 1116991671687995444) (lf 11476885643) (lf 11476885643)) (node (lf 8929061900174174208146) (lf 9298275991627431346204) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 139103053766813) (lf 990893079467360312) (lf 139103053766813) (lf 139103053766813)) (node (lf 3440913) (lf 990873289667346452) (lf 3440913) (lf 3440913))) (node (node (lf 10403094675) (lf 119857707090010) (lf 10403094675) (lf 10403094675)) (node (lf 137451504222362) (lf 1135002771931070510) (lf 137451504222362) (lf 137451504222362)) (node (lf 7584161893) (lf 108860778528804) (lf 7584161893) (lf 7584161893)) (node (lf 3162439) (lf 8117513246216660074546) (lf 3162439) (lf 3162439))) (node (node (lf 121506572230805) (lf 85767544340504) (lf 121506572230805) (lf 121506572230805)) (node (lf 118211393151111) (lf 9150566947541339553850) (lf 118211393151111) (lf 118211393151111)) (node (lf 8255348851) (lf 945866981549686858) (lf 8255348851) (lf 8255348851)) (node (lf 3375485) (lf 1044953873959944260) (lf 3375485) (lf 3375485))) (node (node (lf 32438747504683) (lf 6641602571436743295004) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995624981) (lf 113257214541902) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846250203) (lf 8560172032700990390284) (lf 16846250203) (lf 16846250203)) (lf 810737553593761820))))) (node (node (node (node (node (lf 286725) (lf 107212853280796) (lf 286725) (lf 286725)) (node (lf 96218878664843) (lf 7600833263271384809500) (lf 96218878664843) (lf 96218878664843)) (node (lf 51132995510293) (lf 136347495825492) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727732084845) (lf 8117477196528920117260) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 42333143932939) (lf 878307492936286266) (lf 42333143932939) (lf 42333143932939)) (node (lf 33538661834789) (lf 783720900679024684) (lf 33538661834789) (lf 33538661834789)) (node (lf 778319) (lf 891820484734795844) (lf 778319) (lf 778319)) (node (lf 3293461) (lf 93462515236900) (lf 3293461) (lf 3293461))) (node (node (lf 12013756563) (lf 138549404860528) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311931) (lf 963865983540953134) (lf 68723839311931) (lf 68723839311931)) (node (lf 136355080093924) (lf 127552476479524) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539273) (lf 118759604322360) (lf 3539273) (lf 3539273))) (node (node (lf 121506572181645) (lf 1134992876326060056) (lf 121506572181645) (lf 121506572181645)) (node (lf 1035945575395639430) (lf 927847081589669952) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7718199347) (lf 118761349775442) (lf 7718199347) (lf 7718199347)) (node (lf 3506557) (lf 990899677946413124) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1335443) (lf 94568939323436) (lf 1335443) (lf 1335443)) (node (lf 59927477723173) (lf 810733700471226396) (lf 59927477723173) (lf 59927477723173)) (node (lf 1108004270019068102) (lf 666609717040283660) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 140754468946140) (lf 801722100888141844) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 6346382602072256233604) (lf 105564055633984) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101716973740181) (lf 9150422824656682041388) (lf 101716973740181) (lf 101716973740181)) (node (lf 1876163) (lf 990907373118521426) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 14496006180) (lf 3178789) (lf 3178789))) (node (node (lf 810733704834072708) (lf 1116971880478343184) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723570745373) (lf 864790090139303988) (lf 68723570745373) (lf 68723570745373)) (node (lf 16846250187) (lf 882798994580340778) (lf 16846250187) (lf 16846250187)) (node (lf 3408215) (lf 8707854095871248138296) (lf 3408215) (lf 3408215))) (node (node (lf 1319067) (lf 98961147199512) (lf 1319067) (lf 1319067)) (node (lf 1053962173196812426) (lf 9150512907644345892928) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2023543) (lf 6124985642184786214924) (lf 2023543) (lf 2023543)) (node (lf 837759150552727568) (lf 8560280153176907939914) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 882786900221427845) (lf 1135014320024813612) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 16040452267) (lf 9298023790048298139676) (lf 16040452267) (lf 16040452267)) (node (lf 121510733373595) (lf 909808494965243924) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056439) (lf 882786895388966932) (lf 2056439) (lf 2056439))) (node (node (lf 11745222795) (lf 136352529055816) (lf 11745222795) (lf 11745222795)) (node (lf 1515577) (lf 927836086473424940) (lf 1515577) (lf 1515577)) (node (lf 7047258149) (lf 945832896689225740) (lf 7047258149) (lf 7047258149)) (node (lf 3391789) (lf 14496464932) (lf 3391789) (lf 3391789))) (node (node (lf 1269787) (lf 8043591143241168617488) (lf 1269787) (lf 1269787)) (node (lf 140750441873568) (lf 981883680853753908) (lf 140750441873568) (lf 140750441873568)) (node (lf 139104127590573) (lf 909828288926007352) (lf 139104127590573) (lf 139104127590573)) (node (lf 3309923) (lf 115456506216508) (lf 3309923) (lf 3309923))) (node (node (lf 12953329809) (lf 1135012667535654936) (lf 12953329809) (lf 12953329809)) (node (lf 12322848423038629232654) (lf 136347495530568) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 13872496543863466164280) (lf 76973598867468) (lf 13872496543863466164280) (lf 13872496543863466164280)) (node (lf 107212852920344) (lf 127557845287016) (lf 107212852920344) (lf 107212852920344)))) (node (node (node (lf 9664798854) (lf 864790095440904244) (lf 9664798854) (lf 9664798854)) (node (lf 1466419) (lf 927827292662120476) (lf 1466419) (lf 1466419)) (node (lf 68725718605853) (lf 990883183862710310) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105537) (lf 8117477200926966628372) (lf 2105537) (lf 2105537))) (node (node (lf 9731940489) (lf 119859854393428) (lf 9731940489) (lf 9731940489)) (node (lf 1531963) (lf 810743595270570030) (lf 1531963) (lf 1531963)) (node (lf 15638257863) (lf 118757189025812) (lf 15638257863) (lf 15638257863)) (node (lf 3408193) (lf 828760191998033970) (lf 3408193) (lf 3408193))) (node (node (lf 33537051025421) (lf 927820693713305616) (lf 33537051025421) (lf 33537051025421)) (node (lf 13222035588) (lf 102260219117626) (lf 13222035588) (lf 13222035588)) (node (lf 16040911023) (lf 909834885995774020) (lf 16040911023) (lf 16040911023)) (node (lf 3309941) (lf 972888583340376132) (lf 3309941) (lf 3309941))) (node (node (lf 15503581351) (lf 963883575726948376) (lf 15503581351) (lf 15503581351)) (node (lf 50033618214931) (lf 113257214492748) (lf 50033618214931) (lf 50033618214931)) (node (lf 2056315) (lf 882782497342455820) (lf 2056315) (lf 2056315)) (lf 117658683621400)))) (node (node (node (node (lf 1106053) (lf 927848736091652124) (lf 1106053) (lf 1106053)) (node (lf 8633913991695816810658) (lf 774704905331245084) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12544308438262509764628) (lf 81372988039188) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 68727329235005) (lf 8117513225325939146764) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 42333143932933) (lf 927848738104918074) (lf 42333143932933) (lf 42333143932933)) (node (lf 64324987412517) (lf 810742495758942252) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810593) (lf 990899676537126980) (lf 1810593) (lf 1810593)) (node (lf 3424537) (lf 97860561813540) (lf 3424537) (lf 3424537))) (node (node (lf 15944596496389) (lf 774698303697911824) (lf 15944596496389) (lf 15944596496389)) (node (lf 33539064438813) (lf 1135002771931168814) (lf 33539064438813) (lf 33539064438813)) (node (lf 16644907238) (lf 828753600028540966) (lf 16644907238) (lf 16644907238)) (node (lf 3391821) (lf 7305793459875714990136) (lf 3391821) (lf 3391821))) (node (node (lf 990879889489084556) (lf 94563100622872) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 180326886875206) (lf 105560633049152) (lf 180326886875206) (lf 180326886875206)) (node (lf 16846315699) (lf 115457848672338) (lf 16846315699) (lf 16846315699)) (node (lf 3408255) (lf 8117477228414757322822) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1409392645) (lf 927836092177694764) (lf 1409392645) (lf 1409392645)) (node (lf 11068532865973856010252) (lf 7084387479601361141788) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16711885015) (lf 76972189777932) (lf 16711885015) (lf 16711885015)) (node (lf 1056891) (lf 118757188206612) (lf 1056891) (lf 1056891))) (node (node (lf 774704907278172292) (lf 963877535526600768) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12349513876) (lf 864785692092792876) (lf 12349513876) (lf 12349513876)) (node (lf 1892547) (lf 129756868477023) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 7785119780) (lf 3309861) (lf 3309861))) (node (node (lf 5838675991) (lf 702640711539064848) (lf 5838675991) (lf 5838675991)) (node (lf 532543) (lf 98961147363380) (lf 532543) (lf 532543)) (node (lf 62129722712141) (lf 1044928581165973546) (lf 62129722712141) (lf 62129722712141)) (node (lf 3391835) (lf 909834881834975292) (lf 3391835) (lf 3391835))) (node (node (lf 1269903) (lf 1135006070465789976) (lf 1269903) (lf 1269903)) (node (lf 42336231399437) (lf 1116998268757901376) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130791) (lf 8117234002149041668108) (lf 16712130791) (lf 16712130791)) (node (lf 89619861962768) (lf 990910679370924114) (lf 89619861962768) (lf 89619861962768)))) (node (node (node (lf 11208302727) (lf 878307492130979886) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971431) (lf 963856087936204828) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003407855771) (lf 1062930883168428052) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105473) (lf 1062930883168141332) (lf 2105473) (lf 2105473))) (node (node (lf 13892968591) (lf 119859854393420) (lf 13892968591) (lf 13892968591)) (node (lf 3825639449) (lf 1116987273641558060) (lf 3825639449) (lf 3825639449)) (node (lf 7852564549) (lf 1062926487001071628) (lf 7852564549) (lf 7852564549)) (node (lf 3359023) (lf 1062977062656868388) (lf 3359023) (lf 3359023))) (node (node (lf 6107389979) (lf 864770298124697616) (lf 6107389979) (lf 6107389979)) (node (lf 614467) (lf 9150548929844295155764) (lf 614467) (lf 614467)) (node (lf 138554371817644) (lf 1044936277747367992) (lf 138554371817644) (lf 138554371817644)) (node (lf 3260781) (lf 14496464956) (lf 3260781) (lf 3260781))) (node (node (lf 319523) (lf 119852807815192) (lf 319523) (lf 319523)) (node (lf 16040714443) (lf 1117005965339246664) (lf 16040714443) (lf 16040714443)) (node (lf 136905775456441) (lf 972870987395973132) (lf 136905775456441) (lf 136905775456441)) (node (lf 107214061027352) (lf 1062970466124005468) (lf 107214061027352) (lf 107214061027352)))) (node (node (node (lf 5033517067) (lf 107214463991860) (lf 5033517067) (lf 5033517067)) (node (lf 92487031319405306755432466) (lf 1116978477548601372) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 68725718491165) (lf 882798991828877354) (lf 68725718491165) (lf 68725718491165)) (node (lf 3293443) (lf 8707809040083765051412) (lf 3293443) (lf 3293443))) (node (node (lf 1187977) (lf 138549404860500) (lf 1187977) (lf 1187977)) (node (lf 102816351084699) (lf 864786790799114286) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577781959) (lf 81372988211220) (lf 16577781959) (lf 16577781959)) (node (lf 3522881) (lf 118759201669170) (lf 3522881) (lf 3522881))) (node (node (lf 51131384569877) (lf 9298275985030361579536) (lf 51131384569877) (lf 51131384569877)) (node (lf 47834058006599) (lf 963872580610654266) (lf 47834058006599) (lf 47834058006599)) (node (lf 70926084186217) (lf 1044942874817134660) (lf 70926084186217) (lf 70926084186217)) (node (lf 3424633) (lf 909834884653596740) (lf 3424633) (lf 3424633))) (node (node (lf 7046750245) (lf 7516880920) (lf 7046750245) (lf 7046750245)) (node (lf 133605361377491) (lf 136347495596108) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255135803) (lf 1044912086343712780) (lf 8255135803) (lf 8255135803)) (lf 13087146008)))) (node (node (node (node (lf 1597573) (lf 107212853608476) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 783712102170083356) (lf 1417261) (lf 1417261)) (node (lf 12618104422856248672278) (lf 107761267105860) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 114852675792889672658288700) (lf 1062968268711362572) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 81000834017453136398098442) (lf 981891933633462330) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 64325524332597) (lf 810742498443296812) (lf 64325524332597) (lf 64325524332597)) (node (lf 876645) (lf 118760544133190) (lf 876645) (lf 876645)) (node (lf 3391773) (lf 97864319909924) (lf 3391773) (lf 3391773))) (node (node (lf 46732801187861) (lf 864770297587499024) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738221977629) (lf 837768491569725492) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315742763) (lf 945847190340386854) (lf 7315742763) (lf 7315742763)) (node (lf 3490127) (lf 8707746009480191049784) (lf 3490127) (lf 3490127))) (node (node (lf 270359) (lf 94565516541976) (lf 270359) (lf 270359)) (node (lf 50033081278475) (lf 105558754033728) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727597867061) (lf 14496628852) (lf 68727597867061) (lf 68727597867061)) (node (lf 13086818339) (lf 990900777458040902) (lf 13086818339) (lf 13086818339)))) (node (node (node (lf 4630683653) (lf 963877534184423468) (lf 4630683653) (lf 4630683653)) (node (lf 15906218125) (lf 837755300114546716) (lf 15906218125) (lf 15906218125)) (node (lf 50033349713947) (lf 945832893937762316) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007735) (lf 801722101559345172) (lf 1007735) (lf 1007735))) (node (node (lf 1140973575) (lf 1116999922857476160) (lf 1140973575) (lf 1140973575)) (node (lf 12416508055) (lf 94563100852268) (lf 12416508055) (lf 12416508055)) (node (lf 1925283) (lf 76974941044748) (lf 1925283) (lf 1925283)) (node (lf 3375401) (lf 1062957271447273508) (lf 3375401) (lf 3375401))) (node (node (lf 14429642887) (lf 774698305577123856) (lf 14429642887) (lf 14429642887)) (node (lf 35738222010401) (lf 98963563282484) (lf 35738222010401) (lf 35738222010401)) (node (lf 68727060930605) (lf 882803392626851890) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178845) (lf 1044942872669356092) (lf 3178845) (lf 3178845))) (node (node (lf 2214830097) (lf 102260219002904) (lf 2214830097) (lf 2214830097)) (node (lf 59929625468997) (lf 1116998268758130752) (lf 59929625468997) (lf 59929625468997)) (node (lf 2023667) (lf 828739301008506892) (lf 2023667) (lf 2023667)) (node (lf 107212048072720) (lf 8560280157574954451026) (lf 107212048072720) (lf 107212048072720)))) (node (node (node (lf 11208417415) (lf 95668451049518) (lf 11208417415) (lf 11208417415)) (node (lf 12953444525) (lf 1134992876326420508) (lf 12953444525) (lf 12953444525)) (node (lf 1126020867820175514) (lf 6375833636) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8658034801) (lf 972885281584218132) (lf 8658034801) (lf 8658034801))) (node (node (lf 1224996691971784716) (lf 138551552344140) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 8120705081) (lf 9150512896649229615148) (lf 8120705081) (lf 8120705081)) (node (lf 15638241477) (lf 765693309640589332) (lf 15638241477) (lf 15638241477)) (node (lf 3277107) (lf 1062940778772791334) (lf 3277107) (lf 3277107))) (node (node (lf 14698127515) (lf 9150449830861283524624) (lf 14698127515) (lf 14698127515)) (node (lf 1663171) (lf 9298276004821570879540) (lf 1663171) (lf 1663171)) (node (lf 7584211051) (lf 108860778528828) (lf 7584211051) (lf 7584211051)) (node (lf 3408241) (lf 1062977062656868412) (lf 3408241) (lf 3408241))) (node (node (lf 1400995) (lf 113254932774936) (lf 1400995) (lf 1400995)) (node (lf 16040714383) (lf 138546787287112) (lf 16040714383) (lf 16040714383)) (node (lf 141303956054201) (lf 801717707270930444) (lf 141303956054201) (lf 141303956054201)) (lf 107215269134360))) (node (node (node (lf 13624254603) (lf 98966986162228) (lf 13624254603) (lf 13624254603)) (node (lf 102816485367955) (lf 9150566931048665137180) (lf 102816485367955) (lf 102816485367955)) (node (lf 12839492372788570325020) (lf 101161445589048) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 3326221) (lf 1062968269248233492) (lf 3326221) (lf 3326221))) (node (node (lf 5570207763) (lf 117660831318102) (lf 5570207763) (lf 5570207763)) (node (lf 102816283967642) (lf 95663149350958) (lf 102816283967642) (lf 102816283967642)) (node (lf 1908841) (lf 101164197019684) (lf 1908841) (lf 1908841)) (node (lf 3260741) (lf 8117450195821876772914) (lf 3260741) (lf 3260741))) (node (node (lf 85837127663781805736280084) (lf 85766739034136) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217785703672605851654) (lf 1135009369000869946) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1657395039200723052) (lf 990900778800218182) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3539321) (lf 8707809066472044118084) (lf 3539321) (lf 3539321))) (node (node (lf 162734700691494) (lf 138546787516440) (lf 162734700691494) (lf 162734700691494)) (node (lf 1089990970752647314) (lf 119854284357708) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980598971) (lf 7748515293456293724172) (lf 16980598971) (lf 16980598971)) (lf 774708756574732316)))) (node (node (node (node (lf 1597575) (lf 810742501865848876) (lf 1597575) (lf 1597575)) (node (lf 33538124898317) (lf 6862999529118679597084) (lf 33538124898317) (lf 33538124898317)) (node (lf 119311441748119) (lf 120955406639196) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105067180253) (lf 990868891620835340) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 95118293049483) (lf 1135009371618508858) (lf 95118293049483) (lf 95118293049483)) (node (lf 33538661720085) (lf 837764093523214380) (lf 33538661720085) (lf 33538661720085)) (node (lf 106994141370981130044981282) (lf 118760812568650) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440927) (lf 1062950674377408548) (lf 3440927) (lf 3440927))) (node (node (lf 810733704834072708) (lf 79170474541072) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723839311901) (lf 9150422829054728552500) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906726091) (lf 1062940780652232742) (lf 15906726091) (lf 15906726091)) (node (lf 3342675) (lf 8707773031077955321912) (lf 3342675) (lf 3342675))) (node (node (lf 221199) (lf 95663149137944) (lf 221199) (lf 221199)) (node (lf 99740291233317385788735498) (lf 1116998268757835840) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 112434676557187077582258228) (lf 1062977064535949416) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (node (lf 774708755769425936) (lf 990910678834053194) (lf 774708755769425936) (lf 774708755769425936)))) (node (node (node (lf 13221568645) (lf 107213927350316) (lf 13221568645) (lf 13221568645)) (node (lf 11142328850567594852366) (lf 864776895462899740) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121510733439179) (lf 1062926485121916940) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138689183988937637950) (lf 7231952420594004721684) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 9731956875) (lf 13086916680) (lf 9731956875) (lf 9731956875)) (node (lf 135252279705766) (lf 981879282807144492) (lf 135252279705766) (lf 135252279705766)) (node (lf 1876069) (lf 76974941241356) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 990907372917112868) (lf 3162411) (lf 3162411))) (node (node (lf 10330428900450345598996) (lf 7084360451406527102992) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11806492703664705601568) (lf 1116991671688069172) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 110016824881924623630434348) (lf 97865662627890) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3318163) (lf 1062960569982206012) (lf 3318163) (lf 3318163))) (node (node (lf 4362346513) (lf 927847081589604376) (lf 4362346513) (lf 4362346513)) (node (lf 12249124504285601153092) (lf 5637767240) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2039929) (lf 118756651335692) (lf 2039929) (lf 2039929)) (node (lf 89619862257680) (lf 1062964968565866578) (lf 89619862257680) (lf 89619862257680)))) (node (node (node (lf 79174032212100) (lf 95668451278894) (lf 79174032212100) (lf 79174032212100)) (node (lf 12886327468) (lf 85769423781916) (lf 12886327468) (lf 12886327468)) (node (lf 68725718605909) (lf 14496292900) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105597) (lf 7453376399873705295892) (lf 2105597) (lf 2105597))) (node (node (lf 149535729000460) (lf 113262784806990) (lf 149535729000460) (lf 149535729000460)) (node (lf 16711622837) (lf 981879284283686956) (lf 16711622837) (lf 16711622837)) (node (lf 7449927719) (lf 882786899952435220) (lf 7449927719) (lf 7449927719)) (node (lf 3244349) (lf 1044928579018129450) (lf 3244349) (lf 3244349))) (node (node (lf 14698373275) (lf 1134986279256653840) (lf 14698373275) (lf 14698373275)) (node (lf 97926681079912863791333380) (lf 864793390553235514) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449731119) (lf 120955406614588) (lf 7449731119) (lf 7449731119)) (node (lf 3506545) (lf 7748524331441874059332) (lf 3506545) (lf 3506545))) (node (node (lf 1368103) (lf 7516815384) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 136347495825480) (lf 1728595) (lf 1728595)) (node (lf 1153058410315055288) (lf 7453313345080875483148) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 113260637044760))) (node (node (node (lf 13624369291) (lf 1135006073083625524) (lf 13624369291) (lf 13624369291)) (node (lf 1482805) (lf 783720897994670124) (lf 1482805) (lf 1482805)) (node (lf 16980353181) (lf 107758515421244) (lf 16980353181) (lf 16980353181)) (node (lf 3457297) (lf 8707908119275567382548) (lf 3457297) (lf 3457297))) (node (node (lf 12013707411) (lf 119859854573658) (lf 12013707411) (lf 12013707411)) (node (lf 1126002723126591642) (lf 927837185985052718) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 66528037642313) (lf 111059801817124) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293511) (lf 1044953872751984690) (lf 3293511) (lf 3293511))) (node (node (lf 121506572230797) (lf 963856087935844376) (lf 121506572230797) (lf 121506572230797)) (node (lf 127008023044231) (lf 1116994970223247418) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852679251) (lf 118760812904522) (lf 7852679251) (lf 7852679251)) (node (lf 3391869) (lf 1062968272469459012) (lf 3391869) (lf 3391869))) (node (node (lf 32438747488267) (lf 6862963500321660567580) (lf 32438747488267) (lf 32438747488267)) (node (lf 64327135158341) (lf 981902372551442516) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846250171) (lf 8707745985290935238668) (lf 16846250171) (lf 16846250171)) (lf 878300893853155356))))) (node (node (node (node (node (lf 90119) (lf 85767007526940) (lf 90119) (lf 90119)) (node (lf 102815948431499) (lf 774704903452196892) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327672045589) (lf 138546787516500) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727732084797) (lf 8560199054298754662412) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 24740957921293) (lf 107214866546746) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538661834773) (lf 9150368781461153497132) (lf 33538661834773) (lf 33538661834773)) (node (lf 1810649) (lf 909834883244310596) (lf 1810649) (lf 1810649)) (node (lf 3326229) (lf 118758664650788) (lf 3326229) (lf 3326229))) (node (node (lf 14161240211) (lf 138551552344176) (lf 14161240211) (lf 14161240211)) (node (lf 33539064504365) (lf 981880382318870574) (lf 33539064504365) (lf 33539064504365)) (node (lf 136355080093924) (lf 129751499767844) (lf 136355080093924) (lf 136355080093924)) (node (lf 3162443) (lf 990893079265771576) (lf 3162443) (lf 3162443))) (node (node (lf 720662262378037388) (lf 810742494416699416) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 57729259987013) (lf 105558754000960) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577880275) (lf 990907375869984850) (lf 16577880275) (lf 16577880275)) (node (lf 3539325) (lf 8707908145663846449220) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1597587) (lf 107213927022636) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 810733702350274588) (lf 59926403915789) (lf 59926403915789)) (node (lf 1108004270019068054) (lf 76972189581324) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1153060609606910172) (lf 828743699055018004) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 702640716170477700) (lf 107215269232704) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12349513906) (lf 9297996777246626889772) (lf 12349513906) (lf 12349513906)) (node (lf 1876131) (lf 1062964968028889170) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 120952453562404) (lf 3195173) (lf 3195173))) (node (node (lf 98966516703364) (lf 1134986279256260624) (lf 98966516703364) (lf 98966516703364)) (node (lf 95509714830349899919687724) (lf 864790092018352180) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 16846250155) (lf 891806193835098154) (lf 16846250155) (lf 16846250155)) (node (lf 3424599) (lf 990893080876646456) (lf 3424599) (lf 3424599))) (node (node (lf 1319063) (lf 98961684070424) (lf 1319063) (lf 1319063)) (node (lf 8634058124478159274122) (lf 963875879145603136) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147495) (lf 7231790286609372577804) (lf 8121147495) (lf 8121147495)) (node (lf 864780748316999696) (lf 8707854105766852788298) (lf 864780748316999696) (lf 864780748316999696)))) (node (node (node (lf 4765048839) (lf 810743601377476654) (lf 4765048839) (lf 4765048839)) (node (lf 11745419407) (lf 85767007830044) (lf 11745419407) (lf 11745419407)) (node (lf 138003542139035) (lf 945837291984273428) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056431) (lf 118757188403220) (lf 2056431) (lf 2056431))) (node (node (lf 13892706443) (lf 113262784528460) (lf 13892706443) (lf 13892706443)) (node (lf 4362543157) (lf 94563637755948) (lf 4362543157) (lf 4362543157)) (node (lf 7852630117) (lf 118756652154892) (lf 7852630117) (lf 7852630117)) (node (lf 3440941) (lf 1044956066809085988) (lf 3440941) (lf 3440941))) (node (node (lf 3959660571) (lf 810727105280507920) (lf 3959660571) (lf 3959660571)) (node (lf 1597507) (lf 98963563380788) (lf 1597507) (lf 1597507)) (node (lf 138554371817700) (lf 945857085945036856) (lf 138554371817700) (lf 138554371817700)) (node (lf 3342691) (lf 120960775323708) (lf 3342691) (lf 3342691))) (node (node (lf 1319057) (lf 5100863512) (lf 1319057) (lf 1319057)) (node (lf 12322920488879339945998) (lf 138546787221576) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13872528070710259417144) (lf 747674507984289804) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 94568939094040) (lf 129756868542572) (lf 94568939094040) (lf 94568939094040)))) (node (node (node (lf 9664798852) (lf 107214463893556) (lf 9664798852) (lf 9664798852)) (node (lf 63225878437907) (lf 9150512887853136592924) (lf 63225878437907) (lf 63225878437907)) (node (lf 68725718556749) (lf 1062940778773078054) (lf 68725718556749) (lf 68725718556749)) (node (lf 3162371) (lf 972892978165727252) (lf 3162371) (lf 3162371))) (node (node (lf 10805715085) (lf 10939662420) (lf 10805715085) (lf 10805715085)) (node (lf 33539064487979) (lf 810743596075876398) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638257831) (lf 990873291009523732) (lf 15638257831) (lf 15638257831)) (node (lf 3440961) (lf 828760195756130354) (lf 3440961) (lf 3440961))) (node (node (lf 51129237069837) (lf 981863889644453904) (lf 51129237069837) (lf 51129237069837)) (node (lf 125357547602052) (lf 102262098165818) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040714415) (lf 945863683014803524) (lf 16040714415) (lf 16040714415)) (node (lf 3252619) (lf 8117477227315245695044) (lf 3252619) (lf 3252619))) (node (node (lf 15503515783) (lf 1117005965339246616) (lf 15503515783) (lf 15503515783)) (node (lf 102158438020456222141603906) (lf 117653516222540) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389615707) (lf 909804095509331980) (lf 8389615707) (lf 8389615707)) (lf 117660831105048)))) (node (node (node (node (lf 1138821) (lf 107212853379100) (lf 1138821) (lf 1138821)) (node (lf 8633859947400709554314) (lf 9150359765465805717532) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1761367) (lf 9127583780) (lf 1761367) (lf 1761367)) (node (lf 68726792364093) (lf 945832895347048460) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 42334217805837) (lf 107214866645050) (lf 42334217805837) (lf 42334217805837)) (node (lf 64324987412501) (lf 810742496027377708) (lf 64324987412501) (lf 64324987412501)) (node (lf 2105561) (lf 1044942872669577284) (lf 2105561) (lf 2105561)) (node (lf 3473689) (lf 882803388063301668) (lf 3473689) (lf 3473689))) (node (node (lf 29139004497941) (lf 783705503086870544) (lf 29139004497941) (lf 29139004497941)) (node (lf 68723570860077) (lf 1116988373153480750) (lf 68723570860077) (lf 68723570860077)) (node (lf 16644907236) (lf 91268592402470) (lf 16644907236) (lf 16644907236)) (node (lf 3359055) (lf 7453367412465659838520) (lf 3359055) (lf 3359055))) (node (node (lf 990878240020267148) (lf 927836086473162776) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 180326886875204) (lf 1116998268757803072) (lf 180326886875204) (lf 180326886875204)) (node (lf 16309182643) (lf 120960775684188) (lf 16309182643) (lf 16309182643)) (node (lf 3441023) (lf 972892981521170502) (lf 3441023) (lf 3441023)))) (node (node (node (lf 2483134469) (lf 927848737165393964) (lf 2483134469) (lf 2483134469)) (node (lf 11611234445) (lf 837755297430192156) (lf 11611234445) (lf 11611234445)) (node (lf 16644776150) (lf 882782499154460684) (lf 16644776150) (lf 16644776150)) (node (lf 1056887) (lf 990873288056274964) (lf 1056887) (lf 1056887))) (node (node (lf 774704907479523460) (lf 981891934036115520) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416606375) (lf 864785693971841068) (lf 12416606375) (lf 12416606375)) (node (lf 1892515) (lf 1044956066809110620) (lf 1892515) (lf 1892515)) (node (lf 3326245) (lf 909834881834975268) (lf 3326245) (lf 3326245))) (node (node (lf 1237139) (lf 702640711807500304) (lf 1237139) (lf 1237139)) (node (lf 516155) (lf 927840484519903284) (lf 516155) (lf 516155)) (node (lf 68726792478765) (lf 1062942979675488298) (lf 68726792478765) (lf 68726792478765)) (node (lf 3440987) (lf 945863679390810172) (lf 3440987) (lf 3440987))) (node (node (lf 1237135) (lf 864793387331960856) (lf 1237135) (lf 1237135)) (node (lf 59929625469003) (lf 1135012667535818816) (lf 59929625469003) (lf 59929625469003)) (node (lf 16712130775) (lf 8559955859918876213260) (lf 16712130775) (lf 16712130775)) (node (lf 107212048007184) (lf 1044953874899468370) (lf 107212048007184) (lf 107212048007184)))) (node (node (node (lf 13355786375) (lf 107214061240366) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971407) (lf 981870486714122268) (lf 131403384971407) (lf 131403384971407)) (node (lf 1126020867820241098) (lf 91265840758820) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8658067577) (lf 81371645575188) (lf 8658067577) (lf 8658067577))) (node (node (lf 7600842263877932630150) (lf 10939662412) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120639541) (lf 1135001672419475500) (lf 8120639541) (lf 8120639541)) (node (lf 7852564517) (lf 76974941700108) (lf 7852564517) (lf 7852564517)) (node (lf 3506479) (lf 127551134302244) (lf 3506479) (lf 3506479))) (node (node (lf 10537361555) (lf 864770298393133072) (lf 10537361555) (lf 10537361555)) (node (lf 680003) (lf 9150566944242804670516) (lf 680003) (lf 680003)) (node (lf 1135037413930598572) (lf 1062950676256882744) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3342701) (lf 1044956066809086012) (lf 3342701) (lf 3342701))) (node (node (lf 352291) (lf 7516782616) (lf 352291) (lf 352291)) (node (lf 13893197967) (lf 119852807913544) (lf 13893197967) (lf 13893197967)) (node (lf 136905775325369) (lf 8560054939110678544396) (lf 136905775325369) (lf 136905775325369)) (node (lf 98966985670680) (lf 1062977063193772136) (lf 98966985670680) (lf 98966985670680)))) (node (node (node (lf 9597722763) (lf 963869287243235380) (lf 9597722763) (lf 9597722763)) (node (lf 12550840499) (lf 1134992876326518812) (lf 12550840499) (lf 12550840499)) (node (lf 12839492372788973043788) (lf 118758665084970) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3178765) (lf 945837293393559572) (lf 3178765) (lf 3178765))) (node (node (lf 1319057) (lf 138551552344148) (lf 1319057) (lf 1319057)) (node (lf 138001260109995) (lf 864786791067549742) (lf 138001260109995) (lf 138001260109995)) (node (lf 16577781927) (lf 91268592222244) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 990889780730888242) (lf 3547567) (lf 3547567))) (node (node (lf 51131384569869) (lf 774704900767711256) (lf 51131384569869) (lf 51131384569869)) (node (lf 56630151028807) (lf 981886979388571706) (lf 56630151028807) (lf 56630151028807)) (node (lf 13577380161132323242088) (lf 1062957273326649412) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3449251) (lf 972892981386952772) (lf 3449251) (lf 3449251))) (node (node (lf 7046897703) (lf 136347495596056) (lf 7046897703) (lf 7046897703)) (node (lf 1089990970954113218) (lf 138546787287116) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980599027) (lf 1062926485121630220) (lf 16980599027) (lf 16980599027)) (lf 136350381572120)))) (node (node (node (node (lf 1138823) (lf 1116999920441557020) (lf 1138823) (lf 1138823)) (node (lf 33538124898341) (lf 7600842270470639566876) (lf 33538124898341) (lf 33538124898341)) (node (lf 12618104422856248573974) (lf 111059801989194) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852675792889672121417788) (lf 118756651991052) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 81000834017453136196747268) (lf 102265521045562) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 31339638464533) (lf 9150395803058917769260) (lf 31339638464533) (lf 31339638464533)) (node (lf 942181) (lf 990900776048754758) (lf 942181) (lf 942181)) (node (lf 3473693) (lf 101159096746020) (lf 3473693) (lf 3473693))) (node (node (lf 83418980840616371454885892) (lf 79169669234704) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 68723839311925) (lf 837768491838160948) (lf 68723839311925) (lf 68723839311925)) (node (lf 7181262891) (lf 118758396985382) (lf 7181262891) (lf 7181262891)) (node (lf 3539279) (lf 882806689819557944) (lf 3539279) (lf 3539279))) (node (node (lf 270351) (lf 1116987273641295896) (lf 270351) (lf 270351)) (node (lf 99740291233317385855918146) (lf 963875879145537600) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 66528305913909) (lf 1044956068956667996) (lf 66528305913909) (lf 66528305913909)) (node (lf 107212047581200) (lf 972892981789605962) (lf 107212047581200) (lf 107212047581200)))) (node (node (node (lf 4630814725) (lf 981879287706239020) (lf 4630814725) (lf 4630814725)) (node (lf 129753983303820) (lf 9150422815860589019164) (lf 129753983303820) (lf 129753983303820)) (node (lf 104576584825608357357961290) (lf 118756651819020) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007727) (lf 972875385979420692) (lf 1007727) (lf 1007727))) (node (node (lf 3154255887) (lf 1135014321366990912) (lf 3154255887) (lf 3154255887)) (node (lf 16577405095) (lf 927836086473392172) (lf 16577405095) (lf 16577405095)) (node (lf 1990851) (lf 747674513084563468) (lf 1990851) (lf 1990851)) (node (lf 3424553) (lf 107759924707364) (lf 3424553) (lf 3424553))) (node (node (lf 1761431) (lf 774698306382430224) (lf 1761431) (lf 1761431)) (node (lf 11806208975238779568160) (lf 1116991671688036404) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 62129722466349) (lf 118759202291762) (lf 62129722466349) (lf 62129722466349)) (node (lf 3244381) (lf 1062957271447273532) (lf 3244381) (lf 3244381))) (node (node (lf 4362346525) (lf 1135009369000722456) (lf 4362346525) (lf 4362346525)) (node (lf 51132458639373) (lf 1135012667536048192) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577781975) (lf 76969840771084) (lf 16577781975) (lf 16577781975)) (node (lf 963859940119330832) (lf 8707854110164899299410) (lf 963859940119330832) (lf 963859940119330832)))) (node (node (node (lf 13355901063) (lf 107214061338670) (lf 13355901063) (lf 13355901063)) (node (lf 11745468561) (lf 927827290380402716) (lf 11745468561) (lf 11745468561)) (node (lf 1126020317460381850) (lf 107758515421220) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8658034753) (lf 8117450179329202356244) (lf 8658034753) (lf 8658034753))) (node (node (lf 149534722342924) (lf 113262784577614) (lf 149534722342924) (lf 149534722342924)) (node (lf 66524816023577) (lf 94565516869676) (lf 66524816023577) (lf 66524816023577)) (node (lf 15906676933) (lf 801722106659618836) (lf 15906676933) (lf 15906676933)) (node (lf 3359035) (lf 828755793951522858) (lf 3359035) (lf 3359035))) (node (node (lf 12550627475) (lf 9298023783451228373008) (lf 12550627475) (lf 12550627475)) (node (lf 1728707) (lf 864793387868880954) (lf 1728707) (lf 1728707)) (node (lf 7584211047) (lf 111059801817148) (lf 7584211047) (lf 7584211047)) (node (lf 3441009) (lf 127551134302268) (lf 3441009) (lf 3441009))) (node (node (lf 1466531) (lf 5637767192) (lf 1466531) (lf 1466531)) (node (lf 1071970524325265550) (lf 117655261069384) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 136904835801273) (lf 828739301277106188) (lf 136904835801273) (lf 136904835801273)) (lf 13086818328))) (node (node (node (lf 11476787339) (lf 107214464221236) (lf 11476787339) (lf 11476787339)) (node (lf 12550824083) (lf 1116978477548830748) (lf 12550824083) (lf 12550824083)) (node (lf 16980353243) (lf 882806688410271800) (lf 16980353243) (lf 16980353243)) (node (lf 3375377) (lf 118757188861972) (lf 3375377) (lf 3375377))) (node (node (lf 5570453523) (lf 1117010366271782998) (lf 5570453523) (lf 5570453523)) (node (lf 137451504287914) (lf 95665028399150) (lf 137451504287914) (lf 137451504287914)) (node (lf 7584161895) (lf 9127297060) (lf 7584161895) (lf 7584161895)) (node (lf 3293509) (lf 882803391284674610) (lf 3293509) (lf 3293509))) (node (node (lf 85837127663781805736280076) (lf 85767007469592) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217821735768159698950) (lf 102262098264122) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1657395039200723048) (lf 1062958372838277190) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3187075) (lf 945863681672626244) (lf 3187075) (lf 3187075))) (node (node (lf 162734700691492) (lf 1135043453861691416) (lf 162734700691492) (lf 162734700691492)) (node (lf 51132995625029) (lf 136347495825484) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315739) (lf 972885281047347212) (lf 16846315739) (lf 16846315739)) (lf 878296495806578716)))) (node (node (node (node (lf 1204363) (lf 878300894926897196) (lf 1204363) (lf 1204363)) (node (lf 59927477723179) (lf 7084360458003596869660) (lf 59927477723179) (lf 59927477723179)) (node (lf 135804250415303) (lf 127552476479583) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224653533) (lf 8707908114877520871436) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 86321394720901) (lf 1135014320964337722) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325524299813) (lf 837764093791649836) (lf 64325524299813) (lf 64325524299813)) (node (lf 1892581) (lf 990902975072010314) (lf 1892581) (lf 1892581)) (node (lf 3473695) (lf 101162854842404) (lf 3473695) (lf 3473695))) (node (node (lf 85771907383428) (lf 963849490866044944) (lf 85771907383428) (lf 85771907383428)) (node (lf 33538661785629) (lf 9297996781644673400884) (lf 33538661785629) (lf 33538661785629)) (node (lf 15906726059) (lf 91268592861222) (lf 15906726059) (lf 15906726059)) (node (lf 3391829) (lf 8117513249515194957880) (lf 3391829) (lf 3391829))) (node (node (lf 188431) (lf 1135002771930857496) (lf 188431) (lf 188431)) (node (lf 1053962173398212802) (lf 1135012667535753280) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 112434528969722038816768052) (lf 127552476577896) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 878296495001272336) (lf 1044953874362597450) (lf 878296495001272336) (lf 878296495001272336)))) (node (node (node (lf 10000375941) (lf 1116987276527599660) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567594819598) (lf 864776895999770652) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 138003542139091) (lf 81370236092436) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105595) (lf 7748461254658811691028) (lf 2105595) (lf 2105595))) (node (node (lf 9731956871) (lf 117660831105096) (lf 9731956871) (lf 9731956871)) (node (lf 135252279705750) (lf 94565516771372) (lf 135252279705750) (lf 135252279705750)) (node (lf 7315726437) (lf 882782501905924108) (lf 7315726437) (lf 7315726437)) (node (lf 3244331) (lf 115456506216484) (lf 3244331) (lf 3244331))) (node (node (lf 1261038683667218452) (lf 810727102596153360) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 11806492703664705568800) (lf 1135006070465986612) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 110016824868412175078228012) (lf 101164197052472) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3514795) (lf 111058459639868) (lf 3514795) (lf 3514795))) (node (node (lf 10805813393) (lf 105558753935384) (lf 10805813393) (lf 10805813393)) (node (lf 12249124504285601153036) (lf 117653516157000) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13872528070710259515496) (lf 990868890009763852) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 107212048302096) (lf 1044956074325377116) (lf 107212048302096) (lf 107212048302096)))) (node (node (node (lf 79174032212100) (lf 1116988376039227438) (lf 79174032212100) (lf 79174032212100)) (node (lf 11678351504) (lf 1116978477548535836) (lf 11678351504) (lf 11678351504)) (node (lf 51133398294557) (lf 120952655151140) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050817) (lf 7748524305053594992660) (lf 17249050817) (lf 17249050817))) (node (node (lf 9731956877) (lf 1117005970372755534) (lf 9731956877) (lf 9731956877)) (node (lf 16711688377) (lf 1116987273641852972) (lf 16711688377) (lf 16711688377)) (node (lf 6912794663) (lf 891794099207192596) (lf 6912794663) (lf 6912794663)) (node (lf 3277117) (lf 1062942977796046890) (lf 3277117) (lf 3277117))) (node (node (lf 8043618171440365453450) (lf 79170474967056) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 97926681115941660810297348) (lf 9150449853951027707962) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040943823) (lf 127552476479548) (lf 16040943823) (lf 16040943823)) (node (lf 3539313) (lf 8117459212916736180292) (lf 3539313) (lf 3539313))) (node (node (lf 3154436103) (lf 136347495530520) (lf 3154436103) (lf 3154436103)) (node (lf 50033618231379) (lf 138546787516488) (lf 50033618231379) (lf 50033618231379)) (node (lf 1121531562716496056) (lf 972878683977482252) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 113262784528408))) (node (node (node (lf 13624500363) (lf 1135006070465912884) (lf 13624500363) (lf 13624500363)) (node (lf 33538930286643) (lf 783720898263105580) (lf 33538930286643) (lf 33538930286643)) (node (lf 138553297944732) (lf 111057050353724) (lf 138553297944732) (lf 138553297944732)) (node (lf 3490065) (lf 1044916485195890708) (lf 3490065) (lf 3490065))) (node (node (lf 14161191059) (lf 1117012565295038554) (lf 14161191059) (lf 14161191059)) (node (lf 35738222026805) (lf 95663149383726) (lf 35738222026805) (lf 35738222026805)) (node (lf 8121098345) (lf 115457848393764) (lf 8121098345) (lf 8121098345)) (node (lf 3342663) (lf 118759202127922) (lf 3342663) (lf 3342663))) (node (node (lf 88521223348365) (lf 981870486713761816) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035945575865442498) (lf 1135009369001164858) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852679219) (lf 990902977823473738) (lf 7852679219) (lf 7852679219)) (node (lf 3416479) (lf 118760410087492) (lf 3416479) (lf 3416479))) (node (node (lf 90068884478223274941366282) (lf 7084324429206577840156) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 46734814781461) (lf 117655261069396) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846119099) (lf 882782500563746828) (lf 16846119099) (lf 16846119099)) (lf 837759151358033948))))) (node (node (node (node (node (lf 155659) (lf 85767007789084) (lf 155659) (lf 155659)) (node (lf 129205167038635) (lf 7895981168451274506268) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327135043605) (lf 1135043453861691504) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329366109) (lf 8707773006888699510796) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 42333143965709) (lf 102265520750650) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325524299827) (lf 6862999537914772619308) (lf 64325524299827) (lf 64325524299827)) (node (lf 17248788697) (lf 945863680263340100) (lf 17248788697) (lf 17248788697)) (node (lf 3375385) (lf 1062942977795899428) (lf 3375385) (lf 3375385))) (node (node (lf 14161436819) (lf 1135043458626453624) (lf 14161436819) (lf 14161436819)) (node (lf 33539064504349) (lf 95665028497454) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638249700) (lf 9127755812) (lf 15638249700) (lf 15638249700)) (node (lf 3260747) (lf 1062950674377441336) (lf 3260747) (lf 3260747))) (node (node (lf 8117288054694580748428) (lf 864785690750451736) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1477237857281687620) (lf 963875879145504832) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16577880243) (lf 1044950571398529106) (lf 16577880243) (lf 16577880243)) (node (lf 3359103) (lf 1044942873474957380) (lf 3359103) (lf 3359103)))) (node (node (node (lf 7158066364012550996100) (lf 94568939356204) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59927477723149) (lf 9150395794262824747036) (lf 59927477723149) (lf 59927477723149)) (node (lf 1108004270018969750) (lf 801717705861644300) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 139105000063196) (lf 81367887282196) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 774698310208405636) (lf 927848738507571264) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101167217918100) (lf 864785691287486508) (lf 101167217918100) (lf 101167217918100)) (node (lf 1925351) (lf 120960775348316) (lf 1925351) (lf 1925351)) (node (lf 3227941) (lf 127550328635428) (lf 3227941) (lf 3227941))) (node (node (lf 1237015) (lf 6346382602065745772560) (lf 1237015) (lf 1237015)) (node (lf 95509714816837451367415836) (lf 9150449850652492824628) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15772246187) (lf 118758665420842) (lf 15772246187) (lf 15772246187)) (node (lf 3490135) (lf 8707908139066776682552) (lf 3490135) (lf 3490135))) (node (node (lf 1319055) (lf 98963563118616) (lf 1319055) (lf 1319055)) (node (lf 51132458688581) (lf 981890277923520576) (lf 51132458688581) (lf 51132458688581)) (node (lf 8121147479) (lf 7748299120674179547148) (lf 8121147479) (lf 8121147479)) (node (lf 878307490117713936) (lf 990902976481296458) (lf 878307490117713936) (lf 878307490117713936)))) (node (node (node (lf 9597689991) (lf 837765199141748782) (lf 9597689991) (lf 9597689991)) (node (lf 16040452263) (lf 927827290380369948) (lf 16040452263) (lf 16040452263)) (node (lf 138003407855819) (lf 118757188689940) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023663) (lf 990873288056471572) (lf 2023663) (lf 2023663))) (node (node (lf 11745222791) (lf 13086916684) (lf 11745222791) (lf 11745222791)) (node (lf 35737953542169) (lf 963864884029259820) (lf 35737953542169) (lf 35737953542169)) (node (lf 7315693637) (lf 990868892963012620) (lf 7315693637) (lf 7315693637)) (node (lf 3506477) (lf 1062970465587003428) (lf 3506477) (lf 3506477))) (node (node (lf 6107144219) (lf 9150395787665754980368) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 1116991671688134708) (lf 565315) (lf 565315)) (node (lf 1135037413930598572) (lf 118759604944952) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3178861) (lf 127557845188668) (lf 3178861) (lf 3178861))) (node (node (lf 1581217) (lf 5637734424) (lf 1581217) (lf 1581217)) (node (lf 12322920488879339913230) (lf 113255335444552) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13872528070710125199416) (lf 6789167508031340363788) (lf 13872528070710125199416) (lf 13872528070710125199416)) (node (lf 107213926793240) (lf 8707908158857985982556) (lf 107213926793240) (lf 107213926793240)))) (node (node (node (lf 2885787659) (lf 98966985867316) (lf 2885787659) (lf 2885787659)) (node (lf 11289920815357093109794) (lf 981870486714220572) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 51132995575837) (lf 828755796300333098) (lf 51132995575837) (lf 51132995575837)) (node (lf 3187075) (lf 8117513229723985657876) (lf 3187075) (lf 3187075))) (node (node (lf 10805715085) (lf 13087146068) (lf 10805715085) (lf 10805715085)) (node (lf 94905178124558541550665754) (lf 9150395804158429397038) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040911047) (lf 1044916486538067988) (lf 16040911047) (lf 16040911047)) (node (lf 3473729) (lf 882803388063383602) (lf 3473729) (lf 3473729))) (node (node (lf 33537050976269) (lf 79172354080784) (lf 33537050976269) (lf 33537050976269)) (node (lf 125357547602052) (lf 1135009369000837178) (lf 125357547602052) (lf 125357547602052)) (node (lf 1076488969238724782) (lf 118760410251332) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3375481) (lf 8560199085085080240196) (lf 3375481) (lf 3375481))) (node (node (lf 1035923583015338118) (lf 117653516222488) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 102158438002440724053245970) (lf 119852807913548) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389615675) (lf 118756651532300) (lf 8389615675) (lf 8389615675)) (lf 119859854393368)))) (node (node (node (node (lf 1204357) (lf 963877533110681628) (lf 1204357) (lf 1204357)) (node (lf 8633913990596238000266) (lf 9297933718055750565916) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 47834326425623) (lf 101164197339192) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852675792889672658419804) (lf 990910674673303564) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 80999653353768227677749252) (lf 963872585778118714) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538930286629) (lf 7600869300864496861228) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777825) (lf 1062957271447494724) (lf 1777825) (lf 1777825)) (node (lf 3490073) (lf 118759201587236) (lf 3490073) (lf 3490073))) (node (node (lf 46731190542357) (lf 810727101253746704) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723570860061) (lf 9298276001523035996206) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925227) (lf 882796795557085222) (lf 1925227) (lf 1925227)) (node (lf 3408207) (lf 7748515317645549535288) (lf 3408207) (lf 3408207))) (node (node (lf 990879889489035404) (lf 94563637493784) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1663051) (lf 1135012667535720512) (lf 1663051) (lf 1663051)) (node (lf 1126035163082014898) (lf 127557845450856) (lf 1126035163082014898) (lf 1126035163082014898)) (node (lf 3506559) (lf 8117513257211776352326) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4630618117) (lf 107213927120940) (lf 4630618117) (lf 4630618117)) (node (lf 15906218155) (lf 837755297698627612) (lf 15906218155) (lf 15906218155)) (node (lf 1794139) (lf 891789698409218060) (lf 1794139) (lf 1794139)) (node (lf 1056879) (lf 1044916484390027284) (lf 1056879) (lf 1056879))) (node (node (lf 1171471) (lf 105564055928896) (lf 1171471) (lf 1171471)) (node (lf 12416606359) (lf 9150449846254446313516) (lf 12416606359) (lf 12416606359)) (node (lf 1990891) (lf 1062970465587028060) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 990899676335603748) (lf 3162407) (lf 3162407))) (node (node (lf 14429642899) (lf 702640712344371216) (lf 14429642899) (lf 14429642899)) (node (lf 516143) (lf 98961684234292) (lf 516143) (lf 516143)) (node (lf 62129722662989) (lf 828760197098307634) (lf 62129722662989) (lf 62129722662989)) (node (lf 3490139) (lf 118760409694268) (lf 3490139) (lf 3490139))) (node (node (lf 87971266216078) (lf 102259413696536) (lf 87971266216078) (lf 87971266216078)) (node (lf 51132458688525) (lf 963875880890449984) (lf 51132458688525) (lf 51132458688525)) (node (lf 2040055) (lf 666609718449569804) (lf 2040055) (lf 2040055)) (node (lf 927848735286345744) (lf 1062968273408983122) (lf 927848735286345744) (lf 927848735286345744)))) (node (node (node (lf 11208351879) (lf 95668450983982) (lf 11208351879) (lf 11208351879)) (node (lf 131403384938639) (lf 85769423749148) (lf 131403384938639) (lf 131403384938639)) (node (lf 990912328639266970) (lf 93464864047140) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 8658067569) (lf 7305793440084505690132) (lf 8658067569) (lf 8658067569))) (node (node (lf 1187857) (lf 13087146060) (lf 1187857) (lf 1187857)) (node (lf 66524279119897) (lf 927836086876094508) (lf 66524279119897) (lf 66524279119897)) (node (lf 6778560549) (lf 81372987555860) (lf 6778560549) (lf 6778560549)) (node (lf 3162419) (lf 129750157590564) (lf 3162419) (lf 3162419))) (node (node (lf 10537361547) (lf 864770298930003984) (lf 10537361547) (lf 10537361547)) (node (lf 1614019) (lf 1116991671688364084) (lf 1614019) (lf 1614019)) (node (lf 138554371768492) (lf 101164197511224) (lf 138554371768492) (lf 138554371768492)) (node (lf 3285391) (lf 1062970465587003452) (lf 3285391) (lf 3285391))) (node (node (lf 417827) (lf 136347495497752) (lf 417827) (lf 417827)) (node (lf 16040714439) (lf 7516880968) (lf 16040714439) (lf 16040714439)) (node (lf 141303956185305) (lf 8707628891700623392780) (lf 141303956185305) (lf 141303956185305)) (lf 107214463729688))) (node (node (node (lf 10403029131) (lf 963877534721294388) (lf 10403029131) (lf 10403029131)) (node (lf 12148170899) (lf 963856089681149980) (lf 12148170899) (lf 12148170899)) (node (lf 12839352759550854397980) (lf 990885382885965866) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3244301) (lf 990910675210174484) (lf 3244301) (lf 3244301))) (node (node (lf 1543675923) (lf 981902379597906006) (lf 1543675923) (lf 1543675923)) (node (lf 138001260109979) (lf 864786791604420654) (lf 138001260109979) (lf 138001260109979)) (node (lf 15503777959) (lf 93467615510564) (lf 15503777959) (lf 15503777959)) (node (lf 3178821) (lf 1044932977064640562) (lf 3178821) (lf 3178821))) (node (node (lf 85835946946058649289785356) (lf 837755296490422296) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 43435608825863) (lf 102262098198586) (lf 43435608825863) (lf 43435608825863)) (node (lf 13577380161132323242088) (lf 107761267277892) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3473785) (lf 8117513256112264724548) (lf 3473785) (lf 3473785))) (node (node (lf 7046897701) (lf 138546787287064) (lf 7046897701) (lf 7046897701)) (node (lf 981902380672499858) (lf 117655261069388) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980599019) (lf 76973599064076) (lf 16980599019) (lf 16980599019)) (lf 136352529055768)))) (node (node (node (node (lf 1204359) (lf 1135014318951071772) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 783712102706954268) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311441748167) (lf 115457848500306) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852565098911132447113276) (lf 8560280119092047478796) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 81000834017453136398098436) (lf 107214866874426) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 64325255864357) (lf 9297969755648862617644) (lf 64325255864357) (lf 64325255864357)) (node (lf 876647) (lf 1062958370959122502) (lf 876647) (lf 876647)) (node (lf 3490077) (lf 118759604289572) (lf 3490077) (lf 3490077))) (node (node (lf 99516339626131) (lf 79169937670160) (lf 99516339626131) (lf 99516339626131)) (node (lf 35738221912093) (lf 837768492375031860) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040960235) (lf 990883186614173734) (lf 16040960235) (lf 16040960235)) (node (lf 3162451) (lf 7453376419664914595896) (lf 3162451) (lf 3162451))) (node (node (lf 778273) (lf 1135001672419213336) (lf 778273) (lf 778273)) (node (lf 99739700883462732043010058) (lf 981890277923455040) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68727329169461) (lf 1062970467466182748) (lf 68727329169461) (lf 68727329169461)) (node (lf 734172510832263184) (lf 8117513259410799607882) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 9463472261) (lf 981891932693938220) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 9297996768450533867548) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357961242) (lf 990868890211549196) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974959) (lf 801722105317441556) (lf 974959) (lf 974959))) (node (node (lf 5301739535) (lf 13086851144) (lf 5301739535) (lf 5301739535)) (node (lf 12013854871) (lf 94563637723180) (lf 12013854871) (lf 12013854871)) (node (lf 1990819) (lf 765688911594078220) (lf 1990819) (lf 1990819)) (node (lf 3457321) (lf 990902974870536228) (lf 3457321) (lf 3457321))) (node (node (lf 10330428900450345598996) (lf 774698308261478416) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11806492703664705601592) (lf 1135006070465953844) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 68726792233005) (lf 990889783683940402) (lf 68726792233005) (lf 68726792233005)) (node (lf 3277149) (lf 107759924707388) (lf 3277149) (lf 3277149))) (node (node (lf 2214797329) (lf 105557948629016) (lf 2214797329) (lf 2214797329)) (node (lf 59928551661581) (lf 9298276011418640646208) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023655) (lf 882782497342259212) (lf 2023655) (lf 2023655)) (node (lf 981874338628845584) (lf 990907374527807570) (lf 981874338628845584) (lf 981874338628845584)))) (node (node (node (lf 13356032135) (lf 963865988708352046) (lf 13356032135) (lf 13356032135)) (node (lf 12953444497) (lf 85767544733724) (lf 12953444497) (lf 12953444497)) (node (lf 1810525) (lf 108858027065380) (lf 1810525) (lf 1810525)) (node (lf 8657969217) (lf 8560172037099036901396) (lf 8657969217) (lf 8657969217))) (node (node (lf 1224996691971784716) (lf 963883583041880142) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 8120639513) (lf 1135001672419541036) (lf 8120639513) (lf 8120639513)) (node (lf 129757943210180) (lf 828743704423890964) (lf 129757943210180) (lf 129757943210180)) (node (lf 3391803) (lf 8707691958588081111082) (lf 3391803) (lf 3391803))) (node (node (lf 14698111123) (lf 79169938063376) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 864793388137316410) (lf 1613893) (lf 1613893)) (node (lf 7584211023) (lf 115457848393788) (lf 7584211023) (lf 7584211023)) (node (lf 3457393) (lf 129750157590588) (lf 3457393) (lf 3457393))) (node (node (lf 3557138469) (lf 117653516156952) (lf 3557138469) (lf 3557138469)) (node (lf 1695889) (lf 119854284357704) (lf 1695889) (lf 1695889)) (node (lf 1153058410315186392) (lf 7231952416195958210572) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 10939367448))) (node (node (node (lf 13624270987) (lf 1116991671687872547) (lf 13624270987) (lf 13624270987)) (node (lf 16308986035) (lf 1134992876326748188) (lf 16308986035) (lf 16308986035)) (node (lf 14832853149) (lf 909828286174543928) (lf 14832853149) (lf 14832853149)) (node (lf 3408145) (lf 8560280123490093989908) (lf 3408145) (lf 3408145))) (node (node (lf 10134659219) (lf 1135024766928781398) (lf 10134659219) (lf 10134659219)) (node (lf 137451504287898) (lf 1116988373153153070) (lf 137451504287898) (lf 137451504287898)) (node (lf 8121032807) (lf 107761266884644) (lf 8121032807) (lf 8121032807)) (node (lf 3342661) (lf 909824989048946738) (lf 3342661) (lf 3342661))) (node (node (lf 86322065875085) (lf 927827290380009496) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023109831) (lf 1135009369000935482) (lf 127008023109831) (lf 127008023109831)) (node (lf 1657395039200706664) (lf 108860778905670) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3219847) (lf 990910678431400004) (lf 3219847) (lf 3219847))) (node (node (lf 1400875) (lf 6420241642551826022428) (lf 1400875) (lf 1400875)) (node (lf 64327672045651) (lf 138546787516492) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315707) (lf 8117450174931155845132) (lf 16846315707) (lf 16846315707)) (lf 783715955829489692)))) (node (node (node (node (lf 1335435) (lf 837764099630121004) (lf 1335435) (lf 1335435)) (node (lf 59926403964941) (lf 810733699665920028) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311441649815) (lf 129751499767903) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153060609606910172) (lf 1044912087149379596) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 95118293082253) (lf 105564055601216) (lf 95118293082253) (lf 95118293082253)) (node (lf 64325524299797) (lf 837764094328520748) (lf 64325524299797) (lf 64325524299797)) (node (lf 1925349) (lf 1044946171204460618) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 107756703416356) (lf 3490079) (lf 3490079))) (node (node (lf 98966516703378) (lf 981863889643962384) (lf 98966516703378) (lf 98966516703378)) (node (lf 68723570810925) (lf 864790089333997620) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040943819) (lf 828755799051796522) (lf 16040943819) (lf 16040943819)) (node (lf 3424597) (lf 945857084602859576) (lf 3424597) (lf 3424597))) (node (node (lf 778255) (lf 864790088797028376) (lf 778255) (lf 778255)) (node (lf 981897982089117834) (lf 927847081992372288) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 112434676543674628493180980) (lf 129751499833452) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 783715955024183312) (lf 1062968272872112202) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 13221601413) (lf 1116999921515298860) (lf 13221601413) (lf 13221601413)) (node (lf 11745452199) (lf 864776897878818844) (lf 11745452199) (lf 11745452199)) (node (lf 121510733439131) (lf 882786897200971796) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105591) (lf 8117396136133673811988) (lf 2105591) (lf 2105591))) (node (node (lf 11745239183) (lf 119859854393416) (lf 11745239183) (lf 11745239183)) (node (lf 135252279607446) (lf 1116987273641525292) (lf 135252279607446) (lf 135252279607446)) (node (lf 7852597349) (lf 891789701160681484) (lf 7852597349) (lf 7852597349)) (node (lf 3326251) (lf 127557845188644) (lf 3326251) (lf 3326251))) (node (node (lf 1261038684137005078) (lf 810727102864588816) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 12953526433) (lf 9150512901047276126260) (lf 12953526433) (lf 12953526433)) (node (lf 110016824881924623227781164) (lf 882806691161735224) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3162467) (lf 990907372917112892) (lf 3162467) (lf 3162467))) (node (node (lf 12953329821) (lf 105560632983576) (lf 12953329821) (lf 12953329821)) (node (lf 1695823) (lf 119852807848008) (lf 1695823) (lf 1695823)) (node (lf 113643749955258445950943288) (lf 1044912086343516172) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 1116982327450206224) (lf 120960775520348) (lf 1116982327450206224) (lf 1116982327450206224)))) (node (node (node (lf 79174032212100) (lf 1135002774548742190) (lf 79174032212100) (lf 79174032212100)) (node (lf 12886327440) (lf 1134992876326453276) (lf 12886327440) (lf 12886327440)) (node (lf 68725718605901) (lf 129749620613156) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105593) (lf 8117459186528457113620) (lf 2105593) (lf 2105593))) (node (node (lf 1187983) (lf 1135020368882270286) (lf 1187983) (lf 1187983)) (node (lf 136902151184565) (lf 1135001672419770412) (lf 136902151184565) (lf 136902151184565)) (node (lf 16040927463) (lf 909808497716707348) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 93466273480746) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 981863889644388368) (lf 1286173) (lf 1286173)) (node (lf 97926681115943859833552900) (lf 9298023806540972556346) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040943791) (lf 129751499767868) (lf 16040943791) (lf 16040943791)) (node (lf 3178869) (lf 8707755023276515573828) (lf 3178869) (lf 3178869))) (node (node (lf 10847144907794593103878) (lf 138546787221528) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 63228026200147) (lf 1135043453861691464) (lf 63228026200147) (lf 63228026200147)) (node (lf 9445854497302006923448) (lf 8117396131735627300876) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 10939432984))) (node (node (node (lf 7453250302387237781643) (lf 1135014320561684532) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638579237) (lf 7600842279266732589100) (lf 31339638579237) (lf 31339638579237)) (node (lf 778331) (lf 14496292924) (lf 778331) (lf 778331)) (node (lf 3522833) (lf 91263491948580) (lf 3522833) (lf 3522833))) (node (node (lf 12013723795) (lf 1117012567442522202) (lf 12013723795) (lf 12013723795)) (node (lf 35738222026797) (lf 95665028431918) (lf 35738222026797) (lf 35738222026797)) (node (lf 7584161865) (lf 14496628772) (lf 7584161865) (lf 7584161865)) (node (lf 3375433) (lf 990889782341763122) (lf 3375433) (lf 3375433))) (node (node (lf 121506840682645) (lf 85769423388696) (lf 121506840682645) (lf 121506840682645)) (node (lf 963883583311200390) (lf 9298276008120105762874) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7986896947) (lf 1044946173352017994) (lf 7986896947) (lf 7986896947)) (node (lf 3441021) (lf 8560280149878373056580) (lf 3441021) (lf 3441021))) (node (node (lf 90068884532266470469812234) (lf 774704902646890524) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327135158293) (lf 119854284357716) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298289549712696230074) (lf 7453376395475658784780) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 878307490923020316))))))
set_option maxRecDepth 524288 in
private def p27400 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d94337473f8eea1cfa332c7750cc91c5e3ba87168c771e2c31d47458f1e18ea3a1c78d0c751d063c3863a89371d0424d473f8e7e126a350c74509351a7e3a1849a83431a7c0d0469d8d3a068234dc6a1034119ae34d81a0801319ac00446658cca0022813c1c9098a409a173c32d05cd0ba619682e8886f11fc21b44138902104a208c4810821105624084148787120c1e143c189060f021e3c483078d0e5e1a58396872b0d2c1ca43e9869a0fa2853c1d3214d0d9e1a78366a10b0d5484250718a2a41c2821c353208540c61a99030a033132480c502b865a40aa81dc3532075063e1a7818ea16700fc36850b180820d8a106c1d30419082e0e9820a86c30d3c1b043a586a60e921cfc353073d0e761a9839c87db0d541f6420f83a6083a7f0c1d31fc10fbe1aa83ee87070d441c1427983aa09e2108c1d304210e061a8838086fb0d441be437f86a20dfa1d0c35307410e8e1a983a287e70d541f94fdb86a63f6a701c1d31c0542be0878b468d171db434546b58eda1ad2393c73d0e4d42b610082f2a15705440c250a98dea1d8a853c24100ea0832359d03f0d6513b627684e50bb1093e324824f035d031e06380c3004d0d761a3835ca14b12ac00d81e6a147428c1ff83fb1ca5428e73284071ed942862f884790c450fc61aa83f0a13f06d4180909d828a05ca84dc40707fe3dc284cc4d10a111a663768698a12f052c2f583dd086d42562f982f48ed71db43b55093813e0632846d08d175142466ae8cc902ce339a846cbaf07ba2ec2845d08b211a423e0b5816d196142366728167198d422e66c8cbb02d2356a844c3a9076e3822843ce791f060ff47db43f18b1a0fc2551caa3148228d417f8a0ca0ff053c04d81849e8739347a183fd1e6d0fc608383f0954741fc55783011545019601e822d00c91afe36f86bea10b03f41f950838026006c02d508189da13a43244269839e09a283fc30b062e2d7283ec35501fa0fc283dc5f305ed2dc65cd8a5d06022dc283cc65d068541de1aa83f09fdb00e403046cb9fda1b2a83ac0b5047941ce2f982f89c3305440c54e038a4e01f41074dfb8ac6157c25c495792ae29140428ab29bef380c6fd8df7075238626fdce0320e60e9c6fd5073875a380e7038e03076637c27c0c3af07563e02838c1cd00d607fa837c4c706bd1bd639d86f48d071cec34146858dbe1a12836cd851b320fec6b4506b87660ed46655069a0d210141fc8d8aa0d336141ff8d98a0cf129c25485fea0cb127c25085fea0c7134427280aca0c3191432181e3058206b4128505f8cc6071c1a1505d8ab20cbc05a823aa0b7193c2f2853108be185482cc57320af1dec3be8752a0ab194419c4629813e026c314804f004d414e26286090a7941462648513039a019c80c81fd209f1aec351504d815a1964324504b8b961744324504984a201dc06583a0a08f01ac0fe46cf8eea1b3a822d045099a13247c450459d66131475a504382a6053c1cf50418a9e009c0a681aea07f1e2436546938efa1a4a81ecfed0e1902b62f785ed097102a6054800d0159079e0e881e6a07701cc1d050398336035a81bc5f108f2189281ac147087140ce2ac8574a06301cc1d1502f8a361522816c03d1fe2009a815c5eb02960b9a1b2c5fd0c91063e0208364831b06340d1818ea0530a3420380f10229409e14e822303b1409607480a68bc3033c12e45dd8bc218fc2ee50238e921a9a810c7210f121a1a80fc607077214f280ec6670ddd406e30384050b3d40660e4802d044a076280bc1c9053a08540ec50158c12124a809c0a3202305dc0be81aea01f1bc43a4c7650e91403614e900b8c12167a800c037200140262dc813505791c1638287750ddd401e00a800d00bd401638287750d45400e00a800d2003038c02e4fff87fe03cc08a4ffd899a0a840ec4ffb8b7204d421246818e9e1a027fcc7050eea19b2092c12b0b4e04fc2e2868f0e7a1dc208fc125001e047a032c0710145018e032800b00c53fd6281853f8b92173c324453b86a63fd2249c53f092614ea7fbcff102353fd6293807d07413fce038823f04193fc607c80f7035d3f4e2b283d48c5305dc0be809b035e03dc7e946278c4e18f43144fd383a20294013817702fa3f4a37dc73b0df53fbe31d85750f0e3fb63c487508df31dd438246678cce1be238cc0fb02411aee3ba86ba86cf13541b340038006000428981fc8cd319a438c4feb81fa04727f4c01d02391b4e33486d286c70d3c1b147778a7a1c143ba87468d631ddc35846d1869e0d92357c7750d5d1af636887650d793f9e07e81228cf71d6433d454f825e04cc013454b8a9e127c2a54fe5826204b40134fe382a6114219dc32b06753f8603a824104213f7e1828b589fbb06940d4818a9e1b3c3478883ab1e313c361d783b51e193f6e0a7815307453c6e7ed8f1b076e3c327edc3b107563c4a7ecc3b71e5505fe0bc817f035d3b960d381ab03153a66792829d1d313b8e20083f51e3d37a66f48ded076a3d3a6f4c3b7076637a2744c3851ae109f613e8e891dc537466e88db5051637ba744cee51d5609fc778427d9d120a4c13e828f1d253f5e1ee88c89dcb0a0414b8e8a9dc73b8c744cee5050e0a747444ee59d3a0a0c7724ee39d2a3b8c1458f089fab013c7e9c053035d3f4601e81229f9f3f3c667802d19613f3e01580311965) (q (ReplayFast.packedGroup 6 0x3a45a78b1b164e195c1eb8b3f0aae2cec0e28ae7152a14d42b9875d0dd6432c18b831905fe44645134ae7969e2c6c593865701de0f5c59f8557166a095457380b909fe42d43aa87510eba1ad481f86eb047a0cf40f490e493532c6c59381b913512c6e0778b3b07ae2cfc59a81c5169e095c06f825915ce2a5405c84ff0a6a15c43ad87510e2640fc88690b720ba2d2c5a681f9026a2c6c0ad81ae813b02748204947829a053c01341fb82a6062a077c947224a2cec5a7894701de195c5938b47016a2b9c12981fa968f2d3c59d8947166a13fc06c86790e02433c1c640ef96762d3c4a380ef03f72a540448535166a077627f8571202e036a077cb3b169e03bc0e0894722562b9c1298b27225e07ec05780b7167e159459a84ff03ba2d4c32d8b470102026c11980db206e189433c85ef0e020e8c1c5836907a92d1e0e08b3b0316054c5a68b47164e26a4170806305a235220eec5310ae21d6c3ae867d0dd6036c865808103b907ee8958ae704a62c9c4a381fb01b144be8958ae704a62c9c59d8b4f01de070422b847708f62d345a985310bca44441818b1b02a242b410082f90c8a44bc0579130a25f03bc23d8b5322562b9c1298b2708ee2d342f2845716762d3c298911106062c6c0a8820105f2191485681c1225e2cfc0659131835e0adc128512f8aae0e448974b4788b22d1a34ec67b0d3944be2b9903d078944b6395870ea2572d3c2ac8947016a414459a51298256441a893c7510ae544960db89a8a0a313fc8285107827e441c06c512382a241ca890c21b1ea5447e31f86430c494476339874ca2332c6c5a9847b1c31438e07e8120a18316c432450b7872242be2ad83c48b0f161c324505d8ab608ea81cc1bf1c3121e67ed83d490ef00bc04a41dd9c320c0c58d410b8be211d431240ef944e2cec8608b4f128e289c077810b164e195c0d981dd03f719ec37390e3067907760d990b68217251c5138b3b04a62a5429a8b35036613fc2b89017216d03be81c8b53169e251c5138b3b010e06cc57380b501ae19d433b903f0d2641740fb80ef164e446458d9073028605c45a3810f135103be5738b4f128e289c59d903916a6097482f82c30366021c05a80d70cea40fc82e81f70ab21dec33e875b0cee1a4c33c86b50cf621e443b821303ba26a459a84ff206615c40fa86310a5e03bc58d9073028642bc0b840ef865e05140fd81710d3a03bc08586650d46076281ccb4f128e289c59d80870366193c298911b15ce44741298b27063640e486d511d96762d3c2988601128e289c0438a950152152c1918deca23702d42ac901aa23305141808174a1b70c6c86d51178e020e2a88ac64704a1082e28e820aa2271944888c33b0c2a443e3b086e2a21b0f5c59a90c5167d442688480daa21700fc1b150f18cae43c2884c13f220f1a2c33c50f5833643d2882c6ad0ded440e81f8674a20317ac1c88438a1ff42f409f50fd9fca0afa87dc0b9078d43e680b80d688ab17f422a50f7807a029287ac33b2192035a879c55921e140e687886e30c6a40e2878d0cd21df430c2b950ed8a62193c23581470bca0e4430a8731087143ae30a86998d321e12874c14b0bd60ba234ac1750d2a035a873c14b087143960fa90e385a226a2870c4e503cd437e26a8360a1bb432419d50db8ca20cea86cc15308a5435e2ab83c4a1ab13bc1c150d3828e118c868c5e508711cc636f87828c5f13241129019204614f22bbc1390d221cc22b8c5770c5e15c2867c359168d43360da90cb8cae0cea864c67d0dd1431e3ab8574a18b155c1b583c6a1871bac3ae50c188ce2d1a85fc08d0a6a08aa85ec68f0dd142ee1b5838aa1730f7421b50b781b6021c59d50b587ae2d3c59f909789fe41d62ab8574a0df405c06c506381d6018a82ac55b0479414606c90170ae91a5633d8694a09319a437950478bca10da81cc7610c2940d635f86a08d3f011c02481ae8013002434f502989c6426280fd03902e9406e06b8573202f19fc3ae50138bca1cea806c0b701b13ff6083858d04f13fce0058017024518a601e86289f0300f4809478f86a641223c6c4c520351e2e266900c8f13131480f478788fe425a3bec3b11f011dee19790748eeb0744831476d865641523b2c34720dd1d6611290508e7b1454823473b88fe40d2397c0311ff91bb62669016873700cc814439983a63fca19ec32b067908ee197823a83ff07340ff41fd839a07f21b8c34b0735077e1a483708397072c0ef423d865e08f211cc32f047109ae1a5839883b307240ec41cf839e09aa133c1cf04cd0ce61958338866f0cac19b433586560cd21adc34706b50d7e1a3835e87cf0d341f3437386920dca1bac34906e90f961a683e4887311fc21c43c589060f1221ac47f08691a6e376869a8dd71bb437546c98dda1b2235cc6ed0d711a4637686908cff1bb433f41a18e7a068234bc73d0d2d1c4e39e87128dbf1cf4397467d8e7a19f2347c73d0d1d1ab636f86ac8ce71b7c33940098e760022338c73b0ce11d5e3ac87568d6f1d6435b471f8eda1c7a392c76d0e491c063b687008ec31df43bd472b8efa1caa38ec77d0e391c2e3be870a8daf1df436b46c38efa1b0a3a0c7890e811ca63c487288e431e24390470d8f121c3236ac7890da91d3e3a787608e6f1d3c39b46dd8e9e1b7239ac7650e691b6e3b286da8cdf) (ReplayFast.packedGroup 6 0x73425e91aaa41f16546024b4d86be2d3404a520d8df209aa905c51d041d48265a6835aa19f433c1e251e381f609e2218c43123c547ce26791f2a40f1dac3a14373808a13741b9412585ae04928ddc49d2375481626a818ea4070eac1af520186be44148f94789843e1e228ffc3b506bd417605c905ca3fb431c19e51a38cae0cda863d0c70dcd443e8878612a223012c7f650f581fa0fba86ac51b0739402e32d847b22c12b9e23580870366193c18d90f515cd3ffe095865505aa17ea17cc5fd02b60be24d6c31b061e26b2766c6510bca444273dc05721a9387e080907699d308943974cd5842e34b2669ccd305160a346674cd399aa0a84678478b89c60e023b1c29d0442076208ac11506c11a162f8844c8d0710c45f3459d8a3a1522296c51b074113de10684a703cd0f9e29383a2822b00fc01d804100160f6c26a84d3022a0f9c1ff9069097712146c9449b847e079a206c2231bdd024613591a300d20ec404843e787ce39f473883f723f90f9e24e8ce9199e33ac65883e703d633440f38237047e1d6466941159c3e0454206426b80d21444135440d99d2333c6758cb10af60f9c80c86a90e9e1e2c66c43e7853a336208ac49f09761274014800d001604541f38d0519661d8c67a43e78af603cc1a681c905421a0c66584f707ce0fa4206842f07060e8c65f8cc109b21444218849b198e1d3c340859f1ffe18040af847c89ef0a840e4871b0cd21c5c356875f0e5e167c2ce84f70a5a126a341c2a1039215ec341871b0e2e1a14356875f1ffe1cbc2ce8501011a2eea341c6830af603cc1f4842f07463604218878d9b2212146cb4683854215ec0798e7b20321a8c35586a90e2e1a0c3a783e91ffe167c3c6842f02be180423e8d8c8ec70a7c80581670ec61a0c7ff4ccd8be6188208ac115199938be1eb8380822b367c0148d071c5e03cc68390190d561a0c08a81671ac138be14d8d6084d70ec41354e1f897638bc8ff8fcd1d9a387c900829b1ea94806079802920321aac341811502ce3d528ffcd8f1b3612ec6648d031cf715ec07981c9044a0a8439786a30d521c5c3a783e70b3a10342dd842c9c5f39ec73e8e2f1b5a48048ff8e70a4030a7472451ff8af64064354874f0b3e181c8fec4851ced47ee1db835aa3f3190c31f8620a2a316e48a851f7893e12741e4838123eb00541d051f3806a07623bbc0690a220ec43bb826a8db7076419386db0d4d47c60168cbca3df08140ac82f2a3d303d414181cf23d20762358d04906bd1a9635886a48737073c1cd830f0b3d47b600e80a6a3d709a48f4c6cf0d45479e0da8ae6a3cb03a405451e381ea160c1f451e18752144429e4007800e073a8efc303151147763758772a3b719542e0877323b31bac19e51d78caa0cf28eac31b1549474e1d98764a3a30b0c15251cf81c646828e6c233014d472e1878b58a39308cc2a445398a2614e28e3c015014d471625484a10a11468601b91a0a387003c00e80a4a0170ffc2bd900aa38308cc2a6501b8a62406a8dfc00f003a03a405247898a261e22811d0230a7146f60259124a377129c2a651b9894e15128dbc0e3224946d621d83eca367002c00b8120a363019c04851af81d2097a8d6c52700fa08428d5c5130e7d46a628a826aa34f129c1d051a5890602e40d051a3877e033c1ec51a180ba467e00a80a4a33b2a540b9519b89b2077a8ccc43b2061465e034809496ef0c0418d8b768b331aa43a78598a32b11a45ce519389a60d828c8c51b0a89463e08482aaa31b19bc048518b8ea215d28c4c067012919be33786a6a30f287450d83031451461620b907ca307138c1c1518183b216743a786a8a2ff134c0c7517d8ab215ca8bdc32d0bce1d02589d17b163e0c0c589517b86120c545aa458b943e2cdc1878b128b0f162c2c351798bce18528bbc5a70b7945d627d8570a15f02e48575173876e394a8b8c19b087145be0ad85fd08a145b632f85daa2d702ec05e8026a2d3197c8b05167a1920cf28b2c14505cf179c17351638b6e0b028b0c1c10921457e09585a7082545762358b52a2b7098c1544b53861e2d4a8accfe5004e09bc15e51578aae15ca816c07103a640b28aac6350ad9454e0b5816d1b5141d627e9074a2a304d4214514f8b4e1702082cdf70efa3d941db8fa48203041408081ae9f3f3e7c70983ab1ef5453629a853115c1452e29a89f2a29306e418a8651058e0ce28a3c6510bca117c888514582a206ba8a1c15105f1450602081208daf0ba436b86e2a27f1474106513d8bd6439a89dc15120f544e623d9127838238624d4c1b30c9e021c4d4450d8e82449a285c50b093a143280fc1b30cfa1a5c80f513784020be289ac69d01ad44ce335868b026d44260db9108a26304340d88172a25f179430a512b8c8616cc2dc907d08a1449601c805ca23304d4213510d86aa0d4c227416582a20622069c67b02ca034a5a7cb4f027d43ae2cb81131cf1439632781b30a66021480d50cf8d361c5285ac2790579410634c817496a705142f390eb02e92d3e345866a829305241734b4d8ce61bda2fdd0ff06790d9e01f8366840f17ec10382f8969700e434f8026968f3d2c72284071e5d2cfe01d836296771a2c372833c966b054c23b818a964f043c0b84b1b836e0362573c33b02ea2a5634b86e8944f44141ae49a98a62446a077c9a901de))) (q (q (ReplayFast.packedGroup 6 0x4d3e077893b05aa243a988c26d26220bda26ec04509b94d3601b805ca6970de402c519f8016467a9a4c11703094d1e18d9040a68b0e9c1da8e04a68704d4216534184da47ba102c20500fd4cfe1b58b94a66b01e499a533d895a12cc2b3533b860628ba99cc30314594cde2988fcaa6474c8c5928b5b060e28fa93bc65524ed4cd62908210a667139c1be5331838a1242992c49d26494cbe5da8a3f061e2d6a996c59525a627ba31dc5a70c754cae17e8313062a28da994c6550cae2f6a993c4851efd4bc626892f0a64b127c2b34b79828e05145bc5323a64628941808b18a6470c4c17e8a32a5ef12ac97b53218c8a190498fc4850c454c76189831514ed4c6e28f83a09f273e0c7e483851f254c66037806d035d4abe2d3836b255e105298bc52104194c5603c81aea5e7169c979531382ee02aa815c26320554c460d482bca61f002c00a80aaa61b00f47f480aaa6070b54981530b86aa45bc4805309a4ba170a09cc36b025643ec388868b0e021c9409c838907fa1042983c4df0a0d4c1625484af0acd18ee24191010bd618ea944c1b125120ce2981c10f03720c6c234876d25131b94374868b0d2e4a22980c17302de0ebc85752ff86aa0d448a8883293f727ec4fc8301150d27ee18982fd13f54bf615e82bb0262079a97dc15904191a662348698a4c3194c2c9853124c216fa97cc42b22314bde2588566a5eb07440ea82baa5134a2409d52f3a2f6179c18787790c2518ee395863aa5e3137c28152218a2e15222b0c56124414966505831b15bd3cee32685910b813cd679d92591e694bbe009802101554ace19089fc8ecf1d9c95952ed86060ba2975c03d02394ba6212842302660e02973c35506a2108a972c7c50f8e12e2971c27105794b8614f8ec2a5bf0a3474747678b4e1c843b385c4a2e7044427e86530b2a05022e3ce7322e636a22e1c5c70c5a170a96ec3030bce4b6e2c88612825f109c0978422a5b301d410652d797be2f4c2ca8b36a5ab4404896d12d216d4b4e2c8859313491a66309869902e54b3e9678b0925a3165c07752cf8b261644572440b88ca0d640888597081604ea955c50107191c76326859125551a2624285d68817102c38e8688a59b11e486c52cb810e27fa964d0b715754b1e1369008a58b04d41605279a58a49e451252c5821a043c5a25279822229a292fd27924be27e293cc10d021e2a42669ccd324f14b0e681828b1a714b0613682a8a57f11641c88f64a57b0f7420952bb8c5a498a917c1bd245d4ae61ac838c825f04bc1f952b382564aca95bc26d20f54ad6136907b03520b02959c36b0b4e10523b4c7610ed14ac623a8452a55f06741e352ad8c8e0b0417581aea557119430c52a9820606ba78dcf1b1bc2375c1d48ddaa54f18343048f248c07180c3a052a59b3635fc1d88cc889bb13741ba52a387521d92950c15b02aa0fca94fc135057d4a761e3870d0dfd4a6e2c885c6a5330c6c3b652979f8238441db8f78a52b0e446bd52938e561b8a948c10107e54a3e2ea84d6a083051c820912ea51b17542854cd399a633ac1448d3aa517191432086208283171c3b8868f027b05040c9813ca51306640b952878542101c900528585ae26fa941cffd05814a067598dc107563ae293fcbe90a662fb293ec5330a6a2f12364c6c90eb93b1e0ad82fa812f025c75c8eb3074e3b1a93dc05703cd49e66698d06a4ef06e419c91dd0b8949d62c9914ea41f164c9074e899b1e3a246b34d779aee36741c28d6ea4e7164c32681b724e31704937c7710d1e04fa936c055083e0e0a935c535011a0e4470352699cae48cc73e5267a22e1c42932c36b2176105439086fea4c70dac20a52619bca1dba92fc1111409025e04b8eaf075a3ab204bc3a907663ada049c0970002024a903d2070b8949763b587549bcb1d5c2b64aa59bca0c5417e8aa49bcb2a641848ab09bc737941d48de2a4b7496c75683b11b6d496e1db83a91b7149661d58deca4af01c40535255959a2a741818aa89f533e247d483ab1c41494e0de8184a4a30f2c81d524f809a0e02134c0f104d118a60e88628a3d3160c8f450f38cae43ca875c46921d548ee26f923aa403133c9005203805e480a674c1c919d147fe01791fea3c3131c8f051a5865e469285bc0b9216d44060a59100a497133c9255249843e4922926c317219947c601a91f0a2cb0c3c8b250db836a436a59ac1c116691cf60e6873c8e5f07243974399845a0e62925c03506b54926033851303f9491e21d83a29fdb01347f651198b724462922c4df09c2192224dc4e50935490e10082f881cf007400780e703020292920c2950532341a91fc4ab0946140a91ec05506fd0e9628f83a4a477145c26884b8a473139c1c052378c8e04cc213923580a206ba05ec1bd017a06ba919c401080e39da918c58704f148be06081aea45b06e409d47e583a20d4427780ac8fc71f8c3f284b8a45706d40dd81b9121148a6914922b164604344de522b8226043c4cf522992e228740888a3ca44f33fc69a82831ab148961ee845d1ccd488e05b86e90cfa0362910c55d0971487e299864f0ae548760e386630921480601a9200a43701c410752198c82191430f52178cb2175a800c1bf068509a62be82688df71bec355404b8096400238cc2a30e314856151921381f6484601e81208d070fd41d38682a357) (ReplayFast.packedGroup 6 0x10ac09a929f084a0b0416d8ffca2cf06ec8b380d88b8304ac2d38655067a1b9434587250ed648b48af83ff0b814f4e0db813ea7a318b419e53cf8cb2187a9e6c6370ae9024e249911d01254f2e00f83a28457075c11553c98ab202d482853c786fa4ccc9e2c4eb0c914eee58993ba9f730fd42008fb8a787074412853c18376432a9dfc4fb26124d9288ad11505810146028837ea77b15649b251df83760cea8bbc4fb0ab2477c8bb53bb971e0bf45b346cb8ab208f43659364a77315642b986cb04794d963299364a76f116c1ee8fb69fbf155c32984fb0aea1d543ad87251fbd4ed68b380d68ed31da43084e5d9cba3e3c2018f5a9fbf1c4c9574a9f9fbe4ed454882fd153d4ed618882ff162d3f7e5558fdf16454ece27d85c492ef25dc7c350ef8aae432a86ed0dd01b520962ab90ee9047208c4128026a4bb417c13051dfa4ba15d2543ca8723be2a5a9d8c1a70356027c9299349023245aa9d4c52307394a0e09a91191ff649ec94146cda0ba42bc38986cca1df195c87783368b3b134425385192096141221cc22f0b390f161c885570c9e14c422f85e50ada1d6c36f87130872066c1e24a77860629da9cbc407144d4e2e27f8570a707133c9c5536b83064e0a863c529218d24a60db8928a56317c495852e38b664b8a87dc55b21f54b362f892cca53f16e494f527b89de49ea928c51f24a1433e24190cea6c71914320937d0c414d562b2825aa67b0b445545239879e48e2990c2d105a627b297bd32125ee2e6a990c2d305ae26e27cdcf771c1e0eac7cd52f785a22772538cdb114e142f626f84d30a0d39f60f986b50dc92dbe5cc8b6f0602296a6d8cdb11cf93a8628f839c94df2aa45378a009b63089c10e82231b6139f673e8db50432372273ec225272d040e03c82eb020605722b3c4df0acd37ce35b868c996b3a9c6f582171db52e1e09f8a65a17a0cd239ac46d0de31cd4378412f81d604ba531c3ff1be528d65748aef0602285a4bbcfb907fa39f231dcea11b6913a69b8924a825f04bc65a825507ae4c949839305267a4bdc67684e926aa4a2a097c6450c82188465a932107ae190412a9305266211d49b5932506c24c1c3239217025e3a2412c845720160b0c97b933d0c8a1544294935521024ad49bf897717162e0c5c68b8116aa2e1c5c48653065a18ea4bbd36312ee0c049448b6492ef0cac4bb8a3314ea195453149778656195c51a8a65037225dc4b74a35a6c24e8c37484fd0dbe28d29d1d3a926c140d628a90350e794a269d19360a3b3195c0dc91d90eb948de1369094996b48dc94541ed999207b465a4ed7821e4a2268dcd051a9a07a468d4e9b9d36378410b8ed6a75f363c68a81eb19fd4e5e10f82271d054dc69cb9370a75b1d646935397843e0894677524b9b3634140f58d1aa46f4df49908641038a4cc4910939707ae127425092371d12145c910849d26420f5c2b3825720164eb49258a2ca75b4c846ac53ab89ce0f3c2b3524b8c8e492c95a53a9a1864cd2865d3a3219532fe65f838519914e9e28084ff18054e9628084ff13e13ffe0dc8ffea747430c9af51a980d646a29d0d07b15594de60089378a73f379c75182171db132de10a8cb69d433a7c1d58ea0a73b10041fa8d8a9a2f345c68081eb1b294e6e0e19078a72b4e546599399843633ba9cbc4d524414e569bb82171a114dde65a81eb199138b675d8e2d07fe3b22925d377048e070c12d4a27a3e6133c01a8a269c7b38ec72083fb1c7944168f9910524954e4e155935d05494e4615582ad05514e3e2618fcc99db342c6818ced03da33ca685cd0b03de07a468c4d0b9a16352a9c6cd6b03d6343a9c5c4c709823b2a9c4c4c30992133c7c2538789d2091c0f34d0b83d6342a78fd387080e0ff478f53879e2a0ffc7875385a70a336c67083fb19d54e169c2840707fa362a9c2cd6f07fe35929c1c03d1fd5342669581eb1a114e062bd859ea6ff357467a81eb1a194df626f937b89a2141a9bcc02303aa04741544ded860237b2974cb8105a2271291bc37d24724ba49b5843f246d4dde123825b26eb0b6483c53738a0213fc5fa5371996e08646594cd599963354682424b84964c5a9b7c6410c8e176a9b6c2151e913f167bd8fc507f63eba9b5d23925d2005c1f953518b1a4d429b4c03119b5431e2639044945b28b451c8aa706162d5254dc657218e4332516ca2d062e0c0454d4a2d93fe0bfc5164ded828a479a538cded1dba085c7544a6f86020c5c54e497d86162d5a4bdc10107dd25de4bb897d12ea18ec4bd4a6394c629c4537863b14b541ee83d8a0b05fe28ca9b3c011003e02aa9b2c4fb0ae94ba632384e725d24cca9b1c1b9036a25ca733ce6707f639529b0c65706794d7e32b8572a6bb03ec08e535b83622c9a99ac6570add4bee32086470bb1440632b856f2186432a83dc31706022a825bfd09525f641ea539c201228529960dc81b5130128d65328a3514ba44045394a7994f20c0c18d8a3494f329e41808b7e88130ea42044df78a3e0f2c1ce477d8a42084499a8075035d04166fb81050efa0ee41da8f68a4e70c245ab526f859e169c0959272a29f04ac937914ea6b314c48bc5357860e0c2452150d988ee4362600c46b08c2119c6004929837206c449453558a2e4d4e2a184b8a6a3041c1f9534fa69e4d444a982cf12254d4616382c91245)) (q (ReplayFast.packedGroup 6 0x1c0ff54679ffa402290dc11506c508c628e823124354b162dc92c4a597196c2484933a59624caa32c3c92479518e2918441074551861e4904ea8bf16141f9545980ee0f341cf545588824ea2a26c4e50a0d509e8fb83c90da2002c00691a707014f3621d83f29de30a2c14e82a11c6538de71b828905363bc271bce4d050638da9d9cf51080e3cc286ec1bb062e021486e50c9a19203529abc5a727654cae0d980872235433618090cc82eb05141878174a083118c8205187a30e4cac9ab8a2aa6eb033c12f532d89a215128ffc40123fd406e327901a82df19dc349816ea1f312842a25035811a479a7aac24503cd1d8e26687628fbf0fd426791fe81b700e481a40d581aa065406d46d78ca61b94373876b0eae4f342e246c98ca2051c23191e684ef0c0486681450dad08a611489ed04770b7482f422993d608a448d8277131e08ec4bc80850366275429a81dd138d09de4f5865309fa08a448d823b12f206cc129899b016a275404390f9206508a6a2a82570d9227b411481f7047625e44cd81f913660be44f589e90ca6156413b87df13de4dd41918533225e1e0427e8de48fbf08a40fb923684ef27ac114899b03f226cc36489ed03ee070c11d89790fbe1f844d2831d1eaa42540eb84fd20f217cc32e827705621924310923b1d4d3d5611d8979134a0c744f582130d9227b44f7932d0a663d5c8dd90991ea91b260e18661284e1b244f781c328991b263649454a6b3193c9ac46c993d6517c3649458a8bf14cc32789a5047625e41909375045207dc8bc912f13660be44f4545d8cc2516e0e183428d9315643c08757243d08a6a2a8257133627ac2ac86c913de193c11d8979064614cc82f82d905ba26944f681d709fa08a2364c25703861b24a26c2dd20f11b264f689eb04b2263c4cd85590ca613f411d8979038641e416c89a5063a075ca26822984521b242b7545984ae266aa2ac259131d4dd611d937512f150863309426a6eb11ac4ea423b93d650844f693d9134a08ec4f789d526ea14c4129898f0a960c7c0eb8ea8a8a719848005421a0be0b64a10898f047627bc4d2831f25a6513e0eb8eaa9eab13f47aa542184a627549bac99b047627bc4f5864f0a6245f43aa876b0d8227b427e905f05860b6496985c28d831984a10423b837e41e49ba89a5289e246c12c8257131e266c4f5945313aa14d4a2a855903ae0c1411486c10d8640fc36a87530476066c174862b05ba15bc27e89eca8af40f485b5455936611ec391503782a64b3423c9037031247368e6818aa8a707dc0fc91231365514606592918b0a4a42a27c9eb019e4dd44d281bf20f20b0c23d900b0e464a344e389b305ba018c4f684fd0ca63574182898f04a6266c2ac9033277e1d5414e86b503e94dd60df9374a89b14d44ea531580ea4c52881d10301b1512e16c929e8bbf0b742d785de9e3f10f41f64e3d9e3e38f2a24c4a7095e09e497e544785960b5c0775445a6a24542a21c8a51146009a3ecc7d90fae009aa20c4fd03e550fe804842ca87b04f459dc1b91675373e1a794312855370628d83a28b8306e42e04a9d9b8208546e7466f8cde2b341818a9c8cdf0c6417f8b72811f00b40ec866f011d50ee26885090a894a161699284a87327c41688bb2a86f0b444fa54358a6a14dc602514da29a2b7429b8c06a86712b42528504a86312c42518544a787074c9e1542fa23249ec94f412d825a4aa4a16c5af057950ae2428104805700ac0b38094a1530c3c5ab4faf9ce63dec1fe8fae8a7b144c29e43e987f6480c854938081e703cc1ff857b07d150a693d80cb209d45568aa8610a427054c0e0847703111cae22d87868e4744ec0a88e1924260622209c62d0c560f7420984370e561c8aa13c2df0685158e2b18648a84b06f404f818aa847138c1be53ff806e4ffaa10c2dd2001507e161905ea83b0b6482f541b82b617f417b47858f0a1bac19d45398e8e14e2a0cd40d194d505e54a8338a7974f2c25c4feb80723faaa0ac4e3085111560ad84548bf317d42fc84b89fd300347f445b189c216c425c5413847e49ea5fdc47f09022feaa08c401194d503e39b846ea81b1014623540b84663092a04c02f27f21c141ad5407890611fc035851506e150162538548a7eb4fec9fa93fca80716b42eb5401802e047280ac22720294736039803d23994fe6241847f27f1099e2be828b04cd4ff623f93fc87cb11fc240857b07c94ffe0398026a09311fc24083fb0af641243b253fd8c0e11b2824d04907c94fee241847f0a220e528cdc4830902466a9fcc069072d4fde0b4846ea7eb1be4399503581fa009a0e6c1cd20694fce2d78648824b06dc09253f18cae4f221f3c07d07cd413e02b904ea7df16b42ec51ed801e47b29f6d0b1030d4b2e04492caa09f13bc1c04d7f9a0635fc6648d2b099a00b439e904f03b133e66818cf7070a33e29f5c3a724014b5e5608a8b0b262afa213c5b5084d1426253849f0a114b4696b8ebb165e164c5e85181899a460275dc59125a116162c485850c9138261fd8eba8d07382470d8dfd0d0638329f4c1b3064602140ba53e78bca116c30753e583764f8e18c833aa7c3045c08c80c6a0ab02e482a53df8c6e1712810c10f0276408420953dd8b5616a425c53db867a0674372868b27a54d4e2a09352a7b3198416f9000a7af169c2e253d58b5e) (ReplayFast.packedGroup 6 0xd3c1aa88b50a8e14cc075924b1a3648fc2ea8fc511511e761a78353020a2292226cef11c6d05d6226880902ea1e74a0e844c8f3b1e743d6905f04a61f1c16e87f10f9e1fbc18f8593289d1eb63ce847b0f851e763ce87ad21061ee416e8013004a41e43fd811b0596335c679829b1a791ee623d88148f5b1e7423d87fb059e204c8b9880c8f3b1e7412987ad0f721ef484185930f820c7c6b047c1a4de4bfa3dec2cf036e3eac1a8835511be02dc8a8912911ed1ee63d6825321061ee4421890703ae0b2c16e8cf28f731eb412990830f721fd4360883e8f73075c18f8cf48f5b1e747d5835106aa1fec434915110de1eb436080ee8f5b04ac05b81b705ae441a0bac44d10121eb4129879d02ea1ee404388288f733eac41680b7108606cc41d8557203620a234ac35306aa221422a88be82eb128c25885470f3a02140af80210026028c0d984571f560d4c1aa869511b6241405b80d70cee1a4c9f48175028e225c22a88fa8d2b1e7404281b308ae3eac3dc87bd11be227405b814506161a523dec0850366193c2998b5321ca222a3dcc35506a611543ce808503663eac3dc87bd0646237c48080b701ae19d438690d70722234a3dec79d010a29c46da823f20be0b7c841923f26ed1ee604281b328ea21fc438864f0a660c8c82047ad889a20240af879d1f56008400980a504a611d425184b1069e0d4c2a487ad105a20dc4148391010e1ee23d6c475069e0d4c04287ad11f6236c46783910f7350ac70047ad810a11d40d98457004a006c01080130f5a14d446388cb118a051c05b80d70cee1a4c59387d88f5b1214709479d9f56128c01084b100260d4c3d787bd04a61e74703879901461f0423a87ad0a9249ac3dc47c18f3a1ef425184b10f82151c29987ad06a6373c0468e129c0f1e742ab84a3004212c41a7801306a611ec23b87ad0a9a029c3e087b90a623aa482d83910442381a8bcc53322f13e3e0d18342901311347c78808a22b091415981ae9f1f3e3c82f5079837e41e27c7c2531f1e12c425185490c4d3e3e1299477037e12d401280210962004c16c81211f1e06240d58151041e09e488a547786823f4c0df84b5004a12c40098247056a0b64090818902a217fc3244809889a0084009880904a6028aa3ac31d03ae36d2a39c2df20bd32de65d8cb7196551be32984fd02491a161a983550d092026404825328d7128c258854890130d3c1a98105101200940099083023a422a872c0b70aae4392973cf5b10194afe1a883550b4e454445551c984da0a9234cc1130b2e1a627a0cf411e9a0fd4799513586b222a288dc4771fa544362d6842b25cd11367d588a70f4e420c22688b1116a193c1a78353286222942988d6d1b02455c1d587d38eb619f406a444d86a60d543e988ad0be211d422647d38f4e22c47d588a7016e443486b87150cfe03640db87d2a21b009400d802100260e44a214fab8aca0d441a980cb07a93e3e0d481a5031139de1a783551cee39567b783ff1ca939de1a883551cee0e147c783fd1cbd39de7d983fd1ced3d767d58f7707f63efa7adc01b069e004c02e88ef1cba35a41fe8ce49cbb0fe41fa8cda91df0d3c1aa8ce11b0a100c6b248d9869e0d5472e83591eb623bc46c88d708b20f747b748ef86b20d3c1a9836b257e23ba7adc34f06a20d547ae8f5b07f2393a72ec34f06a20d5446588c511920f741b58e5ca2130d3c1a98355117222fc22c83911f2e3d941fd8fa69fa7054c886466b86b219aa758c46508b22402335c34f1ad110ce40681a19fa606843f081b703721ecc45482591d61068621981ab11ce44d47e9815311c60544446832d028606843d983d7118e3ac446a83910cd602e412a88548cd7446c86741a18866050c0a8888d065a054c471847f1fa606340d588e7226a4424294882f223604240d0866b0eb61a2c9af88a920be0b0c09d87e0a26b0d441a985510aae0f5446a5109869e0d4c08288c69d63128c258834f06a63ac44634fd381d210cc3d98fd31152442488dd4710fc144260a181bb02a2223419681ab105e054c471847f010244d27e9c433035620bc040815311c611fc0a8888d065a050c7e99135036e08a27e9d471045120be1a88353016a02dca354433a8de02043f09471086622a482f82c301d244243d94433918e4434471946f239250c447686510fc206e41959471010211fc1a9835508be20bc3d988e70a62446c7da8fa510aa10cc1c8913511aa15947e951c9a8de189c25184b1239151c61a88355025651b27e9c35106a602bc1ea88d50722231a7a7c0cb1fa520be47684a30962509441788c70a9a0c6429b8f4ea8df07040c5542d84da50b21f4c4cb07d151b68a888e0a8d723547e988549d1f0a7474753898b5e0aec27692fca707053408b8188a5033dbc86f8fb4a4b7442c9f64ea9a4b64a02749c2d705a6270a725c2db258d388e7258ea905423d5a142c285053a38da142c2851c620a1c7114285850a0a7c749532f8c92111ca2f52678c3a186c3244eb384da0b82758c549020938d693390fa840b05641024b7d860645e253bc5170a321922519ce751c560a2c71a497fa4f225fc08989a68cc34cbc3308a3306362df2330c30114ed12f69c493831d6612f475845df8cc2177a061c0c300f606ba666c65d199951a62d684248183030405d83a0937b08a44de400785ca)))) (q (q (q (ReplayFast.packedGroup 6 0x1fec1848f428e5b202c469880b06a20d548a888f70156205c33588ed109a21fc480878707ba1cb4392915f0fe121fe40580ab2236205a426c4571fa63ac2425c0810d2902ae40580ab0f2b1e54235846711d91e564698469118d02ae1a883550156233c3ca9151109502ae33580ab10161a52055c14502be008400980810156029412c80090caa0c048f3484b901619ac46988c7119219342c8848125e5202e041832d0cd6212c23f85eb101621341a88355119e22dc3ca88850e4e1c4c957887e909b202c42585eb08fe0cb4335835106aa23147d58851119e22dc2ac865309f6220c7f7480b9096202c23088a711520f647d583e30042004c0af80a508c219ac1a78353285614a442688ad0f66215445588e6915b006c009805c909b230442687a91157194c99548a98cd60d3c1eb923f1172236c46a84fb06b24c9c1f148a79096202c23083bf072248fc1a7835106a60f8c2428f651f163e8c1c291091175202e425880b08ae1164219480b9016229a41bc4a3004212c41a7801306a6152441b48a7901a11ec219480b9016402c1a8835522a210b2452c6430c4522860dc93609017212c0128013023a21a4450839110160f5c7ad48a1869e0d4c1aa8f651f2e0ff4731488b8caa0b5476b48158cd60d441aa8814910b194c1a883550f2a1d14441c5a710ff4544464484b919623ec471866b069e0d541f18485247e22fc1ac84fb1ee23dfc421c3f71f0d20562d3946c8cd723a4461923f1096241c33588ff223620542348869004a0d3c00983511f26047473b466b918623a433588dd10d2210a425c08311fe19ac46e884b10d312141f1484b810623fc46188e91087234441fc34f06a611641c883591ec920ee6b48d73070a3652335c8c311d2006c00983d711a2116402ec05d008a121433547cb84aa1f2a41bd02502091e660d881b70f3120be3ee812b11ad1a561a783531b9e1a52416d42b068920a6414802100260d4c12c83e3014a373a414c4a309620d3c1a9854d25de50ac1f14821861e4272409c65f092120262f986228d9306d432b93468b070c6c36440f58b0603d23ffc4fd1fdd1fd632891668fdf02bc41747d386d643ea3e3c6570ae91f061d58f3c8f7b0c6c8988a9522911ee68ce91de8f5f194419b47ad836a051c0b946138bca194430947a79dee374c1d58ef48d7b0094009811c8d6308947514431806a133c1d386b108610aee2d782ba839f022c42a40f581ea0b940e786bd20e11cf60a882f28a731cf41d486bb0a711e4e14e829b1ce91a56a1883459f3e0d147b183b11be90e4e7cd83931ec60ebc6fa434587520d122fdc3ab1c210f8e1f1840f81d601121f1d08300890e4e1d383b51c010d161db8e00808b128c1a784ab06a201142838e88808b01141a283739b1e07bc67f404586a235c41aa9151117a360c20780451a8e0b6416d80090faa230c0dc86550bf501161a780451acd0d1625184ab0a0d011667f87ad1a8e133c3d38865244e0d441aa9151117a0d4c6bd8d831ae21e4c25a8025068a0ab413c8d1505c6011434a83e307ba0d7437786670cca0e4c1b947ad86aa360c43284b5004a0d4413f8d3504f2454417188bd0d2a0f7445d47a7806a33fa3cecd671af60ea46c847958ab2155c4288fab11891e461a7835306aa3d8c1fd8f948e1f190c31e85da8a5f19642ed452b8cae1ebc3ca8557037247f21f0c1b905a24d821efc26104ba0cc404543c5869e0d541ddd0a31efa39d41fe8fb086df190c310417583520484929400991420f7c0ba88b5010622b41b788a50116212c1eb88b1114e0e4485b870f0e160f143ff8461001214a489a83ba878b0f7c0ba88b5010622b4452808b109644e444183c525a90f7e074836e878b1164454436f8116097a1b6d0b707221c3c38583bc82eb0db44528601116250c42988485115205d43ff834f06a60d547d781831f3d0db64528601116250c4298879d010205d43ff911b115a117c045884b06a63e941c888a707ae22c43d3864f0fa645f20bac60128622294045884b06a60d540ba830f110611541b688a7116226a41eb87a686db22b4452846b0116212c1c8912d202505d645288b10116212c4d487a702ea0f5c45341758116212c29885590c9e11ac1a7835306aa120c05c90ed115a115444193590f061de43c0871322f61d5c87d92bf0ada22cc45090c5070a22ac2158f7a81173eac0ba83c50116095c45387ff116a22c42ab864f06da0dbc44188a508d614c482c935886df022c0ba83c504ae22d4458835506a6115445687ff06da006c009802500423eac45390ed28850db60ba83c50116095c45a87ff06460954410408b82ea095c0458175094612c412a854881170f143ff8fab114e05d44528083115a0e44230808b115222941a7835311420d642428f6281170d4c3ce80e31af9020e23a868480131e441a2834f06a20d4c1aa879d08ea22a4456835907223d647b48f611be20dbc1b6852b0a5e0f7c1f0808b010600221e2c17504aa05d412b88210f7222d44588fab114e128c2588547037a0d4c1aa87bd08aa054445688a50f5a14cc1a98391078a3ae40f7823f222a03a474d47bd904222d4458864f0aae220c18688a5243e416c3a988ad0ec23f4c22b91788f7305d412b88211f56229c458946b06a64b3445680eb114a14d41c88d808f5b22c441084a30962) (ReplayFast.packedGroup 6 0x3846f54619803212940e884ad0022016c282937e8c2f217442d943309fa3a9a295c10d0f9112c616e84b0896b075416f82a4896307540e882ba895707540e982f305ea07440d486430581128e0ea8e371d5500960ad802488ab07540e99094881f11a442943e38c3218ac30b43df85b240021e3c6430c7e3e3c17b43bf86d61c3439083c70c6e498a1aac10f022228821a9c4171cf50d462ab801a869f08fc12d42fb934e14cc4d540d380e643da045d1b701c6400c02480471f01020e32386410bad017e2d584f080bb19448878336808b0c5452f402583aa074c2fe82fa8043008418a831314d900865a4831b1445006e32b91fc802735441c28d5c8013017c00480d307c601141df805d004a006c01080130106208c88688bd0faa22ec09581b926c21b94345813b0212043c1aa88028107034c02e910d0116017c0048083008a0efc25a80250036128c01084b1069e12ac009835106a60f7c3c387cf0fba1f8c1b5840f26c206d43e1809f05b637643ec8f1707563c2a207c0d300ba022c1ef87dd096212ac88684a3096a1f8c1b5878700be1ba438990fb0f950f7e02283bf001206e49b086e50d16034c1f1805d221a017c32b943d027e042409594711066043c4078355890a424a045c3d700bf01140048657077e017c7d5808b0f5222e405b91668657488c9b0408b80be3eac0048045077e022c27f852a81170174886804500120efc0dd93610dca488c345882f27a61f7202fc0090662097a004c08b00120174a3980130036017c25184ab008a141c1f1808306562192045c0090116429412c84a30956141c069808300ba006c009881d05be1cb2069c35501a6084c2428837116d0d5625184ab008a141c009801b00c2034c195c48509fe020c1df805d069e0d546a58d871ad636541fa82db10d5073e8ec87c68343132c1ae40d38426103c1ef40838106006c009806081070f8c02e8485221a020c88d8013004a09ec09080d303420d3c08888ef1cba3392069c4b5094612c425587e10fc61f9c1ee88ee8107004c02e802504f60484242910d096a128c25884ab06aa115419580d30fc21f8c08992250fce020c87587f081a7017488683bf0f3204343fd81cf11c251c43d9848102761fbc3468ce501a644ca3fdc34f06aa4e1222ac013004a09ec090848508aa1f5445d8803116e04442338ce488ab0f5c009805d004a09ec090910d08aa1fec3f0445587ae004c02e802504f6048488684b506a60d5446c845504f2334a3fdc34f06a20d4c46a88c711c220341b5810d1cbe396c1d38e4e8fd713fc67347958cf61fea022c05d0f2a004c16d82dd00120d441aa9151077e006c03080450baa1fac0dc88f310ea2304095813f14ca0d3c1a8880b99f20a746bb47fb8dce0cd23cac3bf0036128c1a784ab00260d4446080610a0e1b2669f8d41070a352a1dfc3bf07c61f84364801300360184251834f09560d5428387eb09fe12143c8cd6b1b0e0fd46ca4787896a128c25884ab25c91d162ac945726bd1cb60308cec8d930efc3ea46bd8cb217621a1c1a506851a169b88cd48cd71914311450d8af60fec8c043bf85a21fea196c5af057d01761a8835522a20172195c0250026047497340ab8cb611ec311405d80ba19ac1a78355065602ac46388c511923eac42888cf247e22dc32984fb22ee3dc47d68401090a3eca195c32b015701744638fd701550cae02e88b700ba0cac1b588c886570d441aa842d1f1902ae02e80ab06a60d5444484551195073e195832f039d0176286868511b60efc196835506a602ac44b845511f6116400d801300ba2302342c50d06aa0d4c055889708aa23ec19683910d0a1e447d046859182121441f43bf877e0cb4286835506a602ac44b845511f61164454450d90d20cb4335868528621b24286835106aa0cb436486bd0156227498583dd22a223da364c79508ca213440b46959e1a377a342c6850be6196c31146858d0a02ac44986950c4d1af61a7835306aa3e5c7b783a91f691a561968459094612c42a482330d2a0d3c1a983551f2e3dbc1d58e0a8d2b0cb405583dd06a20d548a888908d073cc41fd8f3e8a1b164499b44339efe37e41d78f66865b0cb4476865b015622342f988690c450f160a38461062e40d2196c3c501562234300832d06aa0d4c22a88e308be057c42588e70d9220a400443c587c6121421940ab8e5a1af41e280ab065b14c447340ab8d7a1cb41e280ab102a19ac326880d2236238c22f847f0bce0cb428690e70e521b7c3bc874516fa022c42a855911cd1436406911b11c611fc2f3832d072223547d5885511ce156428644879f5242247b583b11bf90f1635e872d08ca19ac2c88025069e004c1aa83c510d23f4c08e9086878b0d5435e872d08ca19ac2c884a3101612c41a78353078a3e9c7c183ab07521a0c8e08fca878b0d441aa91510e5a19ac2c886bd0c9a202c1a7847d0d2a060c1e28f43090e0c0c184800920020b64437878710e11fee161905f00111e1e23285e7069e0d4c1aa83dd0e563dd47cc872907521de430746bd8cd61cb41a883550d7a446c46388cb0b22454446493b707ba12147d846bd8f0e0d3c396866b015620342c8800906060d5435e8f428f0f0094009811d01561f0c40687870cd60d3c1aa82d905ae38f23c3c72d0cd602ac4068591004a0d3c00983550246)) (q (ReplayFast.packedGroup 6 0x1c4c3ec80a3013e03840e8847b0f6603ac1eb87c91a2e0ebc86b87da82370e44366405b8f86016c0ea81d301c242543d18895014607540e980e1212a074496286c1111e2264a3787d080b7038405187c320f20b0c32e81bf206e009419781d503a2016c3dd88f9016a11fc0a592c511e21fa409581b7169d016e3e180e1014619740df903700b61edc2f580a301c219740df90370f6e11fc012855920f20b0c19781d503a24b1436087b50f7e169c32984fd240d016e3e1811b0b7650cc00c801100b6203a08dc11b036e12c43f6411b8146038432e81bf206e12c401280b5065e07540e888fd08fe052c96288f50fda04ac34e8b1a81471ecc05187c5014607443de937e81470754051811b02460a143fc411b823607540e980e1212a028c3fe881101d620040fcc4ff0f51046e0128237283a097a051c1d503a6038484a811b01461e8c0fc84a30f7a1f9c18388028947009405187428247008c008812283f3028c08d84b50f4207e40ea802300221ec409181131c66389c14584a2896b0094051823704be129425684b483f3028c08d81d503a6038484a87a3094a12b43cb8307096a1e82051c0a303a61ecc12c80e103aa42543e293791029028e05181f90f360f5c41541f981c24d9c0ea81d3212a36c40fc879f0fe21f54a0e88808f3f129425981d30a9229c20fcc025094a12cc0e981f90616152476e479b904e07540e980e1212a207c01284a509661524406883508c24b52051c11b03aa074c0709095004a007c008879b0f46028c3fb411b8236033c3cf480d8cb6042a3fbc1f90fed046e08d880c902b2054440831310c12056180830710c5046ea0e811b060e21cc0678019002212c402d9433101e03ba08dc0e103aa074c84a941d00460044430811b0509203e27e87a8901b009411b93748f57228c12c87aa8ff7016ca1987e68a0b1b9c19e44b5896a14123fbc1d306163724042808d0f551f160e887ee86730ce46da40e181c2009411b87c504b51fbe075937e8f8b03840128237094a12cc0e9825f0a8a03a411a47c3804a1d0e11b825e895700bc8c440e1895600943fd85590f86096419781d503a24b1407088410f8a207c418864f0bce1204258883d0b4e1d0c3b584fd05ae4f5a070c4a509661f0c12c8547004a07440e980e1113607e43f78a711da21fdc74147ef8f8609640ea87ee81c3129425987c304b2151c3fd81d50a6603843f7c7ef05b20a92070c1d314e203846af47fb894a12cc3e182590a8e00940e9890310721fec255889503f20c347418a710fef07a407087f68ff707540e881d30ff6225439e881106463b4473f82191da51fee01281d103a607e41868ed08d33051434c41fb837e07ea3e1c7c3094a00443de86d111d612dc0ea802303a20044962941d20ee04849c247c38f3e417c16e80190022016c0ea94330ff61f0c3dd87bf09fa340c69c8283100750743d047fb83aa1fa43f684fd1a0634e4141941d0f991f0e00881d500460744a0e92c50f8621cc077864f09fa049443647a983aa074c3d447f7894a12b43f38d3d05ba14123f9c4fd0ae91fc63f887f3103e0c743fe47f3860a0c1c3f947f19036218418587f88fdf1fbc40d8861061a21ea3f7c7ef06120c7c40f47ef90820c1444d47e783a24dfa3d2c65127c91e5e3d287a306021e5a3f1c55725111f8699a90c323451f760dc82d100350cae0dd832a8fab1f543f98301103d1f5617f83170ff91f3e0dd93608f974b14216452b9afe3672274c2d309fa006a012c0250a5613a23e4c1d10c334ddc659452b8a5618623e1c12105091ef600c801100b51e7e00c81d100221e7c3d9c4a5095a141a3d6c1bb21dd1e1e18191de8a5712cc295801f0742095407484b3094a152400886d1105913a601284a50966074425681d30f0e09542a4882701d203ac28384e88f0f009430cc52b07b1185e16891668a57032c2b293c2867307ac6f54061894a12cc2a44025804a0ce43fb847b0a56006425281d1095a004428380611a2d18567a88ea505163bb2295c02506721fdc427885308b2216432d90a08673009422a88470c2e212442d865703aa06d4295830105520a9408482c3067114ae422852b004a115442386171092211418981b510b6195c30c833986721ba434b909f08ae0094427846110b2196c207c5f10c45009630b884910be18543fb831b0f0e21143e186e90dc21a5c36a87ad10b200944239165081e042414684a28f5b185c424814708c61ef43e4478790be185c42486150fee0c6c0da81d50eda4a643748697055204242078847004a216423187ac881f185c424840f213d1db60ea91d08c2b075430a82c30f0e186630b8849058e1f2230ac85f0f66211c2f3861710920c0c42d86570c321f2442981b90eda1b8c3b0861508ca213a3e1c617109245243e447b383aa074c39e479f80b64dfa30cc531109d185e30c86168f33193c29986108c331f2425588470f662114182881910b609643cf8799058618640ea81d1036e4b1416e885710ba169c095865324e11ece16c87988f5334ac1728d388f3307543c384ab108e0c1c18487f720f2217a30cc1d50c3209f43c3c2a51089186630c82d910891cb60db81368c33185c2558847060a0a74143881904b2075400c801100b633c230bc1d103a612c442e86170c32096442d9433103213f49bf8edb042e) (ReplayFast.packedGroup 6 0x372c10a8dba91ff086c1108e8491fb3fc408e45c185aa17022a6c4af0a9923eea2388fb058a0b344e048fb81de0b5c169899e91e334144788d2c91f30afc75982c091ef087c76d48f591ea33bc10e8cf491eb08641118d2091e729c454e821b04423a1a429cdbb10a6379a19cc3391b8923c610a8d5e91df4db477048df85ae0b445c648db91b6237c515830d148521467a488511d8123b665c8cf3044a3532474c8e91bc5219602a8865035d23ae0c093ef278d23a61d88fd891cf4b14827911891cb079c67648e3893e0d82470c1350b7209b416048df85fe0c6451b48dd878e260a337c2130cde2d5c1868b9c91b70c5c191830b16bd016602c87b091b30c4418e831f1485033600b83d10199235e2028d688843108432448d580f2083a2a3c4d10a8d234e268854891a3194c2e244cf8996133c8638ece919f01cc1ea406f807a01ba213c4e3084d23363d585d68a8f29dc2a3409d81320272465c5fd1d8d232653b85fe918f161483b48c59f963e241da8e20918749e44bf89ea9183519c7fd48bf837a061a45ec2db0bb122ee65f8cbc917316bc16d86bc916f19649f948b5912e1922459c403108122c64208407210d16d686085b509710a26519828925be3b0a457c4af041d1536250854c915b0ff42038e0c9157161470f48a99b4a36bc1fd8da6914f14dc8a548a39146100c2028f1491473c442038f24913f100471f489d880e10147bb489b8f6a0e0244ccce719b60e1466e48978b6e16cc25c48958a461922449c5cd0ba61922448ca3f06162d6a447cd9b1ada0e146ba488d9a4634941c28d2a91131eac2ec4887811a022449548858026354a441c86f0c861af2440c5f310dd21fe03d852c90f714ec1a248758b5e1762439c8670a8d21c62c382b914ee12e2437c6590c4121b63038eaa90d71ec43a181ae8303190c31e85d882f706040bd81ae90d33c241508e3890cf1eac3b14865883e0dfa431c2991d55218698c80a690bf01cc05340e581ca03740d7485d80fe009a40ec2251039216e1508f4a8897112c32442f185e2083a42cce7d0679114e2fc845290af0bc4108485580d22072429c22310a30884709428994660a841448efc909f0554013484d80f60e8a3e2c4d1232102f605e930e889b11343e28e2690970efc8c54849a1fe1f3a1a1c26d06851cc68978731208d211e32d847509211816210843d087e192402a9238851b193431986050b7d031e063825084d30a341344845803a0482420c841108a39b42008e50908b0fd41fb8e589083399c73c483f89fa0b5c2e1483d816e155c8284839906a2af45598531158120de1509396906b49f45e0853717b911461d0839f0a461142419c64d25b520c60da8301282e427a417cd7d1ac60ed4660482b8f56176a414c1771fed209e02a83809047197c2159402903f0884047481da03200b48c6481b895212842834819937a27bc18189b2902f08fc11a4815819e0982408c57b2355203e10c853c90070b2c16289b6900308fc116825c8fcf1f9c52944c1898200cc1af47ff801650023fec5d505c11fee2d386530ffd1fe625784a10a911fde00591c68fe308b492b47ef87e617b431147ed8aca51423f4c1ef25491f8616984fd0fc11f9e99c8a38878f26b44b7830312e10d0e16c83c726220af431e83428fb749ec88c459f8afa131430485130b3e1d7c35d86cf000d1f66327853122f91f562d685da8fa314c494447cd998a121466345278ab2006a02ac05524690bde043901e82b7056c2fe916f07e20bda03ec07d0a4e08323e4c3d704c11f1e2ab853521951f16755828d1d151f0e0648026801300248fc46998bce1a623dfc0a10136153a037c06f26251ef63278531225d1eee0db87b7a0de4d923dac4e727890026004935281b7002406d47b380124ffa2fcc0090bf116c600485b0813b002404e47b18012251a3d7c00927611eae00493dc8f5300249f047a3801243f22b0c0090ac11e86004923a8f3f00248b5479b801245623cbc00920591e1e0048dfa8eeb00245a54629801218a23b6c0090ee91d8e004904c815b0024056474380123f922a7c0090a9d009e00480268973002425c45bd89f615b431b85bc8d9b11dc90e469d9a1233ba25bc1b9170d12d6328878689670c643d7443187ea10c2258c5590f8d12b63299356894b0eaca0444a383764fc223cc2db285907e62c48f1e82eb00b43b14139899647fa091c5a9242d031e0048237004a031a070c55b0271028e16a927680c30b5c8b940238ca24b7200fc64d253500660a693488023007c00c80610146027c0e8801128661fba008c0a303aa008c0e880110b5e0aec16082db02e9006605187c3003e006400886c10ff5007e00f806181460384030805b88f6189a00fc05b003e07e4075847901c2028c09192cd11f2074423d87b31a2e116447244798146027c07580e10246074c11a8259094a0744008847908f61ecc68b87c9113e1b441d783b509fe3d9a23cc0250ab214a494482d1058a1db43e641f9803e028c02d809f01c2074c11a8529019e075484a8025110e1eac46682fd0ab24a243b688668247002407080a3096e129425984ad1fb64f2c23c9424803f016c12c81d503a6038484a801f110222bc3d980eb03f2227a00fc02503721fa42ac81b9032a028c02d809f03a608d429480230032007c008935f0eb6))) (q (q (ReplayFast.packedGroup 6 0x270c18089b492ff29e45204441888225fc72885dc92ff417c4bf8a1d1a8d110622083729deb005c76d4edd89fe2b72220d1930a16197c4bf905f1bea09849b783d7266203a42208edd068a384a76ecf1b1db9110632f839d08824fca76ecab315522b244c58ac323b235ea56bc60915ad25fe4bf85dd1ca23b72778cf4f07b13bb6776808d011224ba776ca57010a25722ffc5250bfd3b868408b5a92ff497482f83d70a1625fc46f84eb1dba437c7444edd9dba1ac2275d04f09d525fe4bf8edd81d2497276cc1e104b5112e22581ae9437286c6a344eba53e0df491e84eb057d3b062b28edc9d0b16b41c1437386e6351a477ce8511de088c10c8ed89d0b3a147604edd819609420f6c1ed19713b6e00a815d1fa9273e4e684fd139d3b5e4ed853313bd200607488009d03086c7404ed59fd2083a1b7c52f0cb20dba2d0c26104b6037c128459b81d223ca24ac5a1092a166a769c7e50c913b460388eb584864c5a742ce85043a3a8a50dca1b19fd3ace7ea90e09d631b9c3ab8e909d2b511c4e782cd13413a4629985709d1b0c7c299879920ae15c271bc4ff1a952656a238995059a26126e5c4e30a0d36c66798d3d04463532434c8691d2903fe07f8278976f3a4475946618cc236c427e8a4096e749cc5ce4b5d85fa0c545b94a4194822d741878bb69a134d0442782f2804300846848b2296272c4c5c7832114711d8e2d787870ec52f165e28b81063629125bbcb8d09fa2e2a52fcb73173a0c0452f4b3196ee372c8e58bac96270c541898a5295c714c49c5485396264eec59b485196622cac58f8ae316661d1459646b190a21ac44294db18cc213f453c4b7796ee372a3b7ca7726591adea2084fd0d6e1dbc46846b1844e1ac2479cdb111e528562ac855714291d8e7588762967b044c0888974808b01145908a2106362cf2226c44d053a0a0c77a444d9d6a0a1c7464285850a1132022c045173a0c8451d404586260112520ca79148127ee0d489fa824b194c09240ff81fe4aa2448d07b11224e82459ce370a9522c67f88120908322c442084051165399e170865f1bb716bc2eb46959e1a1a5473383a71bb53b1e55f84fd15793ac60f1805e955f2abc7584eb98a3e0e7275bd247095e4f32225c44b25213ace54482d113093ac64d182d116413ab6077850109fa2cca6e2d3731b893a6e28f83a29d2f403480b91569d230b2c16289869cbb0a5c9004dbda4d239746de4e8b938e2cbc0868a48955f0b2c16289b8912b1974557451f8a3e2252686c1bd2155200e4018d0d163d093e159824e9d0f00443b14e8386460c5c5944e7f8d161cb273cc2c5059626f273bc5af14ed39d624e91b89cdb485c2a54e679e1a375a731c5431111397e6fa932c9767140427f8bb29cbb49a491984031f91396e7ce83ab1ef1395631a91129ca719644444e519bea234a727c3c9234e493a344c65f0d1138fe32c862290bb1ec442e4e39a8360f9a707ce0f02ce39ba71bc12f24cd38ce83b83ba8a2f145c4694e13a67a262a703c5af0f3538061688992812718340b680929bf74a14a1c4df5894e127c2834df1a86e2eda6f1c151170d3776321863d0bad37661f3941b2359374e32386450b1e15821fac3f51f61373e18d8b54919b19644664dcb946229b41818a3c9b9313fc2808a749b8b2f0c27e8bc09b7b3e1c2028f7e9b77296c27e8a5c9b73190c47c4db7a0ce42026dacbeb09fa2fa26d7c49d280936967fd93510fb5360625790f89aff2dc427e8b6e8bf73e742fd8f789ae335c46bf8eaf075e36da6bfc3a7075636f26b8cdb91d5a0ed475b49fb834a06122cfc2870b3d1a661848698920706c46b848d9920627ea1cfc8d9073d240e1888902901f132440747bd88be1ef26bdc657212d202632e88089aeb10ec24f83a3003a12841f947b983661ee26b9c0eb275d35c609590208a73194c83a434b898e14e20e6c34b039916762dc92828a2f145c2ce479ba5ea1e6a696c29b053a3902692cf771efa101472945058d6e141268ac29d050e3a42686c2d113410af615e92f50e8522ce1fc88b31ee9279616982d113c934265d68321147916362c692a11ff91e8e97a87a299df0b3c5d54cdd85920b1c4f64cd58b0a1092593c2d1078e2c9a669cd3f076e3532593c2d1164e26d2139c27305e520be1d7882e998319342c985be96cf0c045b348558762215265fccbf19820ea46654cbf876e0eac6c04b8780f20842458d087116239525beca1f163e0c6c59b4b27860223722dac5b50c912a1e54b8b27151129965528a86873f29949598ab080f701ec1cf4b5b9faa079a464c15311910276099809c96a706d419e4a99861e2a625a7c2c505a603ba5a5c30123a92c9e18d89f8955f17c43244a9da4f64eba54ac1170232009a464c64902a22322538c12b027e0efc3434a65862a0c4c5074a4399ea44146a84a3799ea07a46864a339a7a3574515c1ef19e928a620383ff1e590cde32a8336943b287455782d11329287616982d7130d286e0f48d14938348f493d916306f926ce9a181ae8fb71f6c96248df91be26dc16989ce935b00440c5818d00721ec24c1c2171a4125fe7818e97044237724b7c1a900fe1d0a4a3c8d9143a0c64514430b86162872495c2ff062e28ba483d39526fd241615483f10775240e17f8317143524066ea8e95042e3b5247fd39f11fe) (ReplayFast.packedGroup 6 0x84156937e8bef004411785430cb6188c3218645015a17cc91882ad09e2005c2fb82e10f4310ac1bf45f787ae175e760825e8b17031c12f40f581ea418c051802908c70a8c73440f5814600a4831822f046614a42a1865b0c4617c42f98011015a191432182db0546010c156826f09e2031c13383d726fe28d468b908f147a29a452b8a610e8a299a051c02920c608cc05182d901e90dde68b816d0c31028e01490630466028c07ac11f050a422c51140a3a51a0b6c11780a305ea0bcc0d486430b120be413d83770052418c119821311f210b4214927b28c208dc07a84470a5637146008dc8888f2f4c52484631799028e1bb802916620b6c01490630466028a218c58520f9028e051842d026a16e421492c51aae32eca308d5b086228946e244319e723bbc79984311d4d028e294842d0146105c44240a397a22f3c5c289c709fa1f8431b80a286ef00a4831822f0a86196c31190950be20ddc08f82851646288c59c8b1716860c042308d5a86ef196c31185f1002202b484a89b3055103d66c28d371ab634a407a8d7c805308bc014837705b2175a1bbc029243a4a34831822f06ee0b6408f85f710820a146de858b1c8e111c442835326fd162e4f284ff0b1517d66b28d16884f3ee42fa43778052487494683410c4617b42f882d9023e21041428dbd07da10ac7564267885a0ddc1ec4029a0c608bc7958029084e099c6da83f587ea3d72133c2a304da241416d826720524462213c4270baf36d472b4427854609b49c882db251a36f4330937e80533cac831822f046600a421382e10cbe1244998811f0346097c5a390ad2116461a213c11f0086210414285890ffa21040088dbd05c2173421584271c8e111c4428353058206b4a32896e888f2cdc2348a1e884f4c8c27f885284cf099c7978661088d099e7a286611f7900a61548f2b002208bc014826707ea3cbc2c484270cc2142c223cfc308023de2133c0111eba3d142c48267084f197c24881a51e5a16b421385d710364212213c5ad07d6175c53b87a109a2109a133c6610a163ef2014d0630052099c22345f590863dc2223c2a90ffe3bc46b24267845e0be40148f2b20c60b6c2fa928d04ce3d046e284671b92111a2fac2a91e5a0b6c11782f904f6418c20b928d0be9290e5b38b8e8beb084c13388851486111e232846714a5099e3308d9d080235aa014c44705521ffc13d8f2b002208bc10982db1de217d4a1d86830cc20b8c68480291c12130c0ec8eff0d461b3c1338ef307f63be2704cec91c123aba77fceff23d23eda778c0fd210a0fbc25492c503ce091c246945e888f08bc17c8f2b05b6111c2fa866128761a0e7e48f7f07f63eca2fac6831ea1111e15487ff01fa3d2431e86450bea111c4639185258a39d477881e69e930aa43ff8e751b0241f420c92c503ce091c79fc48d0c913cae32d86230be23cac9a888410546047a795c65b0c4617c42a18011015a08bc795864505c2047c830884104be26ec21593309e57196c31185f10be6150c00880ad0bda08bc15490851e5626cc1fa4d65a73a35941fb8d6e9e57196c31185ed0be20aa484285f30a860044056822f13663d72778c2551de126ce7f482db20c2097c0e280df1fe205744d94a25875e0ed479543f587ea100451243f587ea3df279ec25104bd2d065a0936096d32fb45c9830316d13cbe7a584011e5d079600881e503c61ec4a12825e9e5b360483e4f23a1421fba2c4c2f926a20bd417985892541391e9d98e469e3f13f42b84efd9efe385c1d58fa29dd713f48194e8f82a6113a734d2c127222cc49bf4e57823e21026dacdb526a138f60c68e1923c537f66c090849b6b0be47fe4ba3910a33c467c4615974618522fbc73d05ea0bcc08f85f725422102678c283053a34ea5fdcd07050e33c25f2c08701a92d068618570824b2fac6da8be912ba04945f247fb95ca2d045a28bfb065e15643fd4d158dba0ca25d1cd151d920a0c77f4b1996322e8c1438e8e97473bf41418ec296333d2c775828b1d4516d632186470b69213628d884c94c709640314a2587ee3db24f6d351055127965128b51061e2c62291c523207525fe4f28ba305ae25fa430c17d10c125f68358d6d077232f24bbc977213639a41fd8e5685e301e417842a79c7a0a9a456c7c906f922a645488ad14c637f2495c92b12fa28ea413c055035e209c062802692af03ec9184887910e255a164c9ed137a0b244d24969911e22ec4b2c3b9119d24ce1be837f094e47d2497c92f12ca118c4b44887910e24ca71ec3f11c793c6e20c932e9e07223c446821919f13a162d58e849c834a9c794860b1e4517fe17685fe91e323d4478451f8a3e40c2064c133019138ee20b933296fb144c78148cf876e35a2036c06d119d2c4e67184071b250326064934a91472c4c5be489f914638ec44f8e4099a7334c65c4f1780ee06ba66accd51e2e0ed41db8f229e2f37841d98dde9e27450c17c93a88cdf19bc92a4f0d806a33ca785c0a101361e8a6ebd319014933567898f110772375a25cca5717260c045b44427884e12e42d88cd49e07132481181d89def353c66b83ff1a8929e66a782a119ad290699089bd05ae2eaa4ddc58507d925fe4f289ba850325fc16b83c684ff09fc14b828119e109fe69d827f1a0d270e08b8628936b015c3d148dd80160e0a1e3c3c711ba)) (q (ReplayFast.packedGroup 6 0xbcc8f7884e884f109c34142939b2a07bc680428f920a218c149828f1d9121760c68ee5022e21723fbc5410c3a398a05ec0bd0fed1ece8cf87b294a714ec7894a4985b6381a42ac22510a9167e10e859e938327045524a438cbe4fba45ec65127c521c611991e490d7027c686424d8a420932425c457020920a62ab884a83a3074443545bd8ca616f22aac5af117907560ea887088ab068c414400988aa00221f4cf1d1e323c9478883e91bbd154e2a985550e7d23fe5218dee905f23fc417444b8896128483e4a439dbe085c7554a3185ae04f203fc1a9035a01fa512cdab1c360ffc7054a15a73233d24f2c7b1031527061888305063e2d7a4d9cee31e2924ae4958a6e920324041108e80926b021c49a49778a3a2dfc10548d9a6a20fb41f992c5048a0402417ca91105e2a4a092c56501960492185c8d916220c2c544440f8cb611d4207424d849a4b62426c84d1e2e37023d3c03d23da0482231c4630f4e35c202ccee51fba01640c5496f895216cc97e486992de3522431cea5052e3d42148c869052a0a444318e2685230a4c1488e3090d321a46968e9d053e38922dac63f0b6925be69f83b5197124be10091e2920b3a647824295852a0a3c14b8e4c8f27353c69f83fb1a89114e229879325c238aa08ac1eb1a2500ee01d81151af1233686f802090b7195c19e86170dca067473f44539c8a216c751444ba1ea054c22944198836106422548c99c860a8479b47a7853a0a0c3d348a5979e13f45e847b38022470c3d9480b9016221244bc0550f410bd61368db905e9223677a81e690a34b144e048459b260fec6c148438232153c0bf482f89fa25da3ffcdad02d205b4724445988b229145dd845d177d116622c8bcd08c2292222cc45908ce2932210c58508411fee0e0818b1c322e1a3f7c27b10a51f9e04d80a1004d114e83e90f50952114a3f0c2af0562049609286488cd719ac3b747c38fce290c6e782e3061e1f9a3e0cb8b17ba0c6c527476f853a3672335c29d0c7b07ac68e463b83d63342231c63b1ba207941d5846305163ba230dc2831df5031606287c28bef2c8451d830716ad17d6320866a8b17096417045898c7e22922b0d33107b1118e3e08dee872733c45fd437789a2372a010c56104a60ddc1c9802100221624231865f1cce39dc99645898b1615861bb90630bea0b742858561153a3a222b0c39306ee17d416e850b004208cc2b0811f0a0e11dc8058dc125a23e847e18f7d1c2a0eac6e245618bea0964010837707b208bc1c9858905ba142c1a0833f20c600442b092d11f863d2c76187931d5915862a185410c3611d444b88b507a615844bd858f055a4eba2fac0210a8a0ddc1c98e668a8b134428593071bea16bc93385448b3310ac170458b84a60e4c17045898b3a16247fd456385360a7472c4507801a2112278d2c51b6a45421c9c2d9072511f686a847d0a591386270926688fb2cd47f44421a10a10f4210843087270b6c1c944638a86150430d8659119a1eac2b1850680ff01fc2a74447899a16640ec4393a0c60ddc1c9850b275d0e4e010801127220ad4159848b0912111c73a846302f20e4c0d744638ffe11f40f38247048a192422281ae888f11ec93387ff270d0fd615187ca87271ebc3d4825e86ef121401042678022150c114c0ad0c45079674f8ee705163cda092c1af05de03fa07ac7430581028e20b89ba811f059c70b40298dae2282010c0210052487480580a31cce008401491610c7e418c805921d046607040c5814f1c323f7459a818d00220a8c08c87b1058207843ed90f51b8235641fa839316d100a6946802905ba00a4129834104b208cc010818d0382062c07c814f1c322cd483181e505b2048400582671b0237041bb8e3d04524b1409280f51692023c2f28b4286ef063459a8d81210a17d2133cdb703cd032621680c907b10796014834104b208cc010818d0382062c07c8fdd166a00442a186230fde190c0568267034f10a421640f58c2a35c4678882f1ba1023e3fd80ee805308cc010818d038200a404782a31b0238f2047c029046600840c681c1031603e47ee8b350022023c32f85cd05b60484160800b1cea36040f382471191023e17081190f6210b496280571bfa4542014c021046607040c5818d20c608bc29485430a823f6c01482a30bed00a6008865b0c4602b43228643166a06340e0818b01f21fbc7728fdd02be084c01482db058241843f2825f07aa033c04780f517762f3c5c28bcd178e1d14579408f9746023a07ac8511aca1852047c8bb19f235dc4468067099a023a066cd6520d900a6170811903ca0b02010c22f0042487401480a30cb6188c3b684912662191406640a3a876197c2e5876e8053008490e8e67004200a4831822f0466028c1518043243a118c156826f0cb6188c99886450b1503360d38f3c814708bc01080cd243a00a483180a316623562066c2f505e618f40d1849081474874008822f0a86196c3119331015a418412f4021a51a028c0149063045e08cc010833f04b20d0412982d91b6a033407a82f901ea08a416e811f05620abc1568a77085a10a49d5864905de06bc05783d11a2e422c223892f14d229ac50a87ba81eb0ab49bf8377144628c41848a6c819b00442a188090c46190c32285ed015a48c415680ff09e200740664021814600a483180f50bee) (ReplayFast.packedGroup 6 0x4ac9e940298052281c0708a0d0c5a27dc0e78927016a06dc16b9128839f0384506876713fd038632f81cf01c215742f0c18127e515762f0892701d6038432f8a050c5a00a49c483f10aba0b4482f89fc8abb3bdc8bf879281c303840dc82dd13f903862f0892713fe00a45038a050c5a27dc070855c8bc318b42f047bb816a15643dd4767941613fc0148a0705ae194c3b3855c8c5b18b44fe81b90052281c50582d111421b9434587d1825604fa316c62d141608ec506802928de281a316c257124d00a60148a0d08561f44493862d04ae0b74a17462d8052283421587d1124e280450583d7140607144fe81b90fd627dc31682c309d64be2316c657067a1adc3748a0f0e26211c31647eb87ae07140e780bf0856197c97c88e7209e13ac2c387e111c24f523e8c81500522834067842b05ba34a2014c02913fd1ade2ab87d08c5b42dc50440298c5a00a449389f913fa071c50586370b7613ec2ac855713ee280c06580630a160b5c35b8d4b03b60b645968ec08053282c27d855913ee00a412b89fc80530b54014462d94164d9427d87550d161ad43b5862d141613ec16b944103ea20fc09e81db0fd527e60db865505aa12b69ed9166839f282c0e78a0d13fe13ec2a8896d095a18b64fe81b905aa006a256c62d039e28342a889ff26ca1d543b584fb12da1ad434582d703ea5104256813d03b6281c3f5c2a1289627e2316c1cf141a15444ff93650eaa1dac41f896c839f1fac0e7855d87ae280a0e7c96d0aba10ac50381cf09e6282c4ff8551025642ec93287010c5a1d542ba47eb92da15742158a07025627fc49381b70fd6280c05bc0b7201a0efc33a47eb8aca09722aec1cf0fd60f642ae80a923260f2c50088d306891fae4ff8a05039e03ac8c98a151401073e4b68a0b13fe190432385d9039e497c08f90630fd5073e1618a0b13fe154416f89fd09fe073a483c039038620963d088b089ef00e427b82d9024113de0e184f68f433b9408f44f781be3fc21c0c039038622c21bbd00b023d00e601c803d001a002c27b838104ae49ec12c87a1041a241c1bb88f28f430d045d9889b079e15262dc86488703358c600803d09ee0964020800d00164a341eb8381093a129c3d08549074220926b1c4f700160f5c1bf4c0184ae13dc93d800b1ae60f5c3c544f787ae13dc30dc2dd0a1513de12c8039007a095c020800d18020b7416c861b09ee18649bf8907044e44fc92544f784b200f412b800d001613dc0f38daf11e5186e36493af1e8e3afc74482ad0c362a2a600c2dd085a0d0401e8257001e0b648a8811f166a300215dc2bb11f521de017920910ed16c6a19850909a242642d894149a6f40f48574d2d876e0ea46ff4d2980c61102433c4d110ce4262689c47722c134364668982996f3564662822119fd2cc64438618942b0d646b3498385b2098247fccb7142a08844c141718366021c0b848f7948e02e450847c78f8e23dc07482d904b6494c0a9818d04f60f5c23d8489090a410c47f82a911e60ac412185fe91ff033c364885491ef1f1c0de809f04aa0634435925313f60aa415882350efa122403c48e391ee3d4a428c8391abd087e10f8cba8f8f0b643e34825890a50ac20b84268f8f1f1c313848510491f1e3e380e905524e44136937f125619849d78619249612141dc8d94904b4e449d747c784b203a43e3825505524b0411a82af0562037c076877d035e01e42468489166235623e3c2a904aa03a411a80df01da4b0415781af11c62e1a30ac4ff180d133e93d885083cb22143e384cf104a18540f2840111fd34262ac93be841b1494106442795662b1456584271591340668091531c1d34067228de702d23d1267dc4fb152523264648e9e8f8f1f1c5454cf1906618cc79d4cd1a86a49fa412cabd156a209455348559f82215470848af855e22ba596d2c5026a22be45781ae8f8f2c7c59589a116662cb40dc87c6914f229c76b4cbfa4b22ab25b1c841090a0eea558c41b1c3d17fe2c385ff0c912a6654c8ab0899f2adc5c28b6305fe133a600d085260a517a5fdc6330b7d2f662f98bd18cb6188242ac8551d7d2ece3da8382899f2f3c5c28a87099d215642a8f9c9663189c59847e98fd23aa2226ccbf08992e8e5ec84fd17ad10ce77e93450865215e0f78d6a80f301e4324852510ad2dde6e48a5109fa293a598c6611b7a2cc25b9c4fb0b8522969d388a496cf511480444cf904a2f1a1cfc4cf20890c2e1cf8285212a0c2a5afd325260d2d761138cf485270a4c6a44a8797762adc29a8bce884f13ec2134947874250aa457c07905d622bc07f48e98b6a10a21cfc39f128e2a1a364cec70a023b72221c6c919f20a5c6bb407b888601ea243c8e9090e0a747544b479cf60944760933291d323a479a4b43968637e470e83b31c2d2d0e5a18f85076a3f1a5a1c3b9076e3dfa563ccf9117608844424ac3a096142a54eca9d1c2d2a969618d9c953b3b147e388551f451b5e27d86d6845313542a58daf04512a465d98b769513135421c4a77958e2b2c5598ac91fbe2b0a537cf391ea63a9c42a8dea8c0715a43014a6d86ca0ac4a0d4a6b96ba2dca533d24b0d3a08749bf4a61875233ea226cd6d1ac60ec465e41e5889a07924a3ce83128d25c618c911290c302a401e886088a311442274905a45625c2431c1ad25c5213e326860e8d07))))) (q (q (q (ReplayFast.packedGroup 6 0x4a7c5b5447b86de2dc427192f708f619548c7943c88f70dbc21f8a5f0c4e4a2c5b884e3129a2dbca378b95201209bc32d840f28be12147fd436f897210fc52f892b0022103c1b785430a821eac297842b054e11ec1808b6d09722dac1ee843f14be24ac2a080110cb2150c444845d26fa151416889bb1e390dbe153847b060210fc52f840f16da21bc1b785e30856118c5b542a7925613dc49689750a3e2974153851f14ba0b6c27142a784aa0a9a28fc97514760b540dc8b6f0cae0cf4372876b0a3e18dc46884fb1489147e51d8b6f12ea0b540dc8a4509f6006a27bca3b16de147c5b884f7037625d416a8d7f0035147e51d80cf09c610fc52f892b002215bc2a185411a1a1eac29784850bea147a2b7c0cf0aee10fc52f86270ade12141b74577887e297c271892b002216c42bb86268b6319642a185411a1a22222bbd1f90d1115be51d81bb09e60b0c5b7801b0aa228ec27b851f14b9158e0dc865709fe39f40e742a7942610fc52f84e31476158c1b7888323262dbc32b82d1287a042421582a70971158e0dc843f14be24ac00885290a8615045b78e530ab213cc16893a28a3f10fc52f84e3081e1964067897505b616bc45c852f085626ec25c919300c60b443c944f78b7618dc32b8d7f05a617148ee87ce89c717dc2718a2f05fa2882271c30106262c52269c92b087e297c26980211476150c23d8d7f20c6142c90290b32121134e23d92f7125635fc5b88b6f0ca614a412a8aed07ae15645c8856f0eaa1d443b5903f27ae41545ca847d83b64a7a23dc43f14be196451d8b57060e2c8423d8b9508560b6c3ea447b93722d5c21f8a5f1476103c5cb85eb0972118e09581b108ba1fac087857688ab1d5c1eb8a451af6295221fc43f267628ea21fc31b21510db6230836c88530b8c8d64427882e41da1f4d0631a750dee2d786bc86f310ec1f342c99fe6011c005845502fa1a7a15fcffd22a10aee86487ce84cf3c2c7ee82be83cb16bc7858fdd0659069e16481a719ba33ba0d3c0ef05aa2c8a0c0c42500221efc4fd414d845a3cf2090c563119103de1b08363093a237202dcb471e9d009e013805a8157134ca26402788f6009c0c680e907b20276013847b031a08cc013900b091e11ec0c4814d02a206ac0c6836701020f5c04e92cd0a52196c3fc85f528be210405580ff050a25045a28b2f134a06dc0ee40ab93060aaa04ec0272016123c23d851b1fb60622013c027013a146c7ed900b091e11ec05591cc81932ac40d740ab804e02741eb80e908f902768058027091e11ec04e83d7208603a40c5409d804e402c247865b08f640dc312911f0a3e17bc7ed818a80df1bc41af402780de009c119805a804f11ec313806f201611ec247818b029a10fc01380ab013a03248d98fdd135a10b42d88cec819301bc2a1854108f6402c247818b029a10fc7ee80ab0022196c064800b085a16d421492391da50326805847b091e062c0a68121004f02ac03780112016123c23d9383023210fc0138fdd13ca016c2a0854301ee032402b8589034d03de805804d11d210b2064c47b2016123c00889e50cb60164216837b04cd009e037900b091e11ec9c181190156004404f81770136270c0138775019102ae037809d2016123c32d847b0b1202ac08c86270d7a188c133876d09c6418c785805980220162055d00b091e11ec39192cd085643d40378589013a41e432d86010c4e17d431185d921621db44ab9063057609f4119869507d22ce47718d3e813b11ec85880210c4d01be04e80f7015601bc074847b120e0b82037c0ab07ae402c07b82c3013a42c4966848f08f610ac2ea91b30a0e1c8c87a837f0c4e14a490587f923c601bc48389ad03ca033454f40ab815606a404e900b091e11ec3d3818a815702748d991250a0e1e9c0c0847b21624b3432d80ab0c8a17bc2f68957041e421431385ef0c8a234c23d900b1dca36bc1ec83d5070610ac47f842708c610cc0778cfb15150606430913881ef402c04e80f70cb611ec2fa86230be6255ca1f40f780b611ec0c0406f80de48443d380e581ee039204ec47b0c4e027423d8379030210b480541819c7e06042f788d286f3402c16d842c813b402c247847b2706004408c865b085617d41bc82a30bbe188c89d879f0bde02740d7806f11aa13dc42e4379a016123c23d9383087e0de41eb865c813b004404e8fdc86f311ec2fa900b00220464247938307b203141ea841f06f221844f2465d89d645422efc47b1a1a189a21fc65b08f63c8a01cc5df087e135401c88111a1a205425085290a960f6432e81c70aca032c42387e10fda047c14283bb16722d144a08a23165e06cc04381dc905f24d45624811807234a22efc03904c110fe12e803981d611042a580ed007204bc2688d73056a499c965403981d61344408854b0c3a249c4b6881509aa127c24e80e901be03b412b80390bbe25dc4fb82ad03ce2d6c5bf8285002e3b6c077843f105d27de26893ae92ef22bc4bb45df924e1344408854b0c3a177c4b6403980723fda4b6cddb05c12046493896d01d603a44838cb7102125b6268892705c216bc736485d84b60b842d0811903c22172493c0eb08812056805854a808704640214811831a3404014434d869a20423f5c14721711d9e8c988228c5b10f4948455d8dae1f3a014c02912d9073e168833c81c3) (q (ReplayFast.packedGroup 6 0x24c1eb825704b2046c53e8a8514fe14e43aa870125722a0208dc0bb00fa024c28583d701d609642ac811b15a626343f982d70eaa34246a5868b05b204f46ae829f151d046e05d807d012603a4075850b04b2046c388870d0e021d449c58539159633241db838c823742bc1c7811b1596332495283ab21be35aa08dd0fb06d21f4c85780b90a721b2c3aa875103b640fc82e81f702362644a2584f082371c0410b8cc907564aaa05dc07d09fe024a03ec11b07ae024c05d84671b8a0964364807d04ae13f44e78af70362070c07781d7063a043485f86c50d8e1a2c34b87132602066409b41c38176024c12c86c901d2371429a807d07ae119c046825709fa2bdc1b68ba30236070c207854a83870b646f0411b80fa096405d86c901d203ac6e2808d012614d4161939b0a96332a05dc0930cc603a4075850b07ae095c12c811b01760b0ca2d411b82362ee45598af1178614e410f8750823703e429a838f157e2ad453d8d370a7102ee03e809301d2037c28583d704ae09640e185710eaa1d6c3a8876b0e2640fc05d811b157e2ad453d865327ae42dc87d905515722aec1b481db026a45441f5944b258a06bc95082be8237023470e820b1bd6373410a8dbe81772ee405d8ab315e23874890905c80fb03a4285825900fa371452280bb1566009c41c811a80fb024c1eb825704b201f40138a47005229445bb8a1112e623dc29a86531e3e0b5c9dc87550eb6076c3b5871327ae42dc85790fb149629341c7836922a2512c962858d256101f607480eb0a16095c12c854b043600a45bb807c8437024c3cf825901d220e42a5850b07ae095c0e1821b08ce155c2b9875b0e261e3427e8af68f1b42dc8578ba3071e11dc0a993ed0209119e27e8bca843715c43ad8713166a046c55a92c914f5046e7a98e1d04423b2a049c0e901d6142c1eb825704b221740498bc1157a2f2410d8467149e009c2a588391c3a2cd408d8f5288cf096455e808d1bd60c74a0e8b328437096412b80eb01d2142c42e83d701262f2455e8bc108ce293c013854b1072332c59a8d5f02372f5c10d811a8127096412b80eb01d2142c0498add17ea217c3c68b7708cf023445284670f991e3612c825701d603a4285809310be2fd4013854b229a301c45284650f19217e5fa8add00fa33242a5808d004e29d2049c50b01d203ac12c80cf0a0233246c784851b2a3574049816d1b36082c2a58d2b004e086c014485d95062bd457f8b0d0a02332403e808d0a96009c50c483f999221746cd8d5d0416086c69542178ed61ad4380868b09f60b5c41f8cc9071a07d409e8217250d21761138d5c843f40fc82e821d043d01f66cd92a5199201f411388e2902b13fc29a8d9a847b156411e47f38ca61fca408c62b17f51d7e6ba86d1001a003c75b453789921c6c38b86ad0ebe14dc0ec407780ee03141d047f1967e332207cc0f9076220443f884851c21204607c83a922161fc42428f7881cb039497545378a6e4e023f8c0f907620ea41d68f7f2216385a07cc0f91c0a0ee47d184851f3903e67ce910b1ece0ecc2428fa281cb03e407291c28adf03a43f844c188061302139c5210add073e0dc81ce80b7032c02d40938772024a027c04f1ea905560aa827290130b0c27547eb9e36231a3f0c331164d024e11380928f5701047f3479f8ca6193c5ef476d836206cc0da89128bd728942f5869507f238322f5c3f7080a369a28ec3f719c110e671684391c620fe475e443987ee1014714423184c2082e105822f007210e2105c22f041617ac118851d11aa03ac11f8257017e1db40e2848507ae2a244698d1710ca18649bf8a2d02da2b1c01445eb8bd617cc32d931e841708bc2a5822f090a082c404825a8edb009c2f5c22f0a95145e55788b925ed0c16010854a817702ec03183051ca2152c55980bb0bd6145c0138b308a2f0c1455980bb0bd6097411f88fe860b233482f40bb84b2070c559854b2736095c3b68b2b060a44fc05d8976860b145c18e8305148a448c5b0476d85b24e6a28bc5170bd7084c2f545178a2e018c47f45178426152c9cd8517196a0b746e244c1874e1302391c2df04bd1bc637886570ca22fda378cb990c9e2e72257d199087612bca2c83f301ce040234ad06319d518b611985ea813b152c1ec809d110d1896013854a8bef46a47fc84f68bdb09ec1704037806e217a2f5c54b0bd3009c43845df8a3610ec9238df7003a0fcca2f84a10c3a4642281c3b11cc1138626892f10a06138473a417ba69a4684023804902f5014673d8ec100a22d1a2dacdd307a916c62d889b31e4916c62d88f1d07f63c422d8cee307ee3c3a2c3c1830c4d09967208f091e0a181c78341498bd209940a44577805e2d322a3c4d12376151c281430d838a18b4998424d938209345948a9705fe2c72126c60114ca0c3418c8b1080eb01d4126820d2095151e2e785c90a8d15be12185668a5f353c1458d2e8a3f161c3f044f7805a085c8d844e3836206d44c344d388ca4d6223dc27112dd10fe2e6842c86df0a9c21f830106de26e221fc9b106df138c1b782db08f635fc831843f14be142c6c784b9890a189a23dc8cd12550dbe1b78b7108f62dbc25c84d3170213ec97b850b00c6352a25cc36f16e20b5425c8b6e88f70dbc23d8d7f25ee142c0758d4a89730dbc5b882a706022d842b18fff03b6) (ReplayFast.packedGroup 6 0xb0c220850b065a12147ee474793a20b445c746bd8fee162435e472181d6134428d919107b20f2c32d900710ce37042f8924488a335e46c58d8919c2330c0158d5687a725ec4dd83d307b1113e22783cd08a11a36322925121b106161168de3030912ce0dd93b4886f417c12f437f80aa0dfa0b8c99b02e212cc21b46879d621e92259d41f02e110de1688aee87870c74365417195fa266c0d3893907862bcc0b8842b16060384346867b0eae2f9450b802716162b8c5834171834e24e42598aef15e6266c5838171161614c421b8b0301c21a343ab938a82e3487422b81c713360f0c0d389392842009c4238ae5142e2c140868be5028e19dc3498170886f069c49c83c30a6210dc50b8be50cfa1a1a21bc53109662bbc90e845707861b3458285e50d0e1b7c21b46878eb615c42798822886f0f0c2d681a71272266c0db868f0cfa2c6c06a819b033a022421b813715020f6c08481808967069c49c899b036e0f0c25983350dca1ba4371868b0cfa1d8432f80e1160610ac06a8afd010e285c0138d1316162c143de8b0689671a1c374867d0dca1a2c19881a71272266c0db8b070966036415d819d010204dc0848167142e070485546879336228458345ab8b564dea2e5c0550f150f0e1e18b0689672bbc5748a350606009c58543c387862bbca0e8af30a162c2427d84b3004e2c2c96790631b3912ce0d38a1700c6363c6ae811f090a339c0b58d948787069c49c8af316120b4c2ae41a7834e0ccc4cd8b0705a22284373875715e635ec1eb8b00866709540c942ff8aae43c20c9c747034e0bfc16889eb138e064c19986e70eae0f5c3434333917a49344f7802712f1064e16889eb09fe195c990865f032a064c19981b512f2009c4f788a713aa4e2c3a987610f7a27a468983d70856278441489e685ff0f5c17f83c3037206d434389790eba009c37584b313dd0f0e1e193610dce1d5c6bd84ff0b962f82343c9c71af627821e1cbc70aae2a1c94442ff93d606e434386e50d160bfc3e88bfc85ff0f5c1e189eb03721a1c37286b50d160cc409f812725f216e4452850b03e6076c47c906305fd0f0e4f581b90d0e1ba438983c30dc91a1e19a88bd062e30140138a6887871c04345836913d606e45fc8bcf027e0674831838907160f0c5f488a5075610ac0748cc485ff2dd417f8d5c882b06e409587d10d0e1a2c39086e527a210523a3c1a715aa195c4c781cf0dce1d5c55b8d7b07ae2b3a388ca2306022c5a2ebc2bd14ad174632485f11d71172e29a8570834f01f40d343c18c9e457212bcb45241e300a0d3c25715de0f042e885cb04262eac0d38ba91646009c5d685930a66152c1708f288b97172c59143c19646095455583c10b9728f408f9229063a1d1a1e0c25515562ea459181bd0cbe009c5c28b93175a152c29e864f063e0f5c5cf85570ae6416c3ad8ba70e26054c23b8d1324b610ac44b8ba506d63d7c7c883a70781095e2e5825700fa2bbc2e88ba9172614d41eb8b8517522e7c2eb8ba509fe0dac5d48571222e1d522ebc65f0b5a10ac2b08b93175209540758aab116614d46c845cb80fa16ec5778ba9170a13ec5c2850b017e2ea40e283d701d6363c5c98485085a04d40d785cb0ba3095455545cb902a21fc86f862d0865162e12a844084af2eac12b8b088b0b123c432451da0d21a5428e8ce48acf049c0d743bf87b208bc82f85d68703368c6d081eb1b5905be0bb8a9502fa015206bc16f01ad0bb6201876c85d741dc160d3050b090ac698a82108463155c86283bf0e221d4439292bb0ae5074e46d81d284130be44068b3503a700a45a58a98834b01d40e9906304b61ff4120823f05c2172c82582c10a4a0694098879704620ac4104874300820afc2268d591b2233fc58c822315190ac6283820e80eb0bac15882ed05d6090c03a42ed85d60ac415182730ba21e7c17681a3034a0cfc12f922f023d0bb617582b1054609cc2e8879f07a60bb2158c5d10546412c4ab85f305610bb615782ad255a1df2158c2a30562255c53685fe85d70a8c1588381055e1f1c2c5879f238a14248f182ed05d619240d783d30acd162e15183810f8e162c1a091c5125e097a3e3c8af0a12429a1c0c33f05c101d6151825b00ea0e0412e479f8402090c4ab46d9836a26e215ec15f057a275459e89a2857b04340878b3884eb003c13a82bc8a470ecc9004327a4a20f241728523083a3cfa172c3c9126507fe17282830992183428983270db21b7435d86a903fe00040ec46db853600c436d478da41a1a8a3b6c4010d291d1e0758cd88e1b00e481746cba0c63362362c25b00fa0972206c40d0d8a3aac1128f568d8b08841138ece881b370c2068e208b1b204430842cf859e49d22bec1b7109115de776882f005114f65c98bad0a622ea201fc03f1bad14e68d782348a23446493d88e089e32cec91644678eda24a448243eb89ca4bf21cdc65716a50db6033857680570ec401542bf9c72380a10fc50b0f8d00ae113851100d2414c88e802a8237101c08d408f811e05ac0b48dea811f023c7a6421b9ab2364c3048d90842f22a40b38a291e8507e60fc83ba8387349444e84031f7d046e26580f10afa0e6a003c609098a144c29e87470d761b3c2be80068177018c03ec07d28ba0b7403e409399662d74682407d8a1602ec03e80e901d620fa03ec0bb00fa))) (q (q (ReplayFast.packedGroup 6 0x199c3a4844703be0dd424980050f6e207208dc1eb18c244446094107a1622cfc60540f3988608943bb409d800202746478001167e307a04ec001195605fc00080f3194a0fec1f286690de604e404e40f38002307c04e800102fe11fc09c83b508021bcc39b846f02be05a47f58c4a81930ee49fe409d890a32ba01cc48317c1008663594071909000686f8001007205fc04e862d185a121464583af27f2041c3844001813a05fc2658001020210040108067a0c6306a010c48500710006316817f0042027401c80671846000420080c880030004064c485186d01a60758c088003120c23f8481074e000437786f30cce1be438b8737072e0e541f2846d000a125c619860106ea01a46174001874e132c241847f06be00041cb8c2b0e0e182c39b86848073027486f862d02fe00e464484cb2822040461a403982fe18b486f809d007232246498c35099612941c28545195100e686f8c89004205fc3168067013a30d4265803902020fec6508c470a96488430e8420813b02740bf862d1862437c64280671886032464e8485013a326a064c47f02720ed420086ef0de61c5c39b83e508de32640af8feb182901a62a6918480cf437c04e80210c5a05fc23f806700d2321420380c1193a04e41da81a08183121464d406982fe437c3168021013a01a425f806701820324202811a819301a425f80670182032435480f28193019c03484bf01821cdc064811b851e322a083c6ad01e731ec0ba8c54819311fc1d793f680cf01a46168c3100ce1bcc26082b9186d019e23f866901e630cc36986810e9e101c0198067185e1fe4615829f0236309c61a8107084d01a60348c3909a2234c6d792210a323fd461a4069819201a414c8c9e83430684379429989a2234c6d792210a323fd464d40c9880e10146468c8b1912134427085470b9236bc9108e8680d301a4265810080d301a40648c8c834305a4a0740c989a2120c23f854b11a64884300850f0a3214241b885bb20961c1c63a874f05321252060c4070201027628d80210c5a05fc46981a1205e13542a58601013a30e464680c1090a32b2060c47f02720ed42008734813b00840bf862d034240bc26a91f7094202746168c550182321c60980eb200e0f646e0848f079a112406440c181820f2e1f2871b06db1ab40ba8c7a81830fdc2428c8a813b0274060840107f6121465140c186da30bc0608c2486db00bc0338c5719220f9433486f30fbe121464a409d8bbe02746178c37184a1004060c03500cd02762ef854b0c0211fc017809d00ce325409c83b50e6902762ef851b0802155464a9085070a112404e80c101da03220d0c0210e1904061d593f90e0a480a033c385034240748cd402180ce18b401081010573121461a410180ce0084080848518fd0406033817f0042437c0808175051e08bc351836d0e2e0f9437c82b886db1be41fd82b9890a31b465094070bbe326a147c485191104062428c5a804318b40bf810121be08bc0108c55185a00b42fb4021842608bc010828f08020db4376816d281630c414e93ea851f30dc62e8c9d07560ae2080c011042618b40bf90df07b200841e483cd0796040462e828f1916325460d876d144e0e143908cac8edb0fec2aa8ca3194e03f424687ea82031db420083f71912321c246848f02021faa3b6c021045e0044109836d0dda05b4616940b185e0a74513838518721c8460446ed98f630ac6298c73076a39721b6c6ed18f630ac63484cb076a0db2376c47f0c1611c439c87370d5a1bcc3768c2502723152376c29d02ea47cc61645898d5a1ce215cc02d0bee162464e8c6f057232022fbcc6b190a31ec15cc2b90dd9162609c84010dde480437c829d27f231f2033c0670c5a096410580cf21be008407585890bee120c24083d7038a25fc409842b13c60b445d045f78c5a033c10585890a8a12142ee88df07ae13ac7444589890631d463b8c6718a230a41d585f680cf437c010817f0c5a033c105877d00ce03ac2c4406798ce31446148c7318f2019c266829d02da207a2c4c51b0eda4cb4285937d0b1219641eb85d08edb1db4606477d8efa03ac606477d81d6303c2a2876d83de30723a8c42b0cbe1f52342c47f074e11b22aac401080e3122196c5fd21b10ae68029406856300bc26391fa830b0ea49fd417fa0c630820bcc0eb00fa05e447d85af0aaa0954013832d01d206f416180df025a0614272817e830b06f45ad92fd03520544a2482b101fe360411a417f81d20cb42aa802704aa05e455780df037a12742538e75046a378c0c2818f035e1fa415b8dd882f31a14196855504aa009c0bf8e75037a2d6c0a980e9058611ec00c83f305864e44152920502f20ae40668a410da3177424685d88d0b009c72f817f837a03a42aa8255065a08d40bf8eb302a237d45c3417f81d2155411a82c304aa00443d78027065a06f4519927b27220a948e48119056e46b40d782b102fe054c24f829316ce43d4368884b019a2da22aac32d04b6091c11b81bd01d2037c1a782c308820ccc013848d0a961d440558685143a15545db47518586110424684850eda142c3a8476d85861104096842b118e03323a8cdfb25ee237c27f8b42865b0b0c3a8877d004e1db419681a9284a121450d476d858650ec3b68d1a8efb0b0c676476d9bf64bdc2988e931be11d461618ced01d2) (ReplayFast.packedGroup 6 0x6dc05b4095812a296c09e8a59029224b4a3789748293296c0a48095027a29642d385bb1b7623443b986eb02fe01f451d417f829222844ba414982fe025209ec095148a296c27d813d147625d416a85b9026a16ec285856303b623e483182a71ab904f65228095027a24b452d817f09f606143b986b903ea07cc0ed8259289600a40eb8a20827b02540bf8a45012a25d452d81850ee21a3c33e80b1a7a6067458d409594ba25d452d813d033e29144968a5b1476195c0e786e70eae1b8436a86e50d6a0b440dc8805100e13fc2518563107a07d450986170aea15c442d82bb03b6295476080b1016608942648031012a098433682010aa6199451782a70291067e09e8a3b0cae25d40e784550dcd04f64ba81c7284228841658a5706aa067c12c8029148a075c27f81f51be604f20cfc1c714ae25d4a108a2105960d5408f8a4500c613fc66b8ce3251a339a0cbc53312e1061e32781870ed616342df87810c6e37920c3c64f0eaa1dfc8aa418596e6295c2ca941d144105fe16b897482f7080413041758caa50f20b5c10f022626820b4c10f0222287a08ec5291e3d03b61b5929d070d030e1eb816901d2137c139937b11e62d7c28580c3046e0ccc3228641217a206c26f937b04e603a403e80df01da191c075811d251a12142158e1f1fc616c475c81051c25047601386450c82191c6898eb9228635641a2866e81872d7c85e850b09be4dec2af823700fa03a4076855101d613cc061816b0052138c0ba881326de0b0c00d8aa9089a4c6c6fb800d003a10ec199811d270905d640d850b01d201f406f80ed251a121421581a71c3e16c45b18e131fd2251a0b5c4df26f609cc2cd40c396be42f426f937b04e603a407588f301d201f40768ac9155a264c168844d263637dc061880d024e32fc25b416984aa2d7a08dc0151369041e34684308203298467b40f3999632cc1118cba81c705740d740db8c9217e474d40c987ee0fe434a40c1807a03ec314935c81170c4c365407ba01e203a039cd511ad205ac66d406fa102079a034c3cf06f9019e11b80250f0d01360f185a080030004301404b80021a6a024c0010e81011e69281c305da39ba01cc51f050900de8279150806701eca2a848b0912015444d402189ca4dea002c47702a607040c34001800a00040108b3f18110086885800180d200440338005000205fc23f8033185a323c6458c130c0e00e40238c85006e1ecc109815f004211c461f87390d5a0302023c3ad27e9008623f815f02ee05f4238869f0e661be438b802107ca036c64340398066304c0338c8b000a30b4034817f080a0fdc61f8039190d00ce034806702fe0324019840107f6155460d8ca3007344947f58049008e4042019c0c900d20044033800102fe01346578c1b0066312462e80350072327403980d302ee05f43138c810eea182414e8117169100ce0008067195e01a40bf80330072327403980371c9e084c64a804b18c6041c37e86ad0e5e3172026c00102fe0134019806f20c6307a026c0690192022c000817f18be30f460680e3224a46f4399804d189a199c0838c56811700040bf803500de312c60f91b70096022c164804d18ca084c13d8c9723e61bec08340c982fe019c0028c370802032401a8c2480d303a4002806880df132c03740e387664ff2064c17f099600140008c3b186e01be1d9806f27f900860398071004103063978c54813b060c0724067890a306403380e302f5019e00282b88073061438292a2800b05fc04e84c5000a019c01783b720920d7c3798737019200e46518485194100e6002806702fe027426283b7020203cc01c80c081e700bc26283b706be1bcc39b80c90dee1ab40798175190103ce653848518b9019e0b4811b00ce001404e817f032e42c40798c3d1892032439c86ad02ea1b2a079c17f013a0014033811b02d2065c858819f01e6001404e800102fe181c1dc80c90e721cdc356874b19d21e2462783e7101a2fb20cfcc59193a310c064858919d1065e3af8b3f182905a608d8b3f2436305a08dc067190a001404e817f18aa046c1dc8c8b02d2321c21d819726a231c20cbc17f18aa02740028067190a046c0b48c870772322c1bc8c6b0b3e31ea0b4c02d07ca14dc14e8c7a8237046c1e58c86823700e464593fd06da1ce201cc63908fe065c0cf8631087600e45df83d712be41445f94067800a05fc04e83b1090609ac383873727fa019c645847f17ce11d45f6860918f5019e1d8848304d61c1c39b93fd0cd20f9408d848500cd046e241826b0e121ab48588c5b19d2311a033cca318ba120c13587090d5a19cc1d8802d044a33a480c9197189209ec0af87aa800b05fc002806702365044a0c90b11915046e033809d02fe046c0b48483191242c43af8c5b188e326c3c68ce882d3101c62380fd02d21314241848903421ddc64d843b1bee517a0d0c60918fd05a61138c7e8237046c644802f19420edc824411ba4363282033c48500cd041e241848109b9019e002806681e72cfc60d400582fe10041fb840501e6001464390b1188903ce200940d21623222002c09d077205fc30384c50906001408390b1188230f4a1380f2820f00042408c83187e105c87a880d17e100160838c3f18aa0ee43038225005a18e42418197033e120408d8c8d251a31d414b90190c5e1a8c35384970932)) (q (ReplayFast.packedGroup 6 0x224c45881770136113c8d98587035a419a02fcdd30b6a017c06d41ad845a081206ec2db0f4d02f61b380270609027e04f817d007a02f445881ad01ba218205ec027013e060c0be80bd0132401c03893192216107c20d8d0d251a0bd406688f1156d0bd644788851e0635dc0668ad6817b00440bb803d0a9e02f454a409f802205dc0be87bf035e485404f842b0f9650a48a8409f80221efc04f817d02ee06bc01e80fd018a0f6214ac8451acd0a1e66388cf1b2d001e1438006827b04f43cd428f86260c440144217856a085a13bc2d10ac509d632b828e80d3139c034411b8016046a128c03526d1093e00e8274829b05341304229802208a2110c34305e900062b58000842f093c770420580221a0a0fec4191155064e4208192832f395486540098b6e16cc0044195a74a273a0c3c0cf0a16018c6ce411d82e202d414a917c821702844e1817d1161006e4e281871372047408589df0fae006c12a8999032a0c54181831b134626c404a87af02a221ac04f942507ae274c52983e5040a1d6c42187130fa6275a0cac9db023a006c12a89990ab2061c4dc819507ae274a0cac4ff1af62a6c3ae80950dd605e48d1401b830e26e408e801b00c6097c5578195004233d20cac10b13be0c0c18d89b1012a06460a8826d2159006e0c3811d122e276c4dc87cf0dc21b5419589d30376042c4ef864f04be13fc8b388590196159400d819b03b6094431a81f704024bb44d84187823a27544ed810b13be193c82f82c304a6266427f90330eaa1dac00f83e6823b275408589df13b6262c27f811d13ba16440c381910eaa1daca0f801e830f277408589df13b614cc4dc92f70632061a08ec9db09fe042c4ef898b0a66275408e8095064611a40ca89b90db2440431a8196832b042c4ef89d5023a0254234898b0646276c29981910ea61d841f1859728e6268a0c8c9db09fe042c74889de823b276c27f810b13be262c4ea811d13724f644d1859703221d4c74841918216277c18f89db0a661b0c3b0822b07c61e6404084570bce40e44d841739d9a0644398411d8216277c4c5831913b614cc2a5811d122e0f5c4e98557243e432c075875b032a1c4c86289d70856364208ec65f0382042c4ef898b0632276c299854b13aa193c0dd87a50f5a1a1c9e086e313a613cc31a85510ab21d840cb86111332115c22d840107ee032c4ec882302a622ac92d8f72816702cc8b3410b93aa042c4c5831d1372276c0138095062e047422e89d9101a14a417f89d307ae276c085898b063a26e404a865721ba245a08ec10b13160c744dc89db004e025492686e9062e047448b8085203d0476085898b063a26e44ed8027012a493437387570799042e0b9811d0c4e115c18e810b25ee276c4dc8657004e20345ec809513b226c41b7839b10621b8408486d520560aa20b9c10b063a4bdc1708216823b0c744dc89db02164bdc013809507361b9c3ab811d13b9042e18e8173155e042c01388cd03f9085e01381fd812a047c110410b863a05cc55789a313b6271427f8659042626e432b886f0c4e042c2f9845713b226c417e91a30dd21b8437386df0daa1d5c89e90e91af601ac8d485150e121afc81981fc82e70b6c32c82770216276443785f31362052c31384572516276c18e89b90cae009c079809506de1b646f690cd01021ba434b875102e627544dd8109042d09de4ed89c509fe196418e89b90fae14a401385430a82233435e809510564d8ca26853f0db2178c2f989b106de09dc17f910103ee274c2ac8ec113310c764ed831d09fe271218ed05f063a0f9e16e89dc863b507418e82531332417c16183e70eaa1dac4d189d50b2a170a1f3c9db070f194c775431d9346262c0138095063a057c08f838687cb276c1e6c3d7138a35ec4e943cb808223f2110c2bd039d03ce8c98398812703cc04982250442357a019c3c900650f0629883c0875b12144b443a79d1210b41ccc65f10e909261598249035d0e5e21588c0872b10ac8b44387857a1b2a1c2c5af0f450856480821486fb19543298aac852f19443c28612815714c43278593052e49842b6863301550a5e2c986370c6a1da466040aba0ae1842010ca37058628cc05584e51ac20a5c9bd80211aa2357c6fa881b0a160df44788225073232ea1bec5bb1ac20e141be8d56870b00d4286437d8ea241f2010cd611aa200d436584070042357c2858df50b760df494391810a460edc1d4857b1ab632ec6aa91991aad0df610988f106f308fc3624375946e34f2119c2330a950dc6043808900510db62b8901717c905ae0b58e8a842b37546e382151b650d7e24282c886ab04bc08f43339d761a52164d0631a8d0ae62978cf2854f49e414cc11f0d950a5680b8b1a851f19543288c06819303247dd84051cd500e613d8039052109ae15582af055103de07b826b167e486c86f8d8884e70a6c14e869481ef105c07b426b967e442c90d90b106c212741b1800b0706105c294942708a1086610c8b7c844f22dc17041f3801623920efc9a70a6226aa099c425084604cc3c541d7887a11142e5842283ab44647fd860526a21f6c3f688e6839f418c66b41c3837e05920d0c5970d29067e1d0844c830b061414a8a78830b33cc9208cce82d705a40b5897280af015c0e8417f89ca13440ea414982564af209ec00b002a3b643d140b78256) (ReplayFast.packedGroup 6 0x1922039c9bd170a464c0ff9063175213cc08e8073147a12145f2836d045219d433e85290a7a1c04394875b101a0e340d18ba707520ecc39d411da0c6033c5d484f307b207fc8c98073004e12145d6853d0452193c2b88701023a1d6c1c58565019619f41b483d501aa02043e2809880e707fc831807317ca28f40138e5f0a7a3642039d19303fe2ea483184f30cea19f4394875b0ae214f429a8027155628f4039845708ea2e9c0d1873b0752359a0d1c62b0c6a15d2039c027147a196c29481ff092202640d1822d01ca41cc406807316b22e9c1d483b3227908a633c875501aa25942b841d3846a0972054cab50fc62a9a031cd771132101c6bb88d71131013646681d3004e013472887f91a1a02a417081c721be018c08f8b6304ba103c46c40a9809a0b7413040638152018c45285771991074e466854a82d3018c3648aa50a550136466804c8077345c30c83af0075013603e820b05ea1684026854b056a499a026c20b00fa0bd42d0825b03c607847179063009a0bf46ac404d80fa082c17a85a10c4a01340b4850b05ee071415981d3112228b4551865b081e13ec426836f01d208a421942fd80fa0bd40b4825b017e07142169151091a07f217bc20b246e152a0b4c2db009b082c03e825b05ea01349bd85a1056a0b8473682f700fa082c17a85a1055a189418586cb050a096c026937b05c208dc00890631126146443984d503260d4c44289a102d2069a17bc625023d0bd69be864700fa152c2fa812f0d120b82178c2cf05cf21bc31384850e1d0b3e167937b09ca417c1df8260859f417c00886bd04c10a1e21c82250bd5081622681fe82f705ec76041ff83fe0b0c143905f172507fe1438b9303fe01f44ae41ff840a033c03181ff05ce189404082ce85cf033c0ff80d50cfa1d6c1028ac505ce009c66842e797764e2c5f442cf840a024c56241ff80c6081456280a90aee07fc65c8b391a1a024a143c2050662096c11b81a704c1081614382051726006c168825517d22574147c6570afa067430b4287840a2e4c00d82d103722eec0b88be9049713fc2934205803609644ae825302e22eec5f487bb04762faa0ffc27b012a175c08f83c2835706ac43c41c3a6fe088c92541bf837e070c02f8e1883f7028404d8a4883e7360c0f7c4851b0906c694984b4835b0c0c17341878b52163a0c1c00b002a07843d1416f8a4a0bc20acc4c9271d052612a919306c20d8c59f849d03e504ee65981ef1991041e07d9140810b0384042826081c3041c56c8993010a2ab455e82d102b21052042c13b28e603844c98ad5021e057c08f80848277264c56a8add01c2043c0af813b1526047c2ca86948277264c56a810715b2170455685a701c2043c0d8812b0292240c09d83dd0d1e2b6c3b88f3b15be417c406807d1a19052616b899281c300a4070802715bd0386014814915ba038455693d91526264c16589930052052456e80e1155a4f645498ad51592041c56c812b157a102c0db818281c338044c981b900522b240838ad9025605bc56f865101c20cf437286e90dc61c7c36f876115aa1194278810924262b6c2f283dd27ce102421a416f804e00a2070c651132606e419e86e50e4a1a2c0838ad902562b542788abd07fe0384208893702b30dac1eb8ad08293041c56c899302b200a40a480db88ee036a0a4cadb0052052433183de8293009c56f864d020e2b644c985a715260b3c3b8872702922b520accaad0b822b52086c46b05ed041e4c98107021a009c0ac842b02de060e03e893682df2b5456f8add0b221b240c34159957a043403e893707b205bc05a8159150505be086807d126e06dc56a8ac906b2036433c870107120da488c4159821a041c366866303821fb47fd410d955a041c0138adf15aa043418a830315262a8413688e1069e1cf2086c107004e2b7c32881b906761b94371876b0ec204340b7815915ba197c6898adb0c26165c3a882db152505be0868107004e2b7c32881b906761b8c3b086e50ed610ac56e815985aa33c2086c107004e2b7c2328ac8820f05bc56e810d15be00a40ac8aad21b61b8436a86e90d2e32fc56a81071c960a9a0b7c10d15be00a40ac8aad26062b520acc029021a2b7ca0e8a9306420a9a086c10d152605640b79473155905be198842b1046418c13081c507ae211c6fa8ac9073a2b4494a8ada82b32b5432d8add0b720434549802903620564a0e8aad06fa224419d86e50d1605ba0acc5f3256e4ad491b864902b2092a0b7cadd0052043c518410d84f60a9c13d811f005204341478aad0052021603e89370152018c0428cb0820f00a456f8469155a19440da8aa110421a648b2810922b62a4a07ac35f0c4502161b88085159103760d980870781036e82f81bf02a607ec02f8188814f436c94990d2813f18545ef409992fa0a1a02fc0e9013e026402f8011030605f401e80a7243a1244170863f0e32270c07a409f80be060c8b44099813201c4831805f0306057c01e87190a0e34344778d9119fe363469a8d2703fe356202fc09f085a03a402f40bd87a20f6202fc5d5017a037488584d7013617342e9803d0e32027c00883d901b6045c4e1816f018a017c08383ee81b703740be83d90136173401e8719002222c48d980cb01b6079c07a40db807a1c6406e817d03060f6400885d5017a442c26b90e31ba6)))) (q (q (q (ReplayFast.packedGroup 6 0x2b020c3c1c501d602fc088848d090a018c11b90b1029e10ac4558089034d0446246848500fa03a412a80e103b604f40318187031e464c2f08a1d0d923c9c3f883b90221063e03e80e901d6095407081db027a121404c8187a1be152c728812706f6287209ec01b155209dc559406783721ada031c0eb018608dc0d0848500c6019c411836306c2069c00784a120ee0222033c0eb00c642c412380c3029e33b2031c1a1090a03ac07480c304aa08dc03e83d700ce064c71d813d029e069c03188df113d053e03e80eb009a063a09ec23704aa064c0e280bf04861914411814f279e069c4bd83f100c6001446587c310a1019e0d080eb01d202fc12182470186191412a807d027a208c97d814f251e019c05182a30b36061c87a820926fd028e08f8507014504f612a813d0a9618941aa413d80fa03a407580c30342077c242824307ae486409e92f711be20244b4413d890a03a412a8cd5042a04f20efc247037b0fd417041a181d603a412180c304aa01f41eb858b1cce020c026821f054642c42cd88e714ee1b2494b418f843e0b820b4c7512845057632d880d07ae4ea430f40a38146121424680eb04b608dc85881bd034e07f406640a384b608dc01280a326aa091c13090b12636121407580c302ba010c0d38ced0b32112c066415d837a01620a7c04d25f504f61328acc8147057409e81990cc6121481c81a120be028c16f842b23660e0a051c13d02ba198c0cc848520720684936905f038206bc0a9814f00fa3fb40b481df0146063a0b4c50b009a0f3c91c8eb5074a002c36288f30e3208dc0b441dfa0be198c1858648831f417c02681c1035e054c0cc9039004e41940c78099035b03340ff41a1890a009c25487b5230a419c7478153079216120aec13d02ba066602f905e82bb1214772413d838204f40ae87c906fd057609e81c1083e05740d7413d84b608dc012814f02a2068409e859905462a540f092c4827b053c0a881a1083a066408c813c8343096c028820f094e22b20ccc1c1004e3fb4215841f02ba4514126850b1465057612d80bf04c101c6038815c82e313240ec415d845a3b4412d820d0682192209dc2c9090a049a097c5fb090a10ca093d06310d104468c98f2081ff04ec65c40f582220682073c25103b1038e02f8fd081a30b0470f40a583be006a029c053014a1a5414e8cce814b0a6c14f8d0680a71b2c6b082a119e9013e67f8d91275a331201ec1b701a1005e2688627004e005c02782a505560adc01e804f002e009c870800b2725013e00b82d9002e134431380f5093e009c15682a90566013c01ec255047e08d401e848b1bad005e26891f9251603d4250849f00a6005c052804fa1c200541088538802f128407a84d109ca013c31380e304f203fc00b849b01ce08d2071c4d123f2038c1f540a589a2189c24582b309a208fc11a84a101ea4a2c8fc805309ca013c01380a5263206bc945815d0be2089a029c4e5004e094c44a90e1111a005c029833f21690296268800f003a005c870849b04aa029411a40f589a22f62071c50b04aa0bc2045c2a904d609bc98c80e2811342c428e404b81122d140938c03059a022c07a804b14d227ac182804d054e0c1c6668b74824f012c0458089168a39e416e830481eb012c5348089168a301419082a713d5022600489eb01ea0bda025c9eb0112012ca0e8b448097049c0258084824f27ac13d800912ce417c12982c302e202d458d86790ed61b040138c0304ae22942e1408b9752002417f40899752002407a404b804e50745a2800912ce07fc0448c0519a20c7c11586c70cfa0bf4004c009180a01f45d4865113d606e4025833d0dca1b84345876b0daa1f445fe808b1806229409f88590b8a049c0cc81db0b4623e49628b7504c606b2045c009180a012c03e8ba9038a27ac0dc8651067a1b9434587d117fa197c21581d52661012e16189eb04522ea416b945d180500260458bcf00fa2ea40138a6913d606e40d3832f0cb60f5c5fc80b9061a15840048bfd02561f4c38a82f50095002632d812f0856300c32a800917fe17c42a44009834e04bc0ff846125aa0f145ba8ad50be60024324430d834e0f5c5fc80b90ab607fc197823713d6115c23a848517fe051c1c892d5219e2dd4095851117f90c2e20e843e811701f45d4802714d22d1408f88c301150c1608f88c3039d0bfe4f580f581ea29a44b382d10376009c6028651067a1ba433e82ff01a903d60ff8967010e03d217fc967060a0bfc5fc82d1037629a40138c050ca20cf4372868b0382020400881ff166a2ffc1858303062a2dd45a290ab02a200640848119018a159c396430b8376194419e86e90dbe117c2f29147076245c43fa430592ce021c0ff42ff8376403207ac2d112ce06ec17e867b0dce436c19a833d180a0c043258b750be62f6402680f485fb03544b340d1816a034217bd41d17510bd60a18145256e2dd2118c6bd110508a616889ea8347030c06f81a700e613cc0d189c713d6278425880b90eb61c4c862811d13cd068e0d3807309e6068c0768bce8347030c06f81a709e6068c5fc811d17fa0dac71a41a380e6069c27980ed8ab21f72039c073129e03a406f850b09e62ea44de81a70ab22e140ff83d7173e02e4061865f023a2e94a11812b01da0dac1188d2d0a7a16bc2e8411d8cbe16b42158133061a) (ReplayFast.packedGroup 6 0x8fc15a807080f701ec3b2408f83761e5201ec25912b22f5c0548bdd004e293c5e08253011e11840438af5139a009c527803d0cee1a4c9ad804a81532f6c5eb825912b21934129905f139a298c16181b705b22ccc2c9914f17aa012c6d2845b090a3662047c1c70cc6050c0a2814716ca2f5c2fe808f20be058c10b850b0147418c9bf408f838e198c051808f028605145b285fd05f2417c11682170c360ce2047c08f04b2256405a804b014606cca0e8b330226035a051d05f009a20345ee8321061e2ccc5b282df05f2418ca0d850b045a0ab430c408f84a62bd200ec4cd02b1003600e800d018e080c130407d92960b4448a4079a0c601aa037c00904bd01ae5898d6680cf418c6b3405983d2347201dc16b0d9500ce0198e88806f07fc00d810f01290096298801a8013002401286c4801300dc004807d07ae03ac01d805900364bdc27580f300ce145c2ee848503fe05e41688095232a20ea033c00900fa4bdc079865f07ae13ac97c802501d6018c242938903fe0fc4066405980b2142c07583d70012464c0b4865f00c64be4012938907e2121403e807880c700a428540598012052401d8037001203a40e2807d07ae03ac02c8dfb11f613ac7448485075a13fc097887f0a5a43540c59341110a103c1404059806e00240758a43074e0f5c004865f11d500ee01d800901d2052409d403b806e0024012807d07ae03ac00d803b17322e4427f8d4b0a1605a46a08751267d00ee0dc803b15fe2f8c05c8a7117de016481f86e123ae2fd421582c880b311f482a403b837222843738757049635ec57d403780120094074807d07ae03ac01b801b15e22ee45c08bc1017206e401d821300c64ba41f084f309f2371437286e90dc2290c079868b0e2640fc5de90d720aa417409581db00d6469469f81ed026e058443b403b80fa03a40048025006e2bc41eb8bb90ab600ec5e08b81156620e40138095249a1b8481f905d03ee4ba410a403b97822e0400d81b925d24a2201bc07d004a096c03e8025006e016407583d7001200ec03380df090a071400888df100610ac09685af08f641dc037823100f303340d1406f9cbe1b42033c1c511be204c2a285dc80b3437c01b403b806e437c00480e9027500de01d8037001203a403e88df027500ee004802500fa052412d40378012197c01b919310e900de00480e901d6026424280298b5e45b2004c025038a0f5c0148037001200ec061904b00b2167497c84cf05de172a02cc1c5005200dc409803b103600242d683d70266030c82581d7210a27b201dc029104600261eb80250052197c00482c1038a0162004c1c5005200dc409865f009a0b0c074807d07ae03ac01d81a703fe0024033806f0186464c054904a80df01bc744921b1b0501be6ee93c680cf271c5e38b850372228435b86e917a61c4c42390b7179900ee01b80eb0076464c14a406380c6006a01dc03701d600ec14a406395e22e040768bc0807700dc014865f004a0d8c6ee800b00de35ca01bc0290cbe009407483d701d6121421585d5006e42c41b08363093a127c005800d001e079c1d082eb007614740ff405981be387a01bc0290856121432f802507ae03ac01b8059035a03f4175405983fe00940e283d716c6037c0684037890a013401486270baa1734215865f01d201f41eb80eb28560b9475c8969166a056c3e18de91aa100a6026802501d201f41eb80eb0a160b8413d8029090a123408280370546133c02c942b168614ec47982350d910166026862705c209ec28581c5019e371412d82350a76018c3fd818b0086016429082b500f1018e04a8a9d14de05b445d8bc4806f1214285802501d20f5c067818d0d8a08d429d942b1b8a025454e808f0ffd00a603e80e9004a096c170827b0a1601341eb80cf046a14ec42a8dc5020a21ea012c1c501d602fc014806304aa0f5c0128441091a07f432e842c804b00a403181c5017e0f5c012848d03fa10b401b8066804b03a402686b1004900a601280eb01d200a42c5804d0d6100a632f802500c602fc11b80e9038a121421588ab034e00a41ab90b121be486c14380c9250100a611b81a70cbe071405f8063085622ac24280eb0199009607580e904aa071405f802500c601f42d0820b07ae14ec0148441090a123411b81a703fa33b48c9942b1c2616c2014c3d700c603a412a807d004a168429d820b019e00a4051850b0d920b8413d8854814700a411b81a700c603ac0e2825500fa02fc01285a104160f5c32f80e1115604446ee93c7023a028c1dd411d9bba42c47e28e8910de20e2088c65f038a02fc03180e1115608dc0d3825500fa00942d0919316c60b6c0d240e180c602fc1eb811d1045028e32f91931bb500a603180e901d6095403e80bf004a16842428067112605bc05188bf211600a2051c2db0145019e03e81bd029d00960e280eb00ce162c01280e110260416858814e81c303ac033858b004a464c24490b11bb6053a012c0eb038a03a4033858b009a01f412a80e103b604f41eb8063020a009456180a9a8aa0d12012c0eb04aa01f407080670b16013416183d7209e08dc01284d71d122a9c55a89890372155c05484e910722afc0918762820b0134409850b0d922d0a033c07d01d203ac12a80e103b604f41eb904f090a0444161804d251a061c082896902ba2a9c55a898900ce)) (q (ReplayFast.packedGroup 6 0x51bc5cc401f80362e6400f8b9b25ee055a00fd063003e005c000836f1c96011200fc1c1003e197c21581d522d1007e97b801b173607fc0138b9d00b22e0428080490ee6007a0abc05901622e02096c12d163e2c9427f8b1f16422c9400b8b290a6215c43aa870125722c8a096c8fb01de2c940968b1f133e02c627d865300921d743b993df26c9012633f86910161011e32c83bb1c6646d44dd81572561005e00b818705cd005e16d81b50c4e21bc02490630be64a2c013811f03c6377411d9193000601bc00b93d5001a011ca31820483c706d425c41df857a0252053c461014d010e0508042819306ec06441d7a0c6367a0e9c22d0ff5073623c8220838b09fc15c417585aa05d2023c1f9008d04960d280c70a9605c40d6804d00de0714246848f1cea36042b280cb024a10b40fe9150824b39ec936841d024a40220e2c1c900dd05c60e28170839308bc76041c5809a197c276937b073106f60d2806e836b01340c341ad835a01340da85ab22d906d628581ad809a069e8318372834b013482f41718a9601340b841a383c601ba0d0c26b035d064e29887bd20ae3c7a0c7c027237e11d432d928b17a2517c2f79031090a473c88591bf1fa20eec3ce81fe8093009c8e7910b237e3f4423a865b11024a2ca2f9231090a08ec1dd828500021c44591403b914600ea004c0090091034e00480d2817f002405f406580120192006c009001901f6004807c82f700240bd41898012074a0c3c009059d02f600480bc82f3002421b401180221f9a0b8c009077d05be00483d282d3004445a41638012119a0b0c011152900fe004803e80ef004403b415d80121c8a0a6c009029901fe008807e818b0044062415b8022209a0acc0110f7d053e00490f6829300443d8414780221ea20a2c009269d050e004922a815b0044056413d80221d0a09dc009123504de0048920826700244a0412f80122522096c009127504ae004893c823b002448741138012242a088c009122104360048918820b002449240fd8012252a07ac00912b503ce004891481e300244b140ed8012253a075c00912a103a6004896081c300244a240df8012243206bc009127d0346004891c81530024491408f801225aa042c009121101c6004891280b300244a6403580122552011c00912850086004891e802f005ca2640139a9e0164683400199ea004c519800126fe0ab4698828b1ac1004e6ac850b19ea17540108d3c800700241304001801233d4519937f009a357c00080130006008c11b823f1a4200d40268d5f0eb2442c65d4035809a357c3ac8cbb0186130c6a8803523e60d2c10c86ab1aaa0ecc37a80bf0152356c1ae86cb07fa12bc6ab4049809a034c0e9402380120342009c04d012601c447a4003800228cc02680c319ea4dfc5158009000649ec6a9802300261404070910b03a5000e6af8237047e34843ac8009010a251412980d5011e2c92000ca33009a357c0618cf509864dfc515800909ea13f407088f11a42035c06f823701d203bc076800101d607340018d55068e0d246a894271aa500060268d5f0ad615a42618c110092178c6b0886f0af2000443e800281db002433a86e101aa468c4988253127503ae2bf82ad1a6103a651980c314564dfc67a84c3009a357c2b4856b09ea13f406f800901c223c416d80e88007144c0e4873f0d421a8c35f800302e103a611b8009009a357c07080d71976348460882d9055a34c407480eb0b0215fc02440eb839a355405f86cb006203c48f581d881d3002433a86e101aa468c4a940df80120134070825d0a720b6406f40e1847e034c12f80df85ba03ba06bc0810a5234840e982370eb1034e11f80d185b2097a067c1c102a611dc067912b0311033e0c58189270618a413340c9836e26da01dc11f007500f64e6803d0046034459980cf1716514c06440cf819e2f7402580d11666165c4e68023058e0c5478440d1939a008c82f8b8b019e2f74328803d0ea22f5409582d1231e13c2067c9cd007a008c0258027149e043c0678b8b0ea22f54095840f17ae11640a3841305a213c2067c9cd004e00f40119473166603261658304807b2f6c0648b8b0caa00f452780230096273446f810f0b820c140e78bd5258e40245b2935d060220c40208f0108023c22064c02320bd00f65ed89cd05ae2f6c011802717ba0b24216905f171600f4181831516ca4b1c599403d809616444e683370372476c37186330ec220cc2328bc0804700f401182d91715008e4e680d100462f740138a4f009a20345eb804b08ba043c161932910622f645b240238046033c5c5402380962f0423289cd007a0b0c0dc8651067a1b84371903f0ec203240e080d117b617040118bd516ca09b409a815111c21cf48a281db03ee0924057823915e9034616d803c819f0b6401ec9cd007a2e2c0678a4f16660344025403d819e293c36080cf149e012c026802717ba273459980f500be165c59a803d081a2af2068c02717ba03d402f81b90096165c18a804b166a009c5eb8bdd08b60a5a067cb33019e0c4c5c5830716ca01341908ccd17b9033e0258b330226057c14c40a7836a160c053831b07623b32064ca4f0372194430083310f820cec374800912b204345e040c780120f62003c21d000d030e8318d5c817f017c069406580be019205cc05f01c902a6a30888480e3) (ReplayFast.packedGroup 6 0x451418c8113062a008c09881c121564d040b04029826e193c0b980708047008c014808b1379008e04a8029025a08ec00780ef004600dc82f82c314c63ab42858d9d0b224b4405889aa806f0274014812d0476003c092803725a220d40eb4037801e049404e8095005204b411d80ef09f600dc4d582fb25a6142c7e64037812a00a4096823b01de00dc011409d812a00a4096823b01de008c4c28a8b132a02c204ac029025a08ec0078b511d76418c2858ead1b39022e014812d047603bc0118b2f009600de16b80b08053008c007802916a219444d382d1030900a6011800f037600a40778ead169e2d044fc80a4805300a4011865722ce067400780370afa029201bc02900461f3c37387570cae4e2c0c289a080530b441618023001e04940dd90631342006c05284ff03ba366c0408029090a464c04c4023804608ec096811d01c20f843738757001e04bc06b8531271604aa011c02301de0384007812f011613f422b921d20be4a3416180c30c1a182c9848f1e8047025404580ef01c2003c0978023006e04ca04ac0ef01c213f404580ef01ae0384007812f0a62417c16185710eaa1d4c3b58761051a213c2c8813280470384007812f01b6008c0c980d68117051408e812d01de038445086d7025502261618a730402190c1278183002208d2036c3b7220900de08f85bb066601b4298803680db01b42dd8ebb03ad01b63008124808f339c6b584071b3900fe6c78033890a365200fc6091b39003e013809508ae11d4242800f06ee00fc00b8033283a007a019c00f012a12141bb941d012a003c0238033004e1214245809d000601bc11a824107960d12023c033001e025423a865b004e47e47f48e9a807f2f64019c095090a06b2007c00f008e013404a84750916196c013803305522f6431085ef007e01b411a81031fc20682036c047001e0b64001403f855e00fa019c00f283a009c04a8475008e00cc007804d17b2000c32d86210bde0aa40b1804b0586122c04482350102022c037806d015e032c27980730cae0d4425980f08113040c7f082af035d00ce007809508ea00ca041d351201225ec43183ec808f0aac007403393da2d8a007c00f002e142a007c095090a11d40198b3f06c2486c1b184a1001e0fcc6c14033804e011c0b5809503be12140d6818f006606b41a24033812a12148318032808f025424281ad031e011c2e3808924361d7c7324047812a121423a848b0cb607fc05680831046048c0b7804724363992056c095090a371473840958c4e06f43138095018e15940e485430a8205ec82f865b02d2068c0564095800605ec82f401f83fe006c04a810f001a0dbc4458bf501d22de400f414d86b23cc20a3c15308ee07040c5921313861a340a3814c8367417c00141ab820a14cc09b409f81ea140404f4187846e01ba07ac9d100c21d1ca0f8061805a03d416c8bd3166e00b407a803d05ba01845ef40f581ea00f41478b8e830b06e4256414f8c12030a055c4fb015501b60368185030d01b602684d70cb618843f2804d2516189c01380c700da0ab40a782a9031d061e0268027239e492c945865b004e20345e891bf28be17bc9c29031012207fa0c2c09d02f701343134165838205920b6c28307d1049e093924a827316e42ff92c4824f1824080cd070c7a367207cd0630001024608080f903d634441d48d0e811336a42818e7280f70694024c213000500be11d806e805b418c015c02f1a7e00ac86f8d4c805733cc03d8cb9005a14a46d8802f1a7e353c04481cf030a1cbc35186ab0d4e1be433887490092352c685802b1a3e1d643c482371a9249ec6a084d9069a35143af80911a8500ae2948db10092342c04481cf1a9e01ec65c84c9047e0004015860902ce350c21486da811300bc8588d3e80f700bc8858d3e809300bc8c98d3e805f0d7c0178d4d0092152c109807b04f6353c6a4840106ae33cc9008233024d01ee024802f024a3532024cd4f1a9210041ab8601009232e409381390de61cdc239816d0001012601785e91a9900be1ab807b06be35242948cf311da00bc00984010092148a03dc35f1a920ecc6798f0d0002088c306808900f6148c68f829d1002004a044c3571a7e353c3c984070802073c9b58d4880930a74000402f8a52334c65c8049005e02242858157846a02de11d8002811308fc03780598476142a017c1db1a7e00bc2638e3706b61bbc37b86bb0ce6016468f823f02f10166112924909ee12ac05a823d0366440a024c52919a632e469f8cf3005e000402490151a9d01263a686ad204e353a022c3930001007e32b87b8801b006c02c81b7003e2e545c09063016e2e440228b9b002e2e745cc86f109fe4f2457680cb0aca00341b48e7b071605ec0ab814d0dfe2d5c59a8729172e1cac0ff400d80b2007c5ca8b81016e2e440db8b99008a2e6c00b86f127922bb42b280cb09fe197c831800d1b1e121424781fd03fe02243c8400d80b2007c5ca8b81016e2e440db8b99008a2e6c00b86f127922bb42b280cb1e9e197c8c9881b1bea01240e081ab035e387c0ff8187001a053459a83a2830f418c15980cd0b5e12142ed404980b2007c5ca8b81016e2e440db8b99008a2e6c00b86f127922bb42b2865f012a01242d793f306ca178c5cb846303fd0126831804882af05ec024c36f0001011602c801f172a))) (q (q (ReplayFast.packedGroup 6 0xac0ba81b90e5e475c35186e50d5e1b3c345876b04d204fc2e28d390252169415681cb1a31010e831803f00560b64006403f85860b4c82f8004801b418c2858023001a14046ce8001053a340a006c00d20c600fc01582e10002003c011850b00fe010c570809f011e094c58780b5163619e435a876f03e9010e831800105c2008c1908309008613fc5bb8b7b037e22942cb84ba8087003c09290630a16007c6cd400da0c6000400781250a1606546cd800d003e0082006c19520c6008c007850b001a010c4f9400d8a16418c01f802b05c200040ca800f0032008c03f8047132e094c4ce93bd001a1d540ed86b50cd607d2023c0230087164c6ce403f8586417c47d40358046418c68282731c4500c642b8d3e8023000c0088dfb11be13fc831804a8023004400282c500460b0c831842d0382484c94f907f16ce03dca14804300ad004600282c500460b0c08b8119002210b40e080cf0b724a7c09a8b67023613bc0a4815a802342c42858005058a008c08b906311be0044161850b20c6237c74484eb079233146fd84ff1cb64bda008c177221605f400880551d1100362ac94410d661dea002c005006a13fc006800f01ea14c407e864f0062032474b8b8300922a9c2798b8508ca00fc51c808717ca26a406e867715d62d543858201077a0e3c411805a807f00340078005006a13fc07a8b8508ca14c407e864f0062032474b8b8300922a9c279803f06ae197c0e09063008e1d6c3c187d90ae62bac31a85510196183c1fd8823115607bc14a404781fa032400780f506ae19f436f80d5008e036201ac005001a00fc1ab800f009200d407e80f501922a9c29880330ae228e43ad867d0dbe418c5c280d501b21194023c0810756066c05a90d115d62e2423b8147024a026201ac03f001a0d640399063006200fc0068359001e14f40b88d9a806300c45c6800d007e0d645d54031a0c600c2019c53106d900c60028653152200c40848033001e03d44db88df028216445c24033807e001401989bd148202c4076403386b20032018ca910a16363c548850b19ce018416b802b1a0600c4024804d1b361324170827b03b21aac37a8035008e474c019404786ae142c02340619522142c6738061006a2a4428584851b2a100c4de40619522012e2858d8e807f001401a9063007e003c006919321be012c07a85311b2100fe01f9063006a00140308d6b09fe01ac5c24061a0c600fc01a806b00e5012e27f8d8e807f418c01a90b11acd00d68318005001a00fc02584ff071a1c0c380867f0eaa2b8c002800f006a03541dc938a8097003c07a8465170900fe0068005001e12146b490df23260a4c6cb8d95058614c427f806113a100160078bb5007a00fc5d88b9900960d642329063011a12145cc80eb1ad2442c8588005198e021c51f408d9ace437c10d403f8096003c5da845b20c602342858a91007d02364df9063001e2ed422d85e5085e197c0468baf211a118c51f81c102de07ca046d063001e2ed422d842b1b1a01bc046865f085e122c3f680c6811b10ac83187670529022e40b806e80ff084c03f800281130a9413e802280ff02ec82f8341067e01fc03d807104261b145338093048600a4042c05d007101fe109807780b2000a038c07100ee01ec479407784260de2038c21300061b1402e8247048a00941a0833f007300e416c802280bb0664986403789fe340a014c2410d89009614882ab0045008600789f48033003c0828029003202140108321283a008a010c00f020a00a411d80a9003604dc298802500421ef43c0875722ea03ca014c01b004a008400c8085014e01c2012c029001e041400c8085003611ac012811303560c8c02e81368053003c0828019010a006c01291e5022606ac2a5808d027608ec05485911c41009609b800f020a00a406f8019010a00dc011941d00e20c6c0124037803202140078105064204dc01480df006e01c4012c02521e500de09b823b01520e1c27e8593059a4c22014c029001e0412014c037005101760388163032d00de0798019010a006c23581370a620c3c9ac87810eae4e2c09b4029a486044200cc0370476003c00c8023020a02a42c98029026e03cc27d8e8d0226417c12982c31a12037a01bc13b001e041400c802300e20c54014803700ee165c03f802108b601741618397028901fe23b800f020a006403b8395011100a600781050bce04442f2802101b600dc09d4019812a006c09b800f020a14c4a0e808b0cbe04ec03b8465003200dc2d6842b0222344c2f384d300421e0c3bc802902961b7c36a83db05d244f4a34818103ee0e3c0ac811900fd0256a0e8002811702a409d8137003614c400c85910e3a1dfc3c0876b0eae16f407940898152006409b8023028a03cc055801a80ef034401b81110032070409b801b08ca134c3c186df0e56008423b815301e6496c0a640378006006403880372486008422d8151226e178c3008191004604942cb808900b900de00c813701be156400d803720b6008201bc151040e11dc0e982f8803301c418181110632044c18a8023026e070400d85310322037c01b807721562cd400c8119004203143a2810c80ef006c0a88207026e028404580c500ee04343a2832d0041022e05080230ade055201bc31902260c0c08881c1228a00dc050809b027900de0e083030222) (ReplayFast.packedGroup 6 0x29aa00cc013003e0074242800704f6002c00780f500323a9443680348033003c13d87ef0032017c0b2401d800e007400b8013005233d40038005006e4c72014c01d002e004c13d803a804b0ab458c401fa75e0094014805f003d00a602093ae804b004c13d8025004f002c0294025a75e004c01282ad04f6002c1424025802609ec08f84530025007e00982ad051100762f680138046418c16c802305b6004c00e800300de0014011800d032200f49bf924b001e03d4298830316c1004e01182db004600749bf800300de004c1368201039a06a4856401d80de000c0118817003a0284017401d83b60014161814305b6003400e93290a09007600381f08013418c0044013801e001c3308d02801333fc003c007009a0022003c0070013002404440078072000c003801d00460b7c003801d0a16004a00ec27b001600aa009c023001a002402382a9000e000c3628237090a01740138024800f000c00382df0052008a003c0030d8a0024831800d0092004c8c98509008a002401182a900ba0cc4003882d057e3b043c78ea101b60cc401180090552017400390631d823fa40cf401381f2004c0288049001a00740258042803b008c0018009003a0174154401d80060124198801f003901260018341067e1b141228247010a03e400986c5047e08dc831804e807300a401182db0052008c00480390092015a025d063249601548828a2701220ecc05f8d17009612bc1fe81151b0d015e006850b0426010c0118009008f42c415440398052008c0698235001200e4023402f813600ba023c0290046034c0238234809302e4154402f80de00bc12281c103a1011e011800901ca0aa2021d0632496186403680548073017c154402f83c201ba014c01301f1009e8318098800f418c8f88093073e418c88281d90092011c0038d6f0d52182436e8329064a057c1718ed4804b09ec83191f1097a01440ec91050d46015435d80d30085007e001919301f2014419f83310d8a08dc831924b0c3200443ac90190d3a1aa401486dd003e0f2a003c00920c6348c0248d33008e001c6b7401f82be0ca2009c009053a05b2004c0090026041c004802b00450026004910b0025002613d8013232600243628003066206cc02682a3067e0d0400e8247048a00e200ec01d20c63f3c0288026801309ec009919320c6084c00f833104a6069401282a300123f3c00e802783b203e402580110c321aa40b38d14804b007c1298178803f418c00f801323260134045801105b6003400780f4803f01bc00982ab2326418c6769205102d004e017850b00260ab411d8003003e005c0138125102e091401280fb02163f42009c017004e00bc0928023002600ac03a921502ad00ae83182730d960a846b04013a0c60dd414e8012804f01fc013827b054600ac03c82db001a289c033402b804e4a340174027804e018c017402784da00bc00f906300b2142c0028017004e00043f0802a804f142c2d781830b9e0164001848503f607940138235048e05fa017c02f00a301ec0389063038500be02b8051005d012e831804a8087418c0214057a0c600bc02684bd04f60a8c07386a70e921aac37a82ad05b6492c02a81010022003415891e1144e0bb4203838119be4e142578d16805f06cc00f8253005e008c018c00520c60b14015402f834e09c4155827b005e121483180311a160a4c06680c10802461407f8d77076a4412017c27b0062289c1cc800c803f007c0bc804d005e03ec02b807501c6062202bc01f02f20146156802300a2028a02ad06327190146831866a805f1b14109801f0046418c01782730242003436588371ac1012e31d8ce68093418c6b64047a0c63542021ccbd1ada49246914031a0c600c2020c06f102e000a01fc191002900ce136847903520bca013c23f090a0792010c1b10e550056037823b002a003457b4015802a16ec006803c802b007c01180210b260b34016804d002a14c40eb4021801e16ec0068af8803f5074037401580de08ec0068af08023049c9bf400b890a047c246800f002a002c0088125236610b491c841f082e031c05e83c920223a3c11a9413027100668938852802b047c85890630046121400c804d251a017c40586270002418c00a4019890a418c0088023004e049400c850b1036514c03781c501f6478c10081e50c52055a00cd0630046110c0158e9528a6200a00ac0f5062a0c2400a90390009005604c8b60802302dc001805d00ee071c0088485002a0104412401580fe418c0078125002a25a496b8839118900460078125038e017401180111fe2450406383c9090e01fc00ac00d1565004624287a0801710ac32f80110032004473d800b002a0e1200cd1831d0a1762008c5cd251a1a2400c848f00d2224c16d80108033019402f805102ba047a008c00f023e46cc70c8b3520ce0e0a006c011283a0032008c03f001a418c007806f0006001400884ff013e000418d830314ea06445bd4011a0c600fc002801105a200ac006804d001e09d4037823704f6142c6cd8d03003e301c00c808e803f01346cd801f000100660dc82d110b21f7405982bb09b6406435281ca802300140ca8019004227c40dd801b006614c44c08011168100fe831850b00fe14046ce803f005601346cd8d03008601bc0028237008e053c0028019001e15744f940478caa)) (q (ReplayFast.packedGroup 3 0x24018400180120004006802d20be237a000c00920be002401680090ea2005c00080f5030e001403e82d11392271c0038019002a26bc01089ca800f0014168807d01ea00f44b98ae725d100060028009005a0b448318001030e005c00880190382206400a801d001e486c00d8359000d004600282d1002e0f1c008801e80130134005928d0011007e0198022803b020c0114019807e008a00ac0cf0045004e13d8e94800f001c67b401184020052007c00719f9002e831800b001e08ec006400f801e03d4009827b004e004c01280108017004c00e801f00321214003800f19ea09ec005818d02ca442c67c8327012e) (ReplayFast.packedGroup 1 0x10006013402c800a8007417c000c00300120004002800d002600b2002c23b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27400 : (runProg 6 (evenMask 217) (s27400,get4 s27400 0) p27400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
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
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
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
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h20 h44 h76 h82 h84 h88 h91 h94 h100 h102 h104 h106 h112 h120 h122
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u91 (R u79 Z1598 79) 91) 127)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s27400 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4150 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1051,(R Z5079 u102 102),Z1051,Z1051⟩,⟨Z2153,(R Z5846 u106 106),Z2153,Z2153⟩,⟨Z3177,(R Z7011 u44 44),Z3177,Z3177⟩⟩,⟨⟨Z247,Z4470,Z247,Z247⟩,⟨Z1292,(R Z5320 u106 106),Z1292,Z1292⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6519 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3417,(R Z7190 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z447 65),Z4708,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1503,(R Z5481 u106 106),Z1503,Z1503⟩,⟨(R u20 Z2667 20),(R (R Z6760 u4 4) u82 82),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3654,(R Z7633 u94 94),Z3654,Z3654⟩⟩,⟨⟨Z712,(R Z4919 u76 76),Z712,Z712⟩,⟨(R Z1814 u100 100),(R (R Z5708 u100 100) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2930 49),(R Z6861 u4 4),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3877,Z7764,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4272,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1093,(R Z5106 u102 102),Z1093,Z1093⟩,⟨Z2229,(R (R Z6027 u4 4) u122 122),Z2229,Z2229⟩,⟨(R (R Z3225 u94 94) u122 122),(R Z7036 u122 122),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨Z290,(R Z4516 u100 100),Z290,Z290⟩,⟨Z1308,(R Z5360 u120 120),Z1308,Z1308⟩,⟨(R u113 Z2527 113),(R Z6655 u44 44),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3467,(R (R Z7240 u82 82) u94 94),Z3467,Z3467⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4748 u76 76) u120 120),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1519,(R Z5533 u102 102),Z1519,Z1519⟩,⟨(R u113 Z2739 113),(R (R Z6782 u4 4) u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3716,Z7682,Z3716,Z3716⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4969 u76 76) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1920 u102 102),Z5726,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2991,(R Z6884 u82 82),Z2991,Z2991⟩,⟨Z3994,(R (R Z7811 u44 44) u122 122),Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4310,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1158 88),Z5146,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2329,Z6135,Z2329,Z2329⟩,⟨(R u127 Z3250 127),(R Z7117 u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4580 u100 100) u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z5381 u100 100),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R u49 Z2544 49),(R Z6723 u4 4),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3527,(R (R Z7285 u44 44) u82 82),Z3527,Z3527⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R Z4819 u106 106),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u88 Z1650 88),(R Z5566 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2788,(R Z6820 u4 4),Z2788,Z2788⟩,⟨Z3771,(R Z7720 u94 94),Z3771,Z3771⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z5010 u76 76),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1998 u40 40),(R (R (R Z5758 u100 100) u102 102) u120 120),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z3094 u44 44),(R Z6915 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩,⟨Z4048,(R Z7846 u44 44),Z4048,Z4048⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4374,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u120 120),(R Z5165 u106 106),(R (R u88 (R Z1234 u84 84) 88) u120 120),(R (R u88 (R Z1234 u84 84) 88) u120 120)⟩,⟨Z2357,Z6255,Z2357,Z2357⟩,⟨(R u127 Z3297 127),(R Z7147 u44 44),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4652 u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5417,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2622 113),(R Z6742 u4 4),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3614,(R Z7481 u44 44),Z3614,Z3614⟩⟩,⟨⟨Z676,(R Z4874 u102 102),Z676,Z676⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R Z5663 u100 100) u102 102),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u127 Z2849 127),(R (R (R Z6838 u4 4) u94 94) u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3847,Z7742,Z3847,Z3847⟩⟩,⟨⟨(R u91 Z960 91),(R (R Z5029 u76 76) u106 106),(R u91 Z960 91),(R u91 Z960 91)⟩,⟨Z2090,(R (R Z5789 u102 102) u106 106),Z2090,Z2090⟩,⟨(R Z3123 u122 122),Z6980,(R Z3123 u122 122),(R Z3123 u122 122)⟩,(R (R Z4096 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4156 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1063,Z5083,Z1063,Z1063⟩,⟨(R Z2157 u44 44),(R Z5955 u4 4),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3195,(R Z7015 u122 122),Z3195,Z3195⟩⟩,⟨⟨Z263,(R Z4480 u102 102),Z263,Z263⟩,⟨Z1296,Z5329,Z1296,Z1296⟩,⟨(R u112 (R u104 Z2494 104) 112),(R Z6551 u44 44),(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,⟨Z3433,(R Z7215 u82 82),Z3433,Z3433⟩⟩,⟨⟨Z459,(R Z4733 u76 76),Z459,Z459⟩,⟨Z1507,(R Z5492 u106 106),Z1507,Z1507⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6764 u4 4),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3670,(R (R Z7642 u94 94) u122 122),Z3670,Z3670⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4942 u76 76) u100 100),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R (R Z1840 u4 4) u40 40) u44 44),(R Z5712 u100 100),(R (R (R Z1840 u4 4) u40 40) u44 44),(R (R (R Z1840 u4 4) u40 40) u44 44)⟩,⟨(R u113 Z2955 113),(R Z6872 u4 4),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3881,(R Z7768 u122 122),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z35,(R Z4280 u102 102),Z35,Z35⟩,⟨(R Z1098 u24 24),Z5114,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R Z2241 u111 111),Z6055,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R Z3229 u94 94) u122 122),(R Z7047 u82 82),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4528 u106 106),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R Z5364 u102 102),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨(R u113 Z2531 113),(R Z6679 u44 44),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3493,(R (R Z7246 u82 82) u94 94),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z517 15),Z4757,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1526,Z5541,Z1526,Z1526⟩,⟨Z2753,(R Z6789 u4 4),Z2753,Z2753⟩,⟨Z3733,(R Z7687 u122 122),Z3733,Z3733⟩⟩,⟨⟨(R u79 Z747 79),(R Z4977 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1930,(R (R Z5735 u106 106) u120 120),Z1930,Z1930⟩,⟨(R u127 Z3045 127),(R Z6896 u44 44),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨(R Z4012 u100 100),(R Z7817 u122 122),(R Z4012 u100 100),(R Z4012 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4326,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,(R (R Z5150 u100 100) u106 106),Z1167,Z1167⟩,⟨Z2339,Z6155,Z2339,Z2339⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),(R Z7125 u94 94),(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4600 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1407,(R (R Z5387 u102 102) u120 120),Z1407,Z1407⟩,⟨(R u49 Z2548 49),(R Z6728 u4 4),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3534,(R (R Z7289 u82 82) u122 122),Z3534,Z3534⟩⟩,⟨⟨(R u15 Z630 15),Z4825,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5571 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z6825 u4 4),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,⟨Z3813,(R (R Z7725 u44 44) u94 94),Z3813,Z3813⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5015 u76 76) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2004 104),(R (R Z5765 u100 100) u120 120),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3105,(R Z6935 u94 94),Z3105,Z3105⟩,⟨(R Z4062 u76 76),(R Z7850 u122 122),(R Z4062 u76 76),(R Z4062 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4392,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1259 u27 27),(R (R Z5175 u106 106) u120 120),(R Z1259 u27 27),(R Z1259 u27 27)⟩,⟨Z2367,(R Z6307 u94 94),Z2367,Z2367⟩,⟨Z3324,Z7160,Z3324,Z3324⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4668 u106 106),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1471,(R Z5447 u106 106),Z1471,Z1471⟩,⟨(R u113 Z2633 113),(R Z6746 u4 4),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3618,(R Z7580 u94 94),Z3618,Z3618⟩⟩,⟨⟨Z689,(R Z4888 u106 106),Z689,Z689⟩,⟨Z1765,(R (R Z5673 u102 102) u106 106),Z1765,Z1765⟩,⟨Z2860,(R Z6844 u4 4),Z2860,Z2860⟩,⟨Z3859,Z7746,Z3859,Z3859⟩⟩,⟨⟨(R u20 Z972 20),(R (R Z5037 u76 76) u106 106),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2108,(R (R (R Z5799 u102 102) u106 106) u120 120),Z2108,Z2108⟩,⟨(R u63 Z3137 63),(R Z6988 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R (R Z4110 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4178 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1075,(R Z5092 u100 100),Z1075,Z1075⟩,⟨(R Z2211 u44 44),(R (R Z5985 u4 4) u94 94),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3199,(R Z7028 u44 44),Z3199,Z3199⟩⟩,⟨⟨Z270,Z4492,Z270,Z270⟩,⟨Z1300,(R Z5333 u106 106),Z1300,Z1300⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6579,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3439,(R Z7223 u82 82),Z3439,Z3439⟩⟩,⟨⟨Z475,(R Z4739 u76 76),Z475,Z475⟩,⟨Z1511,Z5521,Z1511,Z1511⟩,⟨(R u49 Z2706 49),(R Z6771 u4 4),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3683,Z7648,Z3683,Z3683⟩⟩,⟨⟨(R u15 Z726 15),(R Z4946 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1873,(R Z5717 u102 102),Z1873,Z1873⟩,⟨Z2977,(R (R Z6876 u4 4) u44 44),Z2977,Z2977⟩,⟨Z3930,Z7792,Z3930,Z3930⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4290,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1112,(R Z5131 u106 106),Z1112,Z1112⟩,⟨Z2300,Z6071,Z2300,Z2300⟩,⟨(R u63 Z3235 63),(R (R Z7052 u82 82) u122 122),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4544 u120 120),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u91 Z1371 91),Z5372,(R u91 Z1371 91),(R u91 Z1371 91)⟩,⟨(R u113 Z2535 113),(R Z6713 u4 4),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3500,(R Z7254 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u91 (R u79 Z555 79) 91),Z4785,(R u91 (R u79 Z555 79) 91),(R u91 (R u79 Z555 79) 91)⟩,⟨Z1606,(R Z5546 u100 100),Z1606,Z1606⟩,⟨Z2767,(R (R Z6807 u4 4) u94 94),Z2767,Z2767⟩,⟨Z3741,(R Z7693 u94 94),Z3741,Z3741⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4993 u76 76) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1934,(R Z5744 u120 120),Z1934,Z1934⟩,⟨(R u127 Z3056 127),(R Z6902 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R Z4022 u106 106),(R (R Z7836 u44 44) u122 122),(R Z4022 u106 106),(R Z4022 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4336 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1181 u95 95),(R Z5155 u100 100),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2344 u111 111),(R Z6187 u82 82),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3268 63),Z7131,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R Z4616 u102 102),(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨(R u20 Z1411 20),(R Z5394 u120 120),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u113 Z2568 113),(R Z6732 u4 4),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3557,(R Z7296 u94 94),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z647 79),(R Z4856 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5585 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2806,(R (R Z6829 u4 4) u94 94),Z2806,Z2806⟩,⟨Z3826,(R (R Z7729 u94 94) u122 122),Z3826,Z3826⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5020 u76 76) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2010 104),(R (R Z5772 u100 100) u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3115,(R Z6960 u94 94),Z3115,Z3115⟩,(R Z4074 u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4404,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u91 Z1265 91),(R Z5184 u120 120),(R u91 Z1265 91),(R u91 Z1265 91)⟩,⟨(R Z2371 u48 48),Z6411,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3378,(R Z7164 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z414 1),(R Z4682 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1493,(R (R Z5464 u100 100) u102 102),Z1493,Z1493⟩,⟨Z2645,(R (R Z6751 u4 4) u82 82),Z2645,Z2645⟩,⟨Z3635,(R (R Z7587 u94 94) u122 122),Z3635,Z3635⟩⟩,⟨⟨Z693,(R Z4910 u76 76),Z693,Z693⟩,⟨Z1786,(R Z5678 u102 102),Z1786,Z1786⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6851 u4 4) u44 44),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3863,Z7756,Z3863,Z3863⟩⟩,⟨⟨(R (R u20 (R Z991 u4 4) 20) u24 24),(R (R Z5054 u76 76) u120 120),(R (R u20 (R Z991 u4 4) 20) u24 24),(R (R u20 (R Z991 u4 4) 20) u24 24)⟩,⟨(R Z2133 u106 106),(R Z5806 u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3153 127),Z6993,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4120 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4254,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1083,(R Z5099 u120 120),Z1083,Z1083⟩,⟨Z2218,(R (R Z6011 u4 4) u44 44),Z2218,Z2218⟩,⟨Z3203,Z7032,Z3203,Z3203⟩⟩,⟨⟨Z275,Z4506,Z275,Z275⟩,⟨Z1304,Z5352,Z1304,Z1304⟩,⟨(R u49 Z2518 49),Z6607,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3458,(R Z7234 u82 82),Z3458,Z3458⟩⟩,⟨⟨Z502,(R Z4743 u76 76),Z502,Z502⟩,⟨Z1515,(R Z5529 u120 120),Z1515,Z1515⟩,⟨(R u113 Z2731 113),(R Z6776 u4 4),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3703,Z7663,Z3703,Z3703⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4957 u76 76) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1894,(R (R Z5722 u102 102) u120 120),Z1894,Z1894⟩,⟨Z2987,(R (R Z6880 u4 4) u122 122),Z2987,Z2987⟩,⟨Z3980,(R Z7807 u122 122),Z3980,Z3980⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4302 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1150 u24 24),(R Z5138 u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2319,Z6091,Z2319,Z2319⟩,⟨(R u63 Z3244 63),(R Z7107 u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4560 u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u91 Z1382 91),(R Z5376 u100 100),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u113 Z2540 113),(R Z6719 u4 4),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3515,(R Z7270 u82 82),Z3515,Z3515⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R Z4806 u106 106),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1629,(R (R Z5552 u102 102) u106 106),Z1629,Z1629⟩,⟨Z2776,(R Z6815 u4 4),Z2776,Z2776⟩,⟨Z3749,(R Z7709 u94 94),Z3749,Z3749⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5003 u76 76) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1944,(R (R Z5753 u100 100) u102 102),Z1944,Z1944⟩,⟨(R u127 (R u91 Z3063 91) 127),(R Z6909 u82 82),(R u127 (R u91 Z3063 91) 127),(R u127 (R u91 Z3063 91) 127)⟩,⟨Z4032,(R Z7841 u122 122),Z4032,Z4032⟩⟩⟩,⟨⟨⟨Z139,Z4350,Z139,Z139⟩,⟨(R u88 Z1222 88),(R Z5159 u102 102),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2353,(R Z6203 u82 82),Z2353,Z2353⟩,⟨(R u127 Z3291 127),(R Z7136 u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),Z4632,(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨(R u91 Z1421 91),(R Z5405 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u49 Z2597 49),(R (R Z6737 u4 4) u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3598,(R (R Z7439 u44 44) u94 94),Z3598,Z3598⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4865 u100 100) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1723,(R Z5656 u106 106),Z1723,Z1723⟩,⟨(R u63 Z2815 63),(R (R (R Z6834 u4 4) u44 44) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3830,Z7733,Z3830,Z3830⟩⟩,⟨⟨Z889,(R (R Z5024 u76 76) u102 102),Z889,Z889⟩,⟨(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120),(R Z5781 u100 100),(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120)⟩,⟨(R Z3119 u122 122),Z6973,(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R (R Z4088 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4415,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1286,Z5192,Z1286,Z1286⟩,⟨Z2384,Z6479,Z2384,Z2384⟩,⟨Z3394,(R Z7169 u122 122),Z3394,Z3394⟩⟩,⟨⟨(R u65 Z437 65),(R Z4698 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5472 u100 100),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u20 Z2660 20),(R (R Z6755 u4 4) u82 82),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3642,Z7619,Z3642,Z3642⟩⟩,⟨⟨Z704,(R (R Z4914 u76 76) u106 106),Z704,Z704⟩,⟨Z1809,Z5700,Z1809,Z1809⟩,⟨(R u49 Z2917 49),(R Z6857 u4 4),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3873,(R Z7760 u44 44),Z3873,Z3873⟩⟩,⟨⟨Z1025,Z5074,Z1025,Z1025⟩,⟨Z2143,(R (R Z5820 u106 106) u120 120),Z2143,Z2143⟩,⟨(R u127 Z3164 127),Z6998,(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4152 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1052,Z5080,Z1052,Z1052⟩,⟨Z2154,(R (R Z5850 u106 106) u120 120),Z2154,Z2154⟩,⟨Z3182,Z7012,Z3182,Z3182⟩⟩,⟨⟨Z256,Z4472,Z256,Z256⟩,⟨Z1293,(R Z5324 u120 120),Z1293,Z1293⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6535,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3418,(R (R Z7191 u82 82) u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z449 65),(R Z4726 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1504,(R Z5488 u106 106),Z1504,Z1504⟩,⟨(R (R Z2694 u100 100) u120 120),(R (R Z6761 u4 4) u82 82),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3660,(R (R Z7638 u44 44) u94 94),Z3660,Z3660⟩⟩,⟨⟨Z715,(R Z4920 u76 76),Z715,Z715⟩,⟨(R Z1815 u100 100),(R Z5709 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2932 49),(R (R Z6869 u4 4) u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3878,(R Z7765 u122 122),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4274 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1094,(R Z5108 u106 106),Z1094,Z1094⟩,⟨(R Z2236 u111 111),Z6031,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z7040 u82 82),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨Z294,(R Z4518 u102 102),Z294,Z294⟩,⟨Z1317,Z5361,Z1317,Z1317⟩,⟨(R u113 Z2528 113),Z6659,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3488,(R (R (R Z7243 u44 44) u82 82) u94 94),Z3488,Z3488⟩⟩,⟨⟨(R Z510 u106 106),(R Z4749 u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1520,(R Z5535 u106 106),Z1520,Z1520⟩,⟨(R u113 Z2743 113),(R Z6783 u4 4),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3718,Z7683,Z3718,Z3718⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4970 u76 76) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1922 u102 102),Z5730,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z3018,Z6885,Z3018,Z3018⟩,⟨Z4002,Z7812,Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4312,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u88 Z1159 88),Z5147,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2330,Z6139,Z2330,Z2330⟩,⟨(R u127 Z3253 127),(R Z7118 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4584 u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1394,(R Z5382 u102 102),Z1394,Z1394⟩,⟨(R u49 Z2545 49),(R Z6725 u4 4),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3528,(R (R (R Z7286 u44 44) u82 82) u122 122),Z3528,Z3528⟩⟩,⟨⟨Z618,Z4821,Z618,Z618⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z5567 u106 106),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨Z2797,(R Z6821 u4 4),Z2797,Z2797⟩,⟨Z3773,(R (R Z7722 u94 94) u122 122),Z3773,Z3773⟩⟩,⟨⟨(R u79 Z792 79),(R Z5011 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1999 u40 40),(R (R Z5759 u100 100) u102 102),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z3095 u44 44),(R (R Z6916 u82 82) u122 122),(R Z3095 u44 44),(R Z3095 u44 44)⟩,⟨(R Z4052 u76 76),(R (R Z7847 u44 44) u122 122),(R Z4052 u76 76),(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4378,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1235,(R Z5169 u120 120),Z1235,Z1235⟩,⟨Z2358,Z6279,Z2358,Z2358⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7148,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4656 u106 106),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1447,(R Z5421 u100 100),Z1447,Z1447⟩,⟨(R u113 Z2623 113),(R (R Z6743 u4 4) u44 44),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3615,(R Z7567 u94 94),Z3615,Z3615⟩⟩,⟨⟨Z679,(R Z4876 u106 106),Z679,Z679⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R Z5665 u100 100) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u127 Z2850 127),(R Z6840 u4 4),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3848,(R Z7743 u44 44),Z3848,Z3848⟩⟩,⟨⟨(R u91 Z961 91),(R Z5030 u76 76),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2096,(R (R Z5793 u102 102) u120 120),Z2096,Z2096⟩,⟨Z3124,(R Z6982 u94 94),Z3124,Z3124⟩,(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4160,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1071,(R Z5085 u120 120),Z1071,Z1071⟩,⟨(R Z2162 u44 44),(R Z5959 u4 4),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3196,Z7023,Z3196,Z3196⟩⟩,⟨⟨Z265,Z4484,Z265,Z265⟩,⟨Z1297,(R Z5330 u100 100),Z1297,Z1297⟩,⟨(R u112 (R u104 Z2495 104) 112),Z6555,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3434,(R (R Z7216 u82 82) u94 94),Z3434,Z3434⟩⟩,⟨⟨Z470,(R Z4735 u76 76),Z470,Z470⟩,⟨Z1508,(R Z5493 u106 106),Z1508,Z1508⟩,⟨(R (R (R Z2698 u84 84) u100 100) u120 120),(R Z6767 u4 4),(R (R (R Z2698 u84 84) u100 100) u120 120),(R (R (R Z2698 u84 84) u100 100) u120 120)⟩,⟨Z3672,Z7643,Z3672,Z3672⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4943 u76 76) u102 102),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R (R Z1843 u4 4) u40 40) u44 44),(R (R Z5714 u100 100) u120 120),(R (R (R Z1843 u4 4) u40 40) u44 44),(R (R (R Z1843 u4 4) u40 40) u44 44)⟩,⟨(R u113 Z2956 113),(R (R Z6873 u4 4) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3882,Z7772,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4282,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1102 u24 24),Z5127,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u112 Z2274 112),(R Z6059 u94 94),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u63 Z3232 63),(R (R Z7048 u44 44) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z298 u102 102),Z4532,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),(R Z5366 u106 106),(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,⟨(R u113 Z2532 113),(R Z6683 u44 44),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3495,(R (R (R Z7247 u82 82) u94 94) u122 122),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z519 15),(R Z4758 u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5542 u100 100) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2756,(R Z6790 u4 4),Z2756,Z2756⟩,⟨Z3735,(R Z7689 u94 94),Z3735,Z3735⟩⟩,⟨⟨(R u79 Z748 79),(R Z4978 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1931,(R Z5736 u106 106),Z1931,Z1931⟩,⟨(R u127 Z3049 127),Z6897,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨(R Z4014 u102 102),(R Z7833 u44 44),(R Z4014 u102 102),(R Z4014 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4328,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1168,(R Z5151 u100 100),Z1168,Z1168⟩,⟨Z2340,Z6163,Z2340,Z2340⟩,⟨Z3264,(R Z7126 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z346 79),(R Z4604 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u20 Z1408 20),(R Z5388 u102 102),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u49 Z2549 49),(R Z6729 u4 4),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3536,(R Z7290 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z634 15),(R Z4849 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5575,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z6826 u4 4),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,⟨Z3814,(R (R (R Z7726 u44 44) u94 94) u122 122),Z3814,Z3814⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5016 u76 76) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2006 104),(R Z5766 u100 100),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3106,(R Z6941 u44 44),Z3106,Z3106⟩,⟨(R Z4064 u76 76),(R Z7851 u122 122),(R Z4064 u76 76),(R Z4064 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4396 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1260,(R Z5176 u106 106),Z1260,Z1260⟩,⟨Z2368,Z6311,Z2368,Z2368⟩,⟨Z3325,Z7161,Z3325,Z3325⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4670 u106 106),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1490,(R Z5454 u100 100),Z1490,Z1490⟩,⟨(R u113 Z2634 113),(R (R Z6747 u4 4) u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3619,(R (R Z7583 u44 44) u94 94),Z3619,Z3619⟩⟩,⟨⟨Z690,Z4903,Z690,Z690⟩,⟨Z1770,(R Z5674 u102 102),Z1770,Z1770⟩,⟨Z2870,(R Z6845 u4 4),Z2870,Z2870⟩,⟨Z3860,(R Z7747 u122 122),Z3860,Z3860⟩⟩,⟨⟨(R u20 Z974 20),(R (R (R Z5039 u76 76) u106 106) u120 120),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2121,(R (R Z5800 u102 102) u106 106),Z2121,Z2121⟩,⟨(R u63 Z3140 63),(R Z6989 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4112 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4180 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,(R Z5093 u102 102),Z1076,Z1076⟩,⟨(R Z2212 u44 44),(R Z5991 u4 4),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3200,(R Z7029 u44 44),Z3200,Z3200⟩⟩,⟨⟨Z271,Z4496,Z271,Z271⟩,⟨Z1301,(R Z5337 u120 120),Z1301,Z1301⟩,⟨(R u49 Z2510 49),(R Z6583 u44 44),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3452,(R (R Z7226 u82 82) u122 122),Z3452,Z3452⟩⟩,⟨⟨Z478,(R Z4740 u76 76),Z478,Z478⟩,⟨Z1512,(R Z5522 u100 100),Z1512,Z1512⟩,⟨(R u49 Z2707 49),(R Z6773 u4 4),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3686,Z7650,Z3686,Z3686⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4949 u76 76) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1886,(R (R Z5718 u102 102) u106 106),Z1886,Z1886⟩,⟨Z2978,(R (R (R Z6877 u4 4) u44 44) u122 122),Z2978,Z2978⟩,⟨(R Z3934 u100 100),(R Z7793 u122 122),(R Z3934 u100 100),(R Z3934 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4292,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1118 88),(R Z5135 u120 120),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2313,Z6079,Z2313,Z2313⟩,⟨(R u63 Z3237 63),(R Z7096 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4548,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u91 Z1375 91),(R (R Z5373 u100 100) u102 102),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u113 Z2536 113),(R (R Z6714 u4 4) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3508,(R Z7255 u82 82),Z3508,Z3508⟩⟩,⟨⟨(R u79 Z556 79),(R Z4789 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1618,(R (R Z5548 u100 100) u120 120),Z1618,Z1618⟩,⟨Z2768,(R Z6808 u4 4),Z2768,Z2768⟩,⟨Z3742,(R Z7694 u94 94),Z3742,Z3742⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4995 u76 76) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1941,(R Z5750 u120 120),Z1941,Z1941⟩,⟨(R u127 (R u91 Z3057 91) 127),(R Z6905 u82 82),(R u127 (R u91 Z3057 91) 127),(R u127 (R u91 Z3057 91) 127)⟩,⟨(R Z4024 u106 106),Z7837,(R Z4024 u106 106),(R Z4024 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4342 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1210 88),(R Z5156 u100 100),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R Z2345 u111 111),(R (R Z6191 u82 82) u94 94),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3269 63),(R Z7132 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z375 u4 4) u40 40),(R Z4620 u102 102),(R (R Z375 u4 4) u40 40),(R (R Z375 u4 4) u40 40)⟩,⟨(R u20 Z1412 20),Z5395,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2570 113),(R Z6733 u4 4),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3559,(R Z7351 u94 94),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z648 79),Z4857,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5586,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2808 63),(R (R Z6830 u4 4) u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3827,(R Z7730 u94 94),Z3827,Z3827⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5021 u76 76) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2013 104),(R (R Z5773 u100 100) u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z3116,(R Z6970 u122 122),Z3116,Z3116⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4410 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1267,Z5185,Z1267,Z1267⟩,⟨(R Z2374 u48 48),(R Z6451 u94 94),(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨Z3380,(R Z7165 u44 44),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z415 1),(R Z4684 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z5466 u100 100) u106 106),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2647,(R (R Z6752 u4 4) u82 82),Z2647,Z2647⟩,⟨Z3637,Z7593,Z3637,Z3637⟩⟩,⟨⟨Z694,(R (R Z4911 u76 76) u100 100),Z694,Z694⟩,⟨Z1788,(R Z5679 u102 102),Z1788,Z1788⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6852 u4 4),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3864,Z7757,Z3864,Z3864⟩⟩,⟨⟨(R (R u20 (R Z995 u4 4) 20) u24 24),(R (R Z5055 u76 76) u120 120),(R (R u20 (R Z995 u4 4) 20) u24 24),(R (R u20 (R Z995 u4 4) 20) u24 24)⟩,⟨(R Z2134 u106 106),(R (R Z5808 u102 102) u120 120),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3154 127),Z6995,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4258,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1084,Z5103,Z1084,Z1084⟩,⟨Z2219,(R Z6015 u4 4),Z2219,Z2219⟩,⟨Z3211,(R Z7033 u122 122),Z3211,Z3211⟩⟩,⟨⟨Z281,Z4510,Z281,Z281⟩,⟨Z1305,(R Z5353 u100 100),Z1305,Z1305⟩,⟨(R u49 Z2524 49),(R Z6611 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3463,(R Z7236 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4744 u76 76) u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1516,Z5530,Z1516,Z1516⟩,⟨(R u113 Z2732 113),(R Z6777 u4 4),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3706,Z7665,Z3706,Z3706⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4959 u76 76) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1897,(R Z5723 u102 102),Z1897,Z1897⟩,⟨Z2988,(R Z6881 u4 4),Z2988,Z2988⟩,⟨Z3986,(R Z7808 u44 44),Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4304 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1153 u24 24),(R Z5139 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2326,Z6095,Z2326,Z2326⟩,⟨(R u63 Z3247 63),Z7108,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4564 u100 100) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z5377 u100 100),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2541,(R (R Z6720 u4 4) u94 94),Z2541,Z2541⟩,⟨Z3517,(R Z7279 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R Z588 u44 44),Z4815,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1630 u24 24),(R Z5557 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2777,(R (R Z6817 u4 4) u122 122),Z2777,Z2777⟩,⟨Z3756,(R Z7710 u94 94),Z3756,Z3756⟩⟩,⟨⟨(R u15 Z766 15),(R Z5004 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1945 u40 40),(R (R (R Z5754 u100 100) u102 102) u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z3071,(R (R Z6912 u44 44) u82 82),Z3071,Z3071⟩,⟨(R Z4038 u120 120),(R Z7842 u122 122),(R Z4038 u120 120),(R Z4038 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4358 u120 120),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R Z5162 u102 102) u120 120),(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R u88 (R Z1230 u84 84) 88) u120 120)⟩,⟨Z2354,(R (R Z6215 u44 44) u82 82),Z2354,Z2354⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7137,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),(R Z4640 u120 120),(R (R (R Z379 u4 4) u24 24) u40 40),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨(R u91 Z1424 91),(R Z5409 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u49 Z2607 49),(R Z6738 u4 4),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3601,(R Z7441 u94 94),Z3601,Z3601⟩⟩,⟨⟨(R u79 Z660 79),(R Z4867 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1735,(R Z5660 u120 120),Z1735,Z1735⟩,⟨(R u63 Z2826 63),(R (R Z6835 u4 4) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3831,Z7735,Z3831,Z3831⟩⟩,⟨⟨Z917,(R (R (R Z5026 u76 76) u102 102) u120 120),Z917,Z917⟩,⟨Z2083,(R (R Z5786 u100 100) u120 120),Z2083,Z2083⟩,⟨(R Z3120 u122 122),Z6974,(R Z3120 u122 122),(R Z3120 u122 122)⟩,(R Z4090 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4418,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1288,(R Z5317 u100 100),Z1288,Z1288⟩,⟨(R u112 Z2390 112),(R Z6495 u94 94),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3395,Z7170,Z3395,Z3395⟩⟩,⟨⟨(R u65 Z440 65),(R Z4700 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1499 u95 95),(R Z5473 u102 102),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2664,(R (R Z6756 u4 4) u82 82),Z2664,Z2664⟩,⟨Z3649,(R Z7624 u44 44),Z3649,Z3649⟩⟩,⟨⟨Z706,(R Z4915 u76 76),Z706,Z706⟩,⟨Z1811,(R Z5705 u120 120),Z1811,Z1811⟩,⟨(R u49 Z2920 49),(R (R Z6858 u4 4) u44 44),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3874,(R Z7761 u44 44),Z3874,Z3874⟩⟩,⟨⟨Z1037,Z5076,Z1037,Z1037⟩,⟨Z2144,(R Z5838 u106 106),Z2144,Z2144⟩,⟨(R u127 Z3165 127),Z6999,(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4153 u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1057,(R Z5081 u106 106),Z1057,Z1057⟩,⟨Z2155,(R (R Z5851 u106 106) u120 120),Z2155,Z2155⟩,⟨Z3184,Z7013,Z3184,Z3184⟩⟩,⟨⟨Z261,(R Z4476 u100 100),Z261,Z261⟩,⟨Z1294,Z5325,Z1294,Z1294⟩,⟨(R u112 (R u104 Z2491 104) 112),Z6539,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3420,(R (R Z7197 u44 44) u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z450 65),(R Z4728 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1505,(R Z5489 u106 106),Z1505,Z1505⟩,⟨(R (R Z2695 u84 84) u120 120),(R (R Z6762 u4 4) u82 82),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3661,(R Z7639 u94 94),Z3661,Z3661⟩⟩,⟨⟨(R Z718 u94 94),(R Z4938 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1821,(R (R Z5710 u100 100) u106 106),Z1821,Z1821⟩,⟨(R u113 Z2952 113),(R Z6870 u4 4),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3879,Z7766,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4276 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,(R Z5112 u120 120),Z1095,Z1095⟩,⟨(R Z2238 u111 111),(R Z6035 u82 82),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3227 u94 94),(R Z7041 u82 82),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4520 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),Z5362,(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,⟨(R u113 Z2529 113),Z6667,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3489,(R (R Z7244 u82 82) u94 94),Z3489,Z3489⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4750 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1522,(R Z5539 u120 120),Z1522,Z1522⟩,⟨(R u113 Z2744 113),(R Z6784 u4 4),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3719,(R Z7684 u122 122),Z3719,Z3719⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4972 u76 76) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1923,(R Z5732 u106 106),Z1923,Z1923⟩,⟨(R u63 Z3023 63),Z6891,(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z4006,Z7813,Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4314,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1161 88),(R (R Z5148 u100 100) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2331,Z6147,Z2331,Z2331⟩,⟨(R u127 Z3254 127),(R (R Z7123 u44 44) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4592 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u20 Z1405 20),(R (R Z5383 u102 102) u106 106),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u49 Z2546 49),(R (R Z6726 u4 4) u44 44),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3530,(R Z7287 u82 82),Z3530,Z3530⟩⟩,⟨⟨(R u15 Z621 15),(R Z4823 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1659,(R (R Z5569 u106 106) u120 120),Z1659,Z1659⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6823 u4 4),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3774,(R (R Z7723 u44 44) u94 94),Z3774,Z3774⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R (R Z5012 u76 76) u100 100) u102 102),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z2001 u40 40),(R (R Z5760 u100 100) u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3096 u44 44),(R Z6921 u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩,⟨(R Z4058 u76 76),(R (R Z7848 u44 44) u122 122),(R Z4058 u76 76),(R Z4058 u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4384 u100 100),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1254,Z5170,Z1254,Z1254⟩,⟨Z2365,Z6287,Z2365,Z2365⟩,⟨Z3317,(R Z7158 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4662 u106 106) u120 120),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1452,(R Z5424 u106 106),Z1452,Z1452⟩,⟨(R u113 Z2624 113),(R Z6744 u4 4),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3616,(R Z7577 u122 122),Z3616,Z3616⟩⟩,⟨⟨Z680,(R Z4884 u106 106),Z680,Z680⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5669 u100 100) u120 120),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u127 Z2852 127),(R Z6842 u4 4),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3854,Z7744,Z3854,Z3854⟩⟩,⟨⟨(R u91 Z963 91),(R Z5034 u76 76),(R u91 Z963 91),(R u91 Z963 91)⟩,⟨Z2104,(R (R Z5796 u102 102) u106 106),Z2104,Z2104⟩,⟨(R u63 Z3127 63),(R Z6984 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4164 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1072,Z5086,Z1072,Z1072⟩,⟨Z2189,(R (R Z5963 u4 4) u82 82),Z2189,Z2189⟩,⟨Z3197,(R Z7026 u122 122),Z3197,Z3197⟩⟩,⟨⟨Z267,(R Z4488 u106 106),Z267,Z267⟩,⟨Z1298,(R Z5331 u102 102),Z1298,Z1298⟩,⟨(R u112 (R u104 Z2497 104) 112),Z6559,(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨Z3436,(R Z7217 u82 82),Z3436,Z3436⟩⟩,⟨⟨Z471,(R Z4736 u76 76),Z471,Z471⟩,⟨Z1509,(R Z5506 u120 120),Z1509,Z1509⟩,⟨(R (R (R Z2699 u84 84) u100 100) u120 120),(R (R Z6768 u4 4) u94 94),(R (R (R Z2699 u84 84) u100 100) u120 120),(R (R (R Z2699 u84 84) u100 100) u120 120)⟩,⟨Z3680,Z7644,Z3680,Z3680⟩⟩,⟨⟨(R Z722 u94 94),(R Z4944 u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R (R Z1844 u4 4) u40 40) u44 44),(R Z5715 u100 100),(R (R (R Z1844 u4 4) u40 40) u44 44),(R (R (R Z1844 u4 4) u40 40) u44 44)⟩,⟨(R u113 Z2958 113),(R (R Z6874 u4 4) u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3883,(R Z7782 u44 44),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4284,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1105 88),(R Z5128 u100 100),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z6063,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨(R u63 Z3233 63),(R Z7049 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z299 u102 102),Z4536,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u91 Z1369 91),(R Z5370 u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u113 Z2533 113),Z6691,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3496,(R Z7249 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u91 (R u79 Z550 79) 91),(R Z4759 u102 102),(R u91 (R u79 Z550 79) 91),(R u91 (R u79 Z550 79) 91)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5543 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2762,(R Z6791 u4 4),Z2762,Z2762⟩,⟨Z3737,(R Z7691 u94 94),Z3737,Z3737⟩⟩,⟨⟨(R u79 Z751 79),(R Z4991 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1932,(R Z5737 u106 106),Z1932,Z1932⟩,⟨(R u127 Z3050 127),Z6898,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨(R Z4016 u102 102),(R Z7834 u44 44),(R Z4016 u102 102),(R Z4016 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4332 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1171,(R Z5152 u100 100),Z1171,Z1171⟩,⟨(R Z2342 u111 111),(R Z6171 u82 82),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3265 63),(R (R Z7127 u94 94) u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z349,(R (R Z4610 u102 102) u120 120),Z349,Z349⟩,⟨(R u20 Z1409 20),(R Z5389 u102 102),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2550 49),(R (R Z6730 u4 4) u122 122),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3542,(R (R Z7291 u82 82) u122 122),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z645 79),(R Z4850 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5579,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2804 u102 102),(R Z6827 u4 4),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3817,(R Z7727 u94 94),Z3817,Z3817⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5018 u76 76) u100 100) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2007 104),(R (R Z5769 u100 100) u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3107,Z6943,Z3107,Z3107⟩,⟨(R Z4066 u76 76),(R Z7852 u122 122),(R Z4066 u76 76),(R Z4066 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4398,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u91 Z1262 91),(R Z5177 u106 106),(R u91 Z1262 91),(R u91 Z1262 91)⟩,⟨(R Z2369 u48 48),(R Z6331 u44 44),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3372,(R Z7162 u122 122),Z3372,Z3372⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4672 u106 106),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1491,(R Z5455 u102 102),Z1491,Z1491⟩,⟨(R u113 Z2635 113),(R (R Z6748 u4 4) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3620,(R Z7584 u94 94),Z3620,Z3620⟩⟩,⟨⟨Z691,(R Z4905 u76 76),Z691,Z691⟩,⟨Z1771,(R Z5675 u102 102),Z1771,Z1771⟩,⟨(R Z2880 u40 40),(R Z6846 u4 4),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3861,(R Z7754 u44 44),Z3861,Z3861⟩⟩,⟨⟨(R u20 Z979 20),(R (R Z5040 u76 76) u106 106),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R Z2130 u106 106),(R (R Z5801 u102 102) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3151 127),(R Z6990 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4114 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4184,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1081,Z5094,Z1081,Z1081⟩,⟨(R Z2214 u44 44),(R Z5999 u4 4),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3201,(R (R Z7030 u44 44) u122 122),Z3201,Z3201⟩⟩,⟨⟨Z272,(R Z4502 u120 120),Z272,Z272⟩,⟨Z1302,Z5338,Z1302,Z1302⟩,⟨(R u49 Z2511 49),Z6587,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3455,(R (R Z7227 u82 82) u94 94),Z3455,Z3455⟩⟩,⟨⟨Z484,(R (R Z4741 u76 76) u100 100),Z484,Z484⟩,⟨Z1513,(R Z5523 u102 102),Z1513,Z1513⟩,⟨(R u49 Z2719 49),(R (R Z6774 u4 4) u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3688,(R Z7651 u122 122),Z3688,Z3688⟩⟩,⟨⟨(R u15 Z728 15),(R Z4950 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1892,(R Z5719 u102 102),Z1892,Z1892⟩,⟨Z2981,(R Z6878 u4 4),Z2981,Z2981⟩,⟨(R Z3976 u76 76),(R Z7803 u44 44),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4294,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5136,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2316,(R Z6083 u44 44),Z2316,Z2316⟩,⟨(R u63 Z3238 63),(R Z7102 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4552,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u91 Z1376 91),(R Z5374 u100 100),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u113 Z2537 113),(R Z6715 u4 4),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3510,(R (R Z7256 u82 82) u122 122),Z3510,Z3510⟩⟩,⟨⟨(R u91 (R u79 Z557 79) 91),(R Z4792 u106 106),(R u91 (R u79 Z557 79) 91),(R u91 (R u79 Z557 79) 91)⟩,⟨(R Z1627 u24 24),(R Z5549 u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2769,(R (R Z6813 u4 4) u44 44),Z2769,Z2769⟩,⟨Z3745,(R Z7695 u94 94),Z3745,Z3745⟩⟩,⟨⟨(R u15 Z761 15),(R Z5001 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1942,(R Z5751 u120 120),Z1942,Z1942⟩,⟨(R u127 Z3061 127),(R (R Z6906 u82 82) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z4026,Z7838,Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4344 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1211 88),(R Z5157 u102 102),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R Z2347 u111 111),(R Z6195 u82 82),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3271 63),Z7133,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),(R Z4624 u106 106),(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨Z1413,(R (R Z5400 u106 106) u120 120),Z1413,Z1413⟩,⟨(R u113 Z2573 113),(R Z6735 u4 4),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3589,(R Z7423 u94 94),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z656 79),Z4858,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5653 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2811 63),(R (R Z6831 u4 4) u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3828,(R (R Z7731 u94 94) u122 122),Z3828,Z3828⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5022 u76 76) u102 102) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2029 u111 111),(R (R Z5776 u100 100) u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3117,(R Z6971 u94 94),Z3117,Z3117⟩,(R (R Z4084 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4412 u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u91 Z1273 91),(R Z5190 u120 120),(R u91 Z1273 91),(R u91 Z1273 91)⟩,⟨(R u112 Z2377 112),Z6455,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3392,(R (R Z7166 u44 44) u122 122),Z3392,Z3392⟩⟩,⟨⟨(R u1 Z426 1),Z4686,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z5470 u100 100) u120 120),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u20 Z2654 20),(R (R (R Z6753 u4 4) u82 82) u94 94),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3639,(R Z7596 u122 122),Z3639,Z3639⟩⟩,⟨⟨Z695,(R (R Z4912 u76 76) u102 102),Z695,Z695⟩,⟨Z1791,(R (R Z5690 u106 106) u120 120),Z1791,Z1791⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6854 u4 4),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3866,(R Z7758 u122 122),Z3866,Z3866⟩⟩,⟨⟨(R (R u20 (R Z996 u4 4) 20) u24 24),(R Z5056 u76 76),(R (R u20 (R Z996 u4 4) 20) u24 24),(R (R u20 (R Z996 u4 4) 20) u24 24)⟩,⟨Z2141,(R (R Z5814 u102 102) u120 120),Z2141,Z2141⟩,⟨(R u127 Z3162 127),(R Z6996 u44 44),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4260,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1085,Z5104,Z1085,Z1085⟩,⟨Z2223,(R Z6019 u4 4),Z2223,Z2223⟩,⟨Z3217,Z7034,Z3217,Z3217⟩⟩,⟨⟨Z284,Z4512,Z284,Z284⟩,⟨Z1306,(R Z5354 u102 102),Z1306,Z1306⟩,⟨(R u113 Z2525 113),Z6615,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3464,(R (R Z7237 u82 82) u122 122),Z3464,Z3464⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4745 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1517,Z5531,Z1517,Z1517⟩,⟨(R u113 Z2733 113),(R (R Z6778 u4 4) u122 122),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3708,Z7674,Z3708,Z3708⟩⟩,⟨⟨(R u15 Z735 15),(R Z4965 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1918 u102 102),(R Z5724 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2989,(R (R Z6882 u4 4) u122 122),Z2989,Z2989⟩,⟨Z3988,(R Z7809 u44 44),Z3988,Z3988⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4306,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1154 u24 24),(R Z5141 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2327,(R Z6103 u82 82),Z2327,Z2327⟩,⟨(R u127 Z3248 127),Z7112,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4568 u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R u91 Z1390 91) u95 95),(R (R Z5379 u100 100) u120 120),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R u49 Z2542 49),(R Z6721 u4 4),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3521,(R (R Z7282 u82 82) u122 122),Z3521,Z3521⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R Z4816 u100 100),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R Z1631 u24 24),(R Z5558 u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2778,(R (R Z6818 u4 4) u94 94),Z2778,Z2778⟩,⟨Z3763,(R (R Z7711 u94 94) u122 122),Z3763,Z3763⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5005 u76 76) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1948 u40 40),(R (R Z5755 u100 100) u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z3092 u44 44),(R Z6913 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩,⟨(R Z4040 u120 120),(R Z7843 u44 44),(R Z4040 u120 120),(R Z4040 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4362,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R u88 (R Z1231 u84 84) 88) u120 120),(R Z5163 u102 102),(R (R u88 (R Z1231 u84 84) 88) u120 120),(R (R u88 (R Z1231 u84 84) 88) u120 120)⟩,⟨Z2355,(R Z6219 u82 82),Z2355,Z2355⟩,⟨(R u127 Z3294 127),Z7139,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4644,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u91 Z1427 91),(R Z5415 u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u49 Z2610 49),(R Z6739 u4 4),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3602,(R Z7442 u94 94),Z3602,Z3602⟩⟩,⟨⟨Z669,(R (R Z4869 u102 102) u106 106),Z669,Z669⟩,⟨Z1736,Z5661,Z1736,Z1736⟩,⟨(R u127 Z2846 127),(R (R Z6836 u4 4) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3832,Z7737,Z3832,Z3832⟩⟩,⟨⟨(R u20 Z923 20),(R (R Z5027 u76 76) u102 102),(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z2084,(R (R Z5787 u100 100) u120 120),Z2084,Z2084⟩,⟨(R Z3121 u122 122),(R Z6977 u44 44),(R Z3121 u122 122),(R Z3121 u122 122)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4419,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1289,(R Z5318 u102 102),Z1289,Z1289⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6503 u94 94),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3397,(R Z7171 u122 122),Z3397,Z3397⟩⟩,⟨⟨(R u65 Z441 65),Z4702,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1501,(R (R Z5474 u102 102) u106 106),Z1501,Z1501⟩,⟨(R u20 Z2665 20),(R (R Z6758 u4 4) u82 82),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3651,(R (R Z7626 u44 44) u122 122),Z3651,Z3651⟩⟩,⟨⟨Z708,(R Z4916 u76 76),Z708,Z708⟩,⟨(R Z1812 u100 100),(R Z5706 u120 120),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2921 49),(R Z6859 u4 4),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3875,(R (R Z7762 u44 44) u122 122),Z3875,Z3875⟩⟩,⟨⟨Z1046,Z5077,Z1046,Z1046⟩,⟨Z2145,(R (R Z5840 u106 106) u120 120),Z2145,Z2145⟩,⟨(R u127 Z3166 127),(R Z7000 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4155 u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1058,Z5082,Z1058,Z1058⟩,⟨Z2156,(R Z5872 u120 120),Z2156,Z2156⟩,⟨Z3194,Z7014,Z3194,Z3194⟩⟩,⟨⟨Z262,(R Z4478 u102 102),Z262,Z262⟩,⟨Z1295,Z5328,Z1295,Z1295⟩,⟨(R u112 Z2492 112),Z6547,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3432,(R Z7200 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u65 Z452 65),Z4732,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1506,(R (R Z5491 u106 106) u120 120),Z1506,Z1506⟩,⟨(R (R (R Z2696 u84 84) u100 100) u120 120),(R (R (R Z6763 u4 4) u82 82) u122 122),(R (R (R Z2696 u84 84) u100 100) u120 120),(R (R (R Z2696 u84 84) u100 100) u120 120)⟩,⟨Z3666,(R Z7641 u94 94),Z3666,Z3666⟩⟩,⟨⟨Z719,(R Z4941 u76 76),Z719,Z719⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5711 u100 100),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u113 Z2953 113),(R Z6871 u4 4),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3880,(R Z7767 u122 122),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4278 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1096,Z5113,Z1096,Z1096⟩,⟨(R Z2240 u111 111),Z6051,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R Z3228 u94 94) u122 122),(R (R Z7042 u82 82) u94 94),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨(R Z296 u102 102),Z4524,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5363 u100 100),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u113 Z2530 113),(R Z6675 u44 44),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3491,(R (R Z7245 u82 82) u94 94),Z3491,Z3491⟩⟩,⟨⟨Z512,Z4752,Z512,Z512⟩,⟨Z1525,Z5540,Z1525,Z1525⟩,⟨(R u113 Z2745 113),(R (R Z6788 u4 4) u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3722,Z7685,Z3722,Z3722⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4976 u76 76) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1929,(R Z5733 u106 106),Z1929,Z1929⟩,⟨(R u63 Z3024 63),Z6895,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z4008,(R Z7814 u122 122),Z4008,Z4008⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4322,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1162 88),(R Z5149 u100 100),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2338,(R Z6151 u44 44),Z2338,Z2338⟩,⟨(R u127 Z3257 127),(R Z7124 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4596 u102 102) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1406,(R Z5384 u102 102),Z1406,Z1406⟩,⟨(R u49 Z2547 49),(R Z6727 u4 4),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3533,(R Z7288 u82 82),Z3533,Z3533⟩⟩,⟨⟨(R u15 Z622 15),Z4824,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5570 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2801 u120 120),(R (R Z6824 u4 4) u44 44),(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3810,(R (R Z7724 u44 44) u94 94),Z3810,Z3810⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R (R (R Z5014 u76 76) u100 100) u106 106),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z2002 u40 40),(R (R Z5761 u100 100) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z3097 u44 44),Z6934,(R Z3097 u44 44),(R Z3097 u44 44)⟩,⟨(R Z4060 u76 76),Z7849,(R Z4060 u76 76),(R Z4060 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4386 u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1257 u27 27),(R Z5173 u106 106),(R Z1257 u27 27),(R Z1257 u27 27)⟩,⟨Z2366,Z6303,Z2366,Z2366⟩,⟨Z3318,Z7159,Z3318,Z3318⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4664 u106 106) u120 120),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1470,Z5429,Z1470,Z1470⟩,⟨(R u113 Z2632 113),(R Z6745 u4 4),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3617,(R Z7578 u94 94),Z3617,Z3617⟩⟩,⟨⟨Z688,(R (R Z4886 u106 106) u120 120),Z688,Z688⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5671 u100 100),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2855 u120 120),(R (R Z6843 u4 4) u44 44),(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3858,Z7745,Z3858,Z3858⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5036 u76 76) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2107,(R (R Z5797 u102 102) u106 106),Z2107,Z2107⟩,⟨(R u63 Z3128 63),(R (R Z6987 u44 44) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4104 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4168,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1074,Z5087,Z1074,Z1074⟩,⟨Z2204,(R Z5983 u4 4),Z2204,Z2204⟩,⟨Z3198,(R Z7027 u44 44),Z3198,Z3198⟩⟩,⟨⟨Z268,Z4490,Z268,Z268⟩,⟨Z1299,Z5332,Z1299,Z1299⟩,⟨(R u112 (R u104 Z2498 104) 112),Z6563,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3437,(R (R Z7222 u44 44) u82 82),Z3437,Z3437⟩⟩,⟨⟨Z472,(R Z4737 u76 76),Z472,Z472⟩,⟨Z1510,Z5508,Z1510,Z1510⟩,⟨Z2700,(R Z6769 u4 4),Z2700,Z2700⟩,⟨Z3682,Z7646,Z3682,Z3682⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4945 u76 76) u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1871,(R Z5716 u100 100),Z1871,Z1871⟩,⟨(R Z2961 u122 122),(R (R Z6875 u4 4) u44 44),(R Z2961 u122 122),(R Z2961 u122 122)⟩,⟨Z3885,Z7783,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4288 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1106 88),(R Z5129 u102 102),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2295,Z6067,Z2295,Z2295⟩,⟨(R u63 Z3234 63),(R Z7050 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z300,(R Z4542 u120 120),Z300,Z300⟩,⟨(R u91 Z1370 91),Z5371,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u113 Z2534 113),Z6695,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3498,(R Z7253 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z551 79),(R Z4761 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5544 u100 100) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2765,(R Z6806 u4 4),Z2765,Z2765⟩,⟨Z3739,(R (R Z7692 u44 44) u94 94),Z3739,Z3739⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R Z4992 u76 76) u100 100),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1933,(R Z5740 u120 120),Z1933,Z1933⟩,⟨(R u127 (R u91 Z3051 91) 127),(R Z6900 u122 122),(R u127 (R u91 Z3051 91) 127),(R u127 (R u91 Z3051 91) 127)⟩,⟨Z4020,(R Z7835 u44 44),Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4334 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1174,(R (R Z5154 u100 100) u120 120),Z1174,Z1174⟩,⟨(R Z2343 u111 111),(R Z6175 u82 82),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3266 63),Z7128,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z353,(R (R Z4612 u102 102) u120 120),Z353,Z353⟩,⟨Z1410,(R Z5390 u106 106),Z1410,Z1410⟩,⟨(R u49 Z2551 49),(R (R Z6731 u4 4) u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3553,(R (R Z7292 u82 82) u122 122),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z646 79),(R Z4852 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5584 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z6828 u4 4) u122 122),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,⟨Z3823,(R Z7728 u94 94),Z3823,Z3823⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5019 u76 76) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2009 104),(R (R (R Z5771 u100 100) u106 106) u120 120),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3114,Z6944,Z3114,Z3114⟩,(R Z4068 u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4400,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u91 Z1264 91),(R Z5180 u120 120),(R u91 Z1264 91),(R u91 Z1264 91)⟩,⟨(R Z2370 u48 48),Z6335,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3375,(R Z7163 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z408 1),Z4676,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1492,(R Z5457 u106 106),Z1492,Z1492⟩,⟨(R u113 Z2636 113),(R (R Z6749 u4 4) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3632,(R Z7585 u94 94),Z3632,Z3632⟩⟩,⟨⟨Z692,(R Z4909 u76 76),Z692,Z692⟩,⟨Z1772,(R (R Z5677 u102 102) u120 120),Z1772,Z1772⟩,⟨(R Z2881 u24 24),(R (R Z6847 u4 4) u122 122),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3862,Z7755,Z3862,Z3862⟩⟩,⟨⟨(R u20 Z985 20),(R (R Z5041 u76 76) u106 106),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R Z2131 u106 106),(R (R Z5804 u102 102) u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3152 127),(R (R Z6991 u94 94) u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4116 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4188,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1082,(R Z5095 u106 106),Z1082,Z1082⟩,⟨Z2217,(R Z6007 u4 4),Z2217,Z2217⟩,⟨Z3202,Z7031,Z3202,Z3202⟩⟩,⟨⟨Z273,(R Z4504 u120 120),Z273,Z273⟩,⟨Z1303,Z5339,Z1303,Z1303⟩,⟨(R u49 Z2514 49),Z6595,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3456,(R (R Z7233 u44 44) u82 82),Z3456,Z3456⟩⟩,⟨⟨Z491,(R (R Z4742 u76 76) u102 102),Z491,Z491⟩,⟨Z1514,(R Z5525 u106 106),Z1514,Z1514⟩,⟨(R u113 Z2727 113),(R Z6775 u4 4),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3697,Z7652,Z3697,Z3697⟩⟩,⟨⟨(R u15 Z730 15),(R Z4951 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1893,(R Z5720 u102 102),Z1893,Z1893⟩,⟨Z2984,(R Z6879 u4 4),Z2984,Z2984⟩,⟨Z3978,Z7804,Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4296,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1129,Z5137,Z1129,Z1129⟩,⟨Z2318,Z6087,Z2318,Z2318⟩,⟨(R u63 Z3241 63),(R Z7106 u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4556 u100 100) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u91 Z1381 91),(R (R Z5375 u100 100) u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u113 Z2538 113),(R Z6716 u4 4),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3512,(R Z7268 u82 82),Z3512,Z3512⟩⟩,⟨⟨(R Z586 u4 4),(R Z4796 u120 120),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R Z1628 u24 24),(R Z5550 u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2773,(R Z6814 u4 4),Z2773,Z2773⟩,⟨Z3746,(R (R Z7696 u94 94) u122 122),Z3746,Z3746⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5002 u76 76) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1943,Z5752,Z1943,Z1943⟩,⟨(R u127 (R u91 Z3062 91) 127),(R Z6907 u82 82),(R u127 (R u91 Z3062 91) 127),(R u127 (R u91 Z3062 91) 127)⟩,⟨Z4030,(R Z7839 u122 122),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4346,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1216 88),(R (R Z5158 u102 102) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2348,(R Z6199 u82 82),Z2348,Z2348⟩,⟨(R u63 Z3273 63),Z7134,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4628,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u20 Z1414 20),(R Z5402 u106 106),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R (R Z2593 u82 82) u122 122),(R Z6736 u4 4),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3591,Z7432,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4859 u100 100) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1712,(R Z5654 u102 102),Z1712,Z1712⟩,⟨(R u63 Z2814 63),(R (R Z6833 u4 4) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3829,(R (R Z7732 u94 94) u122 122),Z3829,Z3829⟩⟩,⟨⟨(R u20 Z875 20),(R (R Z5023 u76 76) u102 102),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u112 (R u104 Z2065 104) 112),(R (R Z5780 u100 100) u120 120),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R Z3118 u122 122),Z6972,(R Z3118 u122 122),(R Z3118 u122 122)⟩,(R (R Z4086 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4413,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u91 Z1274 91),(R Z5191 u120 120),(R u91 Z1274 91),(R u91 Z1274 91)⟩,⟨(R u112 Z2378 112),Z6463,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3393,Z7167,Z3393,Z3393⟩⟩,⟨⟨(R u65 Z434 65),Z4692,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5471 u100 100),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u20 Z2656 20),(R (R Z6754 u4 4) u82 82),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3641,(R Z7611 u122 122),Z3641,Z3641⟩⟩,⟨⟨Z702,(R Z4913 u76 76),Z702,Z702⟩,⟨Z1808,(R Z5692 u106 106),Z1808,Z1808⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6855 u4 4) u122 122),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3868,(R Z7759 u44 44),Z3868,Z3868⟩⟩,⟨⟨Z1023,Z5073,Z1023,Z1023⟩,⟨Z2142,(R (R Z5815 u102 102) u120 120),Z2142,Z2142⟩,⟨(R u127 Z3163 127),Z6997,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4266,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1086,(R Z5105 u100 100),Z1086,Z1086⟩,⟨Z2224,(R Z6023 u4 4),Z2224,Z2224⟩,⟨(R Z3224 u122 122),(R Z7035 u122 122),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z287,(R Z4514 u100 100),Z287,Z287⟩,⟨Z1307,(R Z5356 u106 106),Z1307,Z1307⟩,⟨(R u113 Z2526 113),Z6619,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3465,(R (R Z7238 u82 82) u94 94),Z3465,Z3465⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4746 u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1518,(R Z5532 u100 100),Z1518,Z1518⟩,⟨(R u113 Z2738 113),(R Z6781 u4 4),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3710,(R Z7677 u122 122),Z3710,Z3710⟩⟩,⟨⟨(R u15 Z739 15),(R Z4968 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1919 u102 102),(R Z5725 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2990,(R (R Z6883 u4 4) u122 122),Z2990,Z2990⟩,⟨Z3990,(R Z7810 u44 44),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4308,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1156 88),(R Z5145 u120 120),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2328,Z6131,Z2328,Z2328⟩,⟨(R u127 Z3249 127),Z7114,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4572 u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z5380 u100 100),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R u49 Z2543 49),(R Z6722 u4 4),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3525,(R (R Z7284 u44 44) u82 82),Z3525,Z3525⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R Z4817 u102 102),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u88 Z1649 88),Z5564,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2779,(R Z6819 u4 4),Z2779,Z2779⟩,⟨Z3765,(R Z7719 u94 94),Z3765,Z3765⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5009 u76 76) u120 120),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1977,(R (R Z5756 u100 100) u102 102),Z1977,Z1977⟩,⟨Z3093,(R Z6914 u82 82),Z3093,Z3093⟩,⟨Z4042,(R (R Z7845 u44 44) u122 122),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4366,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R Z5164 u102 102),(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨Z2356,(R Z6227 u82 82),Z2356,Z2356⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7141,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4648,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1433,(R Z5416 u120 120),Z1433,Z1433⟩,⟨(R u113 Z2621 113),(R Z6740 u4 4),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3613,(R (R Z7443 u94 94) u122 122),Z3613,Z3613⟩⟩,⟨⟨Z671,(R Z4871 u102 102),Z671,Z671⟩,⟨Z1737,Z5662,Z1737,Z1737⟩,⟨(R u127 Z2847 127),(R (R Z6837 u4 4) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3842,Z7739,Z3842,Z3842⟩⟩,⟨⟨(R Z943 u27 27),(R (R Z5028 u76 76) u102 102),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2089,(R Z5788 u100 100),Z2089,Z2089⟩,⟨Z3122,Z6978,Z3122,Z3122⟩,(R (R Z4094 u76 76) u106 106)⟩⟩,⟨⟨⟨Z244,Z4420,Z244,Z244⟩,⟨Z1290,Z5319,Z1290,Z1290⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6515 u44 44) u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3399,(R (R Z7177 u82 82) u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u65 Z446 65),Z4704,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1502,(R (R Z5478 u102 102) u120 120),Z1502,Z1502⟩,⟨(R u20 Z2666 20),(R (R (R Z6759 u4 4) u44 44) u82 82),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3652,(R Z7629 u122 122),Z3652,Z3652⟩⟩,⟨⟨Z710,(R (R Z4918 u76 76) u120 120),Z710,Z710⟩,⟨(R Z1813 u100 100),Z5707,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2927 49),(R Z6860 u4 4),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3876,Z7763,Z3876,Z3876⟩⟩,⟨⟨Z1048,(R Z5078 u100 100),Z1048,Z1048⟩,⟨Z2146,(R (R Z5844 u106 106) u120 120),Z2146,Z2146⟩,⟨Z3175,Z7001,Z3175,Z3175⟩,Z4148⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27400 ok27400)
