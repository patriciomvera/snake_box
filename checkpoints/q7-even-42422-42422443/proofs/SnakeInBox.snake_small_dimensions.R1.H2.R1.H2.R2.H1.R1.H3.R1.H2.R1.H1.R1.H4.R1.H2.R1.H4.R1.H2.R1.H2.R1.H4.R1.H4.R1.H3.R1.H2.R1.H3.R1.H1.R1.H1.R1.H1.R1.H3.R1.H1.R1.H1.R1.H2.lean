import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s31860 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457393) (lf 972878681561825336) (lf 57349)) (node (lf 100066766635142) (lf 102265050841116) (lf 100066766635142) (lf 100066766635142)) (node (lf 15839371466) (lf 9298059838636526469184) (lf 15839371466) (lf 15839371466)) (node (lf 112434676557187077582389332) (lf 8117540244724680163336) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 109960827576454) (lf 981884785264377910) (lf 109960827576454) (lf 109960827576454)) (node (lf 31339638579221) (lf 927841584031383592) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526426882133) (lf 138553095848026) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846315707) (lf 129749620686860) (lf 16846315707) (lf 16846315707))) (node (node (lf 83418980840614172431630340) (lf 119856431841296) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524816023607) (lf 864791188308672556) (lf 66524816023607) (lf 66524816023607)) (node (lf 876647) (lf 122606955495466) (lf 876647) (lf 876647)) (node (lf 17248952513) (lf 8707610890496253411364) (lf 17248952513) (lf 17248952513))) (node (node (lf 990879889489084564) (lf 1080966172666970136) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1564859) (lf 837768492375031860) (lf 1564859) (lf 1564859)) (node (lf 68727060930637) (lf 828737101985054728) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473719) (lf 111061815083046) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1204359) (lf 3187075) (lf 118754235842620) (lf 1204359)) (node (lf 32438747504683) (lf 113260167282716) (lf 32438747504683) (lf 32438747504683)) (node (lf 7583932489) (lf 963880277192114248) (lf 7583932489) (lf 7583932489)) (node (lf 1135043461982748852) (lf 747687700647411724) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 42333143965709) (lf 16912769148) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325524299797) (lf 981894675969933352) (lf 64325524299797) (lf 64325524299797)) (node (lf 16644776136) (lf 1004393985495842824) (lf 16644776136) (lf 16644776136)) (node (lf 114852565098911132447113276) (lf 91269397528596) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14429642899) (lf 98959536488472) (lf 14429642899) (lf 14429642899)) (node (lf 136902151184567) (lf 963875879145439276) (lf 136902151184567) (lf 136902151184567)) (node (lf 7852597349) (lf 14966784056) (lf 7852597349) (lf 7852597349)) (node (lf 3457291) (lf 7969822192339821985828) (lf 3457291) (lf 3457291))) (node (node (lf 1319055) (lf 13690830872) (lf 1319055) (lf 1319055)) (node (lf 15503909065) (lf 1135006070466052148) (lf 15503909065) (lf 15503909065)) (node (lf 139104127590605) (lf 8707529810309797806088) (lf 139104127590605) (lf 139104127590605)) (node (lf 3506497) (lf 828755796904312874) (lf 3506497) (lf 3506497)))) (node (node (node (lf 90169886703749) (lf 89620666974236) (lf 134154512400466) (lf 90169886703749)) (node (lf 59926403915789) (lf 109955994976296) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438020456222074355730) (lf 1117004865827668044) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528440295481) (lf 1062940778772611084) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 13892706443) (lf 79167790317584) (lf 13892706443) (lf 13892706443)) (node (lf 1098979476296319140) (lf 688168) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9224371956382669815962) (lf 1826828) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056863) (lf 8117396136133673811988) (lf 1056863) (lf 1056863))) (node (node (lf 84628054252200188107194376) (lf 109955994976280) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001260109979) (lf 1080977167783411756) (lf 138001260109979) (lf 138001260109979)) (node (lf 16577781927) (lf 13556768842) (lf 16577781927) (lf 16577781927)) (node (lf 3522845) (lf 11006705700) (lf 3522845) (lf 3522845))) (node (node (lf 4362346525) (lf 837755296490520604) (lf 4362346525) (lf 4362346525)) (node (lf 14497161352) (lf 9150485880549023481910) (lf 14497161352) (lf 14497161352)) (node (lf 16040943823) (lf 7969741112153366380552) (lf 16040943823) (lf 16040943823)) (node (lf 3195219) (lf 972870984980430890) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13745036271621) (lf 98960543219756) (lf 13745036271621) (lf 13745036271621)) (node (lf 32439284424723) (lf 376872) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327403610133) (lf 138552290541646) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303956054201) (lf 118753161871372) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12013707411) (lf 810727103401459728) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 112155286683692) (lf 135802102669463) (lf 135802102669463)) (node (lf 139103053766813) (lf 860288694903832612) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023615) (lf 9932963860) (lf 2023615) (lf 2023615))) (node (node (lf 1286173) (lf 98961684070424) (lf 1286173) (lf 1286173)) (node (lf 35738221977645) (lf 918844280247222318) (lf 35738221977645) (lf 35738221977645)) (node (lf 7315742763) (lf 15839518828) (lf 7315742763) (lf 7315742763)) (node (lf 3391789) (lf 8707628905994274553894) (lf 3391789) (lf 3391789))) (node (node (lf 29140078370853) (lf 85767544487964) (lf 29140078370853) (lf 29140078370853)) (node (lf 1053955576194228362) (lf 105565599039546) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 111830139851395719213236274) (lf 7969822176946659196936) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3162467) (lf 134152364916786) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 548869) (lf 3195253) (lf 9003002001051137835064) (lf 548869)) (node (lf 1035927981061849222) (lf 864776895999770652) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 9298077853035035983936) (lf 1695823) (lf 1695823)) (node (lf 139104933028083) (lf 990866691792273416) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1812045835) (lf 864793393975787578) (lf 1812045835) (lf 1812045835)) (node (lf 64325524299827) (lf 900822184887795752) (lf 64325524299827) (lf 64325524299827)) (node (lf 66526426882073) (lf 9298276037806919712880) (lf 66526426882073) (lf 66526426882073)) (node (lf 9298289549712696230074) (lf 6272631656766815633428) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 99516339626117) (lf 85764591550488) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953542185) (lf 12214255660) (lf 35737953542185) (lf 35737953542185)) (node (lf 1925349) (lf 1062972119015325738) (lf 1925349) (lf 1925349)) (node (lf 3227907) (lf 7969759141945038684196) (lf 3227907) (lf 3227907))) (node (node (lf 270363) (lf 105558753935384) (lf 270363) (lf 270363)) (node (lf 11806492703664705601592) (lf 105565196386356) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 110016824881924623630630988) (lf 990866690986311688) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3391803) (lf 129753513033766) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3416479) (lf 1098999263142838332) (lf 1335443)) (node (lf 128655344099490) (lf 117658213859356) (lf 128655344099490) (lf 128655344099490)) (node (lf 1513271052682756168) (lf 9150548940839411433544) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 16712130803) (lf 11006148620) (lf 16712130803) (lf 16712130803))) (node (node (lf 80999653353768227677749252) (lf 900799095143333904) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 93091568025198314593222676) (lf 1135017065582231592) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510733439179) (lf 9127583752) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180253) (lf 765693304540315668) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 963870385950048390) (lf 109955994943512) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136351858475188) (lf 109956800512044) (lf 136351858475188) (lf 136351858475188)) (node (lf 7852564517) (lf 1062972119954849848) (lf 7852564517) (lf 7852564517)) (node (lf 3260685) (lf 9002839860469435924516) (lf 3260685) (lf 3260685))) (node (node (lf 1269903) (lf 1080977167783411736) (lf 1269903) (lf 1269903)) (node (lf 14430101639) (lf 136351522422836) (lf 14430101639) (lf 14430101639)) (node (lf 1135039063399416012) (lf 6789140484234552836104) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3195211) (lf 972870983906459690) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9597689991) (lf 10940022812) (lf 134154915053656) (lf 9597689991)) (node (lf 11068532865973856010252) (lf 117653515894824) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 119861130453138) (lf 131955086458956) (lf 119861130453138) (lf 119861130453138)) (node (lf 66528305946681) (lf 972870983906312204) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1140973577) (lf 79170474672144) (lf 1140973577) (lf 1140973577)) (node (lf 1098979476296204436) (lf 1135024762163740712) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 51133398294557) (lf 1004392886789505044) (lf 51133398294557) (lf 51133398294557)) (node (lf 115457138689183988937637950) (lf 9932603412) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959644171) (lf 131948911886360) (lf 3959644171) (lf 3959644171)) (node (lf 1126004372998013082) (lf 14362001452) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66528037642281) (lf 14966997074) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522847) (lf 8707836070477622345764) (lf 3522847) (lf 3522847))) (node (node (lf 10805813393) (lf 927827290380107804) (lf 10805813393) (lf 10805813393)) (node (lf 99740291179273090748661770) (lf 12214501430) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856946281) (lf 9002758780282980319240) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342675) (lf 828760191998033970) (lf 3342675) (lf 3342675)))) (node (node (node (lf 40134926082057) (lf 117658683621420) (lf 40134926082057) (lf 40134926082057)) (node (lf 102816619602099) (lf 864790088797028392) (lf 102816619602099) (lf 102816619602099)) (node (lf 14564384979) (lf 14630469716) (lf 14564384979) (lf 14564384979)) (node (lf 1121531563521802424) (lf 134148203708428) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013756563) (lf 7527172381168909221904) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 819754091852234796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138553297944732) (lf 12819136548) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105473) (lf 972858890352525332) (lf 2105473) (lf 2105473))) (node (node (lf 33537050976269) (lf 864791188308672536) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311917) (lf 1117004865827602478) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040960235) (lf 111057654505546) (lf 16040960235) (lf 16040960235)) (node (lf 3457327) (lf 101166210285606) (lf 3457327) (lf 3457327))) (node (node (lf 88255274414891845003001860) (lf 7527082315773431414812) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6241755211) (lf 109963645616186) (lf 6241755211) (lf 6241755211)) (node (lf 16443662515) (lf 9127297032) (lf 16443662515) (lf 16443662515)) (node (lf 3211625) (lf 990893079265771576) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 548875) (lf 3252619) (lf 13556596796) (lf 548875)) (node (lf 31338833174537) (lf 7527172387765978988572) (lf 31338833174537) (lf 31338833174537)) (node (lf 16040714383) (lf 117660629778496) (lf 16040714383) (lf 16040714383)) (node (lf 139104933028021) (lf 765693303332175884) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 80396297311661228071944203) (lf 1135012670153392192) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 33538930286629) (lf 1135009369000722472) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526426767385) (lf 105015709261880) (lf 66526426767385) (lf 66526426767385)) (node (lf 70926889558125) (lf 90169885884436) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 98966046916740) (lf 864776894657298456) (lf 98966046916740) (lf 98966046916740)) (node (lf 66524279119913) (lf 900822184887795756) (lf 66524279119913) (lf 66524279119913)) (node (lf 1990887) (lf 11946156082) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 6789203550022498926628) (lf 3318163) (lf 3318163))) (node (node (lf 221207) (lf 918844280247222296) (lf 221207) (lf 221207)) (node (lf 12953526433) (lf 9298059832039456702516) (lf 12953526433) (lf 12953526433)) (node (lf 110016824868412175078228012) (lf 6124985639985762959368) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3522875) (lf 8707836071577133973542) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 118760812511306) (lf 1409359877)) (node (lf 33538124898341) (lf 138548935098396) (lf 33538124898341) (lf 33538124898341)) (node (lf 1513271052682723344) (lf 138551887888456) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 16577880279) (lf 1062939679260966924) (lf 16577880279) (lf 16577880279))) (node (node (lf 81000834017453136196747268) (lf 1116971880478343184) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 99517816152213) (lf 1080976068271767592) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510733373595) (lf 122605478772748) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664527069) (lf 8707628896098669903892) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 48929945329673) (lf 327704) (lf 48929945329673) (lf 48929945329673)) (node (lf 33539064487979) (lf 1135017065582231596) (lf 33539064487979) (lf 33539064487979)) (node (lf 134156258156708) (lf 122609103093820) (lf 134156258156708) (lf 134156258156708)) (node (lf 3195157) (lf 990882084149493796) (lf 3195157) (lf 3195157))) (node (node (lf 1564823) (lf 14630469656) (lf 1564823) (lf 1564823)) (node (lf 126458200129670) (lf 7379562420672666271798) (lf 126458200129670) (lf 126458200129670)) (node (lf 7584211051) (lf 8117306057544056471560) (lf 7584211051) (lf 7584211051)) (node (lf 3440975) (lf 1098971775351881770) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11208351879) (lf 100066497314856) (lf 15838576744) (lf 11208351879)) (node (lf 11142328850567594819598) (lf 136347495268392) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133264076883) (lf 9298276018015710412876) (lf 51133264076883) (lf 51133264076883)) (node (lf 113643749955258445145505848) (lf 101159096745996) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10805715081) (lf 810727101253910544) (lf 10805715081) (lf 10805715081)) (node (lf 93696104730989123407855654) (lf 16912449576) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718556749) (lf 12819005460) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105567) (lf 990873288056471572) (lf 2105567) (lf 2105567))) (node (node (lf 12550643867) (lf 102258474074136) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026781) (lf 16912449580) (lf 35738222026781) (lf 35738222026781)) (node (lf 108807456308923179341512744) (lf 14764728412) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3260709) (lf 1062939679261524004) (lf 3260709) (lf 3260709))) (node (node (lf 319523) (lf 1134992876326158364) (lf 319523) (lf 319523)) (node (lf 113813212455051) (lf 131953610063926) (lf 113813212455051) (lf 113813212455051)) (node (lf 13577380161132323242088) (lf 7969759126551875895304) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490135) (lf 972875381952970802) (lf 3490135) (lf 3490135)))) (node (node (node (lf 79791760605869320014209030) (lf 136350381572140) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 6863008549520194945170) (lf 98961684070440) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14564384919) (lf 16643981396) (lf 14564384919) (lf 14564384919)) (node (lf 8389615707) (lf 14764703756) (lf 8389615707) (lf 8389615707))) (node (node (lf 1220629) (lf 9298059812248247402512) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 918833285130780716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 105014367158308) (lf 778331) (lf 778331)) (node (lf 8658034801) (lf 6272640672762163413028) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663781805736280084) (lf 12214255640) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570810909) (lf 136347495596078) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040943819) (lf 1099000919121363032) (lf 16040943819) (lf 16040943819)) (node (lf 3227955) (lf 8707691956389057855526) (lf 3227955) (lf 3227955))) (node (node (lf 125355399856260) (lf 9297969746852769595420) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132458688525) (lf 12482936890) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846315699) (lf 1062924286098374664) (lf 16846315699) (lf 16846315699)) (node (lf 3195245) (lf 111063023042616) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 852028) (lf 1138821)) (node (lf 57728185999397) (lf 9150485866255372320796) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302231057) (lf 138551351017536) (lf 5302231057) (lf 5302231057)) (node (lf 9298276040563618513076) (lf 9932275724) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13624369291) (lf 1335380) (lf 13624369291) (lf 13624369291)) (node (lf 64325255864357) (lf 1116998268757737512) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564376776) (lf 120959097626716) (lf 14564376776) (lf 14564376776)) (node (lf 114852675792889672658419804) (lf 9002749779680795328532) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5838675991) (lf 1080949679992307736) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023577) (lf 1116994970222805036) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990819) (lf 122607895019576) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 801730900605157412) (lf 3211529) (lf 3211529))) (node (node (lf 516111) (lf 1080973869248479256) (lf 516111) (lf 516111)) (node (lf 680003) (lf 113261777895476) (lf 680003) (lf 680003)) (node (lf 139104127639757) (lf 81372987424776) (lf 139104127639757) (lf 139104127639757)) (node (lf 3375425) (lf 97867943788586) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483200005) (lf 3539327) (lf 118761349382226) (lf 2483200005)) (node (lf 59927477723179) (lf 98959536521256) (lf 59927477723179) (lf 59927477723179)) (node (lf 102158438020456222141603906) (lf 963882476215369804) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577650871) (lf 91263491948556) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301985295) (lf 7379400270195359711248) (lf 5301985295) (lf 5301985295)) (node (lf 134702591025317) (lf 13825065000) (lf 134702591025317) (lf 134702591025317)) (node (lf 9224371956933029675210) (lf 14965768204) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1139548161054703836) (lf 7969795161945964691476) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 84626873552489231146975240) (lf 98959536521240) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124558541550665754) (lf 1080976068271767596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047274535) (lf 129749620613180) (lf 7047274535) (lf 7047274535)) (node (lf 3375385) (lf 111061680865316) (lf 3375385) (lf 3375385))) (node (node (lf 8191210140627507527822) (lf 1117024657037197336) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5973286921) (lf 9298023804341949300790) (lf 5973286921) (lf 5973286921)) (node (lf 7449731119) (lf 6272640657369000624136) (lf 7449731119) (lf 7449731119)) (node (lf 3260753) (lf 120957688315946) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1368199) (lf 1335336) (lf 1062968266563846232) (lf 1368199)) (node (lf 1966224) (lf 105557411610664) (lf 1966224) (lf 1966224)) (node (lf 51132995624981) (lf 117661569302606) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775325369) (lf 101162049536012) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5570207763) (lf 79170474704912) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957911) (lf 100059182383148) (lf 101717107957911) (lf 101717107957911)) (node (lf 12839492372788973043788) (lf 990873288258060308) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 2056415) (lf 111060607123476) (lf 2056415) (lf 2056415))) (node (node (lf 12550627467) (lf 837768490630152216) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860085) (lf 98961684070446) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925227) (lf 852063) (lf 1925227) (lf 1925227)) (node (lf 3162411) (lf 765703200144965670) (lf 3162411) (lf 3162411))) (node (node (lf 1368227) (lf 85767544471580) (lf 1368227) (lf 1368227)) (node (lf 120410416439435) (lf 9298276005921082507318) (lf 120410416439435) (lf 120410416439435)) (node (lf 1990771) (lf 97865662087176) (lf 1990771) (lf 1990771)) (node (lf 3391835) (lf 118759201898546) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79174032212100) (lf 12080930868) (lf 79174032212100) (lf 79174032212100)) (node (lf 8929061901273685835922) (lf 837769590141796392) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16577650839) (lf 136353804124246) (lf 16577650839) (lf 16577650839)) (node (lf 16980599019) (lf 972888576092618764) (lf 16980599019) (lf 16980599019))) (node (node (lf 46732801187861) (lf 9150503874056812068880) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813337) (lf 12080021548) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827031) (lf 14966636582) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 91270471270436) (lf 17249050865) (lf 17249050865))) (node (node (lf 121506572230805) (lf 864793387331960856) (lf 121506572230805) (lf 121506572230805)) (node (lf 516155) (lf 7527091336166825705524) (lf 516155) (lf 516155)) (node (lf 15772246187) (lf 666607512983797768) (lf 15772246187) (lf 15772246187)) (node (lf 3424565) (lf 990883183661121574) (lf 3424565) (lf 3424565))) (node (node (lf 30239724216359) (lf 100066027552796) (lf 30239724216359) (lf 30239724216359)) (node (lf 7315496973) (lf 138550948364346) (lf 7315496973) (lf 7315496973)) (node (lf 68727597867093) (lf 120955406614536) (lf 68727597867093) (lf 68727597867093)) (node (lf 3342701) (lf 12348883000) (lf 3342701) (lf 3342701)))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 8707836081472738623544) (lf 90117)) (node (lf 126456052375714) (lf 9150422815860589019164) (lf 126456052375714) (lf 126456052375714)) (node (lf 129757137707210) (lf 112163071557696) (lf 129757137707210) (lf 129757137707210)) (node (lf 112434676557187077582389300) (lf 972852293282758664) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 109960827576452) (lf 12215148598) (lf 109960827576452) (lf 109960827576452)) (node (lf 64325255864371) (lf 12214255656) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106603545) (lf 136355548954736) (lf 48934106603545) (lf 48934106603545)) (node (lf 16846250203) (lf 134148204068876) (lf 16846250203) (lf 16846250203))) (node (node (lf 83418980840616371454885892) (lf 131951059927056) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 31339772715033) (lf 900819985864507436) (lf 31339772715033) (lf 31339772715033)) (node (lf 876611) (lf 12819185706) (lf 876611) (lf 876611)) (node (lf 1157563659344281792) (lf 9002758795676143108132) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 120957017759898) (lf 1116994970222805016) (lf 120957017759898) (lf 120957017759898)) (node (lf 1564855) (lf 7379562419573154644020) (lf 1564855) (lf 1564855)) (node (lf 68727060930605) (lf 74770817318920) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506487) (lf 115459861659686) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1335431) (lf 3219847) (lf 1062968266563715132) (lf 1335431)) (node (lf 58827831894059) (lf 10469670940) (lf 58827831894059) (lf 58827831894059)) (node (lf 5167980561) (lf 13422461000) (lf 5167980561) (lf 5167980561)) (node (lf 8121147479) (lf 765702099425329164) (lf 8121147479) (lf 8121147479))) (node (node (lf 42334217707533) (lf 1135039058432458864) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987297813) (lf 13422362664) (lf 64324987297813) (lf 64324987297813)) (node (lf 1794139) (lf 860288693024784392) (lf 1794139) (lf 1794139)) (node (lf 114852675792886373586534460) (lf 7969741118750436147220) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12282159239) (lf 100059182333976) (lf 12282159239) (lf 12282159239)) (node (lf 136902151184565) (lf 12885426220) (lf 136902151184565) (lf 136902151184565)) (node (lf 7047258149) (lf 972882535221231672) (lf 7047258149) (lf 7047258149)) (node (lf 3178765) (lf 8117396144929766834212) (lf 3178765) (lf 3178765))) (node (node (lf 1564833) (lf 1080976068271767576) (lf 1564833) (lf 1564833)) (node (lf 14430052487) (lf 117659824472116) (lf 14430052487) (lf 14430052487)) (node (lf 9298240007368016167116) (lf 6125057697579801018376) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3522881) (lf 8707691958588081111082) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 89620667007004) (lf 120960775323736) (lf 1105927)) (node (lf 59927477723149) (lf 112155286667304) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605361377491) (lf 1135019264605585484) (lf 133605361377491) (lf 133605361377491)) (node (lf 70926621122665) (lf 828755793682972684) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13892706439) (lf 837748699420753936) (lf 13892706439) (lf 13892706439)) (node (lf 1098979476296319124) (lf 136347495596072) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1810525) (lf 122610042732556) (lf 1810525) (lf 1810525)) (node (lf 1007711) (lf 828743702276407316) (lf 1007711) (lf 1007711))) (node (node (lf 3959660571) (lf 112155286667288) (lf 3959660571) (lf 3959660571)) (node (lf 855786745484361882) (lf 688172) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892519) (lf 14966931530) (lf 1892519) (lf 1892519)) (node (lf 3440927) (lf 129753378816036) (lf 3440927) (lf 3440927))) (node (node (lf 2214797329) (lf 864776894657396764) (lf 2214797329) (lf 2214797329)) (node (lf 1663051) (lf 112162400469046) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 8117315064743311228936) (lf 16040911055) (lf 16040911055)) (node (lf 3227987) (lf 8707836073776157229098) (lf 3227987) (lf 3227987)))) (node (node (node (lf 22541666230281) (lf 100066497314860) (lf 22541666230281) (lf 22541666230281)) (node (lf 63225878470707) (lf 136347495284776) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327672045589) (lf 9150666037728258162766) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153058410315284696) (lf 120952453562380) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14161191059) (lf 98965710602256) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 5637521452) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053652125) (lf 1004403882979688484) (lf 139103053652125) (lf 139103053652125)) (node (lf 1958111) (lf 129752305074196) (lf 1958111) (lf 1958111))) (node (node (lf 33537051025421) (lf 12080021528) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738221977629) (lf 13422362670) (lf 35738221977629) (lf 35738221977629)) (node (lf 7449960523) (lf 16376127604) (lf 7449960523) (lf 7449960523)) (node (lf 3457325) (lf 801731997163995174) (lf 3457325) (lf 3457325))) (node (node (lf 55528357437477) (lf 1116978477548290076) (lf 55528357437477) (lf 55528357437477)) (node (lf 1053962173263995018) (lf 9150449853951027707962) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16577896691) (lf 828737105206640648) (lf 16577896691) (lf 16577896691)) (node (lf 3309923) (lf 1098976173398753330) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 90119) (lf 3228021) (lf 1062950674377801784) (lf 90119)) (node (lf 31338833174565) (lf 105563585773596) (lf 31338833174565) (lf 31338833174565)) (node (lf 12322920488879339945998) (lf 113262583201856) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 136905641320629) (lf 1062924286098735112) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 2885787659) (lf 12483584058) (lf 2885787659) (lf 2885787659)) (node (lf 29140480991253) (lf 918836583665713192) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426865737) (lf 105013293342740) (lf 66526426865737) (lf 66526426865737)) (node (lf 2072701) (lf 6567779561946705330196) (lf 2072701) (lf 2072701))) (node (node (lf 810733704834072708) (lf 85764859985944) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953542169) (lf 1080963973643681836) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990885) (lf 1004403883919212594) (lf 1990885) (lf 1990885)) (node (lf 3260675) (lf 8117333094534983532580) (lf 3260675) (lf 3260675))) (node (node (lf 270359) (lf 12885426200) (lf 270359) (lf 270359)) (node (lf 96718788228421268288241696) (lf 9150449850652492824628) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 110016824881924623630630956) (lf 74773770108936) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3440955) (lf 134151559610406) (lf 3440955) (lf 3440955)))) (node (node (node (lf 729663413244969092) (lf 3441021) (lf 129749620686908) (lf 729663413244969092)) (node (lf 128654337392778) (lf 119857237147676) (lf 128654337392778) (lf 128654337392778)) (node (lf 1513252360850833424) (lf 119860189937736) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 16712130791) (lf 972867685371379724) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000833945388945089052676) (lf 918813493921251344) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101716973740197) (lf 927853678659469352) (lf 101716973740197) (lf 101716973740197)) (node (lf 138003542139091) (lf 14966390792) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719085) (lf 93468420816916) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 13745439023113) (lf 112155286634520) (lf 13745439023113) (lf 13745439023113)) (node (lf 136352328261814) (lf 13422362668) (lf 136352328261814) (lf 136352328261814)) (node (lf 16443613413) (lf 1564732) (lf 16443613413) (lf 16443613413)) (node (lf 3293453) (lf 11006345252) (lf 3293453) (lf 3293453))) (node (node (lf 1564827) (lf 688152) (lf 1564827) (lf 1564827)) (node (lf 126458200178888) (lf 138550545711156) (lf 126458200178888) (lf 126458200178888)) (node (lf 1135037413930598604) (lf 738665109706276872) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3244363) (lf 990885382684377130) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10134560903) (lf 1080953531236483100) (lf 14764802140) (lf 10134560903)) (node (lf 11142112669538808283150) (lf 119852807585832) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 133055269986450) (lf 136353133035596) (lf 133055269986450) (lf 133055269986450)) (node (lf 66527500640313) (lf 990885382684229644) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1140957193) (lf 9664004112) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 14630469672) (lf 1499191) (lf 1499191)) (node (lf 68725718605901) (lf 828743701672427540) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105595) (lf 909808493555843092) (lf 2105595) (lf 2105595))) (node (node (lf 6107389979) (lf 136347495268376) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 14630469676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 62129453998121) (lf 14497079384) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178789) (lf 9002983975657512042532) (lf 3178789) (lf 3178789))) (node (node (lf 12953329821) (lf 85767544438812) (lf 12953329821) (lf 12953329821)) (node (lf 99740291233316286277107722) (lf 1116992771199762486) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 70926084186217) (lf 6789167505832317108232) (lf 70926084186217) (lf 70926084186217)) (node (lf 3359063) (lf 101167015591986) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79791760533807327459983364) (lf 1335340) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617462112403) (lf 900818886352863272) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804250415315) (lf 1117012562409111636) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153058410315055288) (lf 13556596748) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14161240211) (lf 900799095949033488) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 837768490630152236) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135028616763637916) (lf 11006631972) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8658067577) (lf 8707836061681529323540) (lf 8658067577) (lf 8658067577))) (node (node (lf 51129237020685) (lf 900819985864507416) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311901) (lf 13825065006) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846266603) (lf 115455701016658) (lf 16846266603) (lf 16846266603)) (node (lf 3506479) (lf 7969822193439333613606) (lf 3506479) (lf 3506479))) (node (node (lf 88255274414894044026257412) (lf 810733700471226396) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7315497035) (lf 9298059835337991585850) (lf 7315497035) (lf 7315497035)) (node (lf 16577880275) (lf 972852292208787464) (lf 16577880275) (lf 16577880275)) (node (lf 3228009) (lf 101162049568824) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 286739) (lf 3375481) (lf 14093533244) (lf 286739)) (node (lf 57728185999399) (lf 900805693018800156) (lf 57728185999399) (lf 57728185999399)) (node (lf 1071978770998050958) (lf 119859653066816) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 136905641205941) (lf 801722100888010764) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11476787339) (lf 13423108168) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286613) (lf 900825483422728232) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691900403601495457864) (lf 12818571324) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 70926889558109) (lf 7969732111551181389844) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 98966516703364) (lf 900805692213133336) (lf 98966516703364) (lf 98966516703364)) (node (lf 66524279119897) (lf 918836583665713196) (lf 66524279119897) (lf 66524279119897)) (node (lf 1892515) (lf 14966734898) (lf 1892515) (lf 1892515)) (node (lf 3326211) (lf 801730897652367396) (lf 3326211) (lf 3326211))) (node (node (lf 221199) (lf 109956800512024) (lf 221199) (lf 221199)) (node (lf 17248559289) (lf 918833285667848244) (lf 17248559289) (lf 17248559289)) (node (lf 110016824881924623227781164) (lf 6272559592575707807752) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3178813) (lf 990883184466690086) (lf 3178813) (lf 3178813)))) (node (node (node (lf 2483101701) (lf 3408255) (lf 120959835799626) (lf 2483101701)) (node (lf 24741897609229) (lf 9150666010240467468316) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513271052548505616) (lf 9298276015816687157320) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 16577880247) (lf 1098968476816801804) (lf 16577880247) (lf 16577880247))) (node (node (lf 81000834017453136398098436) (lf 1134986279256260624) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 134702322573477) (lf 1117004865827602472) (lf 134702322573477) (lf 134702322573477)) (node (lf 138003542139035) (lf 122607492284428) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153060609606975724) (lf 6789203541226405904404) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 48932092846101) (lf 131948911853592) (lf 48932092846101) (lf 48932092846101)) (node (lf 33539064487963) (lf 927853678659469356) (lf 33539064487963) (lf 33539064487963)) (node (lf 1892455) (lf 122609640030268) (lf 1892455) (lf 1892455)) (node (lf 3227925) (lf 90166933291044) (lf 3227925) (lf 3227925))) (node (node (lf 1826967) (lf 16107044888) (lf 1826967) (lf 1826967)) (node (lf 126458200178822) (lf 7527136373262611120182) (lf 126458200178822) (lf 126458200178822)) (node (lf 7584211047) (lf 738665112659066888) (lf 7584211047) (lf 7584211047)) (node (lf 3178833) (lf 111062083518506) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1171591) (lf 102265520603176) (lf 16375513192) (lf 1171591)) (node (lf 16174817425) (lf 138546786959400) (lf 16174817425) (lf 16174817425)) (node (lf 64327403610195) (lf 963883575726997582) (lf 64327403610195) (lf 64327403610195)) (node (lf 113643749955257345633878072) (lf 12348489740) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 87970662170760) (lf 837748699420786704) (lf 87970662170760) (lf 87970662170760)) (node (lf 93696104730989123407855638) (lf 1117024657037197352) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995575837) (lf 9932890132) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105535) (lf 81370840268820) (lf 2105535) (lf 2105535))) (node (node (lf 14698127515) (lf 376856) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311931) (lf 1117024657037197356) (lf 68723839311931) (lf 68723839311931)) (node (lf 108807751456828358694338600) (lf 14967079004) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309861) (lf 1098968476817358884) (lf 3309861) (lf 3309861))) (node (node (lf 352291) (lf 810733698323677212) (lf 352291) (lf 352291)) (node (lf 129207314784459) (lf 136351656640566) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194349) (lf 765686710423339016) (lf 16175194349) (lf 16175194349)) (node (lf 3227993) (lf 1062947375842558002) (lf 3227993) (lf 3227993)))) (node (node (node (lf 79791760605869320014209028) (lf 138549404860460) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8929061901273753084066) (lf 12080021544) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804250415255) (lf 16912449620) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389615675) (lf 851980) (lf 8389615675) (lf 8389615675))) (node (node (lf 29139004497941) (lf 7600977371862391160848) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515577) (lf 927840484519739436) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 1062972118612672548) (lf 778327) (lf 778327)) (node (lf 8658034753) (lf 6567788577942053109796) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663781805736280076) (lf 1080963973643681816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570745373) (lf 16643981358) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040943787) (lf 1062970465587028060) (lf 16040943787) (lf 16040943787)) (node (lf 3309875) (lf 9002839861568947552294) (lf 3309875) (lf 3309875))) (node (node (lf 1026919682161262724) (lf 6863008536317934354460) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 59928551710733) (lf 117660227125306) (lf 59928551710733) (lf 59928551710733)) (node (lf 16309182643) (lf 111059801817096) (lf 16309182643) (lf 16309182643)) (node (lf 3244397) (lf 115461069619256) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 15838576700) (lf 1204357)) (node (lf 57727112224777) (lf 9298059818845317169180) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583948873) (lf 112163608428616) (lf 7583948873) (lf 7583948873)) (node (lf 1135043461982863540) (lf 972858889278226444) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 13624500363) (lf 14362632278) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864341) (lf 1135012667535654952) (lf 64325255864341) (lf 64325255864341)) (node (lf 16644776150) (lf 122604673400840) (lf 16644776150) (lf 16644776150)) (node (lf 114852675792889672658419772) (lf 6272640663966070390804) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838659603) (lf 1116978477548142616) (lf 5838659603) (lf 5838659603)) (node (lf 66524279021593) (lf 900825483422728236) (lf 66524279021593) (lf 66524279021593)) (node (lf 1089999768121016482) (lf 12348547128) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3293449) (lf 9002812838871671652388) (lf 3293449) (lf 3293449))) (node (node (lf 86441664369572614215221262) (lf 1117002666804314136) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14430101705) (lf 963869282075836468) (lf 14430101705) (lf 14430101705)) (node (lf 139104396091621) (lf 7969660047360073564168) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408193) (lf 828755793951522858) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 10939924496) (lf 120960372670546) (lf 10000343173)) (node (lf 59926403964941) (lf 100059182366760) (lf 59926403964941) (lf 59926403964941)) (node (lf 102157552558725185994768402) (lf 981896874993287244) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9150697582724241866934) (lf 11140382732) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731956875) (lf 702640712344371216) (lf 9731956875) (lf 9731956875)) (node (lf 134702591025301) (lf 1080977167783411752) (lf 134702591025301) (lf 134702591025301)) (node (lf 8191345281055680184474) (lf 516108) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609204256988) (lf 801722104512135188) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 84628054252200188107210772) (lf 100059182366744) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 94905178124558541550600218) (lf 1117004865827602476) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1958119) (lf 129757338239036) (lf 1958119) (lf 1958119)) (node (lf 3424537) (lf 115459727441956) (lf 3424537) (lf 3424537))) (node (node (lf 1318945) (lf 1135043453861691416) (lf 1318945) (lf 1318945)) (node (lf 7047028745) (lf 7527172402059630149686) (lf 7047028745) (lf 7047028745)) (node (lf 16175194347) (lf 6789149491433807593480) (lf 16175194347) (lf 16175194347)) (node (lf 3293521) (lf 11409358890) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1122313) (lf 131952334995496) (lf 1098997064119681112) (lf 1122313)) (node (lf 16107700368) (lf 109955994992680) (lf 16107700368) (lf 16107700368)) (node (lf 64327135158293) (lf 119860592590926) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303956283609) (lf 1062950674377408524) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5570453523) (lf 9664036880) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669491) (lf 102258474074156) (lf 135802102669491) (lf 135802102669491)) (node (lf 12839352759550854397980) (lf 81370840555540) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2056383) (lf 115458653700116) (lf 2056383) (lf 2056383))) (node (node (lf 14698111115) (lf 864790088797028376) (lf 14698111115) (lf 14698111115)) (node (lf 33539064438813) (lf 900819985864507438) (lf 33539064438813) (lf 33539064438813)) (node (lf 7449976939) (lf 1826920) (lf 7449976939) (lf 7449976939)) (node (lf 3244331) (lf 93469628776486) (lf 3244331) (lf 3244331))) (node (node (lf 1400995) (lf 10469343260) (lf 1400995) (lf 1400995)) (node (lf 129206509461643) (lf 7379562422871689527354) (lf 129206509461643) (lf 129206509461643)) (node (lf 7852679251) (lf 9002812823478508863496) (lf 7852679251) (lf 7852679251)) (node (lf 3244381) (lf 120958225186866) (lf 3244381) (lf 3244381)))) (node (node (node (lf 900799099506311300) (lf 1135006073083625524) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1482805) (lf 864791188308672552) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 138552827412566) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599003) (lf 990910671452045324) (lf 16980599003) (lf 16980599003))) (node (node (lf 83417800140907063963435012) (lf 113259361976336) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279136309) (lf 1080962874132037676) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827023) (lf 91266445205542) (lf 1827023) (lf 1827023)) (node (lf 17249050817) (lf 7969741127546529169444) (lf 17249050817) (lf 17249050817))) (node (node (lf 121506840682645) (lf 900822184887795736) (lf 121506840682645) (lf 121506840682645)) (node (lf 516151) (lf 819754093865517108) (lf 516151) (lf 516151)) (node (lf 1941613) (lf 738665108095467528) (lf 1941613) (lf 1941613)) (node (lf 3359031) (lf 91266444918822) (lf 3359031) (lf 3359031))) (node (node (lf 30239724199943) (lf 9150404801462079504412) (lf 30239724199943) (lf 30239724199943)) (node (lf 59929625468941) (lf 9298276008120105762874) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727597867061) (lf 9127657480) (lf 68727597867061) (lf 68727597867061)) (node (lf 3285391) (lf 129754720993336) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155653) (lf 3539315) (lf 9002983986652628320312) (lf 155653)) (node (lf 126455045701766) (lf 9297996768450533867548) (lf 126455045701766) (lf 126455045701766)) (node (lf 129757137707210) (lf 8855355995265201438784) (lf 129757137707210) (lf 129757137707210)) (node (lf 112434528969722038816768052) (lf 8707836055084459556872) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1138699) (lf 1080963977066709046) (lf 1138699) (lf 1138699)) (node (lf 33538661834789) (lf 1116992771199516712) (lf 33538661834789) (lf 33538661834789)) (node (lf 66526426882121) (lf 138554572243056) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846250171) (lf 1099008059235991564) (lf 16846250171) (lf 16846250171))) (node (node (lf 83418980840616371656237060) (lf 136349106503696) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524279136297) (lf 918834384642424876) (lf 66524279136297) (lf 66524279136297)) (node (lf 106994141370981130044981282) (lf 11409285162) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 765702100633337892) (lf 3162371) (lf 3162371))) (node (node (lf 120956816408724) (lf 900825483422728216) (lf 120956816408724) (lf 120956816408724)) (node (lf 1581121) (lf 7527136372163099492404) (lf 1581121) (lf 1581121)) (node (lf 62129722466349) (lf 9126903816) (lf 62129722466349) (lf 62129722466349)) (node (lf 3522871) (lf 118758396592166) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204363) (lf 3375485) (lf 1098997064119550012) (lf 1204363)) (node (lf 90068884532266470469812234) (lf 1080949679992766492) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7583932433) (lf 1117002666804412488) (lf 7583932433) (lf 7583932433)) (node (lf 8121147447) (lf 828752495148040204) (lf 8121147447) (lf 8121147447))) (node (node (lf 24740957888517) (lf 702640708586242064) (lf 24740957888517) (lf 24740957888517)) (node (lf 93091568025198314593337380) (lf 1080973869248479272) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51133398278219) (lf 122604673794056) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245805) (lf 747678908983590932) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14429642887) (lf 102258474024984) (lf 14429642887) (lf 14429642887)) (node (lf 105565532897460) (lf 1116998268757737516) (lf 105565532897460) (lf 105565532897460)) (node (lf 7852630117) (lf 1004421476508172344) (lf 7852630117) (lf 7852630117)) (node (lf 3195149) (lf 828752498369429540) (lf 3195149) (lf 3195149))) (node (node (lf 1826977) (lf 1117004865827602456) (lf 1826977) (lf 1826977)) (node (lf 15503794311) (lf 119858847760436) (lf 15503794311) (lf 15503794311)) (node (lf 1135039063399416036) (lf 6272631650169745866760) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3547567) (lf 9002839863767970807850) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 819744752848519196) (lf 14496366680) (lf 2617319431)) (node (lf 11068532865973856059428) (lf 113254932512808) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 133605092909203) (lf 117661435084876) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528306077785) (lf 93462515236876) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 927820697673220230) (lf 900799095143464976) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9002839869819446395028) (lf 138546787287080) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51133398294605) (lf 6980100108) (lf 51133398294605) (lf 51133398294605)) (node (lf 974943) (lf 8707691946493453205524) (lf 974943) (lf 974943))) (node (node (lf 6107144219) (lf 5637505048) (lf 6107144219) (lf 6107144219)) (node (lf 1126004372998078634) (lf 136347495596076) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66527500754985) (lf 14094426194) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473695) (lf 134151425392676) (lf 3473695) (lf 3473695))) (node (node (lf 4362346521) (lf 900805692213231644) (lf 4362346521) (lf 4362346521)) (node (lf 99740291233317385855918146) (lf 9150503894947532996662) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1080995317913796814) (lf 747672311913824264) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3277139) (lf 1062942977796407338) (lf 3277139) (lf 3277139)))) (node (node (node (lf 40133852274697) (lf 102265520603180) (lf 40133852274697) (lf 40133852274697)) (node (lf 92487031301390908245950482) (lf 819754091852234792) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038939215151126) (lf 981902372551442516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410315284664) (lf 6979813388) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013723795) (lf 7379535378184181071888) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418967) (lf 376876) (lf 135801968418967) (lf 135801968418967)) (node (lf 138553297944780) (lf 105014366797860) (lf 138553297944780) (lf 138553297944780)) (node (lf 1958079) (lf 134150351650836) (lf 1958079) (lf 1958079))) (node (node (lf 51131384569883) (lf 1080962874132037656) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311925) (lf 1080973869248479278) (lf 68723839311925) (lf 68723839311925)) (node (lf 8255266891) (lf 16375513183) (lf 8255266891) (lf 8255266891)) (node (lf 3359023) (lf 97867675353126) (lf 3359023) (lf 3359023))) (node (node (lf 88253503491431971867082756) (lf 6862999529118679597084) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1053962173398212746) (lf 9298023806540972556346) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16846332147) (lf 8707691939896383438856) (lf 16846332147) (lf 16846332147)) (node (lf 3342691) (lf 12348522552) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 155655) (lf 3277173) (lf 1098979471933636664) (lf 155655)) (node (lf 22542605918217) (lf 9150449837458353291292) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714443) (lf 12885590080) (lf 16040714443) (lf 16040714443)) (node (lf 139104664576181) (lf 1098953083654569992) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5033271307) (lf 1080966176089964602) (lf 5033271307) (lf 5033271307)) (node (lf 64324987412517) (lf 927843783054671912) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972287513) (lf 105014769737770) (lf 48933972287513) (lf 48933972287513)) (node (lf 68727732084829) (lf 6789140490831622602772) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 85771907383428) (lf 810733698323546136) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524816023605) (lf 1116992771199516716) (lf 66524816023605) (lf 66524816023605)) (node (lf 1876131) (lf 122607492366386) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 765702103586127908) (lf 3285391) (lf 3285391))) (node (node (lf 270351) (lf 1116998268757737496) (lf 270351) (lf 270351)) (node (lf 11806492703664705601568) (lf 109963242962996) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 110016382146554406048989228) (lf 1062924286097981448) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3473723) (lf 909818391173873702) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1089541) (lf 3539325) (lf 134148204068924) (lf 1089541)) (node (lf 1053944578863022218) (lf 131951865233436) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12396716463577138528272) (lf 131954818023496) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16712130775) (lf 990882084149297164) (lf 16712130775) (lf 16712130775))) (node (node (lf 81000834017446539126980612) (lf 79170474541072) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716973740181) (lf 112155823800360) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510733439131) (lf 1004421473286946824) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719069) (lf 7969759133148945661972) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 31338296188949) (lf 113254932480024) (lf 31338296188949) (lf 31338296188949)) (node (lf 136352328261812) (lf 1080973869248479276) (lf 136352328261812) (lf 136352328261812)) (node (lf 15906676901) (lf 778300) (lf 15906676901) (lf 15906676901)) (node (lf 3326221) (lf 945846087204700196) (lf 3326221) (lf 3326221))) (node (node (lf 1826971) (lf 131948912214040) (lf 1826971) (lf 1826971)) (node (lf 117661570236550) (lf 837769591886659638) (lf 117661570236550) (lf 117661570236550)) (node (lf 1135039063399366860) (lf 90169080578056) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3260747) (lf 93465468174378) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11208302727) (lf 1134996726765027356) (lf 129757136912476) (lf 11208302727)) (node (lf 11142328850567594852390) (lf 360488) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 133055538421906) (lf 138552156323916) (lf 133055538421906) (lf 133055538421906)) (node (lf 113643749955258445950943288) (lf 93465468026892) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 2214731785) (lf 1116971880478474256) (lf 2214731785) (lf 2214731785)) (node (lf 31339772796967) (lf 16107044904) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398229021) (lf 1004403881905946644) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105591) (lf 945837291111677972) (lf 2105591) (lf 2105591))) (node (node (lf 10537361555) (lf 138546786959384) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026805) (lf 16107044908) (lf 35738222026805) (lf 35738222026805)) (node (lf 66527500509225) (lf 14496292952) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195173) (lf 990882084955062308) (lf 3195173) (lf 3195173))) (node (node (lf 12953329809) (lf 10469310492) (lf 12953329809) (lf 12953329809)) (node (lf 120410416455883) (lf 117659958689846) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584194665) (lf 765686707470549000) (lf 7584194665) (lf 7584194665)) (node (lf 3408215) (lf 9002839868166017318962) (lf 3408215) (lf 3408215)))) (node (node (node (lf 79791760605864921497911300) (lf 548908) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 133602945179827) (lf 918833285130780712) (lf 133602945179827) (lf 133602945179827)) (node (lf 119311441748119) (lf 1135026961187029076) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153058410180837560) (lf 14093533196) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 14161436819) (lf 109960827043856) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 864790088797028396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553297830044) (lf 14966620196) (lf 138553297830044) (lf 138553297830044)) (node (lf 8658067569) (lf 9002983966861419020308) (lf 8658067569) (lf 8658067569))) (node (node (lf 51131384569877) (lf 918834384642424856) (lf 51131384569877) (lf 51131384569877)) (node (lf 33538661785629) (lf 119852807913518) (lf 33538661785629) (lf 33538661785629)) (node (lf 15906726091) (lf 1062972121699680338) (lf 15906726091) (lf 15906726091)) (node (lf 3522863) (lf 8117396146029278461990) (lf 3522863) (lf 3522863))) (node (node (lf 98967120789636) (lf 98966515908636) (lf 98967120789636) (lf 98967120789636)) (node (lf 5167996941) (lf 9298077849736501100602) (lf 5167996941) (lf 5167996941)) (node (lf 16577880243) (lf 990866690986704904) (lf 16577880243) (lf 16577880243)) (node (lf 3309929) (lf 1062950674377441336) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 14496235580) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 109961632350236) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302231113) (lf 131954281152576) (lf 5302231113) (lf 5302231113)) (node (lf 139104664461493) (lf 828743699054886924) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13624270987) (lf 13691543628) (lf 13624270987) (lf 13624270987)) (node (lf 64325524332597) (lf 918839882200645672) (lf 64325524332597) (lf 64325524332597)) (node (lf 136903762043081) (lf 1826879) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727329366077) (lf 738671709728833556) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1237015) (lf 918820090991050776) (lf 1237015) (lf 1237015)) (node (lf 35737953443865) (lf 102260219002924) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990891) (lf 97863514972210) (lf 1990891) (lf 1990891)) (node (lf 3457287) (lf 97867541135396) (lf 3457287) (lf 3457287))) (node (node (lf 778267) (lf 963880277192015896) (lf 778267) (lf 778267)) (node (lf 1153027620231119008) (lf 112162266251316) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 139104396091627) (lf 6789068426640514777096) (lf 139104396091627) (lf 139104396091627)) (node (lf 3277117) (lf 1062940778773151782) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1409392645) (lf 3441023) (lf 13556842570) (lf 1409392645)) (node (lf 59926403964965) (lf 9298275991627431346204) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728595) (lf 113263388508236) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 765703198936973324) (lf 16577781975) (lf 16577781975))) (node (node (lf 1171471) (lf 702640709391581200) (lf 1171471) (lf 1171471)) (node (lf 134702322573461) (lf 1135019264605519912) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003407855819) (lf 105015708942348) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606975708) (lf 801722101559345172) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 48930482233353) (lf 136347495235608) (lf 48930482233353) (lf 48930482233353)) (node (lf 67624059232307) (lf 112155823800364) (lf 67624059232307) (lf 67624059232307)) (node (lf 7449944167) (lf 122610042732604) (lf 7449944167) (lf 7449944167)) (node (lf 3277077) (lf 1062939679261163556) (lf 3277077) (lf 3277077))) (node (node (lf 1564815) (lf 16643981336) (lf 1564815) (lf 1564815)) (node (lf 1646665) (lf 105565330604086) (lf 1646665) (lf 1646665)) (node (lf 7584211023) (lf 8707601867903835865096) (lf 7584211023) (lf 7584211023)) (node (lf 3211601) (lf 115460130095146) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11208417415) (lf 105564055535656) (lf 134156257230956) (lf 11208417415)) (node (lf 1573008) (lf 98959536537640) (lf 1573008) (lf 1573008)) (node (lf 48933972369429) (lf 13825114190) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905775554777) (lf 972878680487821324) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1204243) (lf 900799095143497744) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 1135043453861691432) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718556701) (lf 14966489108) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056439) (lf 1062930883168141332) (lf 2056439) (lf 2056439))) (node (node (lf 12550627475) (lf 131948911902744) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504365) (lf 1135039055815114796) (lf 33539064504365) (lf 33539064504365)) (node (lf 108807751488355205487591464) (lf 852031) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3326245) (lf 9003074047650059616292) (lf 3326245) (lf 3326245))) (node (node (lf 417827) (lf 819740897712635932) (lf 417827) (lf 417827)) (node (lf 120410282221707) (lf 138550679928886) (lf 120410282221707) (lf 120410282221707)) (node (lf 17248952557) (lf 8707628889501600137224) (lf 17248952557) (lf 17248952557)) (node (lf 3277145) (lf 1098976173398392882) (lf 3277145) (lf 3277145)))) (node (node (node (lf 110510650499207) (lf 1335342) (lf 110510650499207) (lf 110510650499207)) (node (lf 8929043885775664726162) (lf 1080962874132037672) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16577650899) (lf 119861129461846) (lf 16577650899) (lf 16577650899)) (node (lf 8255135803) (lf 15838576652) (lf 8255135803) (lf 8255135803))) (node (node (lf 46731190542357) (lf 918813494458548240) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953558581) (lf 98961684070444) (lf 35737953558581) (lf 35737953558581)) (node (lf 778319) (lf 1099000915631702052) (lf 778319) (lf 778319)) (node (lf 8657969217) (lf 6789149506826970382372) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663780156267462668) (lf 1116992771199516696) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 95509714816837451367415836) (lf 1117024657037197358) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16846250187) (lf 129749620686943) (lf 16846250187) (lf 16846250187)) (node (lf 3326259) (lf 11140562982) (lf 3326259) (lf 3326259))) (node (node (lf 1026919682161262724) (lf 7084369465202851627036) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7315628109) (lf 119859250413626) (lf 7315628109) (lf 7315628109)) (node (lf 9224480056519836713138) (lf 115457848393736) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3260781) (lf 118759604551736) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 16375513148) (lf 1335429)) (node (lf 57728185999369) (lf 918820091528314908) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302198289) (lf 9150503904843137646664) (lf 5302198289) (lf 5302198289)) (node (lf 1117027414004498612) (lf 81370839941132) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 909820593553129611) (lf 14631067738) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 33538661720085) (lf 918844280247222312) (lf 33538661720085) (lf 33538661720085)) (node (lf 136354006221000) (lf 860277697908342792) (lf 136354006221000) (lf 136354006221000)) (node (lf 114852675792889672658288700) (lf 6789149498030877360148) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838921751) (lf 1134992876326060056) (lf 5838921751) (lf 5838921751)) (node (lf 106115288719541) (lf 918839882200645676) (lf 106115288719541) (lf 106115288719541)) (node (lf 1876069) (lf 12819300408) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 828752495416639524) (lf 3326217) (lf 3326217))) (node (node (lf 1319067) (lf 1135017065582231576) (lf 1319067) (lf 1319067)) (node (lf 15503843529) (lf 12080283700) (lf 15503843529) (lf 15503843529)) (node (lf 132507057823949) (lf 8117233999950018412552) (lf 132507057823949) (lf 132507057823949)) (node (lf 3440961) (lf 101166478721066) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074084997) (lf 10939105304) (lf 14093713490) (lf 11074084997)) (node (lf 33538124849165) (lf 102258474057768) (lf 33538124849165) (lf 33538124849165)) (node (lf 102158438002440724053245970) (lf 13690896460) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2039929) (lf 972868784883023884) (lf 2039929) (lf 2039929))) (node (node (lf 9731956871) (lf 85771570872336) (lf 9731956871) (lf 9731956871)) (node (lf 134702322458773) (lf 1117005965339246632) (lf 134702322458773) (lf 134702322458773)) (node (lf 9224371956933029675162) (lf 1564684) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 828743699323617300) (lf 1056891) (lf 1056891))) (node (node (lf 84628054252196339615170568) (lf 102258474057752) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 102816351084699) (lf 1135019264605519916) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040911015) (lf 134155384815676) (lf 16040911015) (lf 16040911015)) (node (lf 3490073) (lf 118758262374436) (lf 3490073) (lf 3490073))) (node (node (lf 2214830105) (lf 85764860084252) (lf 2214830105) (lf 2214830105)) (node (lf 57730333745161) (lf 109963377180726) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175194343) (lf 747672308961034248) (lf 16175194343) (lf 16175194343)) (node (lf 3342673) (lf 129753781469226) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13745036271623) (lf 138549404860456) (lf 9003074076237361938520) (lf 13745036271623)) (node (lf 1466419) (lf 112155286683688) (lf 1466419) (lf 1466419)) (node (lf 64327672078421) (lf 131955220676686) (lf 64327672078421) (lf 64327672078421)) (node (lf 141303956283577) (lf 1098979471933243404) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10134659219) (lf 1116971880478507024) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 105557411610668) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053766861) (lf 1062930883168428052) (lf 139103053766861) (lf 139103053766861)) (node (lf 2023663) (lf 118757188632596) (lf 2023663) (lf 2023663))) (node (node (lf 14698373275) (lf 900818886352863256) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860077) (lf 1116992771199516718) (lf 68723570860077) (lf 68723570860077)) (node (lf 8255283307) (lf 15839256684) (lf 8255283307) (lf 8255283307)) (node (lf 3260715) (lf 7969759143044550311974) (lf 3260715) (lf 3260715))) (node (node (lf 1466531) (lf 1080949679992438812) (lf 1466531) (lf 1466531)) (node (lf 1053962173398221003) (lf 7527136375461634375738) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 7852679219) (lf 828737102253850632) (lf 7852679219) (lf 7852679219)) (node (lf 3318163) (lf 11946229810) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900799099506311300) (lf 837769597188259894) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 33538930286643) (lf 900819985864507432) (lf 33538930286643) (lf 33538930286643)) (node (lf 1777753) (lf 131956025983066) (lf 1777753) (lf 1777753)) (node (lf 16980598971) (lf 118754235842572) (lf 16980598971) (lf 16980598971))) (node (node (lf 83418980732527781374738436) (lf 9664364560) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737953558569) (lf 1135006070465789996) (lf 35737953558569) (lf 35737953558569)) (node (lf 843877) (lf 860288695306485802) (lf 843877) (lf 843877)) (node (lf 17249018097) (lf 8117315080136474017828) (lf 17249018097) (lf 17249018097))) (node (node (lf 87971467575444) (lf 102260219002904) (lf 87971467575444) (lf 87971467575444)) (node (lf 516143) (lf 100067638165556) (lf 516143) (lf 516143)) (node (lf 62129722712109) (lf 747672307484426248) (lf 62129722712109) (lf 62129722712109)) (node (lf 3408183) (lf 1062940778772791334) (lf 3408183) (lf 3408183))) (node (node (lf 56628540203047) (lf 7084387479601361141788) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306960629963) (lf 109964048269376) (lf 130306960629963) (lf 130306960629963)) (node (lf 66528305913909) (lf 129751499767816) (lf 66528305913909) (lf 66528305913909)) (node (lf 3375473) (lf 134152767569976) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 286725) (lf 3178869) (lf 990893080071340088) (lf 286725)) (node (lf 1035927981061849222) (lf 7379562406379015110684) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15839494349) (lf 9150503900445091135552) (lf 15839494349) (lf 15839494349)) (node (lf 112434676543674628493180980) (lf 9002983960264349253640) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1006739467) (lf 1135007172595253302) (lf 1006739467) (lf 1006739467)) (node (lf 33538661834773) (lf 864793387331960872) (lf 33538661834773) (lf 33538661834773)) (node (lf 48934106505241) (lf 138555109113976) (lf 48934106505241) (lf 48934106505241)) (node (lf 16846119099) (lf 6125057704176870785044) (lf 16846119099) (lf 16846119099))) (node (node (lf 99516339626131) (lf 138548129792016) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524279136281) (lf 100061195714604) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892581) (lf 14966669354) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 93469494558756) (lf 3219847) (lf 3219847))) (node (node (lf 120957017759892) (lf 918839882200645656) (lf 120957017759892) (lf 120957017759892)) (node (lf 11806208975238779568160) (lf 864790090139303988) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 68726792233005) (lf 972852292208394248) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359035) (lf 11140923430) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335435) (lf 3391869) (lf 1062970465587003452) (lf 1335435)) (node (lf 102266058326154) (lf 1134992876326518812) (lf 102266058326154) (lf 102266058326154)) (node (lf 7583899665) (lf 117661166649416) (lf 7583899665) (lf 7583899665)) (node (lf 7986667575) (lf 90163980304396) (lf 7986667575) (lf 7986667575))) (node (node (lf 42334217805837) (lf 79167790186512) (lf 42334217805837) (lf 42334217805837)) (node (lf 93091568025198314593337364) (lf 1117002666804314152) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825608357357961242) (lf 12818907144) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245789) (lf 6789167512429386874900) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429905047) (lf 105557411561496) (lf 14429905047) (lf 14429905047)) (node (lf 1116998273120780468) (lf 918844280247222316) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7315693605) (lf 105015709335608) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 8707691955289546227748) (lf 3244301) (lf 3244301))) (node (node (lf 1269911) (lf 13825064984) (lf 1269911) (lf 1269911)) (node (lf 15503909071) (lf 131953475846196) (lf 15503909071) (lf 15503909071)) (node (lf 1080994218402152652) (lf 6567779555349635563528) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3162443) (lf 11408998442) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9666265043505212620807) (lf 864780749122306076) (lf 129756868477016) (lf 9666265043505212620807)) (node (lf 11068532865973856059404) (lf 5637505064) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 133055538446547) (lf 119860458373196) (lf 133055538446547) (lf 133055538446547)) (node (lf 66528306077753) (lf 11408850956) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1187857) (lf 918813493921382416) (lf 1187857) (lf 1187857)) (node (lf 1098977826827436180) (lf 14362001448) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 68725718605909) (lf 134155384815628) (lf 68725718605909) (lf 68725718605909)) (node (lf 909407) (lf 9002839851673342902292) (lf 909407) (lf 909407))) (node (node (lf 3959644179) (lf 360472) (lf 3959644179) (lf 3959644179)) (node (lf 1126004372998078618) (lf 138546787287084) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66528037642313) (lf 14093639762) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490079) (lf 972867686445547556) (lf 3490079) (lf 3490079))) (node (node (lf 4362346513) (lf 918820090991149084) (lf 4362346513) (lf 4362346513)) (node (lf 99739700883462732043010058) (lf 113261912113206) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974385) (lf 8707610875103090622472) (lf 1974385) (lf 1974385)) (node (lf 3293523) (lf 1098971775352242218) (lf 3293523) (lf 3293523)))) (node (node (node (lf 40134926016521) (lf 105564055535660) (lf 40134926016521) (lf 40134926016521)) (node (lf 92487031319405306755432466) (lf 837768490630152232) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12618104422856315822102) (lf 14362001492) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 9445854497302812229816) (lf 129749620326412) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14161207443) (lf 105562780467216) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 131948911902764) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510666272924) (lf 122606552842276) (lf 121510666272924) (lf 121510666272924)) (node (lf 9445859000902036996286) (lf 8117540251321749930004) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 33537319477261) (lf 1116991671687872536) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738221912093) (lf 13690830894) (lf 35738221912093) (lf 35738221912093)) (node (lf 7181262891) (lf 16376389748) (lf 7181262891) (lf 7181262891)) (node (lf 3408175) (lf 828753594928267302) (lf 3408175) (lf 3408175))) (node (node (lf 88255274378863047984037892) (lf 7084360458003596869660) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1679437) (lf 8043681238323460374586) (lf 1679437) (lf 1679437)) (node (lf 16443662547) (lf 9002839845076273135624) (lf 16443662547) (lf 16443662547)) (node (lf 3178857) (lf 972878680487854136) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 155659) (lf 3309941) (lf 9003074058645175894072) (lf 155659)) (node (lf 57727112241189) (lf 9298023790048298139676) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893197967) (lf 1135012667535818816) (lf 13893197967) (lf 13893197967)) (node (lf 139104933028069) (lf 738671705165299724) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5033517067) (lf 1135009371618508858) (lf 5033517067) (lf 5033517067)) (node (lf 64324987412501) (lf 12482723880) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526426865689) (lf 105015306608690) (lf 66526426865689) (lf 66526426865689)) (node (lf 68727732084797) (lf 738671706776043540) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 98966516703378) (lf 837755296490422296) (lf 98966516703378) (lf 98966516703378)) (node (lf 31339638497305) (lf 1135007169977434156) (lf 31339638497305) (lf 31339638497305)) (node (lf 1925351) (lf 12819251250) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 8707628904894762926116) (lf 3293443) (lf 3293443))) (node (node (lf 778273) (lf 1135012667535654936) (lf 778273) (lf 778273)) (node (lf 11806492703664705568800) (lf 8855337974269622157364) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 110016824881924623630434348) (lf 6051198663690790535176) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3506491) (lf 972868785957175334) (lf 3506491) (lf 3506491)))) (node (node (node (lf 872488965) (lf 3359103) (lf 1099008059235991612) (lf 872488965)) (node (lf 1053944578863022218) (lf 136349911810076) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1513271052682756112) (lf 136352864600136) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 16712130743) (lf 90166933094412) (lf 16712130743) (lf 16712130743))) (node (node (lf 81000834017453136398098442) (lf 9663873040) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 134702591025331) (lf 13690830888) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003542139083) (lf 81370235961356) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224653533) (lf 765693307493105684) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 31337759285257) (lf 5637472280) (lf 31337759285257) (lf 31337759285257)) (node (lf 1531963) (lf 1117002666804314156) (lf 1531963) (lf 1531963)) (node (lf 16443547813) (lf 1826876) (lf 16443547813) (lf 16443547813)) (node (lf 3178773) (lf 972867685371576356) (lf 3178773) (lf 3178773))) (node (node (lf 1237135) (lf 14362001432) (lf 1237135) (lf 1237135)) (node (lf 126457663258758) (lf 9150422830154240180278) (lf 126457663258758) (lf 126457663258758)) (node (lf 1957999) (lf 7969732104954111623176) (lf 1957999) (lf 1957999)) (node (lf 3293515) (lf 1062942977796046890) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1122439) (lf 10939105320) (lf 134155183489116) (lf 1122439)) (node (lf 11142328850567594852366) (lf 131948911886376) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089990970954113170) (lf 9150666036628746534988) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 113643749955258445950812216) (lf 11945787404) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 9731956873) (lf 1134986279256391696) (lf 9731956873) (lf 9731956873)) (node (lf 65424633258023) (lf 16643981352) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605853) (lf 122605479100436) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 972858889278554132) (lf 2105583) (lf 2105583))) (node (node (lf 10537361547) (lf 98959536537624) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026797) (lf 16643981356) (lf 35738222026797) (lf 35738222026797)) (node (lf 108807751488355205487820872) (lf 14967046232) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3227941) (lf 9003001990056021557284) (lf 3227941) (lf 3227941))) (node (node (lf 303139) (lf 1116978477548240924) (lf 303139) (lf 303139)) (node (lf 129206509478091) (lf 119858981978166) (lf 129206509478091) (lf 129206509478091)) (node (lf 8657969261) (lf 93467615510536) (lf 8657969261) (lf 8657969261)) (node (lf 3424599) (lf 11945869362) (lf 3424599) (lf 3424599)))) (node (node (node (lf 79791760605869319544422404) (lf 131952334995500) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 133603213615283) (lf 927840484519739432) (lf 133603213615283) (lf 133603213615283)) (node (lf 16577667287) (lf 16107044948) (lf 16577667287) (lf 16577667287)) (node (lf 2056315) (lf 14496235532) (lf 2056315) (lf 2056315))) (node (node (lf 7748434236364146507923) (lf 9150485859658302554128) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 900818886352863276) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 1004421475165995044) (lf 1826911) (lf 1826911)) (node (lf 8658067521) (lf 9003001981259928535060) (lf 8658067521) (lf 8658067521))) (node (node (lf 51131384569869) (lf 100061195714584) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810925) (lf 688174) (lf 68723570810925) (lf 68723570810925)) (node (lf 15906726059) (lf 1062972122102333528) (lf 15906726059) (lf 15906726059)) (node (lf 3162419) (lf 828753597881057318) (lf 3162419) (lf 3162419))) (node (node (lf 125356406513826) (lf 8855247889082935050268) (lf 125356406513826) (lf 125356406513826)) (node (lf 59929625469003) (lf 113262180548666) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846315731) (lf 74773770502152) (lf 16846315731) (lf 16846315731)) (node (lf 3178861) (lf 1098979471933276216) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 14764703804) (lf 1106053)) (node (lf 31338833158153) (lf 8855337961075482624028) (lf 31338833158153) (lf 31338833158153)) (node (lf 7583948877) (lf 136352327729216) (lf 7583948877) (lf 7583948877)) (node (lf 1135043461982863588) (lf 81367887151116) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11476885643) (lf 13825761358) (lf 11476885643) (lf 11476885643)) (node (lf 31339638464533) (lf 12885426216) (lf 31339638464533) (lf 31339638464533)) (node (lf 136354006221000) (lf 1564767) (lf 136354006221000) (lf 136354006221000)) (node (lf 68727329235005) (lf 8707601874500905631764) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3691192343) (lf 10469212184) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023593) (lf 12482723884) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925283) (lf 105015708975160) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 7969795170742057713700) (lf 3178761) (lf 3178761))) (node (node (lf 778263) (lf 13422362648) (lf 778263) (lf 778263)) (node (lf 614467) (lf 9298077846437966217268) (lf 614467) (lf 614467)) (node (lf 132507057873101) (lf 666607515668217864) (lf 132507057873101) (lf 132507057873101)) (node (lf 3350935) (lf 1098969576328986662) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3506559) (lf 129755928952906) (lf 2483134469)) (node (lf 33538124898317) (lf 3087368232) (lf 33538124898317) (lf 33538124898317)) (node (lf 50033618231379) (lf 9298086866831360507980) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781943) (lf 828753594659684364) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154255887) (lf 6641530507245635469328) (lf 3154255887) (lf 3154255887)) (node (lf 101716973625493) (lf 981897974504865832) (lf 101716973625493) (lf 101716973625493)) (node (lf 138003407790235) (lf 12818284556) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606910172) (lf 97866467393556) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 48932092846089) (lf 138546786926616) (lf 48932092846089) (lf 48932092846089)) (node (lf 94905178124558541550665770) (lf 13690830892) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7986815079) (lf 120952655151164) (lf 7986815079) (lf 7986815079)) (node (lf 3293461) (lf 1098968476816998436) (lf 3293461) (lf 3293461))) (node (node (lf 1826959) (lf 16912449560) (lf 1826959) (lf 1826959)) (node (lf 7047159881) (lf 9150449851752004452406) (lf 7047159881) (lf 7047159881)) (node (lf 7584210991) (lf 9002749773083725561864) (lf 7584210991) (lf 7584210991)) (node (lf 3244369) (lf 118758665027626) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1237127) (lf 119857706909736) (lf 990910672257384536) (lf 1237127)) (node (lf 1966272) (lf 102258474074152) (lf 1966272) (lf 1966272)) (node (lf 64327672045651) (lf 1117005965339295822) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775554745) (lf 990893079265738764) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3422724115) (lf 918813493921415184) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957927) (lf 98959536537644) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718491165) (lf 972858889748545556) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056431) (lf 1098959680723976212) (lf 2056431) (lf 2056431))) (node (node (lf 14698111123) (lf 819754091852234776) (lf 14698111123) (lf 14698111123)) (node (lf 33539064504349) (lf 1135043453861691436) (lf 33539064504349) (lf 33539064504349)) (node (lf 108807751488355205353373736) (lf 1564776) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3162407) (lf 6789167522324991524902) (lf 3162407) (lf 3162407))) (node (node (lf 1351843) (lf 900805692213264412) (lf 1351843) (lf 1351843)) (node (lf 129207314800843) (lf 9150666024534118629430) (lf 129207314800843) (lf 129207314800843)) (node (lf 140753663541484) (lf 6789203534629336137736) (lf 140753663541484) (lf 140753663541484)) (node (lf 3293529) (lf 111062620389426) (lf 3293529) (lf 3293529)))) (node (node (node (lf 110510650499205) (lf 837768497676632116) (lf 110510650499205) (lf 110510650499205)) (node (lf 8929061900174174208146) (lf 1135006070465789992) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14430134423) (lf 131955757547606) (lf 14430134423) (lf 14430134423)) (node (lf 16980599027) (lf 16375513100) (lf 16980599027) (lf 16980599027))) (node (node (lf 46732801155093) (lf 112159850332176) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772813353) (lf 981883680853491756) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827035) (lf 12819152934) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 747687702123823140) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127663781805736230924) (lf 1135007169977434136) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 532543) (lf 7084369478396991160372) (lf 532543) (lf 532543)) (node (lf 16846250155) (lf 1099008066416705644) (lf 16846250155) (lf 16846250155)) (node (lf 3375413) (lf 972868784883204134) (lf 3375413) (lf 3375413))) (node (node (lf 1368103) (lf 819740899725983772) (lf 1368103) (lf 1368103)) (node (lf 6241755149) (lf 136351925076026) (lf 6241755149) (lf 6241755149)) (node (lf 2007157) (lf 118756383326216) (lf 2007157) (lf 2007157)) (node (lf 3309933) (lf 120958627840056) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1138823) (lf 3539321) (lf 990910671452045372) (lf 1138823)) (node (lf 1400875) (lf 112160655638556) (lf 1400875) (lf 1400875)) (node (lf 7583948817) (lf 113263120072776) (lf 7583948817) (lf 7583948817)) (node (lf 1135041812513980596) (lf 1062930883167813644) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 24740957921293) (lf 16107462768) (lf 24740957921293) (lf 24740957921293)) (node (lf 64325524299813) (lf 109956800512040) (lf 64325524299813) (lf 64325524299813)) (node (lf 136354006221000) (lf 1004392885984198664) (lf 136354006221000) (lf 136354006221000)) (node (lf 114852675792889672121417788) (lf 747678906030800916) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282159251) (lf 2953117720) (lf 12282159251) (lf 12282159251)) (node (lf 136901614297269) (lf 105558753935404) (lf 136901614297269) (lf 136901614297269)) (node (lf 7315726437) (lf 12348809272) (lf 7315726437) (lf 7315726437)) (node (lf 3391755) (lf 101166076067876) (lf 3391755) (lf 3391755))) (node (node (lf 1319063) (lf 112155823800344) (lf 1319063) (lf 1319063)) (node (lf 13893181575) (lf 1080962874132299828) (lf 13893181575) (lf 13893181575)) (node (lf 139104396091597) (lf 666607518621007880) (lf 139104396091597) (lf 139104396091597)) (node (lf 3473729) (lf 7969822195638356869162) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074183301) (lf 1335320) (lf 129756465823826) (lf 11074183301)) (node (lf 59927477723173) (lf 105557411594280) (lf 59927477723173) (lf 59927477723173)) (node (lf 102158438020455122562727954) (lf 1080976068271833164) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528440393833) (lf 91266444738572) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13892722831) (lf 9150287701274697891856) (lf 13892722831) (lf 13892722831)) (node (lf 828761849185206420) (lf 1135020364117164072) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9224371956933029609626) (lf 778252) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056887) (lf 101165002326036) (lf 1056887) (lf 1056887))) (node (node (lf 84628054252200188107210760) (lf 105557411594264) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001260109995) (lf 13825065004) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023655) (lf 13557555274) (lf 2023655) (lf 2023655)) (node (lf 3490077) (lf 120957285662756) (lf 3490077) (lf 3490077))) (node (node (lf 2214830097) (lf 810733698323644444) (lf 2214830097) (lf 2214830097)) (node (lf 14564270217) (lf 8855337975369133785142) (lf 14564270217) (lf 14564270217)) (node (lf 16175194319) (lf 7453232278088559411208) (lf 16175194319) (lf 16175194319)) (node (lf 3162451) (lf 134151828045866) (lf 3162451) (lf 3162451)))) (node (node (node (lf 22541129293831) (lf 98966985670700) (lf 1099008059235991656) (lf 22541129293831)) (node (lf 32439284441139) (lf 113254932529192) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133264076821) (lf 136353267253326) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905641107641) (lf 491532) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10403094675) (lf 7527082309176361648144) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 109955994992684) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733389981) (lf 1004400584444756004) (lf 121510733389981) (lf 121510733389981)) (node (lf 2023647) (lf 120956211920916) (lf 2023647) (lf 2023647))) (node (node (lf 8043618171440365453450) (lf 918833285130780696) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 102260219002926) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315742795) (lf 15838576735) (lf 7315742795) (lf 7315742795)) (node (lf 3309867) (lf 765703203097755686) (lf 3309867) (lf 3309867))) (node (node (lf 1351717) (lf 1116978477548273692) (lf 1351717) (lf 1351717)) (node (lf 981897982156300426) (lf 864793388674187322) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7718199347) (lf 101164197019656) (lf 7718199347) (lf 7718199347)) (node (lf 3514795) (lf 129754318340146) (lf 3514795) (lf 3514795)))) (node (node (node (lf 109960357789828) (lf 864791194952532022) (lf 109960357789828) (lf 109960357789828)) (node (lf 31339638579237) (lf 918834384642424872) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106603593) (lf 136354072559706) (lf 48934106603593) (lf 48934106603593)) (node (lf 16846315739) (lf 1062968266563715084) (lf 16846315739) (lf 16846315739))) (node (node (lf 83418980840616371656237074) (lf 117657408552976) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 35737953558553) (lf 837769590141796396) (lf 35737953558553) (lf 35737953558553)) (node (lf 876645) (lf 105014769451050) (lf 876645) (lf 876645)) (node (lf 17249018049) (lf 747687705076613156) (lf 17249018049) (lf 17249018049))) (node (node (lf 990879889489084564) (lf 12482723864) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1581247) (lf 9150404814656219037748) (lf 1581247) (lf 1581247)) (node (lf 62129722662957) (lf 765686706262343688) (lf 62129722662957) (lf 62129722662957)) (node (lf 3424567) (lf 1098969576328626214) (lf 3424567) (lf 3424567))) (node (node (lf 88859811120682653817520134) (lf 7379535384781250838556) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14765629642) (lf 9150485886046581620800) (lf 14765629642) (lf 14765629642)) (node (lf 68727329169461) (lf 134149546344456) (lf 68727329169461) (lf 68727329169461)) (node (lf 3408241) (lf 8117540271112959230008) (lf 3408241) (lf 3408241)))))))
set_option maxRecDepth 524288 in
private def p31860 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd2a1a2c38106890d0e1c0834284130764104427183ba09c213ac1dd04e908060ec820088f713e423d42e987060ba2176c38305d909e60ee827884e70774139427783ba09da117c1db045d0e561bf8394a0f316fc83c44c189ee130225ec4f7097912ee27b84ba897f13dc25f422d83b608b286ec52f21b9422e27c908aa17b077485e509587064252872c0d704ca4394081473b90321cea102c5430409454625681b8a29f1e0c3e8c7df0fa11dfe40c877e840705440be41f38402080c00b850703e544fe89f8f8aa29b024c115514b8e6e203a8a4c051218d451e2ca859b0a35451602c8543076519de0ee867d0cee09e2889d11308a6118476d5113a072116c76e4bb19762444c49482ff14f9444e18a9112a28719ec27086b4976326145d88303152545067c284611d4144fe7c1845b1d4144f622d903a8e83116c81e467582b602ec0dc44a78f4a1d020a5c14b0cea10dc253513b8cfa0d1289ccf3b1d22116479f513789022b1a751cea31eee05a471e5135891e12044d74ded8b7a16ec28d48179032205a6cecd9d1bda249c18089229bdb0c641838a7a9b3b0c6c182831712d136266f68d8902da05bc6bc4d899b3a05a46c44ded9b2e360c0b58deca26700ec03c51319dca412422a9040a25717cc8984bb7976e44aa58ccb19141a280c1a789dea26303b4225512f954e266c03188eea25b26344c1834f1295446e37c90c1223a146a58cd11b164a0d4458c434787020d1a5dbcbb7062a0bfc5424bb795320c0c5db512b92ea24d417e898ca253038c2265127a23a081a892c03b021a448e0108078a24313e424d4207809a081a88fc4f709f2111a88ec5410a7a1b9a132c1d504c9446e1ad836717c54466071844aa22f19f41a350c18df2430288ac6fb0729444e4b582fd1309444629681f0a21f1fb438dc7dd0e35443601d807ea2170bbc091807e816f02dc128434987020d22884c3810cfa0d22883c151030508b62bc809b04594416045856101522dfe5bf910383a6022c112510191d2284404f8b26a1ff124461350fd8912121c61750fb923622c404f894aa0eb41d409b81311c2941d672a812f1c350fbe7388e7507de39aa753c3f707da40ca5c5c56103a6022c874822516ff1d643914b779b963a9c0988f9e92cf41d44b38b8b16ee0c645bf4b8b85fe0c1c5c54967a0ea259c4ab830112b543e636a86cb0cd5420e1cb8567210643d287bc3f1209943d60e9808f04491cde3ee8736a1e7143c2888688a1e314242858688a1df150c83d50ed904e20a43ff50eb8dde0e2a86ec1d7057a4372874c08b2159439e29286950b2143963b7872ea1c7433437b86e6a14304c423081008f5f159c0478529006e1ebc85087dd0ea51ebe1cb872b0f5e0f2420f80ac8edf20843b750e1a1c2160c2c28c4ca1c32cdc2c08b50a1bf075c15b90dd807e07ca86dc0bf01a5436686c85290a4e415286ccf430a4a3d1286bc51b0c12168a169c37b05a508160ec80590409435616b907aa1a7054c0a783dea1a313e42d6802b029a06e23b2c8310ec9433e0d181b501a5433633c90cb8cee146a864c5710b89431e0ec8204a0f7076483d50c58cf6138435b50c38cea052c19c468587021a14860c5bb0dcd42fe27b83810d0e1b9a85ec5f301da09d20c3c5e30a3618ac30e4185830a06740c350a58a0a42942c850bb862a0c0c5d950b98a4607a285bc06d216b1d3438cc8230e3142ce1f585908cdb19f437346698cda1b3433450b18fe61d3a857c52d080d42b601783f9019602b2855c2391fcd42a62b0823b2125429e28290a58fde20843f050a3839e00dc12081eaa143073c14f823103d5427e2b0823b0b191fce40887f2a13b171c12c509b8a1a142411550998d2a181a84bc5cd0aa1425631c812705d9424e2e6858ca12317c43438276a11f116c06c8102a11b14a415181eaa11718e4093847a8e6b1fec39a45938e7a1f7c40e458f8ade146a089c37b022e189416a86510ef620c4409410f8cf612f2041c1130036043a040c083002e020227fc59309fe163a844c0dd0215421e2bc809b07c11f16342834481bb037c06e81b88eaf11e431d46bb8aa61f143ab46b98d721b2c35d507180ae00aa3f4c1dd056a41c2209c4fb08251e9e41087a68f8b20843f3475990421d62386c70d0f891c1e38387e883db075c15b81eca10b1eac40887c2a1070f24388875ea103075c0f647118e221eba0f8c1d703e11dc641087568eb71dc4408875a83eb075c0fa45ad8242049401545a98b5a14242d4507f8246047c015507d8cf6054c25e507b80b2081a83cc4f7079a104a0ccc199032619cc19d869f20ef1e1c4188824871b0ddc1c64621855a038413a461b8c42142c30d5075a0ea41dc18982fb12d141de83a8bb705f2263283ac30d05ea0c2c4ba5073a0e60d841a68b16a0e72f841aa8b2297bf0d545ef507181c217a413a506f833e069c0c1506b829e054c1f150698da61b440bc817b037140260d081a903053c6e804829f1e45079e0e781e69e273c6c8348f131e6e09fc7ea4f1ba0d60a5413e82911e3541b636986cb02a20d1a789c28305323c4a834d06920d741ac144829f1e2141ae79482851f9941a678e8fc9051a3fba833c41b18694196211841511f5418e2108417183d41868309063005e00cc7075063a0c2363c01b8d78a0c300c401a80391af5) (ReplayFast.packedGroup 6 0x1d3a917c6b10c3548b62349118a457177c06d843ca453038c088522787020e0c13982710a16489600d81f4864f487c19352238bba18128a7d14f08cd48861c1837f0649487e36983830dc20dfc1928664a43b00f490dc52f03e948661c19217809a08028fdc48923f548561b28376a4270de43398746a4231dec3cc51838be2460a907c6730d3d4836382872f0201482e0d384c0a2af104c1eb9156a413025420052078392060a838c1b923ce41c2902c15d0d0e12f2901c0bb017a00aa900c1430ce60ce28ffc63705e147f6313811d05a945d61b9822122e947ee08c862308c947e62a39044a3ef09742fb82c682e70d7c0b951f5a0fe00ac13582ec9d8b37940988ec4a3e7133c2648c72a0bf0c1c08b862505a9403e807900b0c92417a807c6450c96403a8f8c489091e319a87fc549022543f687e89b5132e12144d750fda1fa43fc63c51ef82da05bc70d51ed8b061a8a8f5c14d02f947a61f7880d2065479e07580e70371479606e91e380760432482c9050832317a8f0c6ef0ce2132c8b651df870205440dc51dd82a20d228d2c22b0b8246928edc2b122f9476613d91bf1e25475e19d838d0f121e6a8eac56f0455474e4828c5f083a30ba8e8c151222d46e62f4861ca2bb46e40ae915d0691473e2958618a39b01140ff51cb835e0bc28e4c6710d3d471e39e87828f1f1e3c0b851c5945e135c62551c3807601ea8e0c11f05d146fe0708270a37b0b4c8ddc7850d9106661108198a3730f540ad84bea36b0f348da4eef8bfe03e477751b782ae06e28dac6cb0d9e12fc8adc1a908251e3e39f878e82e7050c339915b02e546ce39d8714a363129c34e51af830a40240c180d3007601d48cb51ad81ba04428c2c381230946ae01d8049005546a60248078a34f1cec3ce838ea34b15e420950f78cf643da8d1c59f0bad468601d8110a33f142428a861ca33b14bc0f7515d8456089c2bc915ca33742040f78019213546662f6863aa2e7050c8b95197829a053c015517386be45ca8cac1530305464e8a181812323179c88c518f82a244228c6c6cd0daa1ada8c5c59123131cb43fc51878c621b9a8c2c681068e460e2f686e6a30316e4127517f8396441a8bec03f03e945ee2a991798e0e1d328bbc6d7069145d60a191738ce60cea8b8c56f22a545be377916d871a1a7c8b5c7fb0f3545a6110833aa2cf1d243e78466a2cb054c87b51638e0e1fc28b0c6870981457e313811d08cd45760ae84bea2b71a7c253c4a71059456672482411f85455e1ce851aa26301348635127823204fa88dc52d03dd444e0a984bea217150c1d851058352034a87bc3cd097d43ae12090a321621642874c3d10139420e3fe87650f0e420c12741998ce61a7c0cc88250eca093a86bc15d0d0e12fa860c0f502e142e60e0879f8dea0e32124c38d04921d8c3cf50a1807a07d2846c73d0f41420e0c9833a9b3b16e41284bb78ff61f8a5c5c40708020f3427448398126026c20940498092012c0dc483783361f8241ac5bf0bad20ce01e9080906303b42f98276905f076488d47af84621eba414c52b21ad209e1c1910a9047076489348218476441240cd1132261204601890a082270c1c089458f83b6163a33ac4f70ce9052e278814a901b0fcc87b480584762e2a401c6792181023e04790828453076411440b786fa02da3efcd9d176d0dde1bb90ea8fbb08ec87447a5807242323d1c1cf217107960e781e4871f0ddc1c7424f86fa093a112c1d304490b561bd82d483ff07440ff425186fa0942125c37d04950f261cb83c885a30dec168433786f20cda126c37d049907a60e781e883d7073c0f5426783aa099a1c5c37707150e261bb8388870f0ddc1c3443d873210f221cc399087111061cc844088770e6421d471f8f4a1c7a3cbc7a50f451e463d287908f0b1e943c2476d8f4a1db20cdc7df03351cfe3ef873e8e7b1f7c39e40158f2e00523aac7970ea91cb63cb872c8e3b1e5c38e47758f2e1dd2387c7dd0e1d1f5e3ee87d68f771f743dd472b8fba1caa3e3c7dd0f8d1c4e4018712808f200c0234801900620023b4c8030ed11d8e40187628ef320643bc47cf90321f3a048c82901211fee41488268fb320a43ec478990521e223b0c8290ec11d1e41887468f9720c43e5478790621e1a3bdc8310ef51f963fd880c8fab1fec3ea47958ff61e523edc8110fb51ede40887b68f5720443d5472790221c9a3dac8230f69141641085048e0b208438247bf90421efa364c8390d911f8e41986c88fc320dc3644749906a1b223a3c82f0d91178640285e08a0b1f8428247458fca14123a1c7e30a09066e3a3819a8e431d140cd471f8e92066a38ac7430335024638f80908e271c8404840478e2a011a00ac71300291c3e38780148e171c2c00a47098e120052382c7050029455620383e286730de419c433b86f20cea232c4f308c9119e2798466881713d420550678842419a1e3c397078d0f2e1cb83ca878b0e5c1e2443f873210fa8a6c1db229944ee1c0913a821f13dc087511586fe4452103c1d9040d445e1c09116a1ab150c86a50f58ace43d2851c527214542460ee9090a1870de486147c587021f1283ec4e120f907b601f81ec83df075c0f7422783b6089a115c1db0455454e0ed8228897313dc25c462183ba1882175c38305d50bbe1c182ee85e30e0c178434b8702)) (q (ReplayFast.packedGroup 6 0x448c08840079a8600dc6b083f319da157c00480071ab6147c97b85651a9243746b385db214a1a5469742bd8452335497b8d5b0db21b440d281ad0dbe1a346b68d3b047a33cc01f82bd03da35dc6948665072a0a543238ba905620d1c890912d1ade114c988468d848634c41f982291ab61b8c368868c84533354114856719da08f46974229802608a466a470b8ade08ba114c2290d2733b42b3c03f222108a634992f71ab613dc01b82290d62139427483e702c2350c6898d2f011a0a140589231263508a66b38d5b0a46073c3498d431a921594689839701b6177c146931b0e961dbc28282670ab2159c1978d0704521c2a349c69323b633b2388c5e9056a4aa2349cd5b0d261c2e526820f19f11a4e27d84f922891a362eb84010c031734624411b813e2cfa009ccd51aa64c7c0099322808713e427d872680274bdc23e8d5b09f2350c6b38d490a42176c22b80430c7a191c690849f077e1594009855f02363584676852d21bd004e252839725121eb4388870d0e86004c21f456589f213ec29c8563a28a33e208dcc951ab618fc321803708ae12942ed83f11956086c08d87c90f861d543ed87a30bf6136208dc56309de15943f087d1094a10e421f811b08cd010e6b392f71a92115c2ed8d5b0a42325423e84ef00864c646898c6b19da073c30085010e1620243838553041e086c10c8cf91956348402682d70401180622b84a50bb614841cb92890f5a1c443f2870d0e86180421c843f0a6a14dc34686930236459a635c5212632344c22b84a50bb60e5c64a84ef18d610e421f801302364c9494487ad0e221f943a186010a6a14dc346869322cd4c962af91db1ac14c6622b85db263231ae3df88070e17180434b8d2e8087359c97b8d4908ae129436886df076a31ac33292f71a92023427c81a5035a13ec8a283ad19f2005c0218021009e0744655802f0e16344c156818302151c2e1cb931901b61c2a991cd53263e356c36886df0cc6350c6b38d4f0c8a117463584a525ee3522635c4f718d54c86026807ea3b714b48ed531f9aa6350c1ff83f1223e13dc6a484a5188d4c762b785a4a637148c01b81eaa633129495653178bd2038415a8276a62b0ff49775313902e1d22988cc7109f247c2987c2b903dd4c362ed92ff211d1c2e386870aa6171424117527f8a0e49fa984c4f709f64c1e04d857907c94c162f48276a60745ac34d530181c20442080c10125ff452c30352fd834a06b40c1518181724602393c3bf25d51c263938708a5f745ac34e52f989122e8a97bc4f909ee4bd288fc5e7223d4bd60718448a5e7197c24d52f1807a44428bec52d22f94bbe27b84fb25db15b41ee52eb809e0eb2974c68702ba0d228b6c6ef0ce245b2885c05922154b9e37e866a8cdb1be43365105a3ce112a3e3c19d220910f639b87c70202122421e51bd8c4a46f2944c08d07e24a223d2c2410f494b963c483389bab08cc6ea473582061cd439452e38f7e1cba853c6dd0bad424e8539092a5c30a7c11e81eaa5bf191424952dd854205a484752db8ade169a96cc56d07c14b5e115850f218d4b562bc83e2a2f345e40f3509387f2424a969c23f1cd14b4639687f924c14b3e1fc80cb01654b3600c822aa597128496286fd0dcd4b26272815309d94b1e27284ed215b054c260400b801642b2962c4a10c5a1262961d1bb05a949862af85cd24c10f26046855f07914266150909902d2203c39b908ea207158411d9102a58319f435952bf8a72473284bc3bb212d0f261f983c8a57b185435952bb8132026c1a452b987560ecc02783c0a56f00dc0198d84a567036c1428267256607aa8dcc2b523714ad62549128a5671dbc3a552b199ee4abe1078d56a55b036c2ef843ea557496c3f052a98d624a9e295861e83fb33dc0e8838103fa07ec3a287050ab2021411752a5826201ba951c00f04cd4a8632f861aa53f1e5c40f477584ce1dd43a247938ede1e4a4f9c9f303f2270294ec64f103e1e5c1c7529b95b607e451e529981c6043294bc509252b145430b529387020e0c2f482b304e5489e1559226a5230e041c182b1237d4a3e2b0858ca133116c2ed9098844707f41118504a51b142c28a85aaa51709040f35289894a0f2a858d0b10b19495e036910f0aa133de67b9219219e495a3afd2330ebe1cac91a52878bce112a942c515045d4a0e045808d1a06498c69f5281860e0c6458042bd8a5e0af40fa527f8a1e16aa93ec01703e149ee6ab852319d149e61649273058149de29586170a2a168a93ac5070a1e169a939c381070649c60708278a4df164c09d526d8a561ac430b526b8952111a30cc5150c3149a600b802102210c9e1c1837f064d499e1c083830402008413c851120f548de1c083831ac648dc6875265811602b2931c381045949861f5858ca4bf45e42a8525d8ac21412925cc45189612244d04811a496452c408524b8a420a3c925517b8a4645ec3d1525b89ea02e40cd524b8bba492a387c70f0ea549668328c1f083223b292bc37f04a94956027807ea4a718f425052518e5602c2927c04f0761493604690aca49719142308604a4931e0c39e813aa48f175c12b524587020e0c921c0ed0be609e2920d23101591db63b686c8a47f14bc0f8523da2a6089c91dc509003207c291cc38122e148de2f48272a46b022c05852338662158488152318e4e) (ReplayFast.packedGroup 6 0x4ba427353d98a2214542e253d781e60d8c9b7c1bd26de0e2a9eac0f5038a0dac26a837726df1e743d0873b0e7e4dba9e9c1170c4a49ba9e8c30b17511e4e3c98374a79f0bb41758123218d4f361a2932da65a0d1a9e5c15904554f2636b834703ba09bc6f644a789aa129a9d2cb4f274a2d0a9e3d30908014f162b485a4a78705441348346a78307640ee82eaa6df4dbc09d53bf8dae1b3c35953bd8dca1b8c0bc8109240606e29ddc5690b4d44b62e1912ca77309bc1a353b78dd617e43274b458dca1b8c06e810c928b2514597894b091a2d124a2c9450922123c59449459282122c4a253b581ee17f493753b385721aca092c47b024a0eba9d8c83d0a354ebe435851aa75b09b417653ab85423d2a9d4c5470a9a293a9d3d34b1272251407c890aa74b123c4a353a38bfa17ec56253a188961302628cc510bfa2e5a4e5c0f71395129e34e8171894e05c29cfc5ff17514e762fd85f914e12ede5db91c8a73719cc19b539996562cfc20a8b36a72f4e5c18c830d12714e5e49f831315d94e561b589daa72719cc9c4539189c61ada889c4e1222549be937864ea71f02844eb538d804a008406251bd822e46f25cfc2692129289609382f082831bac0a0411383f2044a08ec11d08c927be5cf8a2513dd2e7e07980f5173d289607b8a24a6974e349a589d2a71b03cc07a8af4a7170c84332538986f6189c8dd91fca51300940a79288a70f09a488b5385834e0bc29c1c11726354e0625f84b902ae112a233c62308cd4dfe2628c12a6fb0374094537b8836302a9bcc33d03714dde1cd85c4a36746cc09d537581d206e209cd08d02714dce20d8b3ea6e305740aa844c8b2704fc2c9864ea6b7049c17752bd8922044a40ed35b169d1cf68f3844c82ef00dc932923103cd05d60ba818902ed194e36b86cf25790506329881d0e7a04f60a0818b02794dbe0c88170880b1014521536d8986101a9b5c83105e14d0e9a18f42a6d34da4641535980aa4d62908c6f3038a48429b4c9b3091e31ba9b3c05708e20ec29b2c6eb0bf6193a9b1c22b26c3006400f807ea6bf189408b88368ef3013402582f085531e743bc82a8a6bb0c2c51f535b89122d229acc2dd04114d5e3ce877f23f9484682f921107154d56183831b14754d4e0708274a6a328ec5288307123d4176323905ca69f2bd45a385fb16894d368f3844ea69703dc4ec40b38cbe1282057c0b3000602ba9a4c2ad02f94d1e0a88346a68b17ec1868feea6870fe47145341967a2c4c1a98b1c96af17fc2fe8b56a67f039413a533d839205f299dc1c909d14ce602783aea66f08b420053358bba035c13349dd82d22772999ca9b06e6270a998c0d71a754cbe00f822aa65b025c115530d88b64c32959c5df2565441688f91048ebf090c3af47af87da1eba67cc52719f1425e28f9096a133149484c52cf805e4b3a8f6c6ed23d94576343915c9ddf13547774823a432208a90ec0e92439451689a9144a51700dc9454d29807234a2336c3810cd91e960e787a4a6570aec91052dd806a4b7292dc37d24b548ce11c923283e7075c0f94327856e0c9a85cc36721714afe10a92bea4030d7c90050f789ba43da8b2c4df22c94ca60788692a0fb13dc83e5327803a37b2992c4a907c546be0e491aea647013c1df910ca63f17a4157861ca6371894169531982a612f298ac6dd0dae17d46f6531180ae0eb2987c1a7033e05fa984c57107c94be629d83aea5ef014c0dc5065a0ca23dc20e8c34a5df4bbc481842111ed4bbe213842318914b46605841d17f93c5e6188c73091a26da205c0b90b72102a75ccf171d720a147494f17853a0a1c78b5289822205fa930c1c9017a06e292ec31f20f5349e67b820f0416349a193d0dd064d48760d681ab23b7460c13b51b789f602fc0dc5167838a04ea63cc1d90a8643324f3c4f318f126264f39167170e03cc4c4516781f203d44ad49e79222279c07b8a08a28b26d42418c78854f097c153512d8b82146a849c5e90c2d35de37b86629adf13dc8db4d6d8392436a6b0c1cb0729350e18082ff136934ee2ee82649937001c64d4d318a1e454a694c29703d134866908cdf053a3432690c28b050e339a689c41715713426297930e9a0f14bc66a4d01804a0f9267cc24124c1158e27c84fb0ac518162a6860499ab00f40f84cb385724872658c52f05664282650c2ad26013256107821b194131ae32f91209013202413f82911a19202668c82851a151f860708cb28e874be44b14693800e3302346c1d30a3e49720fac0e1056209dc28581f4845332c4003c4f709f6001c114868d0ada0f9400c86930e851f46012801902191d0e8888cc88d1b1a3466a4727899e31a2346cd5b1ac2001c984868d25ee1b640d68d490bb6177c6b38d1306924c5a346d2f70a3e4c2468385651a92074c11d85610732424a15ec03f210108a61148d61000e4c2411482bd1ab61b8c36885cd0bae2d3215ec24104663422114c007045208cc11e93091a0108a627b800709f615b41f28025010a006497793151ab633546a982290e561d4c98d827b022108a61f38037016205bc6974013847a0a7c98d40078026335411482bd1ac2350c1f9855f011a001c6ad851f09ee1a3434585910fee1cac05881610802139a346c01319aa08a415e8d611ab6147c0038d43011a0fcc27b84e902c24b4405840098076))) (q (q (ReplayFast.packedGroup 6 0x28045f054bf98424052a5eca97139a0d9c52654bb952e07044e654b9a85e1282a5bd3fb27754ace78382371c5138d611e82311c693dbe7308f2f04663ea2704c331256535fe1188d7e9b871b5c36786b5058e3dbc2734db19b8636c41078e08a96b049c24d54b39c5e083471f54b184ae52be0e69114a95b1b5c36786b4a9570c8c12b54a7a94e35eca54c2371b49078ea3181e3046e528aa53d4a504665212a52cd7d041e362aa51ce2f042a3882a50cf4d042a3bf20f1d46303c642dc10d82331c7d527e12b81cd21b6523aa32c53d28ca073412b549d92562acc18c8a94a9373c0410a8f509d3b085474e5499808a44faa1ec2c9287a0b027b7d2e925c93bd616482d7058d36ee77a8dbb1b66368c1098da89b7736ec10c820b1b8936ee6dd8de29deb3bd410e8211042e3bfa77acf6f1dea08547924f6f843608347b754978dae1acaa4ac53d218d36ee1078dbaa92714e4a48c20f22f5523e2b4853b0b89523623b84c0a9173ff422d8ff2984b1b9437191e7089a309422554899b3237fc22d8df4a16f083485b547da8fa4e8427354879e823be410a8daca90b374c1078db8a29f2b3c4988a83229e2b1aa41d4831bde36ac1078dbca907520c79982151ded520e106821b1ef5520679d8e9108b63d12a3fc10d058d51f635884e70982038c07682c6a8f7122c7fa5479984e120c4cb547788362ae2a39c61528e520be37286d70dc61b7441754758dae1b3c359865328e718346f65471912a108444f4485959e12145635137954e44dc54f546f8c224efaa36d46d0842106c555546d9562105455d546b8052077489d815ea8d33dac80082151bc1418e8318c1aa1ff24c42488ace96c7265c5b18bbd185e30b40fc86f121fd519e3088d76a8cb095c83d831d2229518ea31821504363bc2a31cf0d041a3d7aa30c1f91f0d517e6e783bb1f7551666f49457877640627aed145113115fe6bf82351af515f62bf857d1eba43ac11d85cd1e193d76a2b82351eba35faa2bc5cd1c5d3d767ae9455846a38d2a1ccdd52872515ca2c94551e1d51662918fc584663f12a2bce310a463a026eacd8d1baa36d2a1cc27b2872515c78790b71ec1515e0bb9455846e3cd2a1cce311c8242de02290b69c7b0ed4345827b28ba14eca2b8e3d03b615cc8a994390a35456611a91589c7b515471e8e2b28b23c2271ecf5d1c7951566c394591ba13d7602294549c7b3d740bb8e3ca8bb41647c88f491c0a0114a2dc523216d51660bb918b005e36baa2bc5270a3e3d1a8f8d1f118e150a636786dd2851515629390b6a8a73a4c0978f20a16f00cc85b81e8a8a31034864541783ba505a092d2f9024a00842265449855e1acaa0ac5f32829462e2b0823b0116462c0564be197c2282a9fec6150a612c6ea248a0716360d6c5ed5375a6ea4ff2a27c6d70d9e1acc329944aa89b1b5c36786b6a89718348964c15982a300c2108bfc97c32f841ad8b22a89351241b38351162151264eb834f13fd511e08393bc97cf05140a18be6a2a3454462554458f1a1da48c051519342123c61e4e679cce3ebc1198f349853105c4d3848f18a9309637286e32116049c8a849958dca1b8c8f38448890312044ca8c25090630a2092c6dd0a7604949ff5443838a265a6a1cbbd1a8630ba831d063185951060e2883e8e7b1b94371873ca6f72ff49bd8c14a7d3148c0bb448ba7d2265c4d5848b136950fe37a838ea3e347c44d5543d81c20432126c221049950ee9e5943903ba44b2a1cc26f279550de16a941d049950d69f4898aa8671f1c903514f8c4604648a79382a53b1ad415d818494034a74500834f13b550c60988ebca85f1b3c36e942d8c221992a15c53922f550a63088666a84f08847cd529d86ce0d4458b4d438de618f43128d43253944d68f89135135505de1198176a79744ec9e59116a84b39f41dd8d86a847067c0d780d2a843151c2e8541fa02e0fa480853778dca1b8c97280dd058d4dd60e281c1122d2fe65fc835306d628025fccbf906a228c20b8c1710d3d4b969ba82789907320c62f841b185d1e4629d93768efb1df498d46c986f2189417d825f0d921e143c891e9a63620360c8833887df0fbc8f4880d07f640da860c4d521811df6972877ca0ef41dc8b9541d8ed21e02636c4cd09a631b2a0dc41918b950662b485a2a82f4dd4015541581da11329f5c26927d60d1a968d2d111cd4fa69f48491091e308aa09c19f05dd50464cb89a7082a268238ac9970836269a0b2c1650e294d260a89349068d4dd637286e301ca4dd21c5c6f50715503e2508ff4a81b144c28b85c4a8171bcc1c5540994162f841af8c18a38b471464354078a760ecaa02c39b09354e4e2799392a80717a413a54018de63052610d019077a37a24cac48f09123082240c993132a12044cd53ff8a760eaa9fdc50727f53f361438fcc9f933fbc75e828f1f914ff64c581bd14154fee28485c4a7f3135c2678c46a68b0d949a253f78ae20f829fac017003203129f9c053075d4fc62b9822aa7df025c0dc53ed84d2445c9f5c1a705d94fa6638848d185d4f9e6058c03082a2ff29e4c5bb22a608ac04b93c8a7bf0c1c9ef53e586324f9283bd077241d4f9624793d4a7c7007c1d753e18ae6454a9dac1190c46123c18993b4a7bf1bac0de848f01ea17e49e953dd81ea29c22fac26f268d110e22185f4a7b7) (ReplayFast.packedGroup 6 0x4efc612c5d3022652c2583c21304323bf24eecf73041e3ca239ecf6d200e083c79146e3862a26922f9c01b004201fa089c1e302262d7c12985f322b22774612873d0c2a18343088b0718522d143718bac985316f42dd93ae984b044c0f18b5f04a61b7439e861118512eb65a28e668e7b4efc2f9c5d3022717cc08981e300461cf430a944a8be71cf408981e30c2217cc8ac944d26c252ac4ee848b0afa4e6426e93c6960f1844195812716be374a571cb0703f22b8a089c1130be627742e185c122b24ff439e860d0c22146ca68839b1eba15f44354b63a0b23d241078f908dc71b8c73c857c8e7b1b3c2f9949682271b3c39e81e30be64564a2686d70dba519c359860d16c6033c068853b25722eb44ee90c9168a10049d28112975b30948454b638be64564a3289dd0a764324200882f21fe406c3718b36822720140894b45975a2d12089cb3b16722b8458289430226290a517cf511f8a3a02417ce7507da40da39ec1e300ee01d42f9882f0dca1cf40e493bf0c22126ca0680cf267a053c868473d8be61b5c36794c50be6078c8ac847d0dae1b3c5af89dd04ae0c7435982af22761cf45b18bad149a28bc5728947169a2c24089c5cd0b9e044a5d6c243047208fc7114b63a9422d8a5a2cb451c4e08d47224b639cbe29345a2c2411e111cf680d905129be1b8c517854916991b8ea6a918a8be752ac37181e30e7a370c5b180bf04ae07349788b450be5008e00e802300fd17ce2d086dd28ce122c80a856928764f845af804f175a01fc1ff801d0d6244b416385f329be53344ec4b638dc652ac12b831d0dba519c641848b16c6418c2a69044a0c7320c24591f915992d8e2458b629b87138c94e49e1809e4be239ec6e32956078c36b86cf0dba4eec285850d0c2a14b412b81cd063a4fec9b080cf23aa27848a193490e7a4b94a72847b058e04242d649e183c62d146e14995a0ce418a371d4ab0ad20bcc0f1807500ee095c0e68323063a2d7c88880cf291e1b8c358839b26ee168426e84e328762d144ca93e1229e4e948a28e79294253544f0514f858e09748a794e9103227629bbc1e300ea01dc12b81cd063a033ca4786e3081a0e6c35891110dae4eec285850d282e4d249729377058e04a49de5417a776142c35891110ad21b5ca3593cb282e0564a3e546ba5ca4ddca3f4a2f969e2fdc1ad8a2e8dc7170c2b486e50dae1b8c36786b5253a185430685a70a36163c0138029073604a40dc946b079a4e028f8d14523e153b679994eb9cca08cc7d654e9a0423ddc1078f2ea9cf08b41ff54e58b86493a833d067082a3122a71c421159952aea6894ab09412d1601d8b44882b419c20a8c5c870f04fc8468386975b14ec206933896bf0134a4a49f7899a31a24f0d4d713c20d6c5d681f916bd27864fb81f913c1276695994dd13b15386a6e89daa9bf4acc52654dda64e05a475054db9cee3864a6cc45b1cd9535e71082371de1535611e82311c6a083c72652b3a56608c411e8e46a9a7271c545835b148553461df81e2a99b44fca408ea1041e1d0482954a19eea3cac10790189d433a44750820f1dc14c9e71d8e29041e39ca87fcacd1a27344c5574e3da1fe2a8a2bece3d0af920be36b86cf05761aca0f1c1e3299a508c36b85d30d9e20bc29e86530d66183499394a103e236ea9d6c72d0ff213fa417c6dd0ba64eb41778653105d533e18b89b4a99b078c12985d30dae1b3ca6694c506552f865f0949aa99b078c2e982532846374c0ec94749ba70c7c6e954a190b251d26d8cdb12942086c1068f928a7b14f483d54cb976a0c0c4c5549f9ece37741068f1c98530abc614546f89062b1a73cd145158130a61958a250935078e0f194b097c315fc73c8c2928c5078ea3781e3039a2f82a37d49f28de5194a11949f1ba71b5c36786dd06561acc15782f09b73374c1098db8a993362c1098d7ca98f0c5417e8970a8bb24ac54a82ff14fd4dbe07a936ea8ab2acc54a830114fd371ea2a8e0b0426371aa2ac21d04223e52a24c6d70d9e0acc35941e383c652c2a23d4491e4e511c6da5449a892511c1058dc6a89337941068f70a88f085c1088f00a8733c9c72d82331f4539e61208e78a767380c6e0820f1b5d462e71882371e1d456636b86cf2765277636b86cf13b93c2611d82431e0930a611d94a293bb15cc9f094492795078e36e89dd28ce078a2bfcc290afd39e610694549c7b4564784823b1c5530a611d82411b4920161f583f91cd515f67e18e7f04663d220f1c9dd0d9e51943e383b5293e1a2c13d80c70dae1acca2382af05760ae412b911720c207349f090db0afa520ca4d81e3100a380ca5393a48afb194c29d90c90dae1b3c35982b9076a1a2c13d8c291c7a4e942be93689c7b38f41fc83eb1cf130a613d945d274a4da4a1c8c29082e317a402d4632966462c402852706623c624eed49f0dae1b3c4ee94c58c221aca8c5d46329660fe48c5457d8b0a15f24eed49f0dae1b3c35982af05760ae412b81cd01a6436c24d940d2989078e2e681e3294e2d320f1c21b03c6085474389dd1c41526ea4d8f951ea20834705549ba93636d41078dc6a937086ca4d54c58f8e508c020920308d203baa61cde107764002a60cddd1ece08547f5529d8dae1b3c94e54478392508c3e390db267a060ca06944697c3034c86d80bd25f12d8e5b18aa29403)) (q (ReplayFast.packedGroup 6 0x17341fc824108521ef43da87bb0eaa1fc43f690a30b1a13fc28085fb0a9d004e6b284390f72004c6af849387f232fa009c3e7211e142c2968d5919d632fc1f68d411a5a004c3a987370fae124c6a694011a8e4b746699417018e032c654804f077e470aa0bc52d19d6356469680130e961efc3a987370ea21f943dd872b047a0a7c84780370a3a13d421885c7282e1a2c2d4541789e213cc2ed844125ba180c00780db19a6191c0548d111a3e05841568082a45b171c1f68d4109ea1d4c3dd87d70862124c06580a31a9a32a41df8b2a8f7310e46b287b9197e34b42968ceb1ab2423c28584f500261d2c3a987a70f761f5c1e3842b1a82032c1fe8493195248b46a64c398b9a35623dccd5f08723594847850b09ea32fc61c84011ab214c42e684290f721f542498d4d211e356427a8d5f0b9a10a43de872d0a124e7c65487dd1a0a503604d822aa73f00f402783bf00fd4ad606380cb195200f41df807c9873357c6b2908f09ea30e421587b30f4e0f146a087b90faa1ef439687bf0872142c28484f109e635642498d4d245a32a43ee802f1a0a026c9928d470bb6110400780ad048634b2916c3bf1835124e2798645092611842298cd3256a351a61cc0c7019632a4298803d273d1f0600c8078887335646a88d6508720fdc65f44399aa2423c27884f308723534322845d09261f4c3ed84d90d2e34b221cd08f1aa213d427884f31872351c2ed845708721f043e187b50fb610ac26d8cbf019605ac9718ca8987348b4a068c390a1613d4279846918a6111aa06d22d07fe30e62348c38a45b35442318cd30a1648b2a04c0131a59314e1e68c52987313cc61c5401895211a422343c789ea13c41e353ff89e231a28f2c4f109e6176c21c508f876a35641dd8ca901020ed46ac83bb19520edc6a68507249e11a46a39339009e4d9c28e80bf211e034465f804f192e0ed427793bd19d600dc9ff845b23ca334a9ffc5db09e213cc21c87c90f7e1d54403860525c74c8c6694605854618143d1508f8bb6325c28684f109de13cc0b081c90372465c016803b007a334c675845b054610e4971908ea79317cc08653c7a21a334a1e2c4f509e2157c1e24d29843234a21e3c08d078d4ef601e807ea75f10bc063807ca747038c015539f809e01e21e5c55f07954e3e017806c907316fc41c91d48b171a54292858aa707496460d5377a7c208b4209536b8c12183c896535b870618bc37352d581364b5295ec05925794bee31686649d233a44151828d1d6d4b96051938ea57b150c1d7529d91e2018c4ce4e919d220a3c78a5173a30609ca489c9c500c6244a4bdca8900c625ea3c7c1430f1e45ca94ac5f9273d4a2e2f785eb0dcd310e22b8f3a9323310c5c985fb188106fe0de81bf115523a64c888e900c62a728fdc5e50bc61b9a8fccc7b06a62fca6cec34701de1a1c34084469a4b02e46ce4d239a4a348c0dc51d78c5618a428d518b8dfe0c8c6b051598dfa451c31486090cc9453e31184890ca1450e08c86230de60e3c3ce873b0f9e205c8b391fb08b6193a233c1190912119a846d08d287d44de36a84951aee183c84cc3a12199009e37c85bf234602fc6b6804f004e16fc20986f90bae1654835910d2679352e0e480d2804f16fc37c85d7073a0e6c1cf85bf017e104c27d86f90392167c2ca859b04a6352c23e80270a36433484c86e70706444c19587df1a39444e3048d76a1b30e0c19587df1a4e33826a5c6f90b7e07242cd85950b3e0e741cd839f017e104c27d80270a36433406981c9077e42646a586e6a13341ac37085eb0c6606e483e812900e700941f140278b7e167c05f84130b2a0e6c01383e320fa1464014844a80e31be42eb400180e60004038506782120612831c56d07c9401e1d593ff1f8b14fc37345ffa74617fa7c8d0530e823b822ffcba9158617fc56a4bdf8a8e29d25c3d2fb07191db627a837d0b721db41284b81a096116481e4b1f8a564a542d24b158bce111a1a6cb1f17022bd41a68b1497030d841a78b80963f2c7c5ef8b8697233e445c1836917213e461b0836f18012036283850f0b491e7e78682391e6501f6027807c8f1315d41ee477d8a9a4af20c5c56b0b4906260c581890ef90b4e3ce87990efe1e1c40682d286771b5c36585d6849f049c845820526d506361a782210dea16dc082824f031a064c8eb41058ece1d943c48799067606243cf40ff820a001407f470f8e1e07927b9c35313812a1e4e18a9b06be2a1a5fccbf928113db66188bfd06d628527b5c03521313d762bd90d89e471bc4a004e67860e4e0a612c527251517d634085f48eeb19ec88946538c724d6a21ec1d50ee9078e06c843c8227078c3298113184a52bc7339361080e100426e8c072611399e0f1865326c2044c7339429184a52bc60393f7100a1b8ca3d4c078b7e095a5d9d4551e462ecc6034f2385fa0c5c5e24bb3860a2eca242c485226d3c268008f21041e3daa77ec5490a9a30b2733c653022652e2614cc290432084c77d4c299e8e082c7c7481d903a251a417c53b0a35194e61281e3022650bc03a94af0dba525432987df27820bac136944927fa37b412b4805900a20ba371d49d18521b8c6034c29862e0c6c4c34653984a078c03b8c290ca607c2711cffb1b870fe47294c299b86183461293fd022652bc12b93c91852374e5a294389b87) (ReplayFast.packedGroup 6 0x146a300c4f108221804476c39b185518062788411088202fc4808013084e31f42df8601107f14ac2eb4601836a13bc00984f1017e24042138c7d0b7e47ec2118c470c7a468c30b44ad99523562208c4ad0882104441f8600912b0e3c94f864c9127306c4768425185920fe36a84750fa5180605f81b509de1b9c1d3840f0736004c300870d0a561f542eb92ef1835180644a8893084620ea256c39b095a122c2508d4c895b10441e68441035243dc0da84ef002647ec0d786c3032a063c360862d217e1b9c34184ad08f612ac1ff44ad874e0f342fb84690972137c41f851b0a561002208c41108830e6c6298441074e004c27784ad08260f3444a8c971ab247ec63285d70c02357a256c4ad0942110436b84ad18a611a420684b9215a16fc0098d1109ba345241fc8a1107e2124662888a9a2b004c200852b278932a61dd8ca89a2322549b584ec99d70e6c2504c538026110467584ad08d211bc688840d18a612e43588d5e9a2319ec00984ef08261eb437386b1035612f2675c39b19d534160cf817c99f3143428c8616905f20bc6a84ceb87ce1104256801319d60f5c67c8655081a1eb429585aa8f5b13bc4178c970f5933e625084ac99d7104c62987d50b7e50646af4c9189aa3242662c4d506be32468d890c0905f0fd46af47ad8dce12bc6a8444188821eb4209839b0b7e170400984f1113a30ac63e882f084214ac2008c468f5b0e6c3d647c382f204323d6c4ad0882128400984f10cbe26c444e8c2b081a0e9c63285d718fa108462383cf0a36184c5d28d1f061e2b2a220c4ad002613c427785e908820e6c250860b0cbe2e9484a89b1179e0be4648840d23f5110627884130b7e0e6c61584f1088231f23d5c0130bce17a42ec87ad0f55110600985e70bd217642108d11078f13c42798d411a8e32fc06d8441210a0f1a3d5c4f109e635a468a8d6b01b611043e187ab078e3312256c4ad09e2334e1cd8c2b191f323c6a64c658a565022256c01309de12b420983d707360e9c6328c8d0a3635344498c8f876e3562646d1fb0bce178c0d8847a98cb004c29585d71abe35346ac83b70b9a30b2256c4ad081a319261ccc2d0f6f30e46af44ad80261edc2f385c10b8612b428d4c6598ca35046a68d59076e1734a004c65802614ac6af47d5802614ac6298d5e8f6f1b743ea44ad895a0f9c2df839b00f512b636b84ad034e22541e6948c895b16fc37286d70dba11ec1cd840d112a224c44f842710761edc8db84ad07fd1ede8b2884903ba076c0ce90f7069622843db888a98a70fac6a0415782ae00aa3edc373167d1f5636b840d241611ea3e9c1a9081e13023dec48d1a9912e625c84bb0dae456a3dcc15d22c11ede1af8d2c882b13d461a889709de307c20a86f91bda325c37347b389e6319a3d6ccc507da35a23d4c41308d20e9c0d487a589821c3633f86830a35136e2df841289b316046b9443986362ae2217cc8d191e2fc41988c9288570074014810c80f751c444940139ab201ec2498012885313c42798c74878b11a425493250a2a111a009ccbf085601ec2e684f5002635041e287a90f4e1ed43f7842f19f24ad467540138856359403d85cd0a4213d4009842908721ef4675872d273e32a43ee8d05086315e4a0640139aca01ec00983bb195210c466a8cea88630eec654804f076a4f1c1dd8ca908620ed42e684f50f4a1d4c3dd93ae886309042e6803b19a61e943a787f3086213fa215cd6500f6173429084f51a9a0edc322842b08521ed43dd87f10fda153c280858908631a54696442b892601ee6af807b08620f9c6b284db09b232fc6a083c70f521ed49168ca9077e013c2158d4708b64f1a26cc43109b601ec1f38d65197e35041e387ad0f521c343da91e5245a13646a344db9aca10c403d87b707ce13d42798cbf09b632a491687b30f7e47946a3846918a64ffa26dc3fd1aa20f9c27887b91a8e47943e187db09b605ac97147b9877e13c4279846925d60f3463247b787fa354422b8d4708c6334c07184f509e611a422483cd18b11366654842b877e50ba03dc4311aca01ec1fe84d91a9a11746a8407b87ce13d41ff8d4d076e32fc6a083c70f5a1ea43ea87b50f7248b4215846108a632a40638cd31a8e00ec027929900f6137ca1c44d99a9a10c41fe856d07ce359400984f509e20edc3dc8d510fa61edc3ed842909b2171c34585a4a45b13d41dd922c82e303d40b854098ada146a916c0cb085518162e986e6886318146af8cbf192e004c27884ef09e610c43d987a70f7e48b467581d728120fb41fb8d411aa215b42d385ab0ba6175435486e70a7e512428d5409966e0f1c6a0856d0b4e34b411b8d051072421a218c0130862032c65492f1245a33aa218c4f5086210ac2e383ed0b4e15b46a0522d992e004c6b284f109de13cca04874b0f7e34b411e8b3707da0fdc6a08d510ada169c2e985d5245a51262ec9183251634446a380db08815026a048d64a6030ac4980543b88de0ecaa1cc4f509e213cc63a839b18b518166b283b507760edc6af8ca91a9a4bc4675942f1a8e181422d92e2a85f11a424c5429807a4952302d1e50f7e201c3e487550bb6148497180390c09505e2808588a80313d41f583c508521ed43d452df89ea13cc62c89e70b7e4b7637e85d6a3871bf4847c62d0cc51f5e010810c8f7313cc96f443989ea)))) (q (q (q (ReplayFast.packedGroup 6 0x10441cd870117fa1bf421485f7031e0f3460d882f0952422c2458d42884f168c03d8c8f002614ac208839b18710f5e3ea8401183501ee0da8411073610a421786cf074e109c253807b0a360f5c20980bf0beb4bbc44944a7836a10bc3068012884f06d4208839b085210bc36786cb002646d41e691650d5a104c30b861f0c1a06a405f86ff0bea129c6428c31084e241a2facc2318de109c47e44a7836a10441cd87a90d96004c2fb86c3032a063c36085f501e20ad4253834717f117d6208839b0f521e5c2fa47a9942a28b421388bc8f2f168c208839b002617dc3618195031e1b0464880f51eda335c1db8cda8beb265c4d98427115d1046214842f036a1b2c00985f70d8606540c786c109e617d43cb91b522ca1ab4514861718f6319c37f8c11082226ba3cbc5f509e6226c214842f036a1b3c0098c450c1a31dc212842111fe309c05f91568c1b1bf437c86168beb13cc0da80130a5610a43068c45105e1ab463d85f51abd1b1e234849a8beb161c5a445a3802606d432d84d9a80a1282214c4f1085213642d18c13062e2b2a2d1c4f1036a10a42d18c2b0c7a10bc00986fb0e02320430b8c7d0d8e14ac2a38d748b4713c4279839b18e9136627884f318ea23b421481b509e217d42d18c810df61be460984d918f9168e2fa84290f52207c3cb88130ef606d436584f1031e065c3638c130b46502a363c1b509e21c0463e8583169517d621487a9103620040da80130bee1b1c36184f1031e065c36085f5284231f22fac6f90e0232042fa8c128f53004c2fb86c50d82193c1db864c8beb1b2c4098815103e1dec3fd87970d36168e90a836b06a62e945158bf520da4f0c12e931b179d136600985f70d8a063c36085cd112910a60da8429002613c463f865b19a510be26c84f109e631d41cd8c2b085e26c427887bd18d110be26c84f1036a004c279842f18e913662fa81b50d961b3c00985e70b460f3426c8515105e1aac2ea84b88beb06d436586cf0026179c2d183cd09b212f40d386cd09e63114217847a8b03196c25044d9836a004c35686cb0d9e179c2d183cd0d86063c36084f309b213b42c08c7b18ce17dc37e87010c3630442fa91f913cd168e3e984128b0313cc63b8c7b0a16145462285a30b0113660da80130bce1b3c365839b0fa6104c1e6842f00261ab428c85150a22136437e8829191e30b46188581183513662458d4c885f196c67541b5802606d426c87a90bca179c217839b27fe1f4c20985bf184631bc3d5854b158110be0da84f118d2004c3d481b5081a178c2f484ef23f642fc931842e8f5313640da87b317e622645e6912d0f520f5c6294bcd836a004c3d984d90a5620d46378c93079a30f42108bcc9927004c29587d5080230f25f9c4d9036a323c5e6c39b18451ece0da93fe89b306d43d944b98a56168a201c3211ac10f1e1ce8c64870b0fe46af41b5870a18f40da801309e213cc63a84b9078e136451487ad0c2e14ac41784028f5b17942f3931889b313cc63d84ef09aa326426c85bf23f620fc30b44d989e631ec2788c7518ee1eb4622927709b11eb61e683fe878f06d427984b918f613c463a83850c7a004c2fb86c30d82130c3d6857b24da1a642ec85e7104a1e1c5e68a2909da0f9c1e687b917e60f1c9004bcd8bca145429584f109e631d48b285aa8f5b06d427984b918f613c463a883518ee18342c08c448c1b0f3420045818b02357a25cc4f109e606d463a83850c7a004c25c84dd0d62311440284f3036a13c463a8013070a18f425c84dd188a138451486b10c1a14bc9fe8ba301f2020c5e6460d89e213cc0da8c7500260e1431e84b90962137462284e114521ac433d8c93179a46e41a38bf30c1a2e8c1ab8d2c8c1b13c42798c7507ae226c009860d289e1eb428d4c9389e213cc0da8c7500260e1431e84b909c2324c51447ad89e213cc63a853f0f592f3666e83f9195d12e627884f318ea19ec44d84ef09720f341eb8c45179a28a42698d371952043c902819d17e60d5c1a88ba318220e544d7914509360aec07a8cd6995313cc8c88cd9192703d44d74bcd8cf61adc295815320fa179c8c8851b225a06040d18fc489734e042f384b8964305743438346870b06d42798385135d279e5e68441905a1e5c1c64385836a279c27884f318ea004c1c28a2916422e8c07b8c9318f641f48c88c8b0881324e27981b50026279c5908ba319260dbc5a44c938d1613cc0da801313ce2c841c28a2909e231d4654861f0bca324c8b285bf2832311463b85811a7132a600984f30a564b7c63b8d3909e6160c5a44c9389de324c8fd4b2189e60e1451484f118ea17dc361818f0d8218448c58c7b18222c845e6882d0f2e0ddc18a8ac6979b1a7434d84c309a215ec201cc45079a100a590c4f318f60da45a4438589e617dc3618195031e1b041c28ba30c2231ec648837316910e16279838518220dfc07a81610bee1b0c0ca818f0d8209ec041844118f618061b88c90888313cc44d84f118ea13bc33d936b26b61b9c5e6865705f2332a1c2c0f502c213cc44d84f118ea1b0c2778195031e1b041c2844118f619ec9b586111746020c1858c8b1996195c37344418bee32441b58373164110461b58c90836b11040da80bf0822180400984f109de22744808c7f0c5a0e6c615842718fa16fc8fd86e70bae14ac2b58c53874e) (ReplayFast.packedGroup 6 0xfd6a458ebe87af07e43be43cb8a1e145413b93ce87934e7453b42cd859a39da19cc33917520c6c5364339861e0c4c559433793224a546284327827a0c060e291a685a70fdc1fa8e7485a30fb479c42cd87f24152153c3f920a10a9636e8b5f05dd09fe2b683e284cb07148a14263a6fa06e2130ce5307da3fc2111c3ff20c6101a0ffccf9058107f61218e2483f707ec59e8353162507ee1b4834f17d9077e0ef8e9103cf3f841458ee483cb148c7fc40a9806e07ac91880a883a70fe473741d1840a194a0e7c62f05d9071e13582e8836b465c0be4197968a04167de8f43046639d206cc1b519d20e0c0e781c7020a32f4941803703a633440cb8d0f246e0a8c06c8ae8832f33dc1c1828b032e074457441d3836a33a465e80372506071c08281cf19ee0e041c191bf1a1e065c0e88ae9051a09fc6b1932b1a3907460e8826104be07e40fd88610e1d065e1c18ad704be2b62082ccbd04f606d46748037020a49ec0f54105a5060dfc1c181e516022b6413d81cf036a33a41c0874b0e9e1e9c3f981d31a0608b491c91531a7e35742ac81970a4e0f2487583cb0b1a46041a986710209074e0e98d0f039e0cc469541e583a6343c13d8d2b039e098c13081b519d20e041bf83311a0608b491c91531a7e357465e8559072e065c29390a3006e43ac3a5875506a607f456e41d384f6073c0da8ce919ee07441c0838306fe490c65e8d45006e0e640e98cd1055a49cc15a8d1d1a56176428a8d630416454c29481e51a061d2c3a887e503ce07fc1118adc83ff0d4c180860283cf09ec1c1837f16020d4c30192811275074e1c1827b01b228ec0da92b119d103660da8ce919ee4abc1c18381248635141cc81b519d233dc65e8037250603640e881e50e961c140fd8a36839f073c67b8381038e4a6a0e7c38307022bfc0e3cd2b036a33a411f82311aba48e468141b586fe06d46878cf7039e347416683810706071c53c8a7b03a628ea0e7c1b51a1e0c9c66881e70572358c69581cf0db60e0436981a3035632f40be816903fe0cc46819239045a357435984010d2a090c0cb8b3c83ff33dc1c0838313e5079e1bf82551066433a0dac1b5244e34720e7c6e50da60dfc0e78ca725e2491a0e7ccf70702079c0e78a5683cf33dc1bf8d57042a296451b81d3869e34aa0e7c2151aad071e67b82131aad06d667b83810706490c65e9293252235149418d6319a20e6406c845b006a0a6c0e38ca725e235740da8d2a838f0744022812f241902c601a8169016106d61c0838324864a4c9488d451ac63dac6684197870208b469f83f31979065629c855083230e041c182ad04e1063e06e91a0831b07140e388ae831315842c8400d8a720b3410985530fce1dc43b781ff001a09920a4d1892469051e0e9808b0e09046e20f8b3e81fb007c3e040478bb610fa00ac2fb04be189433986eb0bf6046c3bb8813104a0a9c15293650c9a1a7434d8039039e117c28f81890f1648048618339066e064c0c88195028e05242b0823526361b243c087850b9214d40c6821b041e005407e872f10da011c3824015891221b400a87c90e8a10ec2f04015808e00520c6c03903ce1d4c3a687370e0e03f42488550831317ec33986eb04be0bec08d88250d3615ec31288130c9a1ddc15282d303120ddc3bf82d12636083c0cb86c90b5e17245668a970e02175a0c4c2fb04be062208dc77b0f0e47a2087c4c7029501ee3ec87cc8027043c27984f500f631640da84950c5a063451080130bee1b0c0ca818f0d82315408d91130c1631845cc8601134d046e27a807b18aa043c2798c59036a125431683a1031a288408d8897002617dc36184ef032a063c360851b134e03d41eb8c8b19b6104463090e3100615a462e85cd19b910463ed8c9087af269c62a8a210bee020c30882bb18c219ac64886ff06d6302a0dac4f500f6043c0c68a210236004c1eb89a709ea315462f84f318b217dc362818f032e1b0407a8411091e0bcc0da8cd7178e46e484a415782b6055a087c4f500f6307c64780130b0201ec27a8c1f095a4ce428889e109e63164647846f08d2046c2788c5b002613bc21386170cf6105426e86e70356043a213c07b09ea307c64792bd09e63164009865f0ca6347c4d381b5178d104607a848f24dd0f5e27984f518b217dc362818f032e1b0423e849518aa317c4d380f5087249ba0dac303157106361eb84f500f613c462d818d09be30d4270811b03690f5e27a807b002613c462d818d09c2046c28a86170c3e462c60584f318b218b434184df186a13bc64b83d711f6109462e85bb0c1a1b9a1ebc4f509e2316c0a989a715720c5468f82bb267906d624985ab1abd0636009807b09ea13c462d87ad02a6046c44b84f318b2063461a882f036a060c0e483a124b1063603d84f509e2316c203818d22ba2fba0c6c4f500f613c462d857b02a61b0c0c181cb18160f5c630859f18ba2cfc0c68b6a87af004c2fb86c3031e1b041a984410d350e161598346836b1c3463284be823713d403d80130a56046c41784071869046e009807b09ea13c462d85f70d86063c36084c3197e06d461a84df09ba288408d8c6118160dac5c341b5802614ac1c2411b802614ac03d8cbf09ea288408d87b718b9046e129811b11f501ee00985a308220e6c03d852b191e0f5c009807b0a56109c2d18c8f036a)) (q (ReplayFast.packedGroup 6 0x33ec8dd462383fe212c28685171076094c2d2887503ae07640ed86230b061af442981f90e8d188e31181ff0a1a145c41d82530b4a21d40eb81d903b6217444781f904423d647b0823f1de1188e0ff884b0a1a145c41d82530b4a21d40eb81d903b6188c42e81f9195e21d40ff883b0a1a145c12985a51096188c42e81f903b6075c0ec8c388c4707740ed83450cde2e7c1a582cb10ea16dc0eb81d90dda160c31188830e8f3c041188f608c4721d41be81dd03b234e47be8fd303f20b3c42b88410e8e133c41291c883ff21d442585b70a1a145c41d82530b4a07740eb81d903b607fc1a58b9f195222044228851110e218c26783730dda160c7be8f35041e1d3a0ffc50d0a2e20ec12985a503fe218c43e86bc83ff21d442585b706fa07740ec874503fe213c439883d10ca21a4376867309e6221443886230e92205c2a4831b229d22160ee81d9113d21be0eb81d903b63d6442dcc5f1e0907fe28685171076094c2d281dd03ae1af443b842b063a07fa425c50d0a2e20ec12985a510ea075c0ed885b114621bc42581f9110a32a4446835d175932a60ee81d903b60d141a186d52709212e0ee81d703b2076c654888d173e212c1b98caf9eb23bdc11a8f7c995321d40ec81db04420d747ac4ca784423eba3a7c74f239122860e59194913f0c84133487d910e0d7443e488390ea214c1b981f9108921e628c850d0a2e144c9d8485383ba076c427837306ba214c5cf88409077228441d886b03ba076c1b9835d11162e7c424483b90d6216441d81d7213a227c38088791092027c6498e2690f321d40ee81d703b2076c5cf888b04423d6478281f903c2220c53d8878993330a4784442ba31610aa43dc745093510ae0ee81d7064610ac15f48779932217c43b835d10f5326664c835906de219264cc87306aa223a64bc21304323c02444c6f92345219e7b8900b041e3c9a313c86711220d74444414b89de52946bd407b80f6052a087c627021d324e0ec8c911c72083c7324c9183b2076c1198f5918bf083c7d642e985d60ba43668c5a95b31bb456c434b82ba0d2a35ec1d703b62eb2351cc5f0cd218bc19246a18d461af43504a7b863a35824f4c2210b6e420c2e8477f8daa1b3453d83468c9f03d407b89e88277189408b873b0efe205c09d8e670c9e03c48fb4c8f842a086c77d465b8caa196c37345538a72148c107855299171b743678662990b085489f4c8188a640ea63fc45d08a2410263ec4c909aa32021a5c1dd03b61a1c1a54c7b84a60caa63bc7c702f931d60e2908d22cd319e0348d9e98bf1bf4331411d8c4e047262ec6f72859316e0cf83948aff15fc6ea4c598392441a629c62f05dd2fd636a86b4821f047403d810e89eb13d45fa4c518de60c649b74c399c6a535a08ec437023930ae2bd916e984f0c3c18d8ba8983f1c046b04c13833a0d22605c343068a0674365839497eb16e49554bf388aa40ea5f7c4511db5036e2ef80da97db18bc3334bcf9e523e941198e5c87131bbc1c44bcd835a1b9a3adc2bb0221099e31782ea81b7036c19882670eb643d25cfc15106852e1e14f829d1dd90fc6821903107e239ba2a8c26905d60ba436a855096d71b543594ae388fa20620ccc35d03312b7616f820889df13bca514ad98b06483a53dc19d072929e63bf905e94b3072c88a4a579b0635fc6bd4a2986be483a512c269039d27ce7658ed1094a3b324f3c5ef088d27862fc848f27a526c624a91c2932328fc5298a51268a28e247fc4d5143d23b651a831b1239229e18f8b9e913714ac2d348998dce12d436448978d5e1aa43734491971a12444b1489587fa104a449c35f20ed21b6309866890c309a4196482f95c6291a414c4990cd5207e29f862d249d206e5568ab514da3bbc4e348158b7e27820efce9103bd204e2b4856b0dcd20061898a688fb70a6414890248fb30b8c9bc47d593de246407c89648fa71bdc3354781895213a230cc5090c3103b63a280ed2115048609087808f9b1b74367866a87b703041ed47c98c12183c28d47c19e8e191c7a547bda0ba4162213c6ff084d1ede80a8ec908c240723d9c62d0c720ca23d6c6fb25811eae7f984531ff91ea6772845d1dbd1e9e11582270f2f15dc1a3478b813610023c4c53f0c5a0eca3c2c4a325590a9e1538e728f0318b423d477d88322ae23bdc5ab0ada09823bbcf250c8a3ca23b3c52b2125078e22a81e2844b0cc4951822487b70f6c20944b98d6212e23b0c6fd238620d41d947558b7e501a3a8c0bf09b51d3e87685d0801b1774141800c8e971d2c3a788c100d2229a3a7c06700ca247a3a5ca4111aa018c4a047458c7228920efc1df1e891c7e97288d48e1f443c2a946c9a5161132362c4af0f111b0e2f384a9089917fe13d85fe8d831bec9c8469d844e03049bb46838a12145430f464d89f2461a306c31d041118068c1827888f311e41d945e18a524b822ecc1c90301172601d93a28b47157c859458186f6045c38f45599366268420b89a68aa3069c1a345358c660bbc178826d065913c63b0876689df086ca5944ad8d024ee2253c6ff092707341ca43cb844e454c01283ca8913429c33244418a0e144430f443fa0f60804287932e88771bfc6b0401586b20052201c6ff080510e627186b8885f089c04993ee88530c743294427864218bc33544158956111a208c6eb07ad) (ReplayFast.packedGroup 6 0x1c8ed475b800e4a2a387c00723f51b9e00390068dbf001c9ad46d9800e4982336c0070cd91b4600392ca8d6f001c8c14693800e41c2346c00723bd1a1600391e68ccf001c8d545db800e4612024c0070091159600388028ac7001c88e44fb800e208a27cc00721c513de003868488ab001c84440dd800e0372114c0070dcd06e600381b88367001c945934c834b24c4a378ac080df001c43783ae800b003c00280ac808724146254007834a001c0218d4e8073428c01b9240800f001c23e8228800f330400384551a9e13e48f88d5b036615942b181a500de1b4436f863d0cd600e46598cec88ab010c0d241b7806645ea0d6c5db0d1906969948693034a06b40be8d5b036e33046978cab02d2034c06588b5042a158a114c6d109f21b7c33191f083670ed427d406f836601bc22a84f70cce34bc14e8229000e1f843ad46678cce33b227bc66709ee329464f829d193513de27b845503661adc36c800718d6330a36cc455036613e414e92f31a691ade22a8667036613e49798cee89ef356c22a8563042a199c037827b09ee354c36c8cdf0d2617a407892a90d6e147c67946d99ab6158c10a852326521ade6ad83bd1122159427c822910c644d438744558cce115467a8d3d053a001c663466788aa09ec8ce8d6688ab1a4c1508d2e850f009411741b3850e1b7c36886650cce13e40db81b3034a06b48f8849b1a450a1e333806f1a1606cc36f856303ee0bbc3f48a250cce01bc68585e904f61b7c0d9856303ee0bbc13a801b243501be03782870d25097e56d81f915fd01be12e86670db206b456c828f1a3234841a38d3d223e32cc6998ca50062356c2b18565042a01146358d350d6e11541de806f0e2e1dc48e6825f12f92b660038cb89013005c86346678ac61a4c14d8d670cce1a4c140829304f607dc1798d0d0a5e1b7c0d982ef0bd2489413a46678ac6199c1798a248ccf0bcc36f81b303ee0bbc36888090cca448417986df036607dc17788090da22b6433384f923e1202617987e91012337c13e8ce695b335c414c8cee944b289456c8ccd0522333a56cc297053a3462512cce319920a4c673489d85f22ed2393c727061e0c244c2472792520c2c54944fb89f213ec6a783bd25d632aa35bcca5026234d227bc7270d6e289427b889d09f2126c5e68611173a020c11480f314451ade27c86b723e22b642b181b31ab606dc0d281ad1a46084c5d64ad995b21adc2b18bad1ab613e410a91f119592b6635b87270ac6356c27c8cb3175a083c8f88cee8d6f2eb439386d10dbe19ac35b8cb30ac6356c1078cec8d6f1b4427b87270c22158c6ad84c30db22eb456c911b0d6d2f3651289aa975b28945604ad983ee325410a8c9e944b1c9c88f8d4908b21a4a393c6d10db2130c35a84f7913a13dc3938c7289ef13dc63e8a25098e28c2512c4f713ef31f451548a3898e1324518859f14591c9e44e8a2309ee1c9a01cc0392921227e00c80250221227626192fc894b129422c8c3a912b145428585a6912301142b1488f9856175a429cd2710a510ae61c842a911b0c743bf93eb05da1b2c62d41cf8dfe316c0e746058baa1812445c5970b3a146a443c5990b42475a442c6130c16146a441c931159e123c560488186fe1c04945487f84a61f7a43ed2e904f105760ae868725d20d1c21890bd0f7121e61518eb290ef0884a22917490eb137c0a985d890e74a9c33148719686251c2418b4890df015c97b486b83961bec0a9907d09c2464a434c0c30055219620f88ca8aaf19ec35945558dba1b3c33244fd8aae13f42aa486380624a9208ec53b1f8901ee03d811c8e871d0c5d4402980520074088454fa2c6153a42fc7cd25b91eee71087bb1e0110b621687728f7708ec778442d8f7610b242ec0d70bba10f242dcf610466390242cd463290a369242bc11311110e1e0e283868c47188c20048558e8a0caa429ccf719e2084c67048518c5a1254973484f9c6e083c72c484d83562f32425c35d15b10e261b4838890931174640475b80761d6a423c0bf1129211627c8c8c908741949c14841863e289223cc53f08f110562f784148bc300dc2f0483d8a4634a20e3c11f038d1706314911287b717041ed419181c2064241dc37b26bd1d3e18593d689e713cc9c447498bce44123a3c4d313ed1af617f92108c47101c26f83e4821721d435e810b10d6088431146bd90d6076c0eb92b28d3f0f9c0c1906b07dd189e05f8412821707740ed810b2276222a311c86f10b10d2e0fc81170c4a50da085c62710d621d40eb81db021608847828e45192221620ffcf310466398a085c88b10d6042c31181dd03b60d0c1a2866f02a20d2c31381d7168a1bbc0ff879b0ff6212434f84cf1139042e0858ca910fe189c435810b10ea075c0ec885503f2324c77b46278c4621ac08581dd03b60da41b98627173e211a311c86b021607740ed88910c460d3c1b3888f173e2132311c86b10ea075c0ed885d0c4607e44438ca9111e088442d462390d6075c0ec81db08573bdc7ac82331c7107fea20838c821721d40ee802903b2076c00e884b03fe188c427887303f21bb435e8b9f068a210c337842b10f2217c1b880f302163a7a35ec84b0c4621cc376887503fe213c0fc81dd03b22194339842b10ee217c12f8f62885721d442781f90b6e0df40ec842b10e220f42a4862520be))) (q (q (ReplayFast.packedGroup 6 0x25c0dc81271afe2ecc1959105155d34c65a28d3108620814200880518122aba889c86f229a143c1d9510f9b762aba698cb45009e03442eb86fd0da61b2c366820504a610c43a88401100a1b8c5579105065643dc0d3812705b20ecc1a38d30a20b3c7c120884ea1ef10bc430c2ef10c20bc287ac7c701a601bc287914ca1db10c43a893390a1e4d8a7acc2151eb143ae11a82411c99438e7d3823b1cbd434e1658324a1971f243594ccb842a332a715ce2b19263982413d321104d430e7d18e5aa18327f480d480983de420428388088f6b4cb491e44338f6a10ca721ce430472394285ec5070a22185a859c431032d12c61f284b1080d42b604c815707c9283618d831514192f962749154941f07e45dd45758aea1a22502c57722a527f65f28a0513fa0d7450750ab8472391a851cdcd0476360a84ecffb1ca608ec7ce50938c72126a648d02319223d22846d4cf1315422611e8e5aa10b08fc1208e50905318bc18f88289d9b0e0419e8ecca10713bca525077844e34bc217506d8c72049c83650759f5208ec7305071a1a64cf2836c2ef05561d12832c3ab075a4176283927ca05b3df46f8821520553e8e8168243046e3e8a816cfed04763e6a807c1ef2102142400c83e087bf0f7491d83dea00f3e7c8559002924f15f40e890fc861b2484493830d12693fc653b893706262b527eccf47043a36ba604d483293608fc12184ef1af52f766dd88530ac641ea502c34f06d228120fdc1fb17ba0d746044be586ce0dcc1ad8be49803454c113850f27c52f6e7ec8c0106ba2f6a7f7c6f90d653f661b4834f17d53f4e38786b7058d3f161b0836d06de283a7d2c5950b3643347024f639a7e0bb26a9c1172492417a6a3cd531a8d23364668065154d3d8623a82289e23025c1174f09951e19cc5684efb903226aa778c48d173935961c0822909ee3592776d1d70cc5390637c8e4104513b4640985a49d9b06e4765c0e519513a4640986889ccf03f48ea46198a5618642d24e5d8b42166469f45178e1e473a286c5170a1a1692697c01f1a5d391643783b29c8304741d88631228d27be3ad844a935b0f4420947d593de1f544d649058dfe241271ac0510401381669f82289bab0c7c44286649b4b24ac4e380f314d936867948f11051e3a326bfcc8b0f9a22141924d75910a198a6b9c3c1092a501a6b8c62f063e31726b5c6f70dbd35a611485631a7e0822077c0ef005522765c4889d1315359e2b58d658d02146a6b1c0f7175918d632686350a35357e8248ff51fb241140068f849abb128497d8498982330344c5848318211116222849a9ab7166c6684d578f92155267accf51b4204cc70247bda01e1ef26a9d0751af204cc6c344438e1a110a6a8c4a9260d353e07785ad23e1353673b86471ce53526342844a9a8f41d46c04d4589da1e042004d4388c2117c8274d41823a0eba69fc6370c66146a25fc70d02ae12fa69ec22f0a2a09e269cc575045134de32b865d045134d6231904c9a6722142b5865a9a5f00940944d2d8d6e1882695c6590cc208a2694c46f0c7534461b9898e99e704dc679464b82264f12324cd110c9640b432490208c97191c32590249a4f4bfc08149f586e627d2691d0cb0b55348637e88851a3f475c3324d19814e028c45c4d15820e480a688cfef1fd619147f3400d8c8e14840064d0f9026200c2d54d0d88e20f02685d087100933ae67586d518b9340e6de8e9f02623dda67dc12f1be133e600f93f095bb150456e4cf5826e04bc7754cf3825e3b3a678cddd28623f9a677c8130a3527ce4f98c46894b404480b8ec9094a404a676c3f5187933ae3088ce98dee1aca673ccad058d338e36a86cb0cc933366d683bb1e81281e66f8ccd140d337e1b483671435303e33690bf09c92826504836906ce289a504cc0f06e6282266ed33306ce0da44e84cdb825206e266ccfef05463af2216c42d1a75335e0708ca899a712843db4cd1a3ae13e2667c6ab0e1d33361b98c009997011429c925699930a6c79b4cc78ac60822662d2e70cd214ac8eb4cc3a32e06e2660c0e100552dfe5bf9264997b1c3464d47358e6a236a248c491175132e604c81b8995f055c25e4cad81ca04a239acb2b083a2cfa01cc241007102be01a8735015d32ae151902499531adc13a4a2188362882652cb8d1732106c5d34c9f896e326e2ba83e498c3318420e8906992b023401c404b8a2201340258021064a0e0c8ff86df00920d0413b4c93847e324611e8e7e87ab055c1ea809c89770f5425d4c8d82b205540154c819196107455c4c6b81320f8a62fd20301a509362db824c98b74ba4a0a488d84d2223202ac5f909aa1a82028c05500a206e261dc0d1037130e619e81b89857105c59f4bcd851e4cc25dac03b08a92eb676f8edb08ae3b9256dc67d0d692b662df914d0825289604b81b8920b18bc9c546838396080a2f2c52b254e1a0c2f185e50c0a169244cc62d092a19aa076c639024e093c076802b240605640dc48978dba14fc31383ae9103220444b813702623a3244bcda90266363a440d4531b5d001e003888090df001c4374891800e46a208ec0070239181600386048cb7001c32d4863800e45ca409c0071025208e00388988d93001c3644803800e225a3ecc0070fb1098e00382628fc3001c8d6442f800e10ba300c0070c01063e003818e8ee3) (ReplayFast.packedGroup 6 0x2744098605095e1a223bcc0d100ea042c03b81b5020a4a342e985d5019e012c8d79197020e49b423c83830372049c93f82e10c0a126c3bc476d81721db2168c2d11c511de627292b9095e1d4223cc25306560b0493c827904c606e41cd8479181d012e06881050baa174c129810b0ef216542cd91d71e6a3dc4815832507063e94687804b221a0612815c7d30cca1a948534f71821646bc358921f10053cd608280d10ef216542e9810b0b3635c43088f350be640ac28880d919a13cd6082810b0b3616548eb83bf28cd1de679a8105251a03442ea85d30be63dc484d83830c5e1b7c409877902a243068d0817c8ef30e0c3b886890ef2054c886817ca1373dc4082927f1e6a4a342ea825302160c9484d9064a14f036432d5065903e19927b8c10524fe17540858f71020a49fc79a928d0216419484dcc6520eb1d4499c5065820a3cd42f9928d01a240ae7d19027807649527d1c2c7040609e279ac105251a033c0688253021601d403b91af036a465c79a8fa3200f0e0c0c74fa3864a214413192a7243d3cd693f85d502163cd47b8c3831bab18bc4098dd49e6b1394083928d24fe042c79a88510896098c36d927918ca130279ac2bb136203641314bb995360c0c5dc4e45a84621022ecc7c70bb1390e0858e318bca347a712d0bf09d1379608b83869b871f3c8af4cdb9026221263ec931152e0bfc5414937958224dca4c948898d336c41fb9326988f1f1c86790db1c890fa61fb83e91cd52b264a981f912e12b1e06e810c93ef012466d49379582522489c945b1f21228e49b88a313ed24de639893718d107064e68acb152e2b440e08c7d22d913266238c3d0992287a03dc07b099a2aba03dca8315822b2c563807b151d2b1656084d31399133656584cd139924de26788a31445099656a893715362b14564831904c9353e41c91d5003e0eca698c70f0c2d325e1d0849a9767135c4e64b6187a21d42507ca9d141e2d824c6cfa11cb208cc792495b984e256c18483111319256e4ad8ba896c73da478f820f1ff12d1610982191df12c661058f9692b70c6c18b895a909f213c71249279f3a394c1198f1e90b713a411147ed870206e23b0cde920321c6e10a8f748dcf042c86546e5906a1b9a369c6d30dca175a349c751076515fe6ef83bb1ff1041608286fd106a175c35e81050dfa175c2de85bb106a18f43498cf9040a094c2e380c70f7a15fc60e86650ec21f1ca1186e5002e1b6484082ab02260d0c860457fa93628bc2bf83bb09fa1fb438d8927008a216c7804927a71e01b40198e308f7b4fc400f87619ae64be235ec5bd0b76081412980d1009e2054a038077077e26c408586e5110a03b46bf41058d2633e41028253020a1af43b081ed18f60cb4155906d05e2069c02b933d06861d542eb86f921811d8635e810503ae1a4c67c820504a6430c3ef865305de0bac0d3819f035e508c02b811f1a0e20cc66a803d277a1d5401582b104d2141c0da83bf0bae0ecc3de86f921d22c6427691c5204d1af6082869319f208141298431247a2ecc200880528461b8c430832b1bca3dc48058215155d0416349810504a61af4196827b06561a4c49394230ec1249e21889270d26081487683bf080220149258b63155d249e12986bd065a09ec1958693024e04143b0c253040a33e44308383018e43dc34e915301a207246008565076a27f479a902b1efa37c429190b68d7b1a4c67c82050d7a194c17794230ec228bc6e98927077e15f464b8e78924f127c49347618d26094c2188401100a1b8c7fd46bd8d2621fc7fd469399f2094c5a286930d7a508c86787c70ec21bf441a85d70dae16ec2de8c1d0cc6353c69883b29a9f1b5c3e390cf284612541d78d31802e1b648408113069227f48714c1d83ae14bc44281ee8ec31a4ca118b4519f208141298c1d0ec133e636690a6983b0bbc17882ab06591d8635e82531b851af63498b4508621d4435e83c117762f941d984950ec12f9600b801f213607c25ddc5070a1e4b340f84a118f8e433c88980d28ec32d14218880504a6100437186930d7a0f048cd90cf040a41b4237846906561d84115914d0032034c91f81c90fa233b23b0c5090a2a15940f88617007e33b235ecb4508622014200875123361a4c867820504a643d483281c920da1af437e833b0bae33e46a046bd8dc60cac55793e728221d845b08c1d14222eec1b381f90d791d860348dde8d272d140eb80d1019e013c66a803d0a0e142472187550766175c3a886d30df21a4c0dc919702ae2f92349c04f1c861d542eb86f9168a335428383b30ea2341c0eb803d24aa0efc3b08bb30a16033c0688253034e1a4c08f907f21d20f642278d3103da4cf440c91f1141241d2698cd310dc647c40e94693834e1d542eb86d303ae094c195887f1a5e32b40948263200e1a4c6a74e43968a3354283804f1a0e00f492a83bf0ec22ecc419820504a641b46e1c32b10fe34c67d18e4297cb02645f24bb399aa142428388331a0e013c06780d1040a094c218923d04561d4420088050702025c99c83b303720efc83689b108ee31ec3ef8ff50f5630f25a2cb45176634c42df93f1003e4be46b98bb31a624f8421894230dba08141298861065621fc6e18401221d2ece69885bf0b7a16ec102825301a2033c40a804f077e501c5a286e503b610c49f88401100a)) (q (ReplayFast.packedGroup 6 0x43348a382290bda1c3c32693cb1e26353c5338a6914aa0d3ca13498d8b3616542ea91591a3e1a9408e4677869226c20aecb79009604141e0807b24fe41ec6dd928d0baa174c129810b176a473c4c6839b08d211bc4d88c0f02ba33948d78cdd0ced2ed65bc887f009604141e0807b251a17544c6846f102618142d5852b05820b240708279067e249a4c6c105009649fc83d825313192de6025810500f649fc83d825310a226366a7898c9363218c5bc498d9b7631f449341ff83fe3eaa03dc04b020a17542e9825302160cac192898d0b2a166c30891d71dda26c43368605100611f433d8205021646bc03d8db118d213224c6c253064a0cac082810b24fe26342b788851362353a4c6c253064a0cac082927f24ba18f41da804b0782125413d842b188e072427692b329062abc67f9019256e50aa351d2b3290511e63ef892680e714ac30b404b8096033c06881050baa174c129810b00e611e41c186a326c217cc4c6832d176a16542cd8fa51a7e1444302866d0cf6057c13b83e3037242543a89310976b01cc129898d065a0414351847924fe44c4329924e931b1a8c2f9936108f20e0c02580cf01a204142ea85d30c5e1b7c409898d0cda19ec0af83e303721d440939310931b11e41c181050baa18bc40986a326c249fc2d5852b0cc612dc83a46a388f20e0c08285d50ba6042c351898d0b2a166c7d28d3f0cda45c467e498d88f201cc12986a3065a041493f91310ca601d434983bf08f20414218807304a61a8c196927f2262194c66846a380e6034402580cf08f20e0c5da81050baa174c085862f0dbe1a8c7d291370cda200c33d839d22e24bb40d992b3283e1292351c25308f204142ea83830c5e204c03985ab0a560efc351468982b605643444989870641fc01581b901d20bc223cc073020a094c192847926c247544c6898893e7175413f84b70cf6047225bc0cf01a209fc927936708de06e425b8604931b094c0398325020a17542e9810b131a16542cd91d720552636082847904a601cc192810b24fe4a3483a85d518ca41924c4c87f124d11e61df84788cef13b40418325283e27cc6d28ced298e262223cc25300e60c9406780d1020a17542e9867710fe263421891d522e2025c76685db222e473c7898478931b0414129804b00e60c9433b887f01a201dc0678cb508aa0e244c68d170b3617542e9810b1a6643348a382290c6247c268bd28d239e2f3c3228ba91f8a3af41518f1c8cef094c0398325020a042c9738669198a18a42ca92a680e7012c06780d1020a174c08580730b2a166c33b83831a7e19b430286a50cf6345c9b085f302be06e433382c905b20b1a68bc0730cee0e0c08285950b36042c69f85d30cda45c42ea8fa51ae233f61df83a119a347c41c44cb5820a48e4129887f065632d468b823719f919de06c810500e6166c2ca804b01a217542e9825319a24d842f991d50cee3dc643f832b124d3cd67f38e55046e3e7a33bc10b0c223bb48eb8d1f1a5619b433d867702be199c1634cd1820a094c0398cb70b3616542ea810b19a234ca6bacd2f037134ce129832b10fe04142ea811d0cfa45c44934cd18c220efc7764cb78b3616542ea85d3021633448669147065608a42f685e3058101ce02580cf01a204141298cb700e603748f14ce7841e53aa672c43125d24bb2039c10504a6012c65b927f0baa174c0858ce71baa3394082810b0baa49fc129804b196e339c6ea85d305ca041408585d524fe094c0258cb719ce375403985f326c2033c06882c705b20b6c13481b90c0a27f40af84b3096e507c6698c3c99cf0414039936123aa17cc946927f20ea042c632827f10fa0b1a039c10504a6012c65b927f019e03442ea85d3021601d403b80731baa339493f928d196e042c2ea8dd50ba6339c17282c699ff389c1fb8f3099cf175416c82db04d206e4409860502ae1a22039c10504a6012c65b85d50ba601cc1958ce585920b962958d3080e701dc03a810504a6012c65b927f019e03442ea85d3021613b4039875105ca04e469982c8996f0e0491c89fd0ef3339465b823319fd0b9693f85d50ba6042c09c86590cbe34ac1728813058e06e42d58157068243c2172c65f092a339a09cc789102635d2039d28d24fe042c2b68c6513620b1c656912b027206e41c086db04f212f4039413982ae31aa025c139004e04142cd85950096033c06885d50ba6094c08582e50ef200ec79a81831edf013c8cb4f3580760cb43588111031e038486c8b799e2629ca3bcc04b04a604142e985d501a2033c09c85950b36009c172832d02164cf40c29071034e054490e86b11e263d8c43f847984c22e52172c2e526c2475424584a107134acc7b742e5821601d403b91af036a465c27086a9020e4bb4015809d247245c440181b9270e18d4094413982720b9406885f321824d84082927f08f104e617280cf01a2042c03a8077036a401c082810b01a201d403b81b501e20b940258253065a4a348e780cf00b617542e9887f0ef22ea479a8261170a2de44af8b970712045c0e281389e6b10c44c68bcf0c8a3b2e1df8ff48ef3476478983811d961a32172c2e5204e0414172936124fe4cf423cc15304fe41d2172c10b020a49fc898928d0096033c06885d50ba601d403b91af036a465c083926d005611e41c181b90ef21544160917105ca) (q (ReplayFast.packedGroup 6 0x5c296927f251a16ac2b688130ea21e24694406f8216281c5ed8b9103924cf434681091a29012e102810509de433c242806f0096167c1298689107243d40e48a07196a3372344cc0f0d462ed2277c105009601bc2cb93632566121602584ef020a1214037804b0b3a165c2cf85d50ba6042c34481b723aa45c48a6801f01a608040e48d3f1c491a26a2c94831545176e7b3820f1fd513be1ff8431036d12ce0858183030a00ec8cb4485820a01bc025859726c606da1e3c3a1074612fa175cd83046637320e0ce2d046e3c2a03dc23d0462392a037c105009616742cb859f04a6042c03d90cf284608140378d3f05e2181413286a3038246bc66e81b683830414132810b0096433c2e985d50d6e222c2cf825325660702132c33f22e107063379483078e43cc19f81b79cbe3cac1198fa680df041403d8205009616742cb859f0baa094c03783ff086207042998265021646bc3518cdd219e0ed4175863d0d4606dc72142eb8c7a0c940dbc27b203237a40db8f2a8383012c082806f07fe10c42cf8253021646bc03d82050d4633741e090cf0b3a165c2ea85d30af6146c38782651a3e34ac560870d038101be082807b07821f1c867804b0b3e17542e98253108e0bac288853f0742047403784b319ba072426f933d0936284424290f28967211c10286a322e2284485f933a80df04142ea807b219e0bac08e866f0ba608141d085110096167c1299483078e43cc259887f00dd12ce08282530ba617542cf866f078e211c26187c7071a13a40dd933d142212161a186210e22338a1e3c4c309be52ec1c6ca97111e2b42175c10500f60f043e390cf009616742cb859f0baa174c085851b0bb645c41328629092a1814623870d267509961298f7080f7081403d41598a221a24259802b02aa43ca09cc1a7013a41fa03dc07700ea033c0688105009616742cb859f0baa094c085807b02720e0c69f89890c0a0f1c0dc8127071a45c4340833f05d60efc0ac84851cf209941b48a96890b47c4993823d1e790566082859d0b2e042c69f84ee82730364082810b0ba61754025859d01a2033c1298597027205641c6d2b300f504e606780d102161b5431a91d70fbe0cac49391d5012e35d203dc07700ea033c0688105009616742cb859f0baa094c085807b071a181409c8989078e06e4093848522e21a0419f82eb077e52842778e79202913be2cf831f10e51216082838d0272033c068804b0b3e165c129859d00f61814085807500ee26241e381b9024e0efc1c494a103490f1e0d386890be20bc21c6d2390ef104e612981050216174c2ea804b0b3a0344067859700f605641e3838d07fe528409c43c78fbe0cac4d84139877e04142ea85d30216198c09c870f078d0e36082810b0ba61754025859d01a2033c129859700f6056442394a1071a0efc09c4479a32e098a09cc1050216174c2ea804b0b3a0344067815900ea165c1298389198a0c9409c83a103490e36195847882b347548b8802502b235941d089f680f7042c8eb8d3f0fbe01be1958fe480970414025806f0ba6165403d810b0b3634fc3369171181e0e3455182050d450e36082804b00de174c2ca807b0216166c69f866d22e20e0c40186050cf617547d2839d040a4bb43518aaf04974acca0f4193840a36ea037c10500961f1c277927f00f60e0c129893700de24dc082804b284613bc03d83830baa174c129857b28b224a45548a9314b62a740e286ef071a47843cc8aa10eca1e1c2428605217e283c3378a8903ee08848b481930495121603d86390c5e041449b84ef24fe424c6a784850711283e17890bf04ba2a24110939a926f0814277810524fe012c351883927c64752430c1e1171913be03d804b078213bc10286532846314c24d44ef8096041410283c124fe01ec129942309de1a8c8b88d4f092a18e443044ef820a012c3e3820500f61754129810b09de0cb449b8cdd039205f4084810718bd24de129810502161754025807b040a13bc19694230f8e0f041c1857b21260bc4302826b055a19bc020933d2406034c0dd8aaf15a22ecc8b78a9689df508c1e083b524fe0e0c06386591baa125432f82f12256311c0e484ed1262020c5608d63126d0d3ea539463046e13ba03dcbb116f201ec02581050baa094c08590cf0f8e263443f857f069e2f7436a8a0e869f2a4c54e8261086244244d8834f15112ec6129832b020a2de42ca810b0b36475c507c10500962de42e9866d22e2303c2cd807b0baa433c6878aa321de303c2158c69141d2de6082804b24fe41ec5bc8dbb00f6094c8678bb128b2303c66e8839039243d25d8ca9d176209842188926981f51646078ccc96f3012c8678b78981f08c4a2f4bb595520da45494b79820a094c195810b0baa49fc1928bb516f2196402587c720f601ec6078cb700df33740e48d6d00dd32dea2c8aa2981f012c3e39483181e32d6666823d2105303e08285d50ba6094c5038bdb0392303c0c14b79820a012c1298325065649fc83d807b16f12ed632b8cda96f304143e385d504a6470c33186d516f20ab41a3917107121a8c0d24b798f8e4cf4163912b10322824a2c9483153d01ee03d804b219d29561a080e904f126c67288f1d04663e6a0aec2290c6a126a03dc15d00f6012c082825302160f041028dbb131a21fc64b859b0b2a17542e9810b196e) (ReplayFast.packedGroup 6 0x1bbc1a989db064e1b4c58b44b7929a0dac4854437835621340a88e90886b1a4c21a86fd05e601bc0258437096e1b9432f846916562b944a386bd00d21afc39c833b0bae3fbc3de8b5106d60d4c4ed91dd162d1ce6037804b0ba64e644448b5106d61bbc1a989db064e2c5c0e486d381e2080a35fc04b1686197c37e82f302161d442df8835074e15b4a4480f1064e1bbc6ad8b50896f10dc10284350dfa012c06880cf0be6013c40a807f007612dc32f847108d22d0c89f8ae503f21af45848d2b03720c7c3698744896f1bf42eb862d00de012c06c91c304521a945a8836b06a6276c1018b16886f1a4c21a86fd00de094c02586bf0ba612dc37286590e720eb405e89f31a9622245a49375086e2d4239cc5d300de094c02589471692071421b8b510cda009c50046e580962cac4a380691bed12de37e84350d7e174c349806f00964d8440f92eb0ea21b94572894716921af40e28437096e22245a846e58ba61bf4037804b01b2198c4a38b490452071421b86a516a11b4e1a087708d7f1b4c19d86e48d2710d402584659656251c2468b42886b012c4228ae50d7a10d424a83c1092a1a4a21ac2f3086a197c32c804b128e2d241298b23038a1bf4037843716a2119419d86b288cb01bc08582530ba619b440191af140110de17983650dde2be41c7831f0f3a370c58444358096251c5a483c102330464129804b16460714037810b00b601d403b813f16861ce439d87cb0f3a0e3c35f86ef08ca2d4421a84371696055c33d84c120fa10c48848a0097bb042c8d74845809611f457286bd078211f4025869310e11af61c18cf703f22c22349d1c30c5a1bf408583a107361af42eb883f108a33ba037cbb100de012c129869314b63f92439c873042e084477b48739b56082c6de469380de21cc1028692976b2ed45ee8f33042e37ba5eec219043a36aa5dacfeb1e3a086c6ee4b6196c237bc1088f7a96c308741098dbc90e701bc43982050bb521ce37e92f11a0e12222edc5db1e3a3bdc1098f328bb7176c10c820b1ef51d86025894480df01bc3b040ed870603b21c6c3f91cbd01be439806f077e1282037c87304a60cb4037942900de0814439804b128a53a2037c04f040a033c068805b10e60bcc025810b04a601dc1958bb525e23354155901b20da33e428382f1071a26241d9811503a62d840374bb590e6081402593a529d121ce4398761840a1d82439c873063e081441994a093e7012c9cc44b7896e27cc93f4873976a0bcc129804b00b621cc5914bb5809611f45da83c1040a520c0f694591bd240644a082151a052ed623e86fd176a2f741c1862f063e2ffc37e86630ba6167c38792a697ff1bf43318bdb17bb20d435e85d697b71814409852b0d4a16aa5dac47d0dfa042c1299217176a175c97894a0976b16ec2de8d7e9763012c5264a9d99ee2a74108820b19392de62cb859d1c612c76a1182ee953b33dc651820d19c12a2679090010436378252dca5b164a0c544a54a5b862e0c6c49f4a1180764f22507ca3f123e0bfc51d42d583f20b54503d41d1a4927f68ac862b18b922162dd85bd110a155249bc1f720f6158e67b85629147143c28a863b09ed21fe4a38069149921ce4a38de516111e1e2eb883526111de625784e4870f2b9459f85b9070d1a265a88947169e2d0c9f289da890b08143a2438d809620721c3cb5116462b945268b4916122c5c37781f9272504162638b4a80df250c1c38b1c8097012c0829111007e0064978825323aa1f1c037933d22122804242406f871a041402592f128461f1c888801923aa1754129852d03de00fc0eb848500de4cf44fe834306920aac15982690ad615fc68f87de890b0e34082804b25e2508c2ea82530a5a07bc888803f002e075ca2c8485218e080428786891ec60acc68f84a10c921de2344c485020a012c888801704020e3429681ef063e1284082804b222214b40f782b925e251643444779954e2ffc4cd831519e11a2601f838d0f6e308a242c10500964bc4a2c838d0ec22a8a1c6c1050096444400c91d5071a4bc43e38485221200fc99e82531401185e2908cca894b3a9c738448580960414888803f25e21f1c1c6933d00324754129852d03de006c0eb848513fa4ba41a184ad06920aac15982691116338c1d087df089e0fd4504438d8096041497890cf0baa444401f801b0032174c296838d0b3e185c288839d074214fc08e92d91a1e19eca0f844f0949185e30b838d0096041497890cf0baa14b40f79111007e174c0eb91471f4a1c3c35b8c7b0585185e082804b222200fc9788205078200b42e38688871b012c0829111007e4bc410283c1076a14b401685c7018e0e342888689203237a47ba8ccb0a42185c80e4689876a031c34486930e3724c4388cde91fca04bc76446938d2637bc7bd82111fd51a4e38d8de88d13197c6f490191eea332c290901c871b0414242859700964bc410283c1219e175429681ef222200fc00b85d303ae146c38786b705860e341d9906d092a31ea1c6c04b020a444401f85d525e2174c86781d70a5a12142cb851b0e1e07bc35b82c307821f1c99e820504a6171c05f9079108e50149ba8d2b114637a480c866f1ef208541c6448580960414102852d03de444400b927f0b5612142b6906d0d2513be7b482151bbd1216025810525e20f0486785d52222)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e1629588130d4a16924adc95b17090f7642b83dc95db2bb449c831514712e164af831517092e3ea0185e90fdb03a407287ed04e52e0e5d48b8314d615245c74b838a9a2f7a1f1c85707c525d617b8974950b309c17c8a84927f0c3c184893e96ff1bdc6764a998dee19924d9c9b3169e0c4c188891e93672ea4539831b12c5261e5d88ee092b70c3c184898680df1bec037489da7b21c3a42bc5711a711c5638a89b2889312a422448018ac22dfa393d35d123d154e2a9852322f10c6642b8727113a2e0a186c95b061a200418c93d09003200454c4ced8dbe331a076c0ed03ba1d12675c44910312e8e2418ba299cb2bc4521830f128533862bb85731a6d337636f832492af0c144ab4cdb8d621862661c3830c5e204a5c4c5a90dee2e243314cb78dee347a65ac3831c09328e1f38c9d89da0fa264ace7b02d23b9a647c113100531ee225881898a313840c24bcb86360c0c5e54a0f867a34f205cc0b9141d30164d18315180930d660894c7034902e605c8b01060624fa20fc8f7186a107c6244c419a8a101a61fc431080128b62008d51080d288650a8a2114590bf617e945c886b1bdc21a41a3834605f260bc50b0b492ffe5238a53123e294451d93df13791d9e1648767057d2fa663283fe90cb2b344328ab89763414c231904a971314ac35588130b4d2df687981f6969731045568549187d278600d91229053147c85447578dd627820dac10b03691a0629f87568c97009c32541f5807e07d225dc6811051056e0ad84ba95b71bec56d41cf8642073a445c10b111529562f88a548ac7166c2ca810b0a3507de0fb856284ab009c12a44f586fa13d24f0c30713c105560aa8d9c9693123c62847d987061f62127c639049d1e3e1af878e964b4f048fa4ae5821651d2548cf8107da38ea543c4d714b713445184a0789ae288a500c26d057d214e14e829f1d8d1ea61f38d0a83a7074c82344b18962350c3d444b1a08641242318edc86d712c420042fda1760bf21b1c36310a60d941b589ec93fb0c3c5c4498f86120c3c4c749f393e60c2c184893093e7258c18a8a72913b0c544ae487f9832300c2688c0c85db0bb49e0907e894b227443f43e987d212924e1c459208125b618c89c2922f143c00f90c6913b423418a831b182d21fe54b8acf063224c242bc72714d5214e5c4837114150d8e5188c1906c62eaa1fbcff707ee394a428c89d10a2258c17a897090a30bfc1858b7c908b03a40dc482984de0d1217ec98705fa25b23e7c10b24051ef637e866486a30d443de47cb98fa1e621a8ca8706d60d4454847bd93a23dcc4e144d789a6135c639479995a224c45608a9727aa27323b0c761122d1d966268a1f27aa30f23b0c9b712c63bbc4d546ef9d723b3c797828b1fa10d4e6398bf106a630321bbc6ef26060dda3a8cbe9091a2fc239cc6b90aae139a379c917142a123451146e587e63252369d04f227a2eb235ec6850d911a2631687d28c9b0d945294635a72e252c9e88b248bcf166c37c9147219a19322dcc947169e0c6459144b78c6a08a2243c7391645119e01f9300886f41ec82e8200886b475c77686a50451104602890c687af179c1634387896e24fa193c153086d094e5a7894716122d44595841115c909460fc8ae882332c240fc8ae480972cac025894681730c5417e893a804f009c5d8406f8cf608a2025c4871691009e0258253164602e421a806f04a6012c08c8027064e09444a38b4f15ca2cac50089db0de60f5c1b18b0915f218e49f64327804e012c39c806e804f02e408c804b04a6296c21a8251064e009c4a38b4f15ca2cac37983d700d215345848de3024e4e641528888864f072405c81190ec2012c1298a5b00de251c5958b5100d20c9a128c1190096094c52d8466823310d4037804b0216094408c873884a31bf436c82510cca1824307919d1bda214c4c685d684a31b844c68cf882331bf405c806f0096046418a830905fa1a2449c893b114e20a208cc119017201bc02581c9165621fc36941198dfa10d4025810b04a611f433487cd25ce43e441f85d70dc218ac314862d0c5e475c4c68c65298e15bc3a891dd070d02e6129804b1646046421a804b04a6296c5a78ae5128e119c37981c507360e3c59f87990b7202e43b2825103ee07e43298b088233012c1298b23086a01bc025810b0d7a046439c86d915f20d8c4ed46d993fa33aa35ec315128d046621a88510dfa012c0858119004e1af41c1862f131a19942b285d70b7a1f2235ecae516922c2459f81f9140e47f208cc845086a2144037804b0d7a251c5a48b5102320d941a98af91c8a2c5a35ec43510a2012c572894716922d4458481c50dde07e49ab838e886b094c025843516451a264a68353127910d621a86890ec2094c19586bd07060cb4037804b02161b6437c811310ae175c7d283a727311b6617986e50db11ce69ca8b508db30cac36c832c8dcb016c06886d28db31284242820505561a4a369c947064e2d42344c4350d7a1b4c129832b0c720cb40378689022619b45004689886a1af4369804b0d111b4e129832b024e0e0c196810b03921b4c0e480cf00ea01dc66146d3a8461f1c069817d0db202ec35fc107021200aa35ec43505e6119e0258b4f128e2d2437981c5071e1e743e784668d274ecc6478f8f041a3d1a21ac253009610d4591432786d6) (ReplayFast.packedGroup 6 0x184498e85a50e4e220435088810cd21844436931d00a11c9e15a8bb50f8a0d743a846a1826e04cc10c8d9e8aff33d47624547809619a430883c11e2d1236616848d18dd12464418491009624c409b81330cd218440d28ad10c5a19ac37f8c7d152e229c84a8369262e365a248c04b0cd217dc30881a50c5a19ac37f8acd034a24c45608ad1152e12342c181c5287e0da4551879b06ee1fec78486a1098613541cd89cd18b221921dec23719e10c4e1898a728717309c56742fb871624d417d892287170c4c542430991164b7217cc9f313fa262a17bc93900c62342151cda91bce0a341518dd719ae3652154c62d10e10746896862680a32ddc1188bb480970f04025857f009629340258af900a2012c7fa872712d21a5c37f8bec80a31194025c2f714e6012c17b8e3d0552014459781d1004e233449841d1809601444ae82f71c7a0aa40e889351266151c82d829905361f0415e8ee883a3012c0288313150a0be484081ef002e141c0e883b085f3014402582f71c7a0aa43ed42f78552012c17b84911fea2ea44ae854d0922380c10b821115da1f0217bc2a900960bdc5c18ff485ef012c24542a980960aa471e8aa31512530a154d19d00960144154849105ed0aa6613895d233a0c440f0848b137222c46d74051a8f6012e3348051009629cc028804b05f104d618c910a80a33fd41de8aa30cd204d4261919d0f9a43e46dd805110c20c242fb88810552266437f86f7130a2e444ce9443071645ac8f640519b762a740418bb502f210ec0bd805116fe2e422bfc94513663fd209ac57f026a263c2458969151329cc4988313159d25765748c2713360c444ae498f826a51ea18cd08b21dd04d62bf919d0632263c09a8a4108ca2a2209ac98f0afe467409a83098dfa2a8c1548dba826b263c18c857f233a04d45448aa2826b263c551898f10c2263c09a8996855343e43e686df126d04d62bf919d063236a44c785f7026a04c46168b8d06122ff41b086f505520e3a619c62d25cd263e18c94c306320ef2213c6fd1b7643e42134969a33a0bda18cc57f1866012e8ce82f700960c64184cdbb21f2339217bcfd9042e0864701404b85ee012c57c81d10d2d0bde17b8ef112c50bde8ce82f7061e0c246dd87cd21f233944b48d6b131d339637f8427884e24da4c7c98f06de2ed2619ca7305f324c417c8c33084e2a0a619c30b152d0ef66ef83bd1ff12e0e4d989b9184e0c44597899b1163019c45848cd86262332597ce0705320a6c6d782bd1b3526e6613802703c20c444cd89b90a96380c7a3821115db20247c74ae9965e2a9a49dc6ff17051dde57486978d2e0c3c17b893a8d2f247c17c8a3a8aff19a4a3d86690d2e15fc3bb8c33128a1f6c5764c33986612445d486490f8208f473e82190c8e29ac1dd8e0698671f6c71e8c2703c20c44458899b00ce36dc14a8daa976703a41a44ae9927228e41818ae897071bf412d46978afe1a5c3bbd0af03dd1a5e01386690d2e33946d289451c7a2ecc5da81e1039a0dbc6d48777222a30cc03489ba8d2f009c18681cd1baa44543ed8ba9170619243e0905b1c06415c34b82171fe11f6e3ed8f2f052a3d2a66cccd91e3936967908fe7053e4012672c491170640025d9cbb31c792bb649c8c27147124fe07282768e4f2bb449f87268aff19a42bf47619ca23c741208fec8aff1d842bf830d19ca25145448f211fce401414f8a3899cb0c347fa8e3d09222ece5da8361286915fe3b0857f004e073488a85a9176625146728a891caa3ffc80183fb148533963b0857f004e073488a85a9176625140e98ce4981336ec5264bb3992243f471e81d1103743bc6044761a10207bc01f852d0cd2061435c848b1fea206c613876090373fc440d8bb32085361e6c38deb046e37422bfc6691b4a15fc12c87011ac237546e1874b1b0e38047038deb02de0a544e94dc39b8632426ead0fd1c7a12440e88975984e0c444ba4dc389160e2441c88429b4b19a4186857f9b4a36f42bf83f711d136f66d48ddd047a36026d2c74b1b5237746f3829f15f13676a6e94a09aff38840b48e8697e70dac02444f5837a13d25f7c28b1f9d117e5f9845f17dd2fce5f98ede9adb3e1479e820f2089358e2038401095e326a6adc1df173935461db8e731e8209048284c178a2a305a205cc5508162dba620c623188135164028b368ecb1d944d04d43884a506a169c2d3209a0fe47384d3d8bae20d49fb4d398b3e096a0dbd2b3036d224601d817b02f222423a3c74714452e9e20b8c54922b2e545d38417173103de07c80f7122934ce3aa85d68907120c61e4d3180ee033c3f04d059a0a3d12694cf151e763c1c06d8f3888a7114c7364d059e7a114c79d4c4588a6404a241cc4509062682548ca911a0a0b42692c32702f9345e80883ed1cbd34566858e7102da3862685c16f02d23b7a65ac6ab0d4a32d2682d327041e0fb481a4d0384aa095a67fc7870801091e053824699fb17542ce8d30879f0e741e7851a99ef069c6824c91a02a32441218e2a94cb055c2604a0994122d0a4abcba912ae2ea45328307124133be13b93d90ee12c369aa83031619211601580e581ca21125efc3bf21152eb60138c8f0b51270e1818bd88da71b4c5d6846313850ce619c892a92af0c6c4ab4b2f94d60c4c4944b2d94822cbc2a48b2c9763386477183f31db1)) (q (ReplayFast.packedGroup 6 0xce418682fb0b2e16741ca8d3f282504e60d7813880a3340c0fd81370cfe14b4888801923aa174c2ea80d90ace280c1ca8d61033e01444f98aaf11460f02028c61316c2084411b805111162cda028c53f05de0142108cdb9043a08447af467f83f604dc1e085d50ba6036424d8dbb0ca626943ef87671ac22abc2ce867e94ef27241b98abe94d3501496c49fb9ca6032c6ef49b98936269608583a10bcd19fe2cf87d10cfd264604a81b8931f0e846b384b69147126c33fc59702160e6c1d084b710b619fc44541fb826e07ec1f3826107ee15b40aec0d9078217542e9810b1146166c354815c914713b4151cc1f1a0507ee09b81fb223636ec4f9911b1fca36ec06c85d50ba6009c28b82a3132226946de8e530196233a151d11b01b217542e983951ac2067c6dd8fe5095a3c4c35b82a31116271c1b68a42854736ec013853f023a0bbc13282a31f3a394c11b80cb118112b651c898f14ed07ee09b81fb09de27ca0fdc137078217542e9810b095a3f944fd927f03f615444dc8dbb0a5a16ac6b2846f114527ee06c8137078217542e98a690ace280c4fd4a69826e16742cb80d9078217542e9810b093633f41d084b7058217c444544ad81b204dc1e085d50ba60e546b0819d034212b4888852d002e29a493f85ab0ada204c209943a94d304dc2e985d501b235841ca819d095a159c50189fb0781280e35b870f058512b66dd8fe5140612b44e38a4306e62ad2501cfe522e2537a256c3c1095a27ea4fecccf0d4a04742b149fb992e222a1b0c9a515360d8453b49f38b3e2aba4dcca43152a0da455a499b939a0dcc56848f58f520bea458ce5f1f4e08ec80d47c18fbe1ea6329849a87bf100495d836b069104de09b8254870b32b461c413799f21c041ca8d61106a06ec0ce819f05de26e41c2813705f61ea21e9c28905423aca09bc33b069220d44dc85d70b760f0457283d3026e0f841ef801f1a6611a427684bc826f101c26187a9004e04dc3dac051149904de3da80f1116204dc3c7c7c1126104de09b90fb06062f645d789fb16ba08843c748b18c262b444cc8e5e8f6b1ed447a8931116226644cd89d091eb04dc87d88b1060625d45ec47b58c262b44498899911611ea684e84ef14990f4e4028401166e0f4c84e43858e02175c2dd8395033a20d46b0833b0782009c21891530f522f948cd87b5070a10043d68d3308ce13b423486d3155a287447a8b35013e151a4dccdbb042e26be0cb8a4c842f10c43d48401042e290a0fdc1fb268116367ce8ffb047215847fc8ddf1ed2147c29c858d22c6425a4d2c36f06d229a24cec3951a05266e04f88ce93330dcc1ae89c092af0d6c5fd48b19162255c67d497586e60d745014957916204bc85142fb85f625d44ab477d8efa2aba10bc217155d263e1b989be930b32f425b496b88fa012a4b4cec31d3a36521fdcffb1fee0fec72947ab8f563fd20f5c527216207aa4aec2c124e20b2217dc2fb12ad2536a3c8c228e1b1c34274477d8efa232a4a5cba9091e258a2a5c54b16a524d64a68a5306062c3a45dc935014e028c45d4935943a027c47a476b8ed64602499c8c5013e27121d5d2bd075524a60728274922f204c31c83b291633aa470b823b1da9229e3808834842f085c0fe48618f1600aa025c04b10c22932432c39b14912186430804b07821192154c2a900962934430c20510c10aa6025886505524b9a432c04b2749014658681371295012e02588b1084e01444329425297e08dc7db4865809622c4213886500a20e246c39111007e3cd448b821d114e0f0449448a79e6a229c6c349179cfa408411b8fc09163014443688b08757194c1d593110a7e0bba466d1d5071122c6028886107822a8a453cd4719e604bc11b8eac9103029c05188b490cb01448238e6f04864052430d46910ca21846e0486d9bee0eec8224865842608447014861843a08447c7477f8efe24a223fc30306362f021e9c3d308fe2acc1838a7e8fb71f6c4308fc3046e408a430c24304763ea23edce491cfe08e473047d7819623123e0ca83060e2b3a3bfca7d060e2a9a1c2d23d06760e122a3c5470c27532410e82111c7d182e5e589aa88ff0f4c18d830317890f4e1e989a480a3014423f4427887e340c4469153122e089a1e9c13712610ef603188f6826f0c6c1de405180a2042c02586fd0c1619a43088613084e07c486e82b300364b9c87c862d0c5e475c9438c3523160e543bf819d247a04dc4d5845f09da13a41e984c08c17014437e810b0096036421386690c16184c91f8ded002e4b9c87c862d19da0694277c4ef1ff1109e02892e70c5a06942138d028ec325ac182899a8ea308a408e863a8e4f005c3eb46a1894e340a10bd44710e6085c1218d7b0422388210bc20b042e09046be4137826e04cc3508d468de715bc37f83951986304c30042eb847a0baa2bfcfa11b9608547ab45479cb2360410a8e3683fb07f43b090891e4d12464cc8583133912360728278878f0f1c894405180a211fe1e0848a877b0c144b841fd8ec242140fe4051809619a43088051136e26ac1e0899708fe26bc316866b0dfe262c1b48c2080a3151c028858307821232028c5470cd2124402583c100a215fc86e8bb506e61bcc8c5825680a319a4308886d263a014486e8d47077a04dc09986a19b2608dc6cb43bd877a2dda028c86d0cd2) (ReplayFast.packedGroup 6 0x27253ed1dd27b506c652581b1248a29f257fcecf19563cba4f9c9f31e8a14847a04aed8702359c6954ae9839612ca2c9c625022e164a556c38104e126b60ab87a4818300ac06089ac954f14fc8cc4a9d803600ec67541319d9204c46f44a9b98da3132544c0530189104e1c186b72396104a542c1cb0369240648088fc920f0e8c0da4901920e131c48047118e222b0223cc10908f1292e84c84b689571d6c25549b9855a2c8230ecc8f0d5e1b82264c6450c05131644e861c883f13142644417882e107a481c1a9034205f2451c09525b121b6525886c909b0b6416d8341109a06e2106c8a3053e38341068f9691470a7c10d820f1b910a2645189b90512221477982151e3123ee6ff83bb20a521a66cf820f1b21105e6a188fb082e240a060c0c110d122d63668bf49103220445a494d929a1a4a2dac5b70b6a297a451d4831372228a53ec6e108f529d616888c31a2d292e1dc83b71bf505ee0bd81790371292619084a0947f28fc1988858947f37647b2820d1e2912ae89484ab1ec22632512c09d0b59282e322949290ab0ab442a4a079eca3dd47c18e091eb50fb681a83ed1ce5117622e901694073cac7e7828d203917c62f891dc868306e41a0893e93f719ec4f349f38a52148c82949d794ea29bc20b8a6c93ab2df4863496b92d63cfa4dcc285053e376c10d8fe2934b086c47f48cf9b6223fc22b821b119d266e6fc8f3f0436412a4c9c0cb1c4d26363ad91189093112c9c68d4881b73f6c7dc903b01b640ca38fc71f109125ae6218f4488af40f422b905291ff37d422b8dfe8e3f31fc38f8c7f20911d1e47f8b9489931d1c264496993262a7c03188ea88bb405422e901c868b4ba4a0a83449093410c424904e868b0d141a185ef26e1134e9bf8c02898b132426284d3145524d65418931159a2a5c08b8c7490f721ec19549339462131c51548f5a4ce23d248eca071879246e7a28dff041a3e2a485c2ad0e361b4a47fc4c5174920c6a0a92e9106123d683d8e3514aa07da467cc431145230e142829f1fc1228e6db8f53042a3c0a442cdb70512369a440c8cf06be230a41fc27327b2218a3f6c3231a051ea63d48bef1d911ea614e82851d6d1b8636a86dd0dc212da3bdc56d18d51d9e3f682748eaf0c74681471f88ae40e238dcc5b2485113608e851a87af50541eb844c8e232b3c465893115062b440e187568de7322c65481de8d2f0c5c48d433f86b60dcc5f542878aee0cfc14386008bff006c012930b03e10f262ff83c9175119dea6c8e768c9b032c665457f89aa27320fdc1fb155d121e243857f18320dcc505457f86d20d9c518454791fe3132244c933148111ae235829b05063ad2235ced705023f521b0c86f0372024c01543518126289210bc217220109961a8826512210d461b38d1084cf11bc3a842179a321c7a0cec46b1045043e51d8a53147a291c525810f149104de61f8dd282470dfc2f24051826e014437e819d04ce314c317811f0cca4c142f483fb254e01440ce86fd18a6048c3298d32833b067409b911b033a04dc02886fd233a12220cec351026e014437e810b1b7621441bf804b072a35840ce82170ba626342a3836119c619dc2188ca3155d151e085885106fe263437e8b78842f04dc1a88dbb0a8e014437e81971b7620d410b45478d2e28e21fdc58d0cd90d8637e865517b50d46028896b02160d441b083fb1a3a26321fdc58d0dfa15fc7fa83fb0caa1a9c266c0d904510d861b0835107ce1334296877a899b388c1a8436180a2042c1b0862900a2151c1b0c351026e01441b083e70dfa358427683f686a30d4409b911b00a21bf41a885d70b7616f460e855486a301440858351099a18a606c898c8b1b042c2dd85bd1aad0d4609b835106c336ec7f283611472193451f435180a2042c1bf8351131a151e2a3857f99c63fba2a3c6fd021618243078ded0bad0d4602886fd1ac236ec7f284ad06a2290c1b78ab486a3014437e85470cca1554314862b11160d422a3c37f0bca13362e38dbb1fca0d442df82170b190d4696e8050826f04dc02882670dfa18bc33282b3056a35c4629819f072a09a46dd81a702fa0d4438d413781b204dc681426586d22472108cb2109c904de028810b110a1bf41ca819d099a04dc97d866519c618a4315821112ba353c1a4421199c6444429685670036347c37982c2826f1334028918b0096042c36c88850a56196c2b58d21026e0844526805102162214025865b23161b6449882650ace266c38842bf813e397a132c1b723aa09943e882be842336ec1598bbb1816084209bc10b00a214ac2b58d21231604dc6dd94c10ace2eec2a3857f046e276c0b489688cff22044e3809f118d133602883398216221496e421196c2084449a8339060627541af8afe8673242c1af893c8553275c1af8b1083d715840f542118c262d8411b8210843b128402541fb8846232a028c05109420aa20aecc81154504de01389fb119501460fd83c111ea04dc02883391a0614b41f385d50ba60dfc6b091110ace0064501821d0b2a158c0ae839d07c20fa210ec3e7043a16aa19cc1fb094a0f043d4813701b20f042e989b900a236ec01381370baa35840fd935111020f9c2e9928d043a16ac0ae883f07d2257421892e91cbe1334440807b1c5908761f3856d1939014602881fb026e175488d810b1b76))) (q (q (ReplayFast.packedGroup 6 0x12da0d8c35307824bc45bb81ff0b36165437c810b058e14d42e981b08a6b0d4c5bb83c125e20b1c3ab804f03fe1be43aa8aa70cda03644f0860087072e1c215435383fe1be42e980d90b2a166c08583279496126a134cd83042a38e20ffc26916ee0c9c0ff832c8683077c3de81c115f107fe0ff8e67072209a402785d30baa03645bb832725e203f44f0832900f20d8416d82d90c0a0d0435b8d2521220d4a1a0d28d04ee3494974834104fe13ac26593f507d207041cd8a9d16690d860ef84850e862f12193c757065607fc97882c70eae0dfc38080fd13c20e442e991d50c021adc9748fa306a613ac26581c1064d0d4e445839d10b50c9e13f84eb07d22cda134c3bf03ff07fc196826903961c041bf83290ba60814193826d0c720e6c68683a30e8a227c11480c50d6e0d02193c1ff065a1c0413482050ba6072c1bf832904da18e43a286b71a4909b624d83c084d307fc04181ff065a0ca488d83c104d2126c1d0846904da1c041bf888b040a1d142e986b684db1b4c48e8d5b05ae36c4560426983fe446c1e0810b008213b42ce83fd06c1097e5d9836f13a107fe1e081ff04be0ab4102887a84bf097c0c2825f03fe0cac085826903da0ab43e883c1093618e41d0826d0b3a0c9c445426d8782126c23489a507d230f44cd8aae84d307fc1e0826906a60cac24d887b074209b44454353821607fc19582690b3a165c69f825f078243542a18ef51116444400c849b064f0e6c221822284d3097c0ff832b07820bcc134847d0eca126c1cd906d1b621df2134c38305be3bd429685ab0ad6181212fc1ff06560f0412f849b0742343444582050a69097e0ff832b078249fc276825f064e0b1c77a82690782126c1cd84690efa520ca668352864f0cac1c1849b10aa4524448425f8a5a437c2d589030ada136c2ea891683ff0c9c0ff825f055a1c041bf83c109360e8444585d31fa5097e12f83c102161c3483381cb09360e8c5d7470d864e097c0ff82c70b3a165c1bf83c102160ffc24d87d107420e6c3708cbd0c0912ae9598f2a84bf0c9c1e0825f055a0104255849b0396241a255c1ff064e097c156804107fa16741e0810b06c3126c1d083a308d21d3212fc1ff07fa0c9c4f9859d0b2e0c74877870106fe09ec1e0810b058e03c41c885d309561c3424d8107021205e4686898f06c21c44a4186a31a5228fc95b825f140d1c361bf83c102161c32193c1ff0b3a165c18e90ef0782042c88882ab21be005c00c832723aa26144e9849b173e11a446589e515ea2b024f2c8a3168631cc5f8835d1eea2f240fc8b6e919723f445188ca930b1c041bf83c107fe126c1d0839b1309274e08583c10b3a005c19385970e020dfc386c49b07421c3425b48a3a91232147c84327a62a11a43aa41ff863a1c041bf83c124fe4a341c885d304ce16ac29688a303fe126c2378327030507fe87783c109360e6c234877d03fe31a44cd8db1029605bc50e48a387820dfc380831d251a174c133839109da16ac296928d24fe0c74877837f0782042c5c182ad020e04240bc849b09ca0e6c686889116420d84451877d03fe2a443518a3f1625099e2b582671025245e1c1927f222214b400b89170b5527066d8814b29060a240b789e513a60d744f84015947a294c51d801514a10d561b683551381116622c8ff28aff15fc5684a2b8dd61a62265ca9b143e28c42658a2a90ff08bc78880931ae91d9648e887f150e1d924d6c8fd083231523decb9d175613445ca474d935a13a227ed1d70f79115e3a6870709fa115c82548538de21bb451a47a3a98e532a14bc26105a208641f6429587fa1e942744291965e0a5c14a82911e9d0e065ed88531e260e0435b4523840a0142289c7a30a46497a0acc51302b12f6e8ec82928f87037c3e14a0f812e283a372c2410dc920a61fc882880df0dfc03745738ae645325ecc099193d288e26183ee92670774660413b860e04ea0acc50f02b12176147885c8dcf1bdc37346d982161b62269c4d3181916ce4998a228b6316c42d98504944b28947344bcba7e20a1a5e2c38915f12f067d382331cbd28967d882331e6d214e14993531e2518361fa8f91042644fa08dcb4d0236236a0ffd483176a016430641c190a607040ff41a7834e06bc512416d94d205bc0b68e14977752a46d54b4786da0dc45a34bb386e20db45294ba186ae28f23b8c37f295a2b6c37d877095eb536c065948893d72bd44f5837317412ebe8cb818284e709d45d98272889f06040a68153089d1b3e367839494d33af47f4816b1ca109c607082708be3425424d4271a6a617c41384891912234340bd49a58fa229a24cdc96b1336269422b48d9814223625d2c56f279645c25c8c0a114852e1ea6a8ce6970747ac7d14287850e08a2212c425166d252e4a58d2f04fd299e4df8a3906b6299a5bfcf912902086ca444b7d8ade45c48a68929279503a613a827301d244224c8c09f15e122de05188b692971dec4c8827e8e8f1d1c5ce442591b610945a6485380f607fa150c94b17390a5e798829920510a4e1508297052633247474293852a0a4c74c42a199b2214c79482a11d192de614f900c8dc31b343704b778782013c8994b2f9e363fa214bc29705220a6476b48ff91fe37e2235c46b1f912c3e072827095ff2bfc5c393ab1d252a6e9fc8a9a85130a24a414b0d829e) (ReplayFast.packedGroup 6 0x3be24c7d3a50d25263619193a4931700ec1e0803b040a00fc2328692919b233464849858296520c351824323aa526a4bac32301051ce63598d630e7125ae1908d0284a32b5c1288a3892c7009c22b495b92b62a54495830b14d9255e33d8222926b384470f82351c1d24a663e89348aff15fc56049178102012a361c6850d850a3e1479334920f109c8cd48ff9846228c551405788e2015a473c4e303091a061d385e688a7114c73b466d86461282175ca5705d62eea263caa9153e131c5504361a05a098c11d866d1f590a1e1b08681050d13d6013891f14a228f451d8a53137a28dc5278a450de218943398143022e13d2470cbcb0f4d232e11582270aee4d1a461c57704550b7e11482df198d10be8379107085d22ce0e48183020e04243e7412982522caa0b5c16b23de32520b5cecf1cc205ac80f44eba22e2c8427543ef89da0fbc8a8485b88fa4e9442d88708c5b11f44b182a1173a35dc3168ba28e2f169c2b681d0828f01b40a38716914b2bec579841b15dd224624a8c46910b072463b412982522cda210c53b28a104a62108b4c80af015c094486b8b9a332a431ccf7085e33dc346433d85b20cf40dc485b8c5a35da077c3c109361b1c1d180ee8c7724fc17845eb82d239d223ac4750a7e17ac31d4211a3a208423e7c7cf02f5215627483d509d91e5e8a68797085d21267a385cd1e911d363a68a6a84fb1d148ff83b281b73fdc80b8fdb04fa036a30fc61f155d1eee6e984b7042608643dd47bda52a2d5c57e479f97aa2f2426a89f886ab299c1aa8ba113791dc629692da801b00347398243203100363b882431ca639dc71d800d1c9d1dc67ba901d1f9e00347f24765848636aa3aac06f04450cf604b833d250a24fa386c0e50e1917062e090530a4a41422e0c51f0a42415214fc7c50b810a164428285053e376a00ac01514711d36520836d13891c466ec83bb1fb90cfe5d2931c85530aa419f8a1b06ba27fa154c2a916611c3649493d902a9198601386608a972a8c77e8c2e8a6b152c29a46db84163e1a2a5cb2d2752152a12fc25f095919b67ac8dcc8cc3436c4ca465d8daa1b2c5c241c383861cf2326cbd108362f1a30fd4e31545170625d851a8b0f090c717453594a24ea452044b7945e12dc3cf42478b0e091a25bd0eb145d115e59b8c2b1699113e36d86b286c306e40728a0e83873d341058f92831b06341b081c311cd11365d989bc882b14fc1d943a58196235a1c6c97512ae28d208cc11914990d860c6898a868322cc1b988a486130e3480d427584da08dc1218fbc84db42ac73a4269813e098e1348e6483ff3ef40458e7483d308547c541bb9bfa37cc1f98d848363435c894417f837605fc9ba4155955a32a2087c0d91da1001e0d8810b000e14ac32f865d0cae043c35285c101b2048e409844c821f06c400380338a561fb430f8c1704aa1fb409140078362001c37b80330362043c681832103fe00244f080070dee488488d815519161bcc4f7815990322e720aac3bf021f06c400386f703fe48841e084950cb2043c0aa815904b5055688d825b1a72166c30285d31a1e19f433d8c7913ce520c467834c821f06c400386f703fe48841e0865910261254190810f02aa09640acc10b0b3e166c30290cd073a1df20aac08310d64bd40e590ef2236055456d88cf237e0562087c1b10782196424a800703fe488488d81e9021e29cc0ef912b0da6200c2e9825883d306c41e08659092a001c0ff92212236043c5bf89fb0c0a0962087c3210cb21bdc910911b04b218142e9867d10c6356a003c1b11a061bfc0038033892a423a003c1b1000e340c37f832103fe00244f092212236043c12c85d3195200ca087c1b1000e340c37f832103fe00244f092212236043c64586f321de27bc131410f9a061bfc190800913c2016c910911b05e611f432c810f0ba607a44f78ca90da6077c4d58b7b16b22e6c47081c303f247f48e39126821f00244f0911b182e20342258275040e043a131d4cd173907a630285d3242e1054654810fa99a356a003c0071a0500ce0ef8a72800f06c41e0866103fe488432c8813092a446c1da832121de001c0f4810f04b2227c041911b0c7a171c2e991d5131a09c40198ac112d6230c5014033806629c2087c0830396227c409817910de098c8a6827114e6446c23e8b9f018a103c53a8aaf09be043c9598a0283d3020c0e5889f02aa09b460b91190c4207a2136c5d323aa263413881e9919e05661448b9c82ab520c0bc886f04c64534351827105120d0c51f8aea800f06c41e08659092a07fc91083b502aa05641c882592236174c0f4839d10722b04369800722560c241a041e995821b4c003884882b30c84877922104b2446c4f985c70c0a10545608f91227e5224830864d29b505560d8832121de0f0433081ff24421964409849522360e440ac82590c0a174c0aa86d303d10556003912b089e112c4e080e702a907a6a418b43173a0a245a3836f14aa0604513415984b2446c87794830c0a1054a668b4300820d3c6a7914d04560e940ac8d74806727cc4b588ff0066115c0f441ff8fda06c612c85d30baa03640d889fd036203642ea82e48363174c13681b103fe0efc5bb80d92236166c2ca810b1a0603f44f0832923aa34fc1b088030ee109b60ff810b04da174c2ca859b0df20364525435381b2)) (q (ReplayFast.packedGroup 6 0x7d61978d0305e601d403b8c27096e09143da89db0ca62a14174887103e9091617994af0606009c1228a851ac22ba437484c3190e0d742ed846705d22d740cc8bd683eb126c0fa8c28833316dc2c18198848b0cbc0138a3313c60e344768853044219cc2c189e90432084c12284f1049912de1798d03295e009c89884270a0e203466a82b513be28cc47684b70b060864787822113c50ad617980771a06485c03a91310a822c94012850719aa109c1bf80d1150a0ad43eb44d58cea505218bc317062a0c6c5f1431793060c5c4bc41718ce606f40a184d502e11ff60fa85da8d3719cc37892130ffa20942e886470d351e2e42a878b09d91f5e16082c9287a0b8c3e784b2856b0ad468182f301a2009c2538395222a1b343eb87b5163e065a3ebd0bd279d196e6819131222a20322b5c3bb0fad086e6978350825f14ac32d856b1a45000610d883d025e000230cc16913b5000685a8000840f1d5c103418b8a56062c9e28d370c31226ea0e905e90d715bc8a6884d81a60734681482b8c5e2a62410c0cb10d5205e00c91d48fa31a0c681479584f6063c0ef475d819e30ea235c70106590dd691983310eba1e541ba422987c6009436441878452196c8cf818687a711ac1e98fcd1d8d1e5e0e4807700ea06d2227c6b902f641a422747678d9a2daa0d5c32d270e0caa0d1c1ab03451cf619888208d8b122ca074699a3e2126c7fa465980ca231a31dc65f263d13d691a91890311123e1c881b888e7236459a446d871204f20e1c73d160e070a22ac2331f41114e225871e82df520c0a586a31b6205bc4ed43d996fa0ab619e8ba485130dfc00e8454842329ec5c14109821201020d6c3630c9105e64268766827b06140b589da82430e640d641118d1a18ea086cd070095041e2ee80d71a4d03c62b6889a81bf00740e6837f01e21f82054c10b003a03547b780d5264603541bf80a90216073400e92030372037c18e921705760c8c0f6802908ee041c9d28d6c820f35b40139369020e15240868d0508a6123c11e8ac91ef504365e4946116dd041e6388b7317a6341422981f9047a31147bf40df8152007408840d5803a042c05481cd18bd02a60f68029039a0dfc01380250042037408380e1017e033c24282050652048432f849501520a2445240298052035406f80f1a012020a06fc577005300a406f8aa280df22d403740df872604f4078810b056e0aec156832301aa00740e6837f004e126c3e8810d0b5a037406f80bf0f2e29340e0857f02161ae435a90990b4243fa09ec323110603c43e888c281e30adc06a8029064603c45ee84a081e307340c1814f110623345ee8a4081ab007407881cd05e6009c2618659063a0c8c15682b7021603540839203028e220c0bc8a4d19220e242bd9171174a4d2433780d300b62b445678ac10bf204f4415869882f303541bf801d0cb2041c3e78323056e042c901849b08e611b42d684a102f20aec15680f104221bec8e884e3191e1acc1cd8a050d8a069a108c32311060c7426181cd06fe0bcc108857b175a352c1fe805b013a2b3c560917115a217e409e9349105619bc515413d8e76205c09e93b70c4a248a108c0270422100404d89ae8423084427283d9013a281496343d987b243fa0a3c8e11599035606a8659055a007408680df028e13d2470c6f1159d13d6568911709e914a6484892506b6247a27ac9cd151e0d6c52641478cb20c7419181cd06fe007408680dd017e035434584e91372266427a40d5803a00a432c827b063a0c8c15d82b711c2042c15681cd06fe031c3e192991c6a1f4408685ad01aa037406785290f2e36ac7968e271dee3c141cc802f008a051a294c37f039a033c3cb898b131e14a45128a4c931f031c85b842b1499262e1758a4c91c339e424d81cd06fe031c8128f2f0a52043439380dd04023ddc85b80cf1bd5196632c8121113e06944614121803a48a4845832902420442461c1ed119a293232cc01d194219641948485093519660e6837f003a044406e80bf0106227c3e18029004e1bfc190865911c207b40678aa3149a43fc24a819709c620346234577803a07341bf87e0805315dc1da84a10aee0c8c37f898b076a00740e6837f24d2126444f80290106434405f8d4103da29344618c0e931715dc1da910d0cda49a2467c1cd0216317a2bbc3b5003a4954436401d803a29342bb803b007e006400b81cd21b6009c3aac755075d15de00e8a4d072600ec01f8019002e07341bf80270aee436c3aa83b308de06dc9f888c304511d561bf850f0a7e14ec115819724ea203440187548aef00ec1e0401d807600fc00c8205130a0072054c2050152230c35140a9872607341bf90db1a81007601d8205072600fc00e8019002e0dfc054843104564fc42bb850f0452178428a850903a21e244c745e1839a11bc62340a9807608141c9803f005a00641bf8027018e262c054846f119e0e6c1d0814b2906216422b83e724ca1cac3a9897510261e441148b85290e178448d49759ac610048648228919f005c4ba83af0a1e141c97c839306fe350401f803b040a009c4c580a908d211bc00c81cd0cc2358c5c285a51686200c46749758076073486d40a9931600ec102803f002e073486d814b10b2501c045849b0076081401f814b0726006c06383230642197c4ba815513e6058414480a904a2) (ReplayFast.packedGroup 6 0x276c75181d90842083c16381f10a161d4425781b3103220ba107c0e50c0232344fb41e38006081415d879713b6046475141db80aa000c10281db196635b452641db8006340c02a817906460e6c4b1840106fe034406780770112009c0018d0308420e4c1bf80d1019e2d0c40c868508ea208a02ac0031a0605e4191839306fe0344067807500ee009c02a8d0903da07c415587970a12076c0e987db0862021c91e822b012e10043c88b210f5a009427584cb0d92415c38f8b4a83b7000c6818179064647c40018d0300ee01540f8850903da34240bc832302160dfc06880cf00ea0e6c0ed83c3215a06e423b8ae31df62b042058b6f179231c43d881f914f1076e0018d0302f20c8c200880522a1071e0de883a80ab000c681817906460dfc02a80d1019e01d403b8027032e087c2188087080220141cd8b67155e312462585590b6e0d2c5e141799a060dfc06880cf00ea01dc0138833034e1e5c0bc81970862021c2008805073624542ac90ff187a0784795864f1d2e090c7074179819e03440018d0310660ca41c9837f038e322c0bc41c7834e1e5c4ed8833040a03440678b8f038e100440281d903b61ea457841db9afe3bda0e3c0030652195c06880cf171e009c68181a70f2e081441981c707260dfc03a80770862215c2108d370e1e076c1d0887083b7042c3e4851b10e20e6c85681b9068611dc2d690f10f160f54169845f166907662008805160a2b840fc8a42838f32444ed8ea304a22bfc5c786ee834f340c1bf80d1019e063a0bcc085015b1adc0bc408981522b1a043c10b20ee086c64683850f4d02163ca8af88023065c438400fa63a0cfc15783d8801b2b748988b8503ed000e02a8ff900aa394c006800325e2069c02a8027076a00441f38f1f04c20fdc01b8fcb1d9615b425c800f1ff9004600192f100aa3c7c00681a700aa031c01b820f27d23f2c02a8ecb001a000c0d38055004e0ed47ce800f1ffa14ac19f400f851a282a006c1c700aa3da2001c0551ca6015400181a7038e0ed40fe8d07001a3fea001c1c7034e01dc1da8075019e034402a824503b602b4042802b2382021c0448011001e000c0098ffb1f963fe47b480d9056a03743428ebf1fe6177c1238f1f16c60a2c61281d9077e3fd40f18752848f3f2c06880cf01b21a147f985df01ba3fe429c851f1a36076c01385ff129220cc6838b0b065e323488b820304f63ff408b82cf087a2d544ed855d0ab61a440de8836815b388c01380c7056a091c05684330e49091e06c81db1c4600d475f80dd10c22ce2122cffb1f963e747fc88290fde1d649198fe4834f071c02a80d1019e01d403b80c7076a0efc12681a7048e091415acffb056317347fc4245848a32c47298ffb1f3a3fe47b48ff50b823ff441485390c8a153a122ce231ca62d8c12241a780aa09340688075034e0ac431386cf1a050ac61d9850719aa100412bce2303fa2cda0d3c07703ba01d406780d100aa03641268401077e071c1cd8257034e258c0fe8d0323360ac488a84a70f2e0fbc7fa425783ba06e464682570ca610541774257891a490c28885ed08f60eca126d2f1077e071c02a8d03094e3fd45b18882848f0774931809b108909167fc8f1f27d23e720ecc037041e154a0e3d21901a201d401381c704ae109c96b8351087e0e5489882e305ce1b2c28793cd0795071e350807501a2486402a80cf00ee071c122909d048e10040ec9095103a3b2a0ecc1d901ca0b8c65c802a848f0154122909d1c462cda122c02701a2196a0facc8d2211071e03a820082e747c4236417181a2049c26a8bde80ab0bcc68184a700a9047e9a18219054d030606089cb137d030607993dc80ab340c17980d1222a05c44da8171136e05c44a381f5060a05c44b881f500aa0dcc1ae8d0301a20c44085817106fe033c03a80770182323444681b9121a41fc44f8682818305c44bf405583ea042c0b88d0305e60344067807500ee03040e38055036a0ad43fe82e881830e543658c8d069222341a387d91066176a02ac3050216340c1bf82f301a2033c03a8077004e01544aa8919130225cc110917510ee047c3c689a90ec6030412389a280ab1bac2c1854902e6254448785b70ba21ffc3fd805512f905ce009817312a5071e18880271366253c4b281c712b107d60b88930838f004c0b9c5830de216dc1ae86730d3619044f441719a0605c418d8307038e05cc547888d1505071e68182f3295e05c418d8ad1038e05c418d86eb02162934068807500ee009c4e68acd14c22ebc2618198838f05c418d8d0305e6009c0b094af028e15fc5268acd14c20664568417382e20c6c18941718716071c0fa8d0305e6009ca57817315a6294456a835b0b061bb40b88ac282e70bcc68194af190e009c03b8075019e03441798d0306fe07d40e394af02160c0c1228b4f0dda0d7c08581bd05e6160c0b8860b02e60cbc1bf811f049905ce2c186ed02c247140cc8173014e2da2126c32f0182315c43b8b70848b0cbc5a98b7519122f5c1ad91750442047c3c687630ed2091c8c08c4f0182318a0e3c38b038e0c0c56741c7848a340a060c69d0181047e01281c7023e35bc59286cd13a9030601580c107a204e415241f59a0607d45678c27060609165e9888d17ed07d668182f300ea009c0fa8ad314c629444e78a5915aa1bb40cc84c315d1)))) (q (q (q (ReplayFast.packedGroup 6 0xf9c38a80c700b64d8409f8279242e04dc32683071ca63c7c02783af03ca143c9b18f9d16c605da09bc99516562a8c18d884f026e47547b481c50a922efc0fc8b64838b1154792413f804e320c38a937b0fbe3c8c0e2838f0f3a1cec1438117091604fa143c64d177909e60e6837f0006335497893bd26c214245f9409781b245348ea843f1a06025c16e848e84e31b6c7a0426f8a8e2472130c5c30c4e0e740404251a312427a126c0070101091e2df86d0848b3f74829828f1dc1087e29c8512841f042c34041f58196185a0f1cfc71d0608cc7a941738c62110a0b8c8e3083a2e620abc0651101051666a8050827325b44e741238246270c4dd412386360c144bb41159a06041660f825881ff036433340e5a646409c0018b76814b04145a8409d842a1aec95f4089804e12444a0408781fe452c9114085966e236c20c8b3e80ef0544138834280eb40fc82a845b1dc501565a28b62801f009c38b4003801e015497880030216340c1c9837f01a2033c03a8077004e02143ab83210fc21e5c0438c17101a16a48988089015a1d1404e84310936334204ec0d10006340c1bf8055004e021c60b80cf010a203489883930eae01dc03a810b0fc21e5c2d48089015a1d14190862709364ae2044c37f0dba1b5c2b485c513120f441cd83ff1a9229942744087810e000c681808506421d5c007805525e2042c1bf80d1019e01d403b82ad0112027436e9495131202940b883bf19a1029604280cf0006042c03b807500aa003c0438089013a1b7406894951a061d5c1bf82ad004e0bc42108138813b1aa497880d11a06033c3ab837f055a1f840858393004e02b440182df0f2a0b8431c8e5d0c6606e46a481570ef6189c04e94cd13ad02765c98a7107060b42044c0d10006340c067808500aa1d5c1bf82ad010e01dc3f0832125e20e4c35a94ad0cf602b435e879517be0a8424d846c810f000c681808506421d5c02a810b07260dfc013852b031648bc8cf84c5196a103410f408580aa4bc4001810b1a060e4c1bf80d1019e01d403b8027010a021c044832303c602741638b1f0d62126c0b9409d804e039410789f70226323460b848c81130154978800f0006340c03a820100ee033c068837f010a021c215810b0726009c1da87e106521e5c31e8089013a305c1238d490f2a02945388b5903f22dea052d4cd29b652047c889bf014a524a04ec0270006340c1bf839302160154194808900ee01d406780d1001e4bc4042808703ea2c3c3ca83bf0c5a0e22044c52b03161a9430486570245021602a80030216340c1c9837f004e021419487b3092a204c33183a10f92062a042c00300ee033c0688d03010a1e5c03a8201001e0154978810b06fe04540a2842b048a0b1c072802b07aa022427481c1121615fc2d991f30f3e07e45b640898006340c191805525e20e4c1bf80d1019e01d403b809d02260222122c0031a060c8c02a810b07260dfc013852b163e192c2cc8a4a822b000c681832300ee033c06880850f2e003c02a92f102160e4c1bf8075004e49d444a85a9022602241638ba50a5649b407881c1097e107a044c10b01ca09e46468287221102161bf8088801f000c0858d0306fe0344067807500ee003c0428757158e02a40f140859a060dfc0688d30801f015497880031a060e4c1bf8027001e04540428511182e44c4122809d82263f4a042c115001e015497880030216340c1bf80d1019e01d403b809d03ea02143ab848d058d021602a92f10006340c1bf8393019e034403a811500ee003c042409d822a003c01380031a060154978839306fe0344067807500ee16a404e8085810a091e08580e504ee02b46469176848b340c526837f01a2033c57c8b430f2a20c4a66409d822a003c0018d0300aa4bc4085837f01a2033c03a80770eae0b1c072848d005632340dc809d13ee0ff423b86d3168504560018d0300aa0e4c1bf852b022a0c8c32582e500aa4bc40018d0306fe04541c9852b0c963f4c1918027001e042c3588247274a115c2368599064d045601380750006340c1bf839300aa003408580d1019e01dc0c586a50d6204540158685195e0914123822308ad091e02a852b0216009c10f83cf01e109162f1860913120ca210fc0550216009c1ff889503a1045601380031a0601541bf818b0d6214ac08a809907fe169c1ed8456822b009c0018d0300aa0dfc0c586a5019e003c1c9810b013a03c41e8889d023a3192007c0550006340c1bf80d1019e009c08a852b067e17a4007411581a2000c681837f00aa47541a89171004e1e5c4ed8393019e01d403b811505b2021c1cd870d064609bc0a294b7050d051602a8d0322e210c4068837f23aa0d4423b87b90ade042c1ff84e90b42187208ac0d11a060dfc8ea8351022a15bc8b88431043e4bc40678027058e2e9459093cd0f2a24e456b85a915ee1b5c0de83ff108e0514579925b0ed501561df805483b710046a241d38b9a162a0d9c5eb1dc505e62188275116103b66ce8a4c80ab000c681839306fe0344067807500ee009c10280550eae0c840768833034e47c464881d3166e100421080ad0dde2be202ac0031a0605e41918055274a05e4681810b06fe0344067807500ee076c0d981e388f22b1a0d9c17900aa076c0f180031a060c8c102810b07260dfc06880cf00ea01dc0138797027a) (ReplayFast.packedGroup 6 0x2c0358ec90ad6032c10a88d5046e05920e3c2b70556002c29682df00d60ae477281d7038e099c13c831d04b2444401685c7086e36643a58295053e387411b8eae853f38642448237042a3a6a14ace171da607d474f42799a723db47644267804e0bf41038b1b0a963b4a0e3c167038e089668182078722436c09d41c7842e35e470b81799c263844198809a82cf44ec93f829e813725ec472406b9dc20eec6cc400b800a0adc9788ee2800b0adc70c806b08fa089415c82b71dca071c34a81790a4a0aac13d8eb71dc20fe42e684ff0fde1fdc3fc87f50ede1cac3f28603273e366401780cb07764b3c0058617000a059c1898d3a80d70adc77082b7057215ec0e38ee50d2a099c76e82ab1d6e0894103817904f60c44403880b0eb21efc3f992331d5615e404d85cd09fe0f9c99292d51db620643c2400b819600bc38e872d001601aa133c1850d7212c46858a26845b4b54590822c844b0ae415b8ee505560892103c2b9056e3b941558207044b177475b4207856e15ec5d882b91dca071c34a81790a4a09ec103860710161fcc2c8855f1db1081e15b82b91dca15ec0e38695176205e429282ab1c323adc76c81d5072e157c2d190a50fee14cc395924d1b324e7c10391410a723b820c4c6950a4a15840c487ef04431d643b785dd0449071e15b8ec882f30adc76482b7048638620b2c2b71d36340c09fc31d086d04ee09d8165004e04fa0b7c48b0d250596595813b80de04ec0bc8400828705940a1942902de01bc1c981cd004e0dfc06980bd154635046b1946c82df050c00c802526c2233a0a1c1cd02ca000c0378393004e0dfc06980bd0176050c0f7850707661ecc4ba90fe8287073400180d3017602d43e38029110a05941338323063a0aac1a18a4d0442050c53089cd151e21dc5684143872601bc0b28d090026009c359855702de19bc64d8d63100a2a2c558892b1566271c53f81430b6a173c0e34267a336034c3e382ab01761e9a0b2c16500de30fc1c3425d9206218a0b7c16f0216073412e8019004a317a12ec39300de155c3d686b3149a326c4028d6314ba2a2ca698ca682df000c0b7422180de009c1338221157e0594684843921fd08861338a5f06fa009c55d85b5125a0bcc376801304420dbc1ae8a6f151a0c8c18e91dd173e2af4540866f04ba46f2110c0271576160c1338a5f005201bc7d782210d062a32133ca5f06fa009c55d85b5125a00a403789c904ce29dc55f80130b061bb47d78ed5044203cc5468a6f25d20c8c18e8ab7157a2a0426786710c4a2eda133ca5f125a00a4037829504f23ebc76a822101e6099a13cc027157600a40378393039a16142c18aab157e065c47382791a12100406980950e710a561ad836d04cf2a3453787ad055e44ea0b7cab9004e099c0b78aa484cf106c566416f88362a8a0b2c9af00df003403740d5838a2be2037c06f039a034c01380d5101a4fca0a3c1bd1452224c41682210b022d6a06ac0d5039a034c05d80bd00de0e4c1bf8d410d52255a09dc02713290356013899500df0e4c0e680270006034c05e806f03da051c09d835f01060354271880d0765051e03781ed039a000c3e382d1004e0dfc0a3406f839a000c1c9802700de49d4a5b816505c60dfc44a911b0a5a0f0418e82670b4d01be0018885039a034c05d87c70216009c1bf82e32236342429683230c9605bc1ff82230ada01bc2d2416f86961b1c24d83a108de323c14a4165800622441e04147a4ea43fc1a784110d4504ee16881cd06460c7416a838d02de061452681c1001a034c05a838b001a0bac0098027028e38f4510871519062a8c0de864d07760dec08b813b02ca53b21c6c38b001a0ff40e6837f01a602f401393f3112e4be4401880c87170b54171c2d10006221410282e3036e2932171c6a329c2520a16ac31d06460b44179802700520aec0b783fd05c6000c10286a302962164a418947169e0b542a48f4112361ebc81a42e3805205bc00e831d021607341bf82e30be64d843e1866685c70b440e6837f05c505be18e82d1039a0dfc0b7800d05c71f1c71a802705c61a8c09f416f80062f743e38e3502dd0e1e01390fe85ab293c5a08ae716a62c2c08b862505a9038608580e1003a480c2bb43859af61d946da438395e20dc459e435f81be124a1a8c197069f115c01380848203035c2ee81008323064469641738a3205ca1a5c00307810436684810c868f000c6a5433f84f61bca193c633082506760ce89ee86270c1c6a943118a4213220b9c51102e50c1637c89fc84cb09941c342fd804e0b443e2913b0b490ba61a8822a85cf19fc4ed8b9111810b965d38c6e85c7520c1a78b2a85c30b4412d42df902e444216ec873293d0b46435856f00064d8a0b6c16d14d2395c0b48ec0859f1b848eb849e856b072425942ada95e340a145c95b0dc635c417e41c5801a02fc0019361234a06da0ccc6ed033100360018027132a340c9b08279038a2cac551817723aa0034026838309550036681800326c2009c4ca8279038a2cac0bb91d5001a12aa143ce2f1e1a08dca7641e18ad21712006c137000601fc01d8d0326c2009c4ca8279038a2cac0bb91d515460e4c06c838303c2003490b8ef5194907160138003132a340c13c9361027e013c3aa4177a166100209fd373169904de35080030756000c0138c83132a)) (q (ReplayFast.packedGroup 6 0x393c7398d851cea32fc7388695261a041c73684611cde100423485cd00ba112493586170036009401080e701d6144471d8209063e03ba057c0050136021c02f800b05560ae415b827b019237f48268fdf0802035c0ab85c107ce0f0406580fb0d16033408180af0e5e0d743b7828e819b036403a84a908d2279c22384490a2a00940668c4081f70364986903f095211a44f384470892145401283e5019b103469586c68193001404d815700160ae42e0808707ce0aac15b827b05e61a540648d591bf63f740838461031102c6121855f011a439c8c480b08193090c00582b90b820f9c002809b02ae021c34a84f51ed6036402f84010782101c11b8df51b9e28b42548469081a279c22384491a561112043c05f076a0f9c005800505560ae47f080910062170480e905320aa39dc0b4875f1f7e17340658ccb010d024615c809b1bfd017e04d82b900be37fc048805f0572414a048c2b90016051c02f83bb20aa173404882b70136221402f800b0572415480e8e770486032c46a4091942e009c0b24087920e3e2a02fc27b056e001404d814702fa068c1558fcf010e08940e385cd00be0242043c52108c204c4043405fa8b24054929805e8123026ca2c8147142e397c01380cb1171017e44281f51a05017606b85cd07761a5401885210192033402f80fb0256018c02e80910fce1fbca0b90968123177406b81d50d2a14843b7828f179a0de4198833303361c843c180910b121fd43f887e50e0e180c0ca905e8123140c2af87130e09017e06485dd01ae07542e686950062148439787330e621cdc3b787f30e0e203c14785890c060de419a833106661404281855f0ab618fc32190970fc6017c04887048347071c34a822502fa051c04d800b05720adc1dd81a31436221414a42378d2a0f9c12185cd275a4b3a112c1c702fa026c0058005055637a46ec86950b9a08943f7876f051e0cbc19893371b9d08961f384ff048636120e3c0050556002c7ef80d7013637f4018817d0776406c0e3814704f60894081872f0ede0a3c1ae8b28844b026c0058dfd02fa0eec0e3901b0d16051c00284610bf2089450c83231ed90896005809b1bfa0eec15b888503ea096c1dd904701b20cec617831f1a56091c29e815d042a3e220fac323225d071e0be81470136002c15c82b71bfa0eec0d18a1b110a23c40658e74834710e450a417d8016414404d8dfb0026051c1f3800505560ae415b827b05e605f423090191ce606267ee85dd0d2a35542928243259e1c8c394872d0ede1f943fc8245179a180c87384ff066a189437886510ab64c4a0bec005006214940a382ab04f63f740838695203105ae34a85dd0c0e201c0b5880a82cf035c40841478572059c73b81670556393c0b38e5f00160adc0d981671cbe05f400583e704f638ec4838275028d05f604d8d8500160adc0d980051ce605ce1f38539042a1a542e690970fce1fac0b5c76f0fe60a3c1ad84fe82cf002c15c83e701360014155827b006a05a4a2c8de91f9e406c80e90190196035c2e681f51eea43bc95e82cb081210b20afc5dd21c9055e01a80311b09051e0c48e46827f072c0be40878c8a021a04dc03d009e50a4016c00300f1002e005800505560ae488892f105be00b40e38007013637a46e78d85011608dc4ed8b9f027e23ec3888331051e234c3b9842324a104fe11b8b110662376204dc00500164bc46f481691b09002e15b852d001604fc8888019028e240c04d800702ae16a426d884282af026c12c800b056e061435786a90a5a04fc8888019028e005c0d189030136001c26d8d40828f15b413f8c510b5504fe15b800b01360ae416f91110036061426f81a3000e016c12c85d30baa1b2409f9459040a340c131832319a62a7a09fc0071a060c8c250874b09163edc11b8e6e8137002c02d82b71109002e04d8007004e002c29681d7112a003c0378d028137026c16f805b027e009c171413f80b6089412c409b8136016c112409b84b20b7c005852d0556075c0138167042e397c04d874b06b60592005c2670ba604fc06c85d50eb60b7c25d8027000e167c0ab82a90a22444400d8019002e016c29682ab05720adc1d883af02e6057c00587b7063209a2005c0d9004e001c2cf82a9002615ec9b38d03090a0c8c1c8874b02ca002c0dc8be7016a103c15f83ff11e223bc45484c30dd6051a0abc2df027e12ec1338027000e167c02d945905aa055c294413f84ce016c445813f02d6009c003886d074e09e4681416b827e099c4458027000e167c16f82ab056e0a7c7b682a906460d0c0b281a9074e05ac1fe84da853f099c013813f1116001c02d82b9056e150c1d3825504f20a7a0b5c481093e05aa09fc267004e001c16f805b027e0b8ea2f94590e9608dc1dd8e7285ab019c03483410e9504fe1338027000e167c09f874b02ca0dcc14ad29d155104fe09f8267004e001c02d82b9056e0a5414fc7b704d323ac5948a1304d22a7a14ac13f2222005c1338027000e0eb415c82b708d20a52131c05b1146098c06588ea852b016c47f413f84ce04fc12a427986461272133c25900b6071a0b2c9131171002e003809a800b1fb4002800b056e3b8a005c00b02ca001c0e3cd0302f30e4486d806e82cb002c15b81c7110a0adc0058d99056e3b8415b82df0556002c03581c71d922e7c0bc82b705be) (ReplayFast.packedGroup 6 0xa3667b8c5281730a3417982ab0c2636ec15c8dc7057e02e41218b60857f072417994230f8e0aa417d919d03de1bfc97d8507188d0ae62b3888485570a340e482aa856f16a444a861112b90aae3e3817c855309d409f428d9a06508c179804b040a0bbc31b85e082d705ac1d6404180060102138c27112de0bd44b0427186160bfc5bd41bb899a19ec0dd4247817e000c069416d83fa05b44ed41e7926a08ec1208e88838b3bac70d82411d25047e6d081e7051a21e205bc0b7109d01565b1805504e1035606a820b04323e5205bc0b70416086471f40d59ea2084c78040b79c5e084c71040b3823e388a024c0b30102001c07e8d0300920c74191800526460e4c06a81c504b2175c69e85af100a07644a18b3b160a235c570889b016d071607e8259106a175c2dd92170c4636744ed40d58166020400380fd1a0601240028393032e4fc42eb82588167340c02480030cd901266818049000604ec9b080bf234a08144199323038a035452480b303be1c6ca668b428093340c1c98081000e012441a825881b30364123429f81b22b1a10dc0d90435083e06c820e830f03640c3429581b21d72147c0d912e9044606c8110825f0364097422981b208a213cc0d9085d097606c825c84eb0364459426d81b20cf2056c0d9015909a606c86c284cf03643e7426381b22c3a122c0d9082108de06c883e845b03644a5422581b221fa0c7c0d9031d088606c861c82f703640bd421581b20cfa0cec0d90339082606c8304840303644f741ff81b224fa0fac0d907c507a606c865c83af036467041d581b233ba0e9c0d91711071e06c8c8e837703641ee41b981b2179a0d9c0d90869068e06c851683370364720419581b235020c5c0d91a6d062606c8d2a82fb036471a417381b217920b5c0d910dd047606c811c82cf0364302416581b21b220afc0d91005055e06c870e828f03648db411b81b21ada06ec0d90ac9035e06c84f8818b036406e408581b206e2024c0d91a060e44042804901fa03140dc80d7064252d206bc0d913c202046818391065212544fb40858102001c07e8d03072602141b584010a1215c42bc80d70bae065c08d4085882e175c9f88833032e0212098c0d91ad104ae15e80050729041e4ca80271085040e1c8832c820303cc07dc0831d9103de0b0808301e60cdc30d8ee481e70584079899f01ee257a079c0f301ea2e4a07cc0d908d21d22075c0d90315039e16380050585035e00290a0819b0ef455740c9846a4a3a058c2ad04b102be0018006815702ac0578f37048240ba057c23d04863d52055ce3325a63a1204ec0d905d10246002911a811b000ca114075917611cc4ed406d8a72027202fc8a300bb0b9461e40479356242407c8920808b0c048b3403592d60802018c0051065002e474806700d222aa002c00b006a39d4828804700ba00140578169012200c413d80cd01ae040c398871901d6057c165800b21de3e240658045042a01b202ec00b006a09ec002805d019a024405780eb057241440b390471cea05a401880d703aa0adc69a8075011a017c81b8397040a20140658f8901560114384408d83fe02340739036808f002c01a80910776414201ac00b0572170406680eb015e024402e8005056e09ec02380351cde059c73940358d2a05a4121803506ea02c423084b1103240c40738fb6808f02bc075869500160ae42e080cd00ba001415b827b008e39cc0b48243006a0dd40588741130e3eec0739034808f02bc075800b05721704066805d000a09ec02380c91c8e09b42b082210fde074a064c69502d2090c7b5803506ea118c7da8fb900be3ecc058c3f30161017e234805e808f011c13d800501d602bc1218695019a05a408080c8808f02bc075800b0572170406680050122017415b827b05e6011c23194db1ce2039c73583970abe03ec42e8101865e48f207dc539040a38ea023c6950bba00c406b81d5020e04043038d150256201c4058cbf19761dbc3f98bcd051e0cd41ad80471cda039c73583970abe162c28285cb0b6214dc29c92c2808f1efc2ee81d50732011c91584a325aa39ac2af858b0a0a172c2d8853909e503ae00582b920aa03ac057809100ba002c15c82cd1cee090c1d240ef980e189a075c00b0572031c05780050122033402e803120a639dc0b482430e7a3efc48382cd03d2290a057c0af05724072057c0eb203200140488e5f01de00c405740ef8016406a075d4570123002c04d8dfd013637a4066805d0136002c002827b01d6024429286951b0a05a4121803506ea118c6e78df901ce06ec0588df2806b00d40b4810681d70ae404d8dff013600146fa8f6b1b09039e25492d4819b0aac0058fdf05560ae47f0805d013600147ee8dd91f9e17340668fd707d602c472740cd9f9e08b47cc82390ac2162c3fb872b0fba393a043d3bf00e1017e22480250789017602e800b26d9017602e805f203200140b48e7280bf0174073800502d2026c6c282ab1c9e0334043852100be0f9c15c827b02e60f0471d85cd21de05ac18f86c70ced039e02e80cd010e017c1da809b000a055c6f480af1cbd0336005901b00160adc0d940c98f260a3a02ec05d000a397c80c800b2036026c6f48157010e017c1da80af8b9a032c30b82051ee90176002809b02ae002c15c85c1010e017c1da83e705560adc13d81d7015e))) (q (q (ReplayFast.packedGroup 6 0x1f7a007c111295e017408586b1001e16642d08cb7093608840c3400f804e49d444a82d10d5229f402e818109ce000ca57810b0d5e1ac43e381e1093620ac428895d0a5a347c007856d076600849d041e180ba52bc358846f026f071c0c3405d846a096409b86b10d5e01742cc810b0b42347c11a86a90696126c1d0839b03c20d4a09bc6b10d5e01742cc810b0b42347c362405d845a1ac402e81371fe908b602e82350222096202ece530d5e1ac402e92fb094201741cd823500ba52dc237815e80bb09b452c849b046a0b843588555105608b42708a59046a463c15b825b0a5a2254223810b001e01742b383f4845b138411a86af0d521ac41388b9515f2028c47181c9045a189c48a4271912a0e048be877104e60f4a136c235055a10941368a1f014622f2136c09f014e23da127ca1f116e276a11ac2350b2a166c08586a902ce1b84314849a846b3fd42ca859b02161aa40b386e10c5247c2119cff5076e3fe2117c3b505a206dc4a24229a74e020c75f4225964e153459d4223805e147c1dd8820840711647fb400b91d2002c32c892a83cf079c49a8e9704663ac20fbc54d18cd061e0c3830c81df09ec077829283d70e4c38141e995a2134456041dd846a07aa0d6c293059206b45d440a5814a2d0a0bcc00302f105260a4928e83af00f45f28078834b020c772418f8f4631f20a8c2f302a200440c086d914b2061e41588508303054417980111056296412d804d18f905c62e98ae480f7463403d88b482a30bcc52c84a4829b1a9c35684cc824b12d411441118006012a081c9dd201903c61098f0281d307dc9ac40c194d62aa41b28a92808f030402340e59b1a35ec11f8d8281c305c45c640db855e09b45c7406b9a060e4415786fb0bd201ac074813b000618ec1e0406b80d60394681839101b60b64157919d0a1202740cb406b9a060e4406d82d705b20abc8ce85e900d6291c07080f1017e07fc34693a71d4103c61578d0301e203841c880db00d6291c16c8509013a0b5c16d919d0df6009c9fd813b015a133400181a90d4e520c0c089d881e3340c1c880db06424c7a074c1dd225a02fc05640e59a060e4406d82db0df617a40ee852b0d4a01bc89684cc80d70b5c03540db855e17a499f80e90652075c04e406b855e03842f482db05b20c841c8806b12060442035c027274e01ac00185351dc101ae9d389db233a01ac75080271482293c48f8a390286294437881bd276a219206bc1f7218d00d600885e901ae142430a852f006a4c5c13b802501b60394117818509c6065c31a86c50d320e6c1a740e581ae185401a80db00220cb206dc5e904ee053498b813e806b00d406d87e9231e035c30a85090022040c16c914d0d19036e0a88011006a1a0c0d540d780224c7c01a40b981ae004435286ab00f6133405c86b1030a14ac0e4864b01b60cb4072821c81b7037c1ca40d78d4a01ec0b3825881731ac480486a500f6059c1a3825880f702e403d82588173178c08586a501721ac40e4818505a2036c03d852b002203c42d380d7024a0e8c0278660824b03c486e86b109360e241f88b3681b7004408580db0a56166437091f081b701ec2f1810b0a561ac400892db0a7e319428d818521ba035c06d83a90746041a06dc81d0496492a06bd009161a061408586bf233d01ee36e82088023183c00886a5021601ec2ca91d702cd01ee008810b0d4a1ac4304860f0c221bdc06b818b099a061c36f8a590d1218ac443858f18ca463c1398775162a063c0d2812522fa405c06d807b1e7d06963a384d320e63f9417a8bc908a2404a0c7d0430e8e41cc80a41259822117c1a682711fc9035e008810b0d62183c308936b04b207249dd920701ae054c11140d780324a22008c01123a218448c7867d01ae1fa444f93f11ad5035e3e88011802200d652c8d028023184430781ef0022197c0858c911a0600d436b936b0d820d3a01acd030396184430781ef0cbe324432b86f7218a13343538679030a402434f9269113e063c01a869322aa1012008c1250cf2035c30786111a06072c201822503de0042092c0d702161824307861103164dac6f68d030dee100c49b81a503de09649f088710276000c5f040d78cbe1bdc862810b0c12183c308824f064a43bc06b86d726d637b4092853b0d8207a40f782590286000c5f0834e81af1bdc32b860f0216133406b9137074e183c30881ef08ca30040cb4013802646ca0f4c1d70dcd077e49982ec826f11f4334848a823b308c61e842311f903fea41836925a103be05681de817314ac3558599023a146a059c1e9278a429c58f404d840a0bcc05c809b00064d840678137234a02cc05c804d00060bcc3dd84651852128424c918b0ca61dda059c0b9009a0bcc52c802725e220348988054809b02e400193610be6042c0e482f301de013497880b3052e15b483580ff267902ce013828b0b51013605c809b05e6013407780d501660a2c8708202809b03bc05c8003004e0bcc02693bd0166268418a8c148407009c60240ef894a080c05c82f300061e8c3178827007603bc0c282f3000618bc4138017292a211c00640ef800618bc413803b18a64c3c09b83fd01dd080e05c82f300061e8c3178827007621d420082f9000618bc413803d0076005c2f981c91ae2080c146949505920f5c50082ab0aea429a155c0030269) (ReplayFast.packedGroup 6 0x2c6488869712110236046806f008d02360378ec900ef12b412f844c80df2b3460f840303961bf401380eb00de04fc0a980770b7e174c98484010ef901de5668403183e072c37e80eb00de01dc88d85d680ef293412e89030dfa065c03b80ef14e501de008817280df01bc15e80270012089c5268197181e001c5514013822e004a037c07727e2064446540218dfe4bea00ac06f004e02c40648003011a1b54365810f002a0ff401086870986064c020ca4d159a2b445308199151d008636580211ac2340a00ac02700de000c064804b036a143405884d9002a07441ff4015800602c4013806f011a032402581b50d96126c1d186c70daa13640878b1f0a1a2034168868702b60ffc5ec8041002a069c36981931581005600185d90d7e077c00a404180060104a1981a6802b064c1e482fb179e00520d3c0030096126c04181d9034e10a40c9857f0f1e3fda0eccbf9176a15fc80b408d8006032402581b5011a076400187c70d8e12f20ecc08d000602c4064804b00de009c0da850d07fe126c1cd81d1a0c60094681408d800602c40ec852d0192012c0378027036a2c7c40683fd011a1f1c24d86c708de130427481c91a0609140e841d98006032402581b5004e01bc286880d016216942b681e303b2159c1ff888509d1078e00187c70d8e1e920ecc0030162009c03785a50ada032402581b5163e20341ff808d0f8e126c27483a308de340c86381d185520bbc17d819307923ff20dacd030192129a037c0031a06073486d806e834f073412240b1804e16a405880c98192340a0d2d1f11fe9003e45a800f0ecd060e183859280bb1acc02e86b4823f093c0d281a6822b047c0e88299022900960128019039a000c62f413b827609ba087c52d021d05e6419880900a101ee26183e7158a07a468186fb039601ec4508a4d02f204ac8bf8183029e07d4125870b144505e62618185158905c61c98d02828707340a141558be210da093d47300e1040e121861881e33d9c7f58ddd04463fb206fc17100e103260bc801c8173149c06440978ade025a049c093044d00d615d8083254202e432f849b0f6600d41948127040a0bc206ac0d510cd02ce13a933c815f08ec40040799a0602bc03c8081094e128403cd2f10166000c07e89e101e201e416480df036a1b2c36b8ce31ac2055417d91d5020506d605980f100f2037c97882c90526000c4f081b5127622642aa84fb04022e743068a72836b02cc078807901be4bc4164800313c203f412c82fb0e02174c60f91d502aa040a06fd2f1000603f44828259183e475414982c917522be406f864713da3afc4d881691ca50456141829b1d15040e1628927045101e6001807881e3000c0788079807601e408a872681e3000c12c92f1016606d4078800301fa47541da85c7226214cc14982c902062be20dac0b325e20a4c1648a72820727cc77281e3179e07647a240f1820606d410c80f083f73afc0fd821904263a1a0fdce9504163a920e8cee51fc20a0408f40b38a56074405981fb015f340c0578207803a02020fdc1d10161078660b85a9101a2fa20edcb811dc1076610c925f1079074601383bf010104be085852b24fe16ac0979296838f07ec55141b782ae319203fc07f103506d658c8f52834f264446f41a5834a093a050c0a111ba029c45f41a58142029c46841898df607342498143803a091c0a140f3943e020c07941018202287a0c3c30d1fe903ce0798ebe827b087c71c40e581ca0e14120823d1be104ee26b8a5b123900be95b8dad005e38a2010c3ff0802008427440c38186103c13083b08253007468140eb8032007c44f81b48133482404c808481cf0ebc24a83b2815b26b461e408ba74e069203fd19b03e6446c1b0401d803a0014419820680731ef49a7401d840e00743f685f3027602fc1c98189039a2be403f8465007101fe0c48187040d00e63f6896b034e1bbc5c78214803b01fc09d80bf040e4d848d285f30312009c29a894500720c7400e80ad15f2127c8108f47053a3ba201cc945004e14d4063832904f629340248fc11cfa3d1c045812907ce00e40739058815b04ec10280bf0726073418e8745081a02b203fc20702760e4c0c480270c4e013c36e807f007603ac29a81b707da0c740138945166e2be420083ff19b629340248afe81d71fb423281db004e2934024813d0cc61ac407541b7840e08140c48027018e0ca429a827b01ce076471f8f951f1a1b9477f4189836e04ec05f91a526c2081a06fd4ed050e08c411e8e4c803b0c7408581cd003a0a2406f907f04cd06060c0893100ca131a0c0c06300ce265a09bc0490bb5044e11f8586805b00b403f406f80de52ba088c65f00e5039e073824d00062caa073c3b501020b441da8005021603440679361036e04a4073804f00761afc14f40e7876a001416887571a0601bc1c981110be6034442381130c96305c29580e7042221f42744111826e00143f6811101020b4411781b70302061e0248a4c83032844236413790da19b468141118fda12844368081009e0ad2051c1890935001e00381791a05028605080a313b500862cf8259001f1abc358800f1aba1ac433480210ada003c2cc85150a12042c0e881068043003c02e94af0042141c08881c7061904463ef8639249e012a010c05d295e042c01094af00ba1ac409b40219a7e)) (q (ReplayFast.packedGroup 6 0x27ac50480c50591019e0348027000e19248e284ed00e9017605480690baa011c00385ab0ada136c0d0899c808f02a403480270ba6042c003859b0df218a41048047073a158c866811b00ba019c97882c11e262ea408f8d4c808f174c10486f9007e02a403480070096013c1d985110a7e057c0dd806f022100fe054810b074200fc2e981b8807f02a41cd8007186601a49468073021e13b409d803f01c606b416482050386011a071d28d004e001c071807514122fe408a871f210e0d1203ac45d00ea398a08aca0917f206c438f40e3818a012a01fc0a900d213b4946810b0a5a16ac2b6811509621c7c01f80e2822b14b42d5856d02230fa461e410f821e4bc4033410f815201a49468007186601cc08782c9004e2dda087c007183e02a4034928d186601cc08782930542061a087c007183e02a4034928d186601cc1cd83a3004e227c08583c1015a0c342e487aa820b31ec61e4069840a165c2ce810b020a01a42ea85d30b3e068c0038051077e043c08d888b074207bc8f88ff51932011c186410f800e01441df85970b3a009c085810500d217542e9859f034607bc08783a106a6146c2f78b77022a0562087c00700a20efc2cb859d0216041403485d50ba6167c0d181ef076a043c08a87431abd043e013800700a20efc5bb41058baa174c2ce8027000e081402883bf19aa041408d815716ee0b12082c0270b3a165c102800700a2042c1df8cc519aa167c0398b77059103160138c1f224902a60138007122d028e6308c3080d3001c314817309f9015e423933880a70c340344035a1fa127c7fa4029949a160c56840219a0600d4991820500ae06a40d78053017602fc15482bd00420054062802901522614a0380a31ac60d3a062d32314b236ec062849b0c360f2432982fb1ff9031637f878901ce11043324021817e06a40e4801d02d64fcc52c84410042128201acd03020a07b401a8d0300ae09641c98007018a462c44f883515110316003810b093611a445385310bae4fd4650931480af072c99180d300ae1c0412c4057a646072c06980c50256043c8c58111000e0c8444f805702f6101c12c8835023303ac1a841118876043e0e5812b1ac2072c0858007006a043c227808502f6053c250849b07360e8c16984070d7e0cdc055834e821f11c424d4047983e011a071c0e3078e112a07fc2d707220e4c47a40eb8e0203aa06cc03b0e4e00b2064c237017e098a061c0631485029617b8a38808f020c0234097830a05b2048c01f003200b2047c005065901f61018ebe80df114c38f80e3096101a63a18ff480cf001c02540659c4e04f473240478792011c7724033864601ba003c007011e019c034807d00ca02942ce85970b3e02442ea8097021600cc77640a5879a16fc064808107fa16742cf80910942126405280c308620702061c18112010296048810b074e2bb4a7382ea80cb0324040808f00ce01a41fe807d0b3a165c048810b02ba029425082cf0cbe1bf42e981670186266c0328c23199a4af4a52823d2905030e0ce84b51a010296064806700fa167c034808110da30c404783fd0b3a165c08582f30af617542e980a51dda062c2fb81730cde2f6419182bb02fe4b440c28cdf06ed02960488097891610c41c4408f80ce01a403e80c90e6a29340648081079a0ff42cf8091040a02946d8406980fa019c04885d50ba6030c03482051a060364526808f064e0c844458945074e025a047c0d9149a01f468180670b3e023c57c832304a5023e04880c300d2081406480d9149a520c033807d0b2e2b6442c874b0812174c2ea859f07ce023c08c8dc51b460edc106810f0d25023e5988adf16060d640fc808f1b7d0366034807d1a06019c2cb8ad9040a030c2e380910192303c06c83230d460bac03788c50e9a2f044c940d9819212841028111154501a610280c900d2057404884a10221025e24f869280d30324033807d0b3e01a4618815d0e6a030c0488097064603fa04bc0c900ce01f42cf80691862057439a80c3012203841b7948280d303240ae873500fa030c033859f0122318403480e106de4af4a4140698192019c03e859f18c2057439a85d30baa16742cb810b00d215348e991d70646059c968818d0cde0da444784c307fd01a6064806700fa167c630815d0e6a030c2cb809100d20e4418e8c0f23aa025c04e814b0436520c11e8db308e20ee4349406982ba4b441b480d9083a01a445740d9934e01a60348dee81870324040407d81920962033c0c90bea175406480670122081403e8081093221b44a6407d812203242fa806700fa4a3493f82050216030c06c8c6523860446040816e81b30244064808110da2a4460d40c3812203242fa810700ce01f4946811d040a16fc040812f09424b1406c80c31a062a44234883914920c8c00588a30d46520c310828515e1030e0928779133501f606485f5020e16fc08585950b3601f423e81b3091501f606485f5020e16fc0338091018601f4102820f09321a4a061c0c90bea041c2df86f90b36165403380910216005c061867b02ce0d4c09891d7092e020434940c38036006400b811d0bea1be408385bf00ce042c13f816509b6066c104820f01861aa44cd4067838e009c30f406592d201940348067115901964648065125d043e0ab811081df089452140eba7e2175a01cc0390115) (q (ReplayFast.packedGroup 6 0x4c01480770006000400384870642005440d8b5113b60dc457c4015800200740e6800303de0f042838890802718f40018001000e37a40099019002a173481680450286434a022d02f1efa148403640418782003a014c205005200b402080030002001c0138d03039a0e4c86d804500d603240ea8321003642040cb8b4f1686022c2fe8af8808b000c0168d03039a034c05e90db00020074a11804503de0f04283827d01ce0ca2022c003005a00a40208d03039a436c0c48001000e009c0cb8b4d1856251c9a580831d92000c8308001000e031c42c949b029602bc2e683311d7501060018093109900b600680008053000c3e38001000e19f401487ad19d206aa014c0030f8e00040359116802b009c3ea80fa8027000ca2c400f82520002006c005002500060208029008200541da800d126200b44e681bd149a009c5668003018e52f454b86f521721e8439f8045155e029c03d8585001e396c740800102e90116020801526da003401689cd149a009c5668a9721721e6c3fd86f5000652f44989423009611f43a78a73008a2b444258a8f0f961e6442084a4808b009c5668a970dea24c43a78a73158203d45a489291ae22b3a020c00d009900a600680270006508c3e381cd028e43fc04280bb017a00540258401080e358c01484210862130c26686fb06920102006c00d005b000c025802111090036102804500062d84006802d295e16e418687df008e15441ad8316805b003402284a5039a0e54366802d00fa1ed2016c04500062d8400684a5039a0e54366807d024601546e3801521b600b202ac2430c25003602280031b762d8400684a706c609945fc8315060615445dc89f5160101163508045000613ba022c0030096011400a84a0808b01540228907213901560138b4d00aa402c2a48b4e80ab009c1588b4c808b020400a804503fa0152040c003043901f60018b1c800300046c6407982960fe4a4d405780060202019c5c700ae00cc041808c80e300fc19d404f80ba015c02781791a0e0434028861105660552027c05d00ae296401f8027009e012c03886110b1a19541fd808301ba05348a98097032e276c9d38d891d9202941aa8357061e24f2038c05d021600fc0938057009e012c52c805d0df200fc8cf849b00aa07f40cb82fb0456454c329801f0cfa035a027c057222a067c52c8027021600fc07e8cf900e203ac06e85bd15ca355c152804e80af017401f80571a120e440cb80710b764f842b980db2795015e01f8071289a0cec37c883501620d3c27184dd13b6020c9d38ec915f2100467f835725762c5a02ac9b30451013e17d8dd30451011600182050026011400a8dbb009b340c0138acd0006073486d947715450116022804d009e08fc11e8e74809f3d0c1218e28809b004c10280031811011600982050006011416e8a4c808b004c1028003004e07f44398acd008a073486d81771a250116001804b0f82000ca118c53031d004e003801300061d5c40d81431a05004e3ab82050006508c3e380b3009a004c4c68003149a520c19584870c22216a009c0070006004ca4d8a4c8027276c0138b4d05e6000c2e685cf2032251c0de8045039a050c069814b016a040c0b18012808b0bcc022814b1499011608b8103008a2c8a009c37b002501363ab8b088083009c020403b80520a3a016c003004e043c510837328b100a62378414804703c4728401181ce2e2c080400f86ce029c124400d801a18448ce400d801e2a62001c003025202fc027809b005a00ec0888023001a0044164802903fa0a4c5784029894e256a008c00d022202fc001881f01a200a40088c5d01e644544ad4029805202fc001881f0cd61bfc68140298222003461e804f005a00ec04d80d1019e000c01380f9093211c414a92c903b601f40839138801b08140068023009e00b401d809b005202dc06a8b6303f6013408181368053008c2008023013642cc526400d8046101c26184010136013c016803b017e000c40f80d1019e009c33487d30cd609a437f800d079a04d402b823300aa2b34526893115a200a454b8acb1aa2212464981c5025a45b202bc003026a02fc40f87d30046013c016803b01362a8c06a8b63185207ec0998088804702fc001881f0046009c03c86690f9a1f4c0e981e1101a015a088c09b017e000c40f802707ce044403c81d282230f9c00180271c460a9c9a181078432187a05fc0bf00061b1205fc0bf295e129205fc205017e194c04d810700aa1e3a083c09b040a041c5b18a4c821f1dfc23f8760817f000c01a90fd093e003404880bf234a08140018027009e026c1d88c29101a15f4526410783fa0b4449340e3807e217a06fc03f069e03164538d02816300fc06f40a9807e4272043c03f1c4501d601f833880e72054037c03f25b901a601f8835020d019e01f883480bb00fc0434053800a11aa023c0b1141a04e201fc03f00f2001c291403f8216001c01f804700a618a400381510349014e02380a900d2174c02e806724fe001c60f803f02161754978806f1206136c2b681b7198a0b24149805280df019c054802700ba0e7c8994067878202a202ec0a900d249fc003803f00cd011e01f80a900d2001c023927f00ba019e1d9804f00950176003804b25e202a4034803f008e4a34085800700ba14242958cc500ce13b409d806f0522) (ReplayFast.packedGroup 6 0x108001009e0952000c2550012002c0008031007e0244075819713b61c0403d80d916be03b2000c0030002095400583910e0201ec2dd85bd00e201ac01f800d000e001420083df210207bc01e80170a1635cc1d981ff090a0ca2006c003007e30fa003c00304aa002c01f8197001a00241f385c7005e001c13d8323063a2ffca4d805910b1001e0078255001600fc0cb800d0012020c003400f8002002c00792a10781003e12a800b0006002401f8197002600341f385c704f60c8c18e82bb17fe41840a5949b10b2015406581dd0206363a003c039274e001c019400d84aa002c1c8870100f616ec0388009007e03fc0748937039e027418e861b0021002e29182550006000401f870100f600dc2dd806b012231041df8003007e1004218870100f616f403592b901c6026c84581970f690026001803f0002101c26f840100d6002437e806f00fa007c0488d728013000c000800907820a8c01f84010936343400580990722340a005c003007e000420380090782126c10280710546137c200806b261201dc380808f065601b443d826b003900261518003007e101c26f809102e201da000c0850012000419587010016019c013400b8012002c250800e80031d5c000400b8012122a000c00d00ce1c04004800b00020cb43298014801b0004006803f005a015ca4d814b2906090c0134015861a00d2000c001257a002400185bf1112186a000c00100d60112000c00d00ba01ac004803f009a000401385fb015500360389081002e00343808067032900360408009011d002e0058057040a00340048329000600fc6dd802d0b7e019c444870112ce00540608022802b377c7f283bb1e4a186c5bc400d80120ca410280571b7629ca005c0090652015c0f980508013095400486fd00ce081c1908323009e00fc022802d0002009c1b7807e801301cc2914007807e171c0a5949b10b23d7402588691b1d000e043800322a2001c3f68008800f000c004803f000e0954380800b01be065c00680e5012208ac11384f70f66120a006c00b008e2682005c255000e00fc035800b01220462005c06b000e081403c8028800f021c00481ed03de4204684850b0036001c02980090062000c23e83c100d1001e001847d23860412001c019007e20144d0804704aa013c6268003001237a4018802b002a0124521400384aa00241c8804f0006287c4d0803f00162cdc1ae800d00b6001c002831d032e206c12e8279151626e42724007800e29b2006c00904aa002c59b8015000a2e52005c36f166d000e12a800302c20024027832302020e0c1b9836d172d000e01289a1001200340158d03009e002c00180f7000a0c7400a8b3d15c22cec5218b050dd601240c1862503f237a4347876c802b00fc0728197012203aa001c3b5009e268400180f700b600240278161007e171c13d8005063a065c40d843f002a010c55a806106e60192015c009166e003e01f8c910fb600148cd400d8056340c4d08009009e01ac0078c3715562ccc024806306e637a2005c009009e00fc02b800b1bd200346c580ef06da03941b98005172d00360048057001637a41c8804f0e0205844d082f3007e010c006803b02d215340fb8e0b0256044c02f402b9a06013c035800f186e2ccc04f83731cc1002600c803f100a01ac0148037001200ac18d89a0801301ac01f807500de148c4d080910012010404093f105460d3c32781e6806f148c02d8036810f006401f8804810b081402b8050803301ac00c4079807e01e200cc019069d01b619686fd19ba0cb200cc06d00d6403c0428019003e07c42838091000a431c028408580da01ac80783e10a1e14240f88017000a431c0a2406d807e01ac843819680b30774a434055a1de520a025c3f904a21f7200ec1090746007201ec09500a900de01e803700da095a01bc06d07ce3fec7298401006e10c47ce40379e3e00dc7fc85cd03ca02e402581dd0fde1d6488183571fc900f66ef92f11ff601647ce803d03e2420491f8ff90a3a3ff42e680850546021c035807501524a3c5268b4f069e1fbc2a28407080204847f98d03009e1e02042d2f11ff63fe42e680591f3a2d3411c8fe4800f018c003408182f2008203ec03f0f0d01ee01f85d680ef00fc67f404b84760522006c04b143e2cec04f800c80db00fc010406b807e0312001c9a10186000a02fc9a1187a2cec59e85f90281000600080a280b300040eb405580022a22026c00123a5012e00080a0808f0004066404580020382021c00105cd010600080ac8077000410b402d80020572015c001008500a6000877c80170004005402780021cd2012c001037d002600080088043000412c401d821600aa00ac001118d004e00088da801f0004479400d800223e2003c00111bd000e46b8001801e00040108003110a00060038029001e000401692a0800f00040068006801f000c0204007800600040148007004e042c00781eb065a073400e8143004a436c06980bd0026005409581ef0782141c623803b08d2017a00ac01300060004007832d003a042c01281430052261401c401380060004007832d039a034c05e801d02160094014800710124b5c008c1970071003e00180010052001c009800f002a0c241e0854300b2004200ac02900061f1c009836300020734190817c8027)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31860 : (runProg 6 (evenMask 217) (s31860,get4 s31860 0) p31860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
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
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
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
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h40 h48 h70 h76 h84 h86 h87 h88 h94 h98 h99 h104 h106 h112 h116
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u35 := (R u99 Z1765 99)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s31860 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3829,(R Z7679 u116 116),(R u1 Z3 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5134 u48 48) u112 112),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R (R (R Z1973 u70 70) u98 98) u104 104),Z5716,(R (R (R Z1973 u70 70) u98 98) u104 104),(R (R (R Z1973 u70 70) u98 98) u104 104)⟩,⟨Z2986,Z6874,Z2986,Z2986⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4450,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1291,(R Z5239 u84 84),Z1291,Z1291⟩,⟨Z2245,(R (R Z5865 u48 48) u112 112),Z2245,Z2245⟩,⟨(R u127 Z3163 127),(R (R Z7034 u70 70) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z483,(R (R Z4894 u48 48) u112 112),Z483,Z483⟩,⟨Z1401,(R Z5341 u86 86),Z1401,Z1401⟩,⟨(R u49 Z2514 49),(R Z6308 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3299 127),Z7186,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4999 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5525 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2767,(R Z6719 u70 70),Z2767,Z2767⟩,⟨Z3577,(R (R Z7354 u34 34) u98 98),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3866,(R (R Z7724 u94 94) u116 116),(R u65 Z25 65)⟩,⟨Z1025,(R (R Z5168 u48 48) u112 112),Z1025,Z1025⟩,⟨(R u40 Z2042 40),(R Z5768 u106 106),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R Z3017 u106 106),(R Z6901 u70 70),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z262,(R (R Z4718 u48 48) u112 112),Z262,Z262⟩,⟨Z1307,(R Z5272 u84 84),Z1307,Z1307⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z5968,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3202,(R (R Z7058 u34 34) u98 98),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4923 u76 76) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1427,(R Z5367 u86 86),Z1427,Z1427⟩,⟨(R u49 Z2543 49),(R (R Z6456 u34 34) u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3366,Z7233,Z3366,Z3366⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5025 u48 48) u76 76) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u99 Z1799 99),(R Z5571 u106 106),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2796,Z6746,Z2796,Z2796⟩,⟨Z3618,(R Z7431 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),(R Z4122 u84 84),(R (R Z7758 u34 34) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨Z1095,(R (R Z5198 u84 84) u86 86),Z1095,Z1095⟩,⟨Z2109,(R Z5800 u106 106),Z2109,Z2109⟩,⟨Z3080,(R Z6930 u70 70),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4768 u84 84) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1336 u94 94),(R (R (R (R Z5294 u48 48) u84 84) u106 106) u112 112),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2347,(R (R (R Z6064 u34 34) u70 70) u98 98),Z2347,Z2347⟩,⟨(R u63 Z3235 63),Z7114,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z591,(R (R Z4942 u76 76) u86 86),Z591,Z591⟩,⟨Z1492,(R Z5394 u86 86),Z1492,Z1492⟩,⟨(R u113 Z2635 113),(R (R Z6539 u34 34) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3458,(R (R (R Z7254 u34 34) u98 98) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z761 15),(R Z5061 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),Z5615,(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨(R u127 Z2846 127),Z6774,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3699,(R Z7480 u116 116),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z152,(R Z4259 u86 86),Z152,Z152⟩,⟨Z1247,(R (R (R (R Z5218 u48 48) u84 84) u87 87) u112 112),Z1247,Z1247⟩,⟨Z2152,(R (R Z5834 u48 48) u112 112),Z2152,Z2152⟩,⟨Z3116,(R (R Z6987 u70 70) u94 94),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z440 65),(R Z4819 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1377,(R (R Z5318 u86 86) u87 87),Z1377,Z1377⟩,⟨Z2384,Z6186,Z2384,Z2384⟩,⟨(R u127 Z3259 127),(R (R (R Z7134 u34 34) u98 98) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z671,(R (R Z4972 u76 76) u106 106),Z671,Z671⟩,⟨Z1511,(R Z5464 u87 87),Z1511,Z1511⟩,⟨(R u49 Z2707 49),(R (R Z6564 u34 34) u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3528,Z7305,Z3528,Z3528⟩⟩,⟨⟨Z875,(R (R Z5095 u87 87) u106 106),Z875,Z875⟩,⟨(R Z1920 u97 97),(R (R Z5659 u48 48) u112 112),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2935,Z6824,Z2935,Z2935⟩,⟨Z3765,(R (R Z7596 u34 34) u98 98),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3843,Z7684,(R u1 Z7 1)⟩,⟨(R Z969 u87 87),(R Z5141 u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1977,Z5724,Z1977,Z1977⟩,⟨Z2992,(R Z6878 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z199 1),Z4470,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1295,(R Z5248 u84 84),Z1295,Z1295⟩,⟨Z2252,Z5872,Z2252,Z2252⟩,⟨Z3175,Z7038,Z3175,Z3175⟩⟩,⟨⟨Z502,(R (R Z4904 u76 76) u84 84),Z502,Z502⟩,⟨Z1405,(R (R (R Z5348 u48 48) u86 86) u112 112),Z1405,Z1405⟩,⟨(R u113 Z2526 113),Z6344,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3321,Z7197,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5005 u76 76) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1628 u24 24),(R (R Z5538 u48 48) u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2774,(R Z6727 u70 70),Z2774,Z2774⟩,⟨Z3591,(R (R Z7360 u34 34) u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R Z7729 u94 94),(R u65 Z31 65)⟩,⟨(R (R Z1071 u86 86) u87 87),(R (R Z5179 u48 48) u112 112),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨(R (R u40 Z2051 40) u48 48),Z5777,(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨(R u127 Z3045 127),(R (R (R Z6907 u34 34) u70 70) u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z268,(R Z4741 u76 76),Z268,Z268⟩,⟨Z1314,(R Z5276 u84 84),Z1314,Z1314⟩,⟨Z2326,(R (R Z5991 u34 34) u98 98),Z2326,Z2326⟩,⟨Z3211,(R Z7071 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4927 u76 76) u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5375 u86 86) u106 106),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2550 49),Z6488,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3376,Z7237,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z748 79),(R Z5033 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u99 Z1809 99),(R (R Z5582 u48 48) u112 112),(R u99 Z1809 99),(R u99 Z1809 99)⟩,⟨(R Z2803 u86 86),Z6752,(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3663,(R Z7439 u94 94),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4174 u48 48) u112 112),(R (R Z7762 u34 34) u98 98),(R u65 Z115 65)⟩,⟨(R Z1102 u24 24),(R (R Z5202 u84 84) u86 86),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R (R Z2131 u97 97) u106 106),(R (R Z5811 u48 48) u112 112),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨Z3087,(R Z6941 u70 70),Z3087,Z3087⟩⟩,⟨⟨(R u40 Z360 40),(R (R Z4777 u84 84) u106 106),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R Z1340 u94 94),(R Z5302 u84 84),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2355,Z6104,Z2355,Z2355⟩,⟨(R u63 Z3247 63),(R (R (R Z7118 u34 34) u94 94) u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4949 u76 76) u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1497 u94 94),(R (R (R Z5404 u48 48) u86 86) u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2665,(R (R Z6548 u34 34) u98 98),Z2665,Z2665⟩,⟨Z3467,Z7285,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z786 79),(R Z5065 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1894,(R (R (R Z5634 u48 48) u106 106) u112 112),Z1894,Z1894⟩,⟨Z2860,Z6778,Z2860,Z2860⟩,⟨Z3706,(R Z7567 u94 94),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z161,(R Z4290 u86 86),Z161,Z161⟩,⟨Z1262,(R Z5224 u84 84),Z1262,Z1262⟩,⟨(R u99 Z2217 99),(R (R (R Z5843 u48 48) u106 106) u112 112),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R Z3121 u116 116),(R (R Z6991 u70 70) u94 94),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z449 65),Z4859,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1388,(R Z5327 u86 86),Z1388,Z1388⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z6194 u34 34) u98 98),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3264,(R Z7164 u116 116),Z3264,Z3264⟩⟩,⟨⟨Z688,(R Z4980 u76 76),Z688,Z688⟩,⟨Z1515,(R Z5479 u87 87),Z1515,Z1515⟩,⟨(R u113 Z2727 113),(R Z6619 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3540,(R (R Z7333 u34 34) u98 98),Z3540,Z3540⟩⟩,⟨⟨Z888,Z5106,Z888,Z888⟩,⟨(R u40 Z1926 40),(R (R Z5668 u48 48) u112 112),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2947 113),(R (R (R Z6829 u34 34) u94 94) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3794,(R Z7639 u94 94),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,(R (R (R Z7689 u34 34) u94 94) u98 98),(R u1 Z14 1)⟩,⟨Z978,Z5148,Z978,Z978⟩,⟨(R u99 Z2022 99),(R (R Z5739 u48 48) u112 112),(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨Z3004,(R Z6886 u70 70),Z3004,Z3004⟩⟩,⟨⟨Z218,Z4550,Z218,Z218⟩,⟨Z1299,(R Z5257 u84 84),Z1299,Z1299⟩,⟨Z2262,Z5907,Z2262,Z2262⟩,⟨Z3188,(R (R Z7043 u34 34) u98 98),Z3188,Z3188⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4910 u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1409,(R Z5353 u86 86),Z1409,Z1409⟩,⟨(R u113 Z2531 113),(R (R Z6411 u34 34) u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3326,Z7215,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z731 15),(R Z5012 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u88 Z1649 88),Z5550,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2778,Z6732,Z2778,Z2778⟩,⟨Z3596,Z7390,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R (R Z7743 u34 34) u98 98),(R u1 Z37 1)⟩,⟨Z1081,(R (R Z5189 u48 48) u112 112),Z1081,Z1081⟩,⟨(R (R u40 Z2055 40) u48 48),(R (R Z5785 u48 48) u112 112),(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,⟨(R u127 Z3056 127),(R Z6915 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z272,(R Z4749 u76 76),Z272,Z272⟩,⟨Z1322,(R Z5282 u84 84),Z1322,Z1322⟩,⟨Z2330,(R Z6032 u70 70),Z2330,Z2330⟩,⟨Z3220,Z7080,Z3220,Z3220⟩⟩,⟨⟨Z580,(R (R (R (R Z4933 u48 48) u76 76) u84 84) u112 112),Z580,Z580⟩,⟨Z1452,(R Z5381 u86 86),Z1452,Z1452⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6504 u94 94),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3413,(R Z7244 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5047 u48 48) u76 76) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5598,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u63 Z2808 63),Z6760,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3683,(R Z7443 u94 94),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4202 u84 84),(R (R (R Z7766 u34 34) u98 98) u116 116),(R u65 Z126 65)⟩,⟨(R Z1154 u24 24),(R (R Z5206 u84 84) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2137,Z5816,Z2137,Z2137⟩,⟨Z3096,(R (R Z6971 u70 70) u94 94),Z3096,Z3096⟩⟩,⟨⟨(R u88 Z396 88),(R Z4785 u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1363,(R (R (R Z5309 u48 48) u84 84) u112 112),Z1363,Z1363⟩,⟨Z2365,(R (R Z6130 u34 34) u98 98),Z2365,Z2365⟩,⟨(R u127 Z3251 127),(R Z7124 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4954 u76 76) u87 87),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1503,(R (R (R Z5414 u48 48) u86 86) u112 112),Z1503,Z1503⟩,⟨Z2670,(R (R Z6555 u34 34) u98 98),Z2670,Z2670⟩,⟨Z3493,(R Z7290 u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5072 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1901,(R (R Z5647 u48 48) u112 112),Z1901,Z1901⟩,⟨(R Z2881 u24 24),Z6788,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3722,(R Z7583 u94 94),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z166,(R Z4306 u86 86),Z166,Z166⟩,⟨Z1282,(R (R Z5228 u84 84) u106 106),Z1282,Z1282⟩,⟨(R u99 Z2224 99),(R (R (R Z5848 u48 48) u106 106) u112 112),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u63 Z3127 63),(R (R (R Z6997 u34 34) u70 70) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z459,Z4867,Z459,Z459⟩,⟨Z1393,(R Z5331 u86 86),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6222 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3269 63),Z7173,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z694,(R (R (R Z4987 u48 48) u76 76) u112 112),Z694,Z694⟩,⟨Z1519,(R (R Z5492 u87 87) u106 106),Z1519,Z1519⟩,⟨(R u113 Z2738 113),Z6688,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3557,Z7341,Z3557,Z3557⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z5114,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1933,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1933,Z1933⟩,⟨(R u113 Z2956 113),(R Z6837 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3811,(R (R Z7644 u34 34) u98 98),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R (R (R (R Z7694 u34 34) u94 94) u98 98) u116 116),(R u65 Z20 65)⟩,⟨Z985,Z5155,Z985,Z985⟩,⟨(R u40 Z2034 40),(R (R Z5749 u48 48) u112 112),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z3013,(R (R (R Z6891 u34 34) u70 70) u98 98),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4658 u48 48) u106 106) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1303,(R Z5266 u84 84),Z1303,Z1303⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z5939,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3198,Z7052,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z519 15),(R Z4918 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1413,(R Z5361 u86 86),Z1413,Z1413⟩,⟨(R u113 Z2538 113),(R Z6452 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3352,(R Z7224 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z738 15),(R Z5018 u76 76),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5562 u48 48) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2787,(R (R Z6738 u34 34) u98 98),Z2787,Z2787⟩,⟨Z3614,(R (R Z7413 u34 34) u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,(R (R Z7754 u34 34) u98 98),(R u1 Z43 1)⟩,⟨Z1085,(R (R Z5194 u84 84) u86 86),Z1085,Z1085⟩,⟨Z2104,(R Z5796 u106 106),Z2104,Z2104⟩,⟨(R u127 Z3063 127),(R (R Z6921 u70 70) u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4758,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1329,(R (R (R Z5288 u48 48) u84 84) u112 112),Z1329,Z1329⟩,⟨Z2342,(R (R Z6060 u70 70) u94 94),Z2342,Z2342⟩,⟨(R Z3228 u94 94),Z7102,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z586,(R (R Z4938 u76 76) u86 86),Z586,Z586⟩,⟨Z1470,(R Z5387 u86 86),Z1470,Z1470⟩,⟨(R u49 Z2598 49),(R Z6527 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3432,(R (R Z7249 u34 34) u98 98),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z757 79),(R Z5054 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 Z1836 40),Z5607,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u63 Z2826 63),Z6764,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3692,(R (R Z7449 u34 34) u98 98),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R (R Z4238 u48 48) u84 84) u112 112),(R Z7846 u116 116),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u88 (R (R (R Z1231 u84 84) u86 86) u87 87) 88),(R (R Z5211 u84 84) u87 87),(R u88 (R (R (R Z1231 u84 84) u86 86) u87 87) 88),(R u88 (R (R (R Z1231 u84 84) u86 86) u87 87) 88)⟩,⟨Z2143,(R (R Z5824 u48 48) u112 112),Z2143,Z2143⟩,⟨Z3107,(R (R Z6979 u70 70) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4792 u86 86) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1370,(R (R Z5314 u86 86) u87 87),Z1370,Z1370⟩,⟨(R Z2369 u48 48),Z6155,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3255 127),(R (R Z7129 u34 34) u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4967 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1507,(R (R Z5424 u87 87) u106 106),Z1507,Z1507⟩,⟨Z2700,(R (R (R Z6559 u34 34) u98 98) u116 116),Z2700,Z2700⟩,⟨Z3517,(R Z7296 u94 94),Z3517,Z3517⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5081 u86 86) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1912,Z5652,Z1912,Z1912⟩,⟨Z2912,(R (R Z6808 u34 34) u98 98),Z2912,Z2912⟩,⟨Z3735,(R (R Z7592 u34 34) u98 98),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4406 u48 48) u112 112),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1287,(R Z5235 u84 84),Z1287,Z1287⟩,⟨(R u99 Z2235 99),(R (R Z5858 u48 48) u112 112),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u127 Z3152 127),(R Z7011 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z478,Z4874,Z478,Z478⟩,⟨Z1397,(R (R (R Z5336 u48 48) u86 86) u112 112),Z1397,Z1397⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6256 u34 34) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),(R (R Z7178 u34 34) u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z704,(R Z4991 u76 76),Z704,Z704⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5512,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2745 113),(R Z6713 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3566,(R Z7349 u94 94),Z3566,Z3566⟩⟩,⟨⟨Z922,(R (R Z5123 u48 48) u112 112),Z922,Z922⟩,⟨(R u40 Z1940 40),(R (R Z5704 u48 48) u112 112),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2977,(R (R Z6844 u34 34) u98 98),Z2977,Z2977⟩,⟨Z3817,(R (R (R Z7649 u34 34) u98 98) u116 116),Z3817,Z3817⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,Z7680,(R u1 Z4 1)⟩,⟨(R (R Z965 u84 84) u87 87),Z5136,(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,⟨(R (R Z1974 u70 70) u104 104),(R (R Z5721 u48 48) u112 112),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2987,(R Z6875 u116 116),Z2987,Z2987⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4454 u48 48) u112 112),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1292,(R (R (R Z5243 u48 48) u84 84) u112 112),Z1292,Z1292⟩,⟨Z2246,(R (R Z5869 u48 48) u112 112),Z2246,Z2246⟩,⟨(R u127 Z3164 127),(R (R Z7035 u70 70) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z484,(R (R Z4898 u48 48) u112 112),Z484,Z484⟩,⟨Z1402,(R Z5342 u86 86),Z1402,Z1402⟩,⟨(R u49 Z2519 49),(R (R Z6310 u34 34) u98 98),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R Z3316 u112 112),Z7187,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z5000 u76 76),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5532,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2768,(R (R Z6720 u70 70) u94 94),Z2768,Z2768⟩,⟨Z3578,(R (R Z7356 u34 34) u98 98),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3868,(R Z7725 u94 94),(R u65 Z26 65)⟩,⟨Z1038,(R (R (R Z5174 u48 48) u106 106) u112 112),Z1038,Z1038⟩,⟨(R u40 Z2043 40),(R (R (R Z5770 u48 48) u106 106) u112 112),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u63 Z3024 63),(R Z6902 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z263,Z4726,Z263,Z263⟩,⟨Z1308,(R (R (R Z5273 u48 48) u84 84) u112 112),Z1308,Z1308⟩,⟨Z2295,Z5982,Z2295,Z2295⟩,⟨Z3203,Z7063,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4924 u76 76) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1433,(R (R (R Z5369 u48 48) u86 86) u112 112),Z1433,Z1433⟩,⟨(R u49 Z2545 49),Z6474,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3372,Z7234,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z745 79),(R Z5026 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u99 Z1800 99),(R (R Z5573 u48 48) u112 112),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2800,Z6748,Z2800,Z2800⟩,⟨Z3619,Z7432,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,(R Z4126 u86 86),(R (R Z7759 u34 34) u98 98),Z88⟩,⟨Z1096,(R (R Z5199 u84 84) u86 86),Z1096,Z1096⟩,⟨Z2121,(R Z5801 u106 106),Z2121,Z2121⟩,⟨Z3082,(R Z6934 u70 70),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z344 79),(R Z4772 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1337 u94 94),(R (R Z5296 u84 84) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2348,(R Z6084 u70 70),Z2348,Z2348⟩,⟨(R u63 Z3239 63),(R Z7115 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4943 u76 76) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1494 u94 94),(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 (R u99 Z2636 99) 113),(R (R Z6540 u34 34) u98 98),(R u113 (R u99 Z2636 99) 113),(R u113 (R u99 Z2636 99) 113)⟩,⟨Z3463,(R (R Z7255 u34 34) u98 98),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z763 15),(R Z5062 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1871,(R (R Z5621 u48 48) u112 112),Z1871,Z1871⟩,⟨(R u127 Z2849 127),Z6775,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3701,Z7481,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z158,(R Z4262 u86 86),Z158,Z158⟩,⟨Z1248,(R (R Z5220 u84 84) u87 87),Z1248,Z1248⟩,⟨Z2155,Z5835,Z2155,Z2155⟩,⟨(R Z3118 u116 116),(R (R Z6988 u70 70) u94 94),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4822 u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,(R (R (R Z5320 u86 86) u87 87) u106 106),Z1381,Z1381⟩,⟨Z2394,Z6188,Z2394,Z2394⟩,⟨(R u127 Z3260 127),(R (R Z7135 u34 34) u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z679,(R (R (R Z4975 u48 48) u76 76) u112 112),Z679,Z679⟩,⟨Z1512,(R (R (R Z5469 u48 48) u87 87) u112 112),Z1512,Z1512⟩,⟨(R u49 Z2712 49),(R (R Z6566 u34 34) u98 98),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3531,(R Z7321 u94 94),Z3531,Z3531⟩⟩,⟨⟨Z877,(R Z5100 u87 87),Z877,Z877⟩,⟨(R Z1922 u97 97),Z5661,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u113 Z2940 113),(R Z6826 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3773,(R Z7631 u116 116),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3845,(R Z7685 u116 116),(R u1 Z8 1)⟩,⟨Z972,(R (R Z5144 u48 48) u112 112),Z972,Z972⟩,⟨(R Z2003 u35 35),(R (R Z5728 u48 48) u112 112),(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨Z2995,(R Z6881 u116 116),Z2995,Z2995⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4498 u48 48) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1296,(R Z5249 u84 84),Z1296,Z1296⟩,⟨Z2256,Z5883,Z2256,Z2256⟩,⟨Z3177,Z7040,Z3177,Z3177⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4905 u76 76) u86 86),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1406,(R Z5349 u86 86),Z1406,Z1406⟩,⟨(R u113 Z2527 113),Z6404,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3323,Z7198,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5008 u48 48) u76 76) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1629,Z5540,Z1629,Z1629⟩,⟨Z2775,(R (R Z6728 u70 70) u116 116),Z2775,Z2775⟩,⟨Z3593,(R (R Z7361 u34 34) u98 98),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3876,(R (R Z7730 u94 94) u116 116),(R (R u65 Z34 65) u97 97)⟩,⟨(R (R Z1072 u86 86) u87 87),(R (R Z5183 u48 48) u112 112),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R (R u40 Z2052 40) u48 48),(R (R Z5779 u48 48) u112 112),(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨(R u127 Z3049 127),(R Z6912 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z269,(R Z4742 u76 76),Z269,Z269⟩,⟨Z1316,(R Z5277 u84 84),Z1316,Z1316⟩,⟨Z2327,(R (R Z5992 u34 34) u98 98),Z2327,Z2327⟩,⟨Z3214,(R (R Z7072 u34 34) u98 98),Z3214,Z3214⟩⟩,⟨⟨Z567,(R (R Z4928 u76 76) u84 84),Z567,Z567⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5378 u48 48) u86 86) u112 112),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2572 113),(R (R (R Z6494 u34 34) u94 94) u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3378,(R (R (R Z7238 u34 34) u94 94) u98 98),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u99 (R Z1812 u97 97) 99),(R (R Z5583 u48 48) u112 112),(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨(R Z2804 u86 86),(R Z6753 u94 94),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3665,(R Z7440 u94 94),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4178,(R (R (R Z7763 u34 34) u98 98) u116 116),(R u65 Z116 65)⟩,⟨(R Z1150 u24 24),(R (R Z5203 u84 84) u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R Z2133 u97 97) u106 106),(R (R Z5812 u48 48) u112 112),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z3091,(R Z6942 u70 70),Z3091,Z3091⟩⟩,⟨⟨(R u40 Z366 40),(R (R (R Z4780 u48 48) u84 84) u112 112),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1341,(R (R (R Z5303 u48 48) u84 84) u112 112),Z1341,Z1341⟩,⟨Z2356,Z6123,Z2356,Z2356⟩,⟨(R u127 Z3248 127),(R Z7120 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4950 u76 76) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1499,(R (R (R Z5408 u48 48) u86 86) u112 112),Z1499,Z1499⟩,⟨Z2666,(R (R Z6550 u34 34) u98 98),Z2666,Z2666⟩,⟨Z3488,Z7286,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5066 u84 84) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1896,(R Z5636 u106 106),Z1896,Z1896⟩,⟨Z2870,Z6781,Z2870,Z2870⟩,⟨Z3716,(R (R Z7568 u34 34) u98 98),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4298 u48 48) u86 86) u112 112),Z163,Z163⟩,⟨Z1264,(R Z5225 u84 84),Z1264,Z1264⟩,⟨Z2218,(R Z5845 u106 106),Z2218,Z2218⟩,⟨(R Z3122 u116 116),(R (R (R Z6993 u34 34) u70 70) u98 98),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4861 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1389,(R Z5328 u86 86),Z1389,Z1389⟩,⟨(R Z2398 u112 112),(R (R Z6195 u34 34) u98 98),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u63 Z3265 63),Z7165,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z689,(R Z4981 u76 76),Z689,Z689⟩,⟨Z1516,(R (R (R Z5484 u48 48) u87 87) u112 112),Z1516,Z1516⟩,⟨(R u113 Z2731 113),(R Z6663 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3542,Z7338,Z3542,Z3542⟩⟩,⟨⟨Z889,(R Z5108 u106 106),Z889,Z889⟩,⟨(R u40 Z1927 40),Z5671,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2952 113),(R Z6834 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3795,(R (R Z7640 u94 94) u116 116),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R (R (R Z7691 u34 34) u94 94) u98 98),(R u1 Z15 1)⟩,⟨Z979,(R Z5150 u106 106),Z979,Z979⟩,⟨(R Z2027 u104 104),(R (R Z5743 u48 48) u112 112),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3006,(R Z6888 u70 70),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4574 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1300,(R Z5258 u84 84),Z1300,Z1300⟩,⟨(R Z2263 u48 48),(R Z5911 u94 94),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3189,Z7048,Z3189,Z3189⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4911 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1410,(R Z5354 u86 86),Z1410,Z1410⟩,⟨(R u113 Z2533 113),(R (R Z6412 u34 34) u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3327,(R Z7216 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5014 u76 76) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u88 Z1650 88),(R Z5552 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2779,Z6733,Z2779,Z2779⟩,⟨Z3598,(R Z7392 u116 116),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R (R Z7744 u34 34) u98 98),(R u1 Z38 1)⟩,⟨Z1082,Z5190,Z1082,Z1082⟩,⟨(R (R u40 Z2056 40) u48 48),Z5788,(R (R u40 Z2056 40) u48 48),(R (R u40 Z2056 40) u48 48)⟩,⟨(R u127 Z3057 127),(R Z6916 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z273,(R Z4750 u76 76),Z273,Z273⟩,⟨Z1323,(R Z5283 u84 84),Z1323,Z1323⟩,⟨Z2331,(R Z6052 u70 70),Z2331,Z2331⟩,⟨(R Z3225 u94 94),Z7095,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z581,(R (R Z4934 u76 76) u84 84),Z581,Z581⟩,⟨Z1453,(R Z5382 u86 86),Z1453,Z1453⟩,⟨Z2594,(R Z6512 u94 94),Z2594,Z2594⟩,⟨Z3415,(R (R Z7245 u94 94) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5051 u48 48) u76 76) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u99 (R Z1817 u97 97) 99),Z5599,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨(R u63 Z2811 63),(R Z6761 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3689,(R (R Z7445 u34 34) u98 98),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z4206 u84 84),(R (R (R Z7767 u34 34) u98 98) u116 116),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u88 Z1228 88),(R (R Z5207 u84 84) u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2139,(R Z5817 u106 106),Z2139,Z2139⟩,⟨Z3097,(R (R (R Z6972 u34 34) u70 70) u98 98),Z3097,Z3097⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4787 u86 86),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1364,(R Z5310 u84 84),Z1364,Z1364⟩,⟨Z2366,(R (R Z6131 u34 34) u98 98),Z2366,Z2366⟩,⟨(R u127 Z3252 127),(R (R Z7125 u94 94) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R (R Z4962 u48 48) u76 76) u87 87) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1504,(R Z5415 u86 86),Z1504,Z1504⟩,⟨Z2671,(R (R Z6556 u34 34) u98 98),Z2671,Z2671⟩,⟨Z3495,(R Z7291 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5074 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1905,(R (R Z5648 u48 48) u112 112),Z1905,Z1905⟩,⟨(R u88 Z2889 88),(R Z6790 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3727,(R Z7586 u94 94),Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z167,(R Z4310 u86 86),Z167,Z167⟩,⟨Z1283,(R (R (R Z5231 u48 48) u84 84) u112 112),Z1283,Z1283⟩,⟨Z2225,(R (R (R Z5849 u48 48) u106 106) u112 112),Z2225,Z2225⟩,⟨(R u63 Z3128 63),(R (R (R (R Z6998 u34 34) u70 70) u98 98) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z471,Z4868,Z471,Z471⟩,⟨Z1394,(R Z5332 u86 86),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6228,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3271 63),Z7175,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z695,(R Z4988 u76 76),Z695,Z695⟩,⟨Z1520,(R (R (R Z5504 u48 48) u87 87) u112 112),Z1520,Z1520⟩,⟨(R u113 Z2739 113),Z6695,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3560,Z7342,Z3560,Z3560⟩⟩,⟨⟨(R Z914 u84 84),Z5115,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1934,(R (R Z5694 u48 48) u112 112),Z1934,Z1934⟩,⟨(R u113 Z2958 113),(R (R Z6840 u34 34) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3813,(R (R Z7646 u34 34) u98 98),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R (R (R Z7695 u34 34) u94 94) u98 98),(R u65 Z21 65)⟩,⟨Z986,Z5156,Z986,Z986⟩,⟨(R u40 Z2036 40),(R (R Z5757 u48 48) u112 112),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R Z3014 u106 106),(R Z6896 u70 70),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4678 u48 48) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1304,(R Z5267 u84 84),Z1304,Z1304⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5956 u70 70),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3199,Z7053,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z525 15),(R Z4919 u76 76),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1414,(R Z5363 u86 86),Z1414,Z1414⟩,⟨(R u113 (R Z2540 u97 97) 113),(R (R Z6453 u34 34) u98 98),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3357,Z7226,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z741 15),(R Z5019 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u99 Z1796 99),(R Z5566 u106 106),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2790,Z6743,Z2790,Z2790⟩,⟨Z3615,(R Z7423 u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4034 u48 48) u112 112),(R (R Z7755 u34 34) u98 98),(R u65 Z63 65)⟩,⟨Z1086,(R (R Z5195 u84 84) u86 86),Z1086,Z1086⟩,⟨Z2105,(R Z5797 u106 106),Z2105,Z2105⟩,⟨Z3068,(R (R (R Z6922 u34 34) u70 70) u98 98),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z328 79),(R Z4761 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1330,(R Z5289 u84 84),Z1330,Z1330⟩,⟨Z2343,(R (R (R Z6061 u34 34) u70 70) u98 98),Z2343,Z2343⟩,⟨(R Z3229 u94 94),(R Z7104 u116 116),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z588,(R (R Z4939 u76 76) u86 86),Z588,Z588⟩,⟨Z1471,(R Z5388 u86 86),Z1471,Z1471⟩,⟨(R u113 (R u99 Z2632 99) 113),(R Z6528 u94 94),(R u113 (R u99 Z2632 99) 113),(R u113 (R u99 Z2632 99) 113)⟩,⟨Z3434,(R (R Z7251 u34 34) u98 98),Z3434,Z3434⟩⟩,⟨⟨Z758,(R Z5056 u76 76),Z758,Z758⟩,⟨(R u40 Z1837 40),Z5608,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u127 Z2834 127),Z6767,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3694,(R (R (R Z7450 u34 34) u98 98) u116 116),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z141,(R Z4242 u84 84),(R Z7847 u116 116),Z141⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5212 u84 84) u87 87),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2146,(R (R Z5828 u48 48) u112 112),Z2146,Z2146⟩,⟨Z3109,(R Z6980 u70 70),Z3109,Z3109⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4795 u48 48) u86 86) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1371,(R (R Z5315 u86 86) u87 87),Z1371,Z1371⟩,⟨(R Z2370 u48 48),(R Z6159 u116 116),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3256 127),(R (R Z7131 u34 34) u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4968 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1508,(R Z5433 u87 87),Z1508,Z1508⟩,⟨(R u49 Z2701 49),(R (R (R Z6560 u34 34) u98 98) u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3521,(R (R Z7297 u34 34) u98 98),Z3521,Z3521⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1913,Z5653,Z1913,Z1913⟩,⟨(R u49 Z2920 49),Z6817,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3745,(R (R Z7593 u34 34) u98 98),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4418,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1288,(R Z5236 u84 84),Z1288,Z1288⟩,⟨Z2238,(R (R Z5859 u48 48) u112 112),Z2238,Z2238⟩,⟨(R u127 Z3153 127),(R Z7027 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z480,(R (R Z4879 u48 48) u112 112),Z480,Z480⟩,⟨Z1398,(R Z5337 u86 86),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6283 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3294 127),Z7183,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z710,(R Z4992 u76 76),Z710,Z710⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5514 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2753,(R Z6714 u70 70),Z2753,Z2753⟩,⟨Z3572,(R (R Z7350 u94 94) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z934,Z5125,Z934,Z934⟩,⟨Z1944,Z5707,Z1944,Z1944⟩,⟨Z2978,(R (R (R Z6845 u34 34) u98 98) u116 116),Z2978,Z2978⟩,⟨Z3823,(R (R Z7650 u34 34) u98 98),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3841,Z7681,(R u1 Z5 1)⟩,⟨(R (R Z966 u84 84) u87 87),Z5137,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R Z1975 u70 70) u98 98),Z5722,(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,⟨Z2989,Z6876,Z2989,Z2989⟩⟩,⟨⟨Z194,Z4458,Z194,Z194⟩,⟨Z1293,(R Z5245 u84 84),Z1293,Z1293⟩,⟨Z2250,(R (R Z5870 u48 48) u112 112),Z2250,Z2250⟩,⟨(R u127 Z3165 127),(R Z7036 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z485,(R (R Z4899 u48 48) u112 112),Z485,Z485⟩,⟨Z1403,(R Z5343 u86 86),Z1403,Z1403⟩,⟨(R u49 Z2524 49),(R (R Z6311 u34 34) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,(R Z7191 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z5002 u76 76),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1606,Z5533,Z1606,Z1606⟩,⟨Z2769,(R (R (R Z6721 u34 34) u70 70) u98 98),Z2769,Z2769⟩,⟨Z3579,(R (R Z7357 u34 34) u98 98),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R Z7726 u94 94),(R u65 Z28 65)⟩,⟨Z1048,(R Z5175 u106 106),Z1048,Z1048⟩,⟨(R u40 Z2046 40),(R Z5772 u106 106),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u63 Z3025 63),(R Z6905 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z264,(R Z4733 u76 76),Z264,Z264⟩,⟨Z1310,(R Z5274 u84 84),Z1310,Z1310⟩,⟨Z2300,(R Z5988 u94 94),Z2300,Z2300⟩,⟨Z3208,(R Z7065 u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4925 u76 76) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5371 u86 86),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2546 49),Z6476,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3373,(R Z7235 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z746 79),(R Z5027 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u99 Z1801 99),(R (R Z5577 u48 48) u112 112),(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R Z2801 u86 86),Z6749,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3620,Z7433,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4138,(R (R (R Z7760 u34 34) u98 98) u116 116),(R u1 Z91 1)⟩,⟨(R Z1098 u24 24),(R (R Z5200 u84 84) u86 86),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2125,(R (R Z5803 u48 48) u112 112),Z2125,Z2125⟩,⟨Z3085,(R (R Z6935 u70 70) u94 94),Z3085,Z3085⟩⟩,⟨⟨(R Z349 u87 87),(R Z4774 u84 84),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1338,(R (R Z5297 u84 84) u106 106),Z1338,Z1338⟩,⟨Z2353,(R (R Z6091 u70 70) u116 116),Z2353,Z2353⟩,⟨(R u63 Z3242 63),Z7116,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1495 u94 94),(R (R Z5401 u86 86) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2656,(R (R Z6546 u34 34) u98 98),Z2656,Z2656⟩,⟨Z3464,(R (R Z7256 u34 34) u98 98),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z764 15),(R Z5063 u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1892,Z5623,Z1892,Z1892⟩,⟨(R Z2855 u87 87),(R Z6776 u116 116),(R Z2855 u87 87),(R Z2855 u87 87)⟩,⟨Z3703,(R Z7486 u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z159,(R Z4266 u86 86),Z159,Z159⟩,⟨Z1259,(R Z5222 u84 84),Z1259,Z1259⟩,⟨Z2212,(R Z5838 u106 106),Z2212,Z2212⟩,⟨(R Z3119 u116 116),(R (R (R Z6989 u70 70) u94 94) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z446 65),Z4839,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1383,(R (R (R (R Z5323 u48 48) u86 86) u87 87) u112 112),Z1383,Z1383⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6190 u94 94),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3261 127),(R (R Z7136 u34 34) u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z681,(R Z4976 u76 76),Z681,Z681⟩,⟨Z1513,(R Z5470 u87 87),Z1513,Z1513⟩,⟨(R u49 Z2717 49),(R (R Z6567 u34 34) u98 98),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3536,(R (R Z7322 u34 34) u98 98),Z3536,Z3536⟩⟩,⟨⟨Z885,Z5103,Z885,Z885⟩,⟨(R Z1923 u97 97),Z5662,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2943 113),Z6827,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3774,(R (R (R Z7633 u34 34) u94 94) u98 98),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3847,(R Z7686 u116 116),(R u1 Z9 1)⟩,⟨Z973,Z5146,Z973,Z973⟩,⟨(R u99 Z2015 99),(R (R (R Z5734 u48 48) u106 106) u112 112),(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨Z2998,(R Z6882 u116 116),Z2998,Z2998⟩⟩,⟨⟨(R u1 Z201 1),Z4502,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1297,(R Z5250 u84 84),Z1297,Z1297⟩,⟨Z2257,Z5895,Z2257,Z2257⟩,⟨Z3183,Z7041,Z3183,Z3183⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4907 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1407,(R Z5350 u86 86),Z1407,Z1407⟩,⟨(R u113 Z2529 113),(R Z6408 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3324,(R Z7199 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z728 15),(R Z5010 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1630 u24 24),(R (R Z5547 u48 48) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2776,(R Z6729 u70 70),Z2776,Z2776⟩,⟨Z3594,(R Z7374 u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z35,Z3879,(R (R Z7731 u94 94) u116 116),Z35⟩,⟨(R Z1074 u86 86),(R (R Z5187 u48 48) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z2053 40),(R (R Z5783 u48 48) u112 112),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u127 Z3050 127),(R Z6913 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z270,(R (R Z4744 u76 76) u106 106),Z270,Z270⟩,⟨Z1317,(R (R Z5278 u84 84) u106 106),Z1317,Z1317⟩,⟨Z2328,Z6012,Z2328,Z2328⟩,⟨Z3215,Z7077,Z3215,Z3215⟩⟩,⟨⟨Z577,(R (R Z4929 u76 76) u84 84),Z577,Z577⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5379 u86 86),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2574 113),(R (R (R Z6495 u34 34) u94 94) u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3380,(R Z7242 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5039 u76 76) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u99 (R Z1813 u97 97) 99),(R Z5591 u106 106),(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨(R Z2805 u86 86),(R (R Z6754 u34 34) u98 98),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3666,(R (R Z7441 u94 94) u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4186,(R (R Z7764 u34 34) u98 98),(R u65 Z117 65)⟩,⟨(R Z1151 u24 24),(R (R (R (R Z5204 u48 48) u84 84) u86 86) u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R Z2134 u97 97) u106 106),(R (R Z5813 u48 48) u112 112),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨Z3093,(R (R Z6943 u70 70) u116 116),Z3093,Z3093⟩⟩,⟨⟨(R u40 Z371 40),(R Z4782 u84 84),(R u40 Z371 40),(R u40 Z371 40)⟩,⟨Z1343,(R (R (R Z5307 u48 48) u84 84) u112 112),Z1343,Z1343⟩,⟨Z2357,Z6124,Z2357,Z2357⟩,⟨(R u127 Z3249 127),(R Z7122 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4951 u76 76) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1501,(R (R (R Z5412 u48 48) u86 86) u112 112),Z1501,Z1501⟩,⟨Z2667,(R (R Z6551 u34 34) u98 98),Z2667,Z2667⟩,⟨Z3489,(R Z7287 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z792 79),(R (R (R Z5069 u48 48) u84 84) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1899,(R (R Z5639 u48 48) u112 112),Z1899,Z1899⟩,⟨(R u40 Z2871 40),(R Z6782 u94 94),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3718,Z7577,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z4299 u48 48) u86 86) u112 112),Z164,Z164⟩,⟨Z1265,(R Z5226 u84 84),Z1265,Z1265⟩,⟨Z2219,(R Z5846 u106 106),Z2219,Z2219⟩,⟨(R Z3123 u116 116),(R (R (R Z6995 u34 34) u70 70) u98 98),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4864 u48 48) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1390,(R Z5329 u86 86),Z1390,Z1390⟩,⟨(R (R Z2400 u106 106) u112 112),(R (R Z6196 u34 34) u98 98),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u63 Z3266 63),Z7166,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z690,(R Z4982 u76 76),Z690,Z690⟩,⟨Z1517,(R (R Z5489 u87 87) u106 106),Z1517,Z1517⟩,⟨(R u113 Z2732 113),Z6668,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3543,Z7339,Z3543,Z3543⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R (R Z5111 u48 48) u112 112),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u40 Z1928 40),Z5679,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u113 Z2953 113),(R Z6835 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3799,(R Z7641 u94 94),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R (R (R Z7692 u34 34) u94 94) u98 98),(R u1 Z18 1)⟩,⟨Z980,(R (R Z5153 u48 48) u112 112),Z980,Z980⟩,⟨(R u40 Z2031 40),(R (R Z5747 u48 48) u112 112),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z3009,(R Z6889 u70 70),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4606 u48 48) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1301,(R Z5259 u84 84),Z1301,Z1301⟩,⟨Z2276,(R (R Z5914 u34 34) u98 98),Z2276,Z2276⟩,⟨Z3195,(R Z7050 u116 116),Z3195,Z3195⟩⟩,⟨⟨Z512,(R Z4912 u76 76),Z512,Z512⟩,⟨Z1411,(R (R Z5356 u86 86) u106 106),Z1411,Z1411⟩,⟨(R u113 Z2534 113),(R Z6439 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3345,(R (R Z7217 u34 34) u98 98),Z3345,Z3345⟩⟩,⟨⟨(R u15 Z734 15),(R Z5015 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1655 u94 94),(R (R Z5555 u48 48) u112 112),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2781,Z6736,Z2781,Z2781⟩,⟨Z3602,(R Z7395 u116 116),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,(R (R (R Z7745 u34 34) u98 98) u116 116),(R u1 Z40 1)⟩,⟨Z1083,Z5192,Z1083,Z1083⟩,⟨Z2083,(R (R Z5792 u48 48) u112 112),Z2083,Z2083⟩,⟨(R u127 Z3061 127),(R Z6917 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z300,(R Z4751 u84 84),Z300,Z300⟩,⟨Z1324,(R Z5284 u84 84),Z1324,Z1324⟩,⟨Z2338,(R Z6054 u70 70),Z2338,Z2338⟩,⟨(R Z3226 u94 94),(R Z7096 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z583,(R (R Z4935 u76 76) u84 84),Z583,Z583⟩,⟨Z1454,(R (R Z5383 u86 86) u106 106),Z1454,Z1454⟩,⟨(R u49 Z2595 49),(R Z6516 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3417,(R Z7246 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1818,(R (R Z5604 u48 48) u112 112),Z1818,Z1818⟩,⟨(R u63 Z2814 63),Z6762,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3690,(R (R Z7447 u34 34) u98 98),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4210 u84 84),(R (R Z7768 u34 34) u98 98),(R u65 Z128 65)⟩,⟨(R u88 (R (R (R Z1229 u84 84) u86 86) u87 87) 88),(R (R Z5208 u84 84) u87 87),(R u88 (R (R (R Z1229 u84 84) u86 86) u87 87) 88),(R u88 (R (R (R Z1229 u84 84) u86 86) u87 87) 88)⟩,⟨Z2140,(R (R (R Z5819 u48 48) u106 106) u112 112),Z2140,Z2140⟩,⟨Z3100,(R Z6977 u70 70),Z3100,Z3100⟩⟩,⟨⟨Z406,(R Z4789 u86 86),Z406,Z406⟩,⟨Z1366,(R Z5312 u84 84),Z1366,Z1366⟩,⟨Z2367,(R (R Z6132 u34 34) u98 98),Z2367,Z2367⟩,⟨(R u127 Z3253 127),(R Z7126 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4963 u76 76) u87 87),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1505,(R Z5416 u86 86),Z1505,Z1505⟩,⟨Z2672,(R (R (R Z6557 u34 34) u98 98) u116 116),Z2672,Z2672⟩,⟨Z3496,Z7292,Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5075 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1906,(R (R Z5649 u48 48) u112 112),Z1906,Z1906⟩,⟨(R u88 Z2900 88),Z6791,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3729,(R Z7587 u94 94),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z174,(R (R (R Z4354 u48 48) u87 87) u112 112),Z174,Z174⟩,⟨Z1285,(R Z5232 u84 84),Z1285,Z1285⟩,⟨(R u99 Z2229 99),(R (R Z5853 u48 48) u112 112),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u63 Z3140 63),(R (R (R Z6999 u34 34) u70 70) u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z472,(R Z4869 u106 106),Z472,Z472⟩,⟨Z1395,(R (R Z5333 u86 86) u106 106),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6232,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3273 63),Z7176,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z696,(R Z4989 u76 76),Z696,Z696⟩,⟨Z1525,(R Z5506 u87 87),Z1525,Z1525⟩,⟨(R u113 Z2743 113),(R Z6703 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3561,(R (R (R Z7343 u34 34) u94 94) u98 98),Z3561,Z3561⟩⟩,⟨⟨(R Z915 u86 86),Z5116,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u40 Z1938 40),(R (R Z5698 u48 48) u112 112),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2961,(R (R Z6842 u34 34) u98 98),Z2961,Z2961⟩,⟨Z3814,(R (R Z7647 u34 34) u98 98),Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R (R (R Z7696 u34 34) u94 94) u98 98),(R u65 Z22 65)⟩,⟨Z990,(R Z5158 u106 106),Z990,Z990⟩,⟨(R u40 Z2037 40),Z5759,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R Z3015 u106 106),(R (R Z6898 u70 70) u116 116),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4694 u48 48) u112 112),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1305,(R Z5268 u84 84),Z1305,Z1305⟩,⟨(R (R Z2292 u76 76) u106 106),Z5962,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3200,Z7056,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z531 15),(R Z4920 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1421,(R Z5364 u86 86),Z1421,Z1421⟩,⟨Z2541,(R (R Z6454 u34 34) u98 98),Z2541,Z2541⟩,⟨Z3359,(R Z7227 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z742 79),(R Z5020 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u99 Z1797 99),(R (R (R Z5568 u48 48) u106 106) u112 112),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2791,Z6744,Z2791,Z2791⟩,⟨Z3616,(R (R Z7424 u34 34) u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4058 u76 76) u86 86),(R (R (R Z7756 u34 34) u98 98) u116 116),(R u65 Z64 65)⟩,⟨Z1093,(R (R Z5196 u84 84) u86 86),Z1093,Z1093⟩,⟨Z2107,(R (R (R Z5798 u48 48) u106 106) u112 112),Z2107,Z2107⟩,⟨Z3071,(R Z6927 u70 70),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4764 u48 48) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1334,(R Z5290 u84 84),Z1334,Z1334⟩,⟨Z2344,(R (R (R Z6062 u34 34) u70 70) u98 98),Z2344,Z2344⟩,⟨(R u63 Z3232 63),(R Z7107 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z589,(R (R Z4940 u76 76) u86 86),Z589,Z589⟩,⟨Z1490,(R Z5389 u86 86),Z1490,Z1490⟩,⟨(R u113 Z2633 113),(R Z6532 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3437,(R (R Z7252 u34 34) u98 98),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5057 u84 84) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1838,(R (R Z5613 u48 48) u112 112),Z1838,Z1838⟩,⟨(R u127 Z2837 127),(R Z6768 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3696,(R (R Z7451 u34 34) u98 98),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z146,(R Z4250 u84 84),Z7848,Z146⟩,⟨Z1235,(R (R Z5213 u84 84) u87 87),Z1235,Z1235⟩,⟨Z2148,(R (R Z5832 u48 48) u112 112),Z2148,Z2148⟩,⟨Z3110,(R Z6981 u70 70),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z434 65),(R Z4797 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1375,(R (R Z5316 u86 86) u87 87),Z1375,Z1375⟩,⟨Z2382,Z6163,Z2382,Z2382⟩,⟨(R u127 Z3257 127),(R (R Z7132 u34 34) u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4969 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1509,(R Z5441 u87 87),Z1509,Z1509⟩,⟨(R u49 Z2705 49),(R (R Z6562 u34 34) u98 98),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3522,Z7302,Z3522,Z3522⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5085 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1918 u97 97),Z5654,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u49 Z2921 49),(R Z6818 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3756,(R (R (R Z7594 u34 34) u98 98) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4422,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1289,(R Z5237 u84 84),Z1289,Z1289⟩,⟨Z2242,(R (R Z5863 u48 48) u112 112),Z2242,Z2242⟩,⟨(R u127 Z3154 127),(R (R Z7028 u70 70) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z481,(R (R (R Z4885 u48 48) u106 106) u112 112),Z481,Z481⟩,⟨Z1399,(R Z5339 u86 86),Z1399,Z1399⟩,⟨(R u49 Z2509 49),Z6302,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3295 127),Z7184,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R Z4995 u76 76) u106 106),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5517 u48 48) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2757,(R Z6715 u70 70),Z2757,Z2757⟩,⟨Z3574,(R Z7351 u94 94),Z3574,Z3574⟩⟩,⟨⟨Z935,Z5127,Z935,Z935⟩,⟨Z1958,(R (R Z5713 u48 48) u112 112),Z1958,Z1958⟩,⟨Z2981,(R (R Z6846 u34 34) u98 98),Z2981,Z2981⟩,⟨Z3826,(R (R Z7651 u34 34) u98 98),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3842,(R Z7682 u116 116),(R u1 Z6 1)⟩,⟨(R Z967 u84 84),Z5138,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z1976 u70 70) u98 98) u104 104),Z5723,(R (R (R Z1976 u70 70) u98 98) u104 104),(R (R (R Z1976 u70 70) u98 98) u104 104)⟩,⟨Z2990,Z6877,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z195 1),Z4466,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1294,(R Z5247 u84 84),Z1294,Z1294⟩,⟨Z2251,(R (R Z5871 u48 48) u112 112),Z2251,Z2251⟩,⟨(R u127 Z3166 127),Z7037,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z491,(R (R Z4900 u48 48) u112 112),Z491,Z491⟩,⟨Z1404,(R (R Z5345 u86 86) u106 106),Z1404,Z1404⟩,⟨(R u113 Z2525 113),(R (R Z6312 u34 34) u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3320,(R (R Z7192 u34 34) u98 98),Z3320,Z3320⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z5003 u76 76),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R Z1627 u24 24),(R Z5535 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2773,(R Z6726 u70 70),Z2773,Z2773⟩,⟨Z3589,(R (R (R Z7359 u34 34) u98 98) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,(R Z7728 u94 94),(R u65 Z29 65)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z5177 u106 106),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u40 Z2049 40),(R (R Z5775 u48 48) u112 112),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u63 Z3037 63),(R (R Z6906 u70 70) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z267,(R (R Z4735 u76 76) u86 86),Z267,Z267⟩,⟨Z1311,(R Z5275 u84 84),Z1311,Z1311⟩,⟨Z2318,(R (R Z5990 u34 34) u98 98),Z2318,Z2318⟩,⟨Z3209,Z7070,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4926 u76 76) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1442 u84 84),(R Z5373 u86 86),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2548 49),(R Z6482 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3375,Z7236,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5032 u48 48) u76 76) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u99 Z1808 99),(R (R Z5581 u48 48) u112 112),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R Z2802 u86 86),Z6751,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3661,(R (R (R Z7434 u34 34) u94 94) u98 98),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z113 u35 35),Z4146,(R (R Z7761 u34 34) u98 98),(R Z113 u35 35)⟩,⟨(R Z1100 u24 24),(R (R (R Z5201 u84 84) u86 86) u106 106),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R (R Z2130 u97 97) u106 106),(R (R Z5807 u48 48) u112 112),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨Z3086,(R (R (R Z6936 u34 34) u70 70) u98 98),Z3086,Z3086⟩⟩,⟨⟨Z353,(R Z4775 u84 84),Z353,Z353⟩,⟨(R Z1339 u94 94),(R (R (R Z5299 u48 48) u84 84) u112 112),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2354,(R Z6100 u70 70),Z2354,Z2354⟩,⟨(R u63 Z3244 63),Z7117,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1496 u94 94),(R (R Z5402 u86 86) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2664,(R (R Z6547 u34 34) u98 98),Z2664,Z2664⟩,⟨Z3465,(R Z7284 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z766 15),(R Z5064 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1893,(R (R Z5628 u48 48) u112 112),Z1893,Z1893⟩,⟨Z2859,Z6777,Z2859,Z2859⟩,⟨Z3704,(R Z7487 u116 116),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z160,(R Z4270 u86 86),Z160,Z160⟩,⟨Z1260,(R Z5223 u84 84),Z1260,Z1260⟩,⟨(R Z2214 u35 35),(R (R (R Z5839 u48 48) u106 106) u112 112),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3120,(R (R Z6990 u70 70) u94 94),Z3120,Z3120⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4855 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1387,(R (R Z5324 u86 86) u87 87),Z1387,Z1387⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6192 u94 94),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3263 127),Z7163,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z685,(R Z4977 u76 76),Z685,Z685⟩,⟨Z1514,(R (R (R Z5477 u48 48) u87 87) u112 112),Z1514,Z1514⟩,⟨(R u49 Z2719 49),(R (R Z6568 u34 34) u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3538,(R Z7332 u94 94),Z3538,Z3538⟩⟩,⟨⟨Z887,Z5104,Z887,Z887⟩,⟨Z1924,Z5667,Z1924,Z1924⟩,⟨(R u113 Z2946 113),Z6828,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3793,(R Z7638 u94 94),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3848,Z7687,(R u1 Z12 1)⟩,⟨Z974,Z5147,Z974,Z974⟩,⟨(R u99 Z2016 99),(R Z5737 u106 106),(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨Z3002,(R Z6884 u70 70),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z213 1),Z4510,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1298,(R (R (R Z5254 u48 48) u84 84) u112 112),Z1298,Z1298⟩,⟨Z2258,Z5903,Z2258,Z2258⟩,⟨Z3184,(R Z7042 u94 94),Z3184,Z3184⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4909 u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1408,(R Z5351 u86 86),Z1408,Z1408⟩,⟨(R u113 Z2530 113),(R (R Z6410 u34 34) u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3325,Z7200,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z730 15),(R Z5011 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1631 u24 24),Z5548,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2777,Z6731,Z2777,Z2777⟩,⟨Z3595,(R Z7389 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R Z7732 u94 94),(R u1 Z36 1)⟩,⟨(R Z1075 u87 87),(R (R Z5188 u48 48) u112 112),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R (R u40 Z2054 40) u48 48),(R (R Z5784 u48 48) u112 112),(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,⟨(R u127 Z3051 127),(R (R Z6914 u70 70) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z271,(R (R (R Z4747 u48 48) u76 76) u112 112),Z271,Z271⟩,⟨Z1318,(R (R (R Z5281 u48 48) u84 84) u112 112),Z1318,Z1318⟩,⟨Z2329,(R Z6031 u70 70),Z2329,Z2329⟩,⟨Z3217,(R Z7079 u116 116),Z3217,Z3217⟩⟩,⟨⟨Z579,(R (R (R Z4930 u76 76) u84 84) u106 106),Z579,Z579⟩,⟨Z1447,(R Z5380 u86 86),Z1447,Z1447⟩,⟨(R u113 Z2576 113),(R (R (R Z6496 u34 34) u94 94) u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3412,(R Z7243 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u99 (R Z1814 u97 97) 99),Z5596,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨Z2806,Z6759,Z2806,Z2806⟩,⟨Z3668,(R Z7442 u94 94),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z4190 u84 84) u86 86),(R (R Z7765 u34 34) u98 98),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z1153 u24 24),(R (R Z5205 u84 84) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2135 u97 97),Z5814,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3094,(R (R (R Z6961 u34 34) u70 70) u98 98),Z3094,Z3094⟩⟩,⟨⟨(R u88 Z385 88),(R Z4783 u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1356,(R (R (R Z5308 u48 48) u84 84) u112 112),Z1356,Z1356⟩,⟨Z2358,(R Z6128 u94 94),Z2358,Z2358⟩,⟨(R u127 Z3250 127),(R Z7123 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4952 u76 76) u87 87),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1502,(R (R (R Z5413 u48 48) u86 86) u112 112),Z1502,Z1502⟩,⟨Z2668,(R (R Z6552 u34 34) u98 98),Z2668,Z2668⟩,⟨Z3491,Z7289,Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5071 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1900,(R (R Z5643 u48 48) u112 112),Z1900,Z1900⟩,⟨(R u40 Z2873 40),(R (R Z6783 u34 34) u98 98),(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3719,(R (R (R Z7578 u34 34) u94 94) u98 98),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z165,(R Z4302 u86 86),Z165,Z165⟩,⟨Z1268,(R Z5227 u84 84),Z1268,Z1268⟩,⟨(R u99 Z2223 99),(R (R (R Z5847 u48 48) u106 106) u112 112),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3124,(R (R (R Z6996 u34 34) u70 70) u98 98),Z3124,Z3124⟩⟩,⟨⟨Z455,Z4866,Z455,Z455⟩,⟨Z1392,(R Z5330 u86 86),Z1392,Z1392⟩,⟨Z2401,Z6216,Z2401,Z2401⟩,⟨(R u63 Z3268 63),Z7169,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z691,(R (R Z4984 u76 76) u106 106),Z691,Z691⟩,⟨Z1518,(R (R (R (R Z5490 u48 48) u87 87) u106 106) u112 112),Z1518,Z1518⟩,⟨(R u113 Z2733 113),Z6684,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3553,(R Z7340 u116 116),Z3553,Z3553⟩⟩,⟨⟨(R (R Z912 u84 84) u86 86),Z5112,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1932,(R (R Z5683 u48 48) u112 112),Z1932,Z1932⟩,⟨(R u113 Z2955 113),(R (R Z6836 u94 94) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3810,(R Z7642 u94 94),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R (R (R Z7693 u34 34) u94 94) u98 98),(R u65 Z19 65)⟩,⟨Z984,Z5154,Z984,Z984⟩,⟨(R u40 Z2033 40),(R (R Z5748 u48 48) u112 112),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R Z3012 u106 106),(R (R Z6890 u70 70) u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4634 u48 48) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1302,(R (R (R Z5264 u48 48) u84 84) u112 112),Z1302,Z1302⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z5915 u34 34) u98 98),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3196,Z7051,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1412,(R (R (R Z5359 u48 48) u86 86) u112 112),Z1412,Z1412⟩,⟨(R u113 Z2536 113),(R Z6450 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3351,Z7222,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5017 u48 48) u76 76) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5558,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2782,(R Z6737 u94 94),Z2782,Z2782⟩,⟨Z3613,(R Z7396 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R (R Z7746 u34 34) u98 98),(R u1 Z41 1)⟩,⟨Z1084,(R (R (R Z5193 u84 84) u86 86) u87 87),Z1084,Z1084⟩,⟨Z2084,Z5795,Z2084,Z2084⟩,⟨(R u127 Z3062 127),(R Z6920 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4754,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1328,(R Z5287 u84 84),Z1328,Z1328⟩,⟨Z2341,(R (R Z6058 u70 70) u94 94),Z2341,Z2341⟩,⟨(R Z3227 u94 94),(R (R Z7097 u34 34) u98 98),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z585,(R (R Z4936 u76 76) u84 84),Z585,Z585⟩,⟨Z1469,(R (R (R Z5386 u48 48) u86 86) u112 112),Z1469,Z1469⟩,⟨(R u49 Z2596 49),(R Z6519 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3418,(R Z7247 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 Z1835 40),Z5606,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u63 Z2815 63),Z6763,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3691,(R (R Z7448 u34 34) u98 98),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R Z4234 u84 84),(R Z7843 u116 116),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u88 (R (R (R Z1230 u84 84) u86 86) u87 87) 88),(R (R Z5210 u84 84) u87 87),(R u88 (R (R (R Z1230 u84 84) u86 86) u87 87) 88),(R u88 (R (R (R Z1230 u84 84) u86 86) u87 87) 88)⟩,⟨Z2142,(R Z5821 u106 106),Z2142,Z2142⟩,⟨Z3101,(R Z6978 u70 70),Z3101,Z3101⟩⟩,⟨⟨(R u1 Z414 1),(R Z4790 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1369,(R (R Z5313 u86 86) u87 87),Z1369,Z1369⟩,⟨Z2368,Z6151,Z2368,Z2368⟩,⟨(R u127 Z3254 127),(R Z7127 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4966 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1506,(R Z5417 u86 86),Z1506,Z1506⟩,⟨Z2673,(R (R (R Z6558 u34 34) u98 98) u116 116),Z2673,Z2673⟩,⟨Z3498,Z7295,Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5078 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1911,Z5650,Z1911,Z1911⟩,⟨(R (R Z2906 u104 104) u116 116),Z6806,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3730,(R (R Z7589 u34 34) u98 98),Z3730,Z3730⟩⟩⟩,⟨⟨⟨Z180,Z4374,Z180,Z180⟩,⟨Z1286,(R Z5234 u84 84),Z1286,Z1286⟩,⟨(R u99 Z2230 99),(R (R Z5857 u48 48) u112 112),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u127 Z3151 127),(R (R (R Z7000 u34 34) u70 70) u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z475,(R (R Z4872 u48 48) u112 112),Z475,Z475⟩,⟨Z1396,(R Z5335 u86 86),Z1396,Z1396⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6254 u34 34) u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),(R Z7177 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z697,(R Z4990 u76 76),Z697,Z697⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5510,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2744 113),Z6712,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3563,(R Z7348 u94 94),Z3563,Z3563⟩⟩,⟨⟨Z917,(R Z5120 u106 106),Z917,Z917⟩,⟨(R u40 Z1939 40),(R (R Z5703 u48 48) u112 112),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2965,(R (R Z6843 u34 34) u98 98),Z2965,Z2965⟩,⟨Z3816,(R (R Z7648 u34 34) u98 98),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3864,(R Z7723 u94 94),(R u65 Z24 65)⟩,⟨Z1023,(R (R Z5161 u48 48) u112 112),Z1023,Z1023⟩,⟨(R u40 Z2040 40),(R (R Z5764 u48 48) u112 112),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z3016 u106 106),(R Z6899 u70 70),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z261,(R (R Z4710 u48 48) u112 112),Z261,Z261⟩,⟨Z1306,(R (R Z5270 u84 84) u106 106),Z1306,Z1306⟩,⟨(R (R Z2293 u76 76) u112 112),Z5964,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3201,(R Z7057 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4921 u76 76) u84 84) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1424,(R (R Z5366 u86 86) u106 106),Z1424,Z1424⟩,⟨(R u49 Z2542 49),(R (R Z6455 u34 34) u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3363,(R (R Z7228 u34 34) u98 98),Z3363,Z3363⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5022 u76 76) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u99 Z1798 99),(R Z5569 u106 106),(R u99 Z1798 99),(R u99 Z1798 99)⟩,⟨Z2793,(R Z6745 u116 116),Z2793,Z2793⟩,⟨Z3617,Z7429,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4106 u48 48) u76 76) u112 112),(R (R Z7757 u34 34) u98 98),(R u65 Z69 65)⟩,⟨Z1094,(R (R Z5197 u84 84) u86 86),Z1094,Z1094⟩,⟨Z2108,(R Z5799 u106 106),Z2108,Z2108⟩,⟨Z3073,(R (R Z6929 u70 70) u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z335 79),Z4766,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1335 u94 94),(R Z5291 u84 84),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2345,(R (R (R Z6063 u34 34) u70 70) u98 98),Z2345,Z2345⟩,⟨(R u63 Z3233 63),(R (R Z7108 u34 34) u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z590,(R (R Z4941 u76 76) u86 86),Z590,Z590⟩,⟨Z1491,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1491,Z1491⟩,⟨(R u113 (R u99 Z2634 99) 113),(R (R Z6538 u34 34) u98 98),(R u113 (R u99 Z2634 99) 113),(R u113 (R u99 Z2634 99) 113)⟩,⟨Z3456,(R (R Z7253 u34 34) u98 98),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z760 15),(R Z5059 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u99 Z1853 99),Z5614,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u127 Z2840 127),Z6771,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3697,(R (R Z7452 u34 34) u98 98),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z147,(R Z4258 u86 86),(R Z7852 u116 116),Z147⟩,⟨Z1236,(R (R Z5214 u84 84) u87 87),Z1236,Z1236⟩,⟨Z2149,(R (R Z5833 u48 48) u112 112),Z2149,Z2149⟩,⟨Z3113,(R (R (R (R Z6982 u34 34) u70 70) u94 94) u98 98),Z3113,Z3113⟩⟩,⟨⟨(R u65 Z437 65),Z4817,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1376,(R (R Z5317 u86 86) u87 87),Z1376,Z1376⟩,⟨Z2383,Z6184,Z2383,Z2383⟩,⟨(R u127 Z3258 127),(R (R Z7133 u34 34) u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z669,(R Z4970 u76 76),Z669,Z669⟩,⟨Z1510,(R (R Z5447 u87 87) u106 106),Z1510,Z1510⟩,⟨(R u49 Z2706 49),(R (R Z6563 u34 34) u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3524,(R Z7304 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z864,(R Z5086 u86 86),Z864,Z864⟩,⟨(R Z1919 u97 97),(R Z5656 u106 106),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u49 Z2932 49),(R (R Z6819 u34 34) u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3763,(R (R Z7595 u34 34) u98 98),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4426,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1290,(R Z5238 u84 84),Z1290,Z1290⟩,⟨Z2244,(R (R Z5864 u48 48) u112 112),Z2244,Z2244⟩,⟨(R u127 Z3162 127),(R Z7029 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z482,(R (R Z4890 u48 48) u112 112),Z482,Z482⟩,⟨Z1400,(R Z5340 u86 86),Z1400,Z1400⟩,⟨(R u49 Z2510 49),(R Z6306 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3297 127),(R Z7185 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z719 u70 70),(R (R (R Z4998 u48 48) u76 76) u112 112),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5519,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2766,(R Z6716 u70 70),Z2766,Z2766⟩,⟨Z3575,(R Z7352 u94 94),Z3575,Z3575⟩⟩,⟨⟨Z941,Z5128,Z941,Z941⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),Z5715,(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,⟨Z2984,(R (R Z6847 u34 34) u98 98),Z2984,Z2984⟩,⟨Z3827,Z7678,Z3827,Z3827⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31860 ok31860)
