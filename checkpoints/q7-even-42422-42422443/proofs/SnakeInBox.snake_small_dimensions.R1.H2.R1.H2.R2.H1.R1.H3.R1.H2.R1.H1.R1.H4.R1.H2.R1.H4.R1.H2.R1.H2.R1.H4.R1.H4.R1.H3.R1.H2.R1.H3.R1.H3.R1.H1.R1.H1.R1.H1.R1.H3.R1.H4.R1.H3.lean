import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s31385 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309923) (lf 57349) (lf 57349)) (node (lf 3959808043) (lf 98964099989528) (lf 3959808043) (lf 3959808043)) (node (lf 61028197556239) (lf 12819152934) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040943823) (lf 127555295051826) (lf 16040943823) (lf 16040943823))) (node (node (lf 13490004103) (lf 123158389325848) (lf 13490004103) (lf 13490004103)) (node (lf 4094074931) (lf 864786791604420654) (lf 4094074931) (lf 4094074931)) (node (lf 135804116164807) (lf 81372987424776) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 134153707094086) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570207763) (lf 102265521143866) (lf 5570207763) (lf 5570207763)) (node (lf 1548349) (lf 7600923349557583544374) (lf 1548349) (lf 1548349)) (node (lf 15101305051) (lf 108861046964236) (lf 15101305051) (lf 15101305051)) (lf 8657969217)) (node (node (lf 12684796045) (lf 819734300642705424) (lf 12684796045) (lf 12684796045)) (node (lf 8486430125394151096454) (lf 1080977167783460942) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986815079) (lf 6936741474914936373286) (lf 7986815079) (lf 7986815079)) (lf 3506491))) (node (node (node (lf 1204363) (lf 3178869) (lf 1204363) (lf 1204363)) (node (lf 499725) (lf 900825483422728216) (lf 499725) (lf 499725)) (node (lf 102158438002440724053245970) (lf 990895278490615868) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17248952557) (lf 8560181066288524214332) (lf 17248952557) (lf 17248952557))) (node (node (lf 11476885643) (lf 963865988708352046) (lf 11476885643) (lf 11476885643)) (node (lf 134153036538034) (lf 8855256909476329340980) (lf 134153036538034) (lf 134153036538034)) (node (lf 66526426882121) (lf 7305793433487435923464) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445950943320) (lf 129756465823826) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10182981059645284720658) (lf 107215269593152) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 516151) (lf 864793391090106426) (lf 516151) (lf 516151)) (node (lf 12987084341976450662432) (lf 9003056020057410568204) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3227913)) (node (node (lf 188431) (lf 7084360451406527102992) (lf 188431) (lf 188431)) (node (lf 110514274869385) (lf 8265123247394833252438) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 108862791794726) (lf 66528037642313) (lf 66528037642313)) (lf 3211591))) (node (node (node (lf 9463472261) (lf 3506557) (lf 9463472261) (lf 9463472261)) (node (lf 96218744414351) (lf 113257751363608) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045651) (lf 14093533247) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315731) (lf 8707908141265799938108) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140973575) (lf 981883685752750132) (lf 1140973575) (lf 1140973575)) (node (lf 9076653868811560468630) (lf 864790092823658548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159866687688) (lf 129751499767816) (lf 123159866687688) (lf 123159866687688)) (node (lf 68726792364093) (lf 9003002015344788996178) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429642887) (lf 117660831105108) (lf 14429642887) (lf 14429642887)) (node (lf 1614019) (lf 900825486912454720) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 8117414150532183326740) (lf 1990885) (lf 1990885)) (lf 3424537)) (node (node (lf 4362346521) (lf 900799098633388048) (lf 4362346521) (lf 4362346521)) (node (lf 12175328519692063694914) (lf 9127583752) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255266891) (lf 103365502009386) (lf 8255266891) (lf 8255266891)) (lf 3227987))) (node (node (node (lf 11208351879) (lf 981874338628845584) (lf 11208351879) (lf 11208351879)) (node (lf 100617462112403) (lf 131949717749784) (lf 100617462112403) (lf 100617462112403)) (node (lf 102762974726248130400632852) (lf 16375513183) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 112434676557187077582258228) (lf 8707809066472044118084) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 18143082815497) (lf 100066497855542) (lf 18143082815497) (lf 18143082815497)) (node (lf 33539064487979) (lf 98964368687156) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733439131) (lf 93467883945996) (lf 121510733439131) (lf 121510733439131)) (lf 2056439)) (node (node (lf 1269899) (lf 119859854639194) (lf 1269899) (lf 1269899)) (node (lf 98531217821735768226848834) (lf 981894675970031688) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 860261) (lf 127553281785876) (lf 860261) (lf 860261)) (lf 3326247)) (node (node (lf 1324114369164197927) (lf 819750793317302296) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 15906611403) (lf 1044940126306500620) (lf 15906611403) (lf 15906611403)) (node (lf 8389533805) (lf 8707809052178392956970) (lf 8389533805) (lf 8389533805)) (lf 3178845)))) (node (node (node (node (lf 155655) (lf 3260777) (lf 155655) (lf 155655)) (node (lf 129205167055019) (lf 900819985864507416) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405532717255) (lf 891817740988891178) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040714415) (lf 9002983983354093436978) (lf 16040714415) (lf 16040714415))) (node (node (lf 900799099506311300) (lf 13087244312) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 499765) (lf 900815591307804718) (lf 499765) (lf 499765)) (node (lf 8191327264458147414166) (lf 6936741458422261956616) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577650871) (lf 9002983994349209714758) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 927848738507571264) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860085) (lf 864791192066850870) (lf 68723570860085) (lf 68723570860085)) (node (lf 794719) (lf 115458116829196) (lf 794719) (lf 794719)) (lf 17248821441)) (node (node (lf 846764701211852940) (lf 927820693310210064) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 48933166964805) (lf 1080977168320561230) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040927463) (lf 7231970444888118886438) (lf 16040927463) (lf 16040927463)) (lf 3408193))) (node (node (node (lf 1597587) (lf 3342709) (lf 1597587) (lf 1597587)) (node (lf 1351139265865924620) (lf 1080969471201902616) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 120410953375891) (lf 13153894463) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986913395) (lf 127555966140476) (lf 7986913395) (lf 7986913395))) (node (node (lf 1155085) (lf 1008901984982138926) (lf 1155085) (lf 1155085)) (node (lf 3691405351) (lf 8264979113515059462196) (lf 3691405351) (lf 3691405351)) (node (lf 66526963769429) (lf 9002893888271801679880) (lf 66526963769429) (lf 66526963769429)) (node (lf 8255135803) (lf 129756868477016) (lf 8255135803) (lf 8255135803))) (node (node (lf 12147925139) (lf 109959216431171) (lf 12147925139) (lf 12147925139)) (node (lf 1564855) (lf 900822188109135930) (lf 1564855) (lf 1564855)) (node (lf 1013431976714764448) (lf 7748380189865518874644) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3293453)) (node (node (lf 1319067) (lf 7896017190651223769104) (lf 1319067) (lf 1319067)) (node (lf 119310502109321) (lf 1080987063925211232) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282196226605860044872) (lf 118758396592166) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3342663))) (node (node (node (lf 13221601413) (lf 3506559) (lf 13221601413) (lf 13221601413)) (node (lf 1433745) (lf 123151745450008) (lf 1433745) (lf 1433745)) (node (lf 64327135158293) (lf 14497079384) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 7969885260326791331908) (lf 2007157) (lf 2007157))) (node (node (lf 9731956875) (lf 98964368547892) (lf 9731956875) (lf 9731956875)) (node (lf 4362526745) (lf 8265042163909842763828) (lf 4362526745) (lf 4362526745)) (node (lf 123159866687688) (lf 6272559594774731063308) (lf 123159866687688) (lf 123159866687688)) (node (lf 114852675792889672121417788) (lf 9003002018643323879512) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1677910025) (lf 131954482479188) (lf 1677910025) (lf 1677910025)) (node (lf 1613893) (lf 1080969471202066496) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 7969876226739257507860) (lf 1990887) (lf 1990887)) (lf 3473695)) (node (node (lf 6510092321) (lf 981863889644453904) (lf 6510092321) (lf 6510092321)) (node (lf 99740291233317385788735498) (lf 860268902083624972) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726091) (lf 107763548586026) (lf 15906726091) (lf 15906726091)) (lf 3424597))) (node (node (node (lf 13356032135) (lf 89619862323216) (lf 13356032135) (lf 13356032135)) (node (lf 102816619585683) (lf 7379508373079091216430) (lf 102816619585683) (lf 102816619585683)) (node (lf 48934106488855) (lf 1098999268176199772) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443654372) (lf 8707836088069808390212) (lf 16443654372) (lf 16443654372))) (node (node (lf 1224996691971784712) (lf 864793393975787578) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 103916399648939) (lf 981883682867068980) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675162) (lf 6936777489418304241676) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2023663)) (node (node (lf 14698111115) (lf 1080987068958376032) (lf 14698111115) (lf 14698111115)) (node (lf 98531217821735768159698950) (lf 109959484964936) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564549) (lf 8117513229723985657876) (lf 7852564549) (lf 7852564549)) (lf 3408175)) (node (node (lf 11745419399) (lf 95663149137944) (lf 11745419399) (lf 11745419399)) (node (lf 14832672909) (lf 860285395295158292) (lf 14832672909) (lf 14832672909)) (node (lf 131957302051044) (lf 8707908131370195288106) (lf 131957302051044) (lf 131957302051044)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 1053937981793255562) (lf 1080963973643681816) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1071978770998050958) (lf 860290894866645042) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1657395039200723052) (lf 7748515319844572790844) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5033385995) (lf 837765199141748782) (lf 5033385995) (lf 5033385995)) (node (lf 4094074901) (lf 95665833803822) (lf 4094074901) (lf 4094074901)) (node (lf 1777753) (lf 7748398197666958622728) (lf 1777753) (lf 1777753)) (node (lf 66528440295513) (lf 115462277578826) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12013723795) (lf 963877535526600768) (lf 12013723795) (lf 12013723795)) (node (lf 8389107765) (lf 927841586850152502) (lf 8389107765) (lf 8389107765)) (node (lf 1843423) (lf 129751768203276) (lf 1843423) (lf 1843423)) (lf 3195139)) (node (node (lf 990895282450497676) (lf 1080943082922508304) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 48933166964745) (lf 117655797940308) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911047) (lf 7969840207837843128358) (lf 16040911047) (lf 16040911047)) (lf 3547567))) (node (node (node (lf 73733) (lf 3449251) (lf 73733) (lf 73733)) (node (lf 11142328850567594852366) (lf 109956800512024) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089988771729391762) (lf 972885284470063172) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986896947) (lf 8707809062073997606972) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731940491) (lf 95668451344430) (lf 9731940491) (lf 9731940491)) (node (lf 100617327796375) (lf 7379562419573154644020) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865689) (lf 8560181037701221892104) (lf 66526426865689) (lf 66526426865689)) (node (lf 16846250171) (lf 134155183489116) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691192343) (lf 981897981551394894) (lf 3691192343) (lf 3691192343)) (node (lf 12953559201) (lf 102262903865402) (lf 12953559201) (lf 12953559201)) (node (lf 843877) (lf 93468420816916) (lf 843877) (lf 843877)) (lf 3457297)) (node (node (lf 1269911) (lf 810727106085814288) (lf 1269911) (lf 1269911)) (node (lf 972888033719779464) (lf 860264503768612872) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15638257865) (lf 134151559610406) (lf 15638257865) (lf 15638257865)) (lf 3260747))) (node (node (node (lf 2617319431) (lf 783715955024183312) (lf 2617319431) (lf 2617319431)) (node (lf 1974465) (lf 1008923970718318616) (lf 1974465) (lf 1974465)) (node (lf 64327403610181) (lf 14764728412) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867109) (lf 118760409858116) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11745222795) (lf 878307492667850806) (lf 11745222795) (lf 11745222795)) (node (lf 8120705077) (lf 8043708256622689763380) (lf 8120705077) (lf 8120705077)) (node (lf 67626206978123) (lf 8707529812508821061644) (lf 67626206978123) (lf 67626206978123)) (node (lf 1007727) (lf 9003056064037875679324) (lf 1007727) (lf 1007727))) (node (node (lf 5972893705) (lf 1008923975214694486) (lf 5972893705) (lf 5972893705)) (node (lf 97926681115941660810297348) (lf 981890280205271104) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 9002893894868871446548) (lf 1925315) (lf 1925315)) (lf 3195173)) (node (node (lf 15100813457) (lf 79173159387152) (lf 15100813457) (lf 15100813457)) (node (lf 15772377291) (lf 882810539720867852) (lf 15772377291) (lf 15772377291)) (node (lf 16846250155) (lf 8707755008982864412714) (lf 16846250155) (lf 16846250155)) (lf 3473751))) (node (node (node (lf 13745036271621) (lf 100066497314840) (lf 13745036271621) (lf 13745036271621)) (node (lf 8929061901273753084066) (lf 810743598491795502) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 103366625961301253300994070) (lf 6936606350433440595976) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134706416615604) (lf 9003056050843736145988) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 9731956873) (lf 102265520816186) (lf 9731956873) (lf 9731956873)) (node (lf 138001394393259) (lf 1008905280899776564) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555817045) (lf 7969840193544191967244) (lf 53332555817045) (lf 53332555817045)) (lf 8658067577)) (node (node (lf 14832328853) (lf 131952335061104) (lf 14832328853) (lf 14832328853)) (node (lf 127008023060679) (lf 981894678251782216) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 8117540251321749930004) (lf 16443580645) (lf 16443580645)) (lf 3195187)) (node (node (lf 15503515783) (lf 819754091852234776) (lf 15503515783) (lf 15503515783)) (node (lf 120959836651660) (lf 12819005460) (lf 120959836651660) (lf 120959836651660)) (node (lf 7584211023) (lf 9002857882564526833714) (lf 7584211023) (lf 7584211023)) (lf 3473761)))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 1138823) (lf 1138823)) (node (lf 352269) (lf 900822184887795736) (lf 352269) (lf 352269)) (node (lf 50033618231379) (lf 990896933328093234) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194349) (lf 8707746011679214305340) (lf 16175194349) (lf 16175194349))) (node (node (lf 11476770955) (lf 927837191689322542) (lf 11476770955) (lf 11476770955)) (node (lf 134702859460787) (lf 6863008549512073887796) (lf 134702859460787) (lf 134702859460787)) (node (lf 48934106603545) (lf 97865662087176) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121131113) (lf 9002956974950468698186) (lf 8121131113) (lf 8121131113))) (node (node (lf 14161436819) (lf 1008913531800387648) (lf 14161436819) (lf 14161436819)) (node (lf 12953559221) (lf 1080963974181027894) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 8560262104693537964044) (lf 1843297) (lf 1843297)) (lf 3326211)) (node (node (lf 270351) (lf 783705505637187600) (lf 270351) (lf 270351)) (node (lf 57729259970569) (lf 123153356161108) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 7748515307749944885286) (lf 15503777959) (lf 15503777959)) (lf 3260741))) (node (node (node (lf 4630618117) (lf 3375485) (lf 4630618117) (lf 4630618117)) (node (lf 16040452267) (lf 1080973869248479256) (lf 16040452267) (lf 16040452267)) (node (lf 48933972369477) (lf 1062957277017636932) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662547) (lf 8707836083671761879100) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731940485) (lf 107214061666350) (lf 9731940485) (lf 9731940485)) (node (lf 855784546461073558) (lf 8043645206227906461748) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526426767385) (lf 115457848393736) (lf 66526426767385) (lf 66526426767385)) (node (lf 70926889558109) (lf 8117540285406610391122) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 5838921751) (lf 1080977173353726030) (lf 5838921751) (lf 5838921751)) (node (lf 565315) (lf 8043681241621995257920) (lf 565315) (lf 565315)) (node (lf 942187) (lf 7969795161945964691476) (lf 942187) (lf 942187)) (lf 3178773)) (node (node (lf 1564823) (lf 8265006115321614434320) (lf 1564823) (lf 1564823)) (node (lf 1044953874296242312) (lf 860290892048072712) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1080992019110461640) (lf 9003074048749571244070) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3490127))) (node (node (node (lf 9597689991) (lf 878307490117713936) (lf 9597689991) (lf 9597689991)) (node (lf 11289668611578937106450) (lf 1080987063388209176) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 51132995510293) (lf 15838576703) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528305913909) (lf 134153572876356) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13892968591) (lf 963877534855512118) (lf 13892968591) (lf 13892968591)) (node (lf 1405189058732671028) (lf 981883680853753908) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 104576584825608357357961242) (lf 8707610877302113878028) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105595)) (node (node (lf 6107127827) (lf 1008926174237950042) (lf 6107127827) (lf 6107127827)) (node (lf 1026930679425286276) (lf 105561438748736) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8929278100447367282850) (lf 111060607123476) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326245)) (node (node (lf 1466531) (lf 1008885489690476560) (lf 1466531) (lf 1466531)) (node (lf 8634058124478159274122) (lf 9396019212) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930667) (lf 120957688315946) (lf 68727060930667) (lf 68727060930667)) (lf 3293529))) (node (node (node (lf 9740205143286557491204) (lf 107215269134360) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1482805) (lf 819750797746552878) (lf 1482805) (lf 1482805)) (node (lf 135804250415315) (lf 9002641686692668473352) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147495) (lf 118760544075846) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715081) (lf 1008913531397734458) (lf 10805715081) (lf 10805715081)) (node (lf 9224227824150620029098) (lf 7084387493895012302902) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12839492374438441861204) (lf 7748515293456293724172) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8658034801)) (node (node (lf 12684894357) (lf 10939760760) (lf 12684894357) (lf 12684894357)) (node (lf 118211393151111) (lf 1080973869785677896) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443547845) (lf 9003001981259928535060) (lf 16443547845) (lf 16443547845)) (lf 3211577)) (node (node (lf 1908903) (lf 98961684070424) (lf 1908903) (lf 1908903)) (node (lf 129757137633420) (lf 1044940126843371540) (lf 129757137633420) (lf 129757137633420)) (node (lf 7449731119) (lf 108863597101106) (lf 7449731119) (lf 7449731119)) (lf 3162467))))) (node (node (node (node (node (lf 155653) (lf 3342691) (lf 155653) (lf 155653)) (node (lf 7181033515) (lf 98964368424984) (lf 7181033515) (lf 7181033515)) (node (lf 12322848423038629232654) (lf 860285396771553322) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16040943791) (lf 129754318340146) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731907717) (lf 10939727896) (lf 9731907717) (lf 9731907717)) (node (lf 3557187605) (lf 864786794020339758) (lf 3557187605) (lf 3557187605)) (node (lf 118211661586583) (lf 7748299118475156291592) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 7969939304621831503942) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570256915) (lf 107214866972730) (lf 5570256915) (lf 5570256915)) (node (lf 4362575931) (lf 864791189650931766) (lf 4362575931) (lf 4362575931)) (node (lf 15101305051) (lf 8707754992490189996044) (lf 15101305051) (lf 15101305051)) (lf 8657838145)) (node (node (lf 14832279693) (lf 837748699420622864) (lf 14832279693) (lf 14832279693)) (node (lf 8486466154191170060422) (lf 8265123242996786741326) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 7305676356389798494246) (lf 7047274567) (lf 7047274567)) (lf 3522875))) (node (node (node (lf 1335435) (lf 3195253) (lf 1335435) (lf 1335435)) (node (lf 892989) (lf 927847081589604376) (lf 892989) (lf 892989)) (node (lf 102158438020455122562727954) (lf 1044940129527726140) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17248952553) (lf 115461338054716) (lf 17248952553) (lf 17248952553))) (node (node (lf 13624369291) (lf 963877534318641198) (lf 13624369291) (lf 13624369291)) (node (lf 134152566751380) (lf 819754096281436212) (lf 134152566751380) (lf 134152566751380)) (node (lf 48934106505241) (lf 107761266884616) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056315) (lf 134154512400466) (lf 2056315) (lf 2056315))) (node (node (lf 83418980840614172431630340) (lf 105564056027200) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 516143) (lf 864793391358541882) (lf 516143) (lf 516143)) (node (lf 141302345474265) (lf 9003074034455920082956) (lf 141302345474265) (lf 141302345474265)) (lf 3293449)) (node (node (lf 516111) (lf 7379508356586416799760) (lf 516111) (lf 516111)) (node (lf 128107668906183) (lf 1008923972329013334) (lf 128107668906183) (lf 128107668906183)) (node (lf 13282196226605860044900) (lf 9002902911963730853926) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3227975))) (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (node (lf 131403384971407) (lf 113258019799064) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995624981) (lf 14094426194) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315699) (lf 9003056046445689634876) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154255887) (lf 1008905283517022260) (lf 3154255887) (lf 3154255887)) (node (lf 4362526773) (lf 7600959377255090946100) (lf 4362526773) (lf 4362526773)) (node (lf 123159866687688) (lf 134149546344456) (lf 123159866687688) (lf 123159866687688)) (node (lf 114852675792889672658419804) (lf 9003056058540317540434) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429905047) (lf 119859854393428) (lf 14429905047) (lf 14429905047)) (node (lf 1630403) (lf 927847084408291392) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 7305793440084505690132) (lf 1876163) (lf 1876163)) (lf 3473689)) (node (node (lf 6509830169) (lf 8043708236831480463376) (lf 6509830169) (lf 6509830169)) (node (lf 12175256455500754599946) (lf 945860934235734024) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7181262891) (lf 7969840210036866383914) (lf 7181262891) (lf 7181262891)) (lf 3277139))) (node (node (node (lf 13355835527) (lf 981891930814890000) (lf 13355835527) (lf 13355835527)) (node (lf 133602945179827) (lf 8322482200) (lf 133602945179827) (lf 133602945179827)) (node (lf 1761367) (lf 990907379560972370) (lf 1761367) (lf 1761367)) (node (lf 112434528969722038816768052) (lf 9002956971651933814852) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10035172900632860393480) (lf 107214598504502) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 94902964506261946789871642) (lf 963869284625989684) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 138003407855819) (lf 7969759128750899150860) (lf 138003407855819) (lf 138003407855819)) (lf 2056431)) (node (node (lf 1532059) (lf 119857707188314) (lf 1532059) (lf 1532059)) (node (lf 98530627489893313900199942) (lf 1008916274136907848) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852630117) (lf 129752305074196) (lf 7852630117) (lf 7852630117)) (lf 3375405)) (node (node (lf 1324114368627269638) (lf 837765192095219736) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 14832722061) (lf 1062954524816015372) (lf 14832722061) (lf 14832722061)) (node (lf 13429788193594314408036) (lf 8707836073776157229098) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3244381)))) (node (node (node (node (lf 155659) (lf 3309929) (lf 155659) (lf 155659)) (node (lf 129204361715851) (lf 927841584031383576) (lf 129204361715851) (lf 129204361715851)) (node (lf 113813078204559) (lf 12819185706) (lf 113813078204559) (lf 113813078204559)) (node (lf 8855513644349823500462) (lf 9003001997752602951730) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1812045835) (lf 810743601377476654) (lf 1812045835) (lf 1812045835)) (node (lf 434197) (lf 1008901980485746734) (lf 434197) (lf 434197)) (node (lf 9076798002144061571222) (lf 7305676339897124077576) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1112522164304265398) (lf 9003002008747719229510) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10403094675) (lf 105564055699520) (lf 10403094675) (lf 10403094675)) (node (lf 8389107771) (lf 864791192335286326) (lf 8389107771) (lf 8389107771)) (node (lf 778331) (lf 118756651761676) (lf 778331) (lf 778331)) (lf 141303352131776)) (node (node (lf 990879889287708812) (lf 79170474541072) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 57729259987013) (lf 113258020143182) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 7305757421183091310630) (lf 16577798375) (lf 16577798375)) (lf 3473729))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 105561169854488) (lf 1433647) (lf 1433647)) (node (lf 133605092909203) (lf 13154902084) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255348851) (lf 129754989428796) (lf 8255348851) (lf 8255348851))) (node (node (lf 1140957195) (lf 1008913530592428078) (lf 1140957195) (lf 1140957195)) (node (lf 7986405415) (lf 8855274923874838855732) (lf 7986405415) (lf 7986405415)) (node (lf 53332287332377) (lf 7453376393276635529224) (lf 53332287332377) (lf 53332287332377)) (node (lf 16846315739) (lf 134154915053656) (lf 16846315739) (lf 16846315739))) (node (node (lf 12147925125) (lf 113260637093966) (lf 12147925125) (lf 12147925125)) (node (lf 1564847) (lf 900822188377571386) (lf 1564847) (lf 1564847)) (node (lf 9445746397716005191840) (lf 7969741118750436147220) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3326221)) (node (node (lf 1319063) (lf 8264952072126085890064) (lf 1319063) (lf 1319063)) (node (lf 128106595131529) (lf 1080987064193646688) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282196226605860028488) (lf 120957419880486) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3162443))) (node (node (node (lf 13221666949) (lf 3539327) (lf 13221666949) (lf 13221666949)) (node (lf 1974447) (lf 131948912214040) (lf 1974447) (lf 1974447)) (node (lf 51133264076869) (lf 14496292952) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727597867123) (lf 8707755023276515573828) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956871) (lf 107214464319540) (lf 9731956871) (lf 9731956871)) (node (lf 8120705079) (lf 8855337974269622157364) (lf 8120705079) (lf 8120705079)) (node (lf 15034163400) (lf 7231790286609372577804) (lf 15034163400) (lf 15034163400)) (node (lf 1056879) (lf 8707908156658962727000) (lf 1056879) (lf 1056879))) (node (node (lf 1677893641) (lf 13087211604) (lf 1677893641) (lf 1677893641)) (node (lf 11953940565910847266882) (lf 105561170018368) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1892547) (lf 8117450179329202356244) (lf 1892547) (lf 1892547)) (lf 3490079)) (node (node (lf 1319057) (lf 1008885487811330064) (lf 1319057) (lf 1319057)) (node (lf 14698537163) (lf 860280996711710732) (lf 14698537163) (lf 14698537163)) (node (lf 15906726059) (lf 8707746001783609655338) (lf 15906726059) (lf 15906726059)) (lf 3359063))) (node (node (node (lf 7305658333200028598407) (lf 89619862355984) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 133603213631667) (lf 810743596075876398) (lf 133603213631667) (lf 133603213631667)) (node (lf 65426781003847) (lf 1099005865245966440) (lf 65426781003847) (lf 65426781003847)) (node (lf 134706416615604) (lf 9002983993249698086980) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1224996691971768328) (lf 878307492936286266) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 103916399648923) (lf 981883683135504436) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029609626) (lf 97865930522636) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2023615)) (node (node (lf 14698373275) (lf 123158389522528) (lf 14698373275) (lf 14698373275)) (node (lf 118211393167559) (lf 8265105225299742343240) (lf 118211393167559) (lf 118211393167559)) (node (lf 958565) (lf 8560235087493820203028) (lf 958565) (lf 958565)) (lf 3506479)) (node (node (lf 15503581351) (lf 1080959575597105176) (lf 15503581351) (lf 15503581351)) (node (lf 15906414733) (lf 860290892853379092) (lf 15906414733) (lf 15906414733)) (node (lf 1957999) (lf 9003056036550084984874) (lf 1957999) (lf 1957999)) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (node (lf 1053944578863022218) (lf 100063611633688) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1071978770998018190) (lf 882810542271004722) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1657395039200723048) (lf 7969876248729490063420) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5033517067) (lf 878304193596047406) (lf 5033517067) (lf 5033517067)) (node (lf 7852236853) (lf 1008901982096457774) (lf 7852236853) (lf 7852236853)) (node (lf 53332287348821) (lf 7969759126551875895304) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147497) (lf 127556905664586) (lf 8121147497) (lf 8121147497))) (node (node (lf 14161207443) (lf 981890282822516800) (lf 14161207443) (lf 14161207443)) (node (lf 106115557187765) (lf 1080963973643927606) (lf 106115557187765) (lf 106115557187765)) (node (lf 1827035) (lf 134149814779916) (lf 1827035) (lf 1827035)) (lf 3219847)) (node (node (lf 990895282853150860) (lf 79172890460176) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 57729259986953) (lf 1080983764853276756) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 8707709970787567370278) (lf 16040911015) (lf 16040911015)) (lf 3178821))) (node (node (node (lf 4630585349) (lf 3473785) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594819598) (lf 963880277192015896) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089990970752647314) (lf 990899682979577924) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7718199347) (lf 9002956967253887303740) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731940491) (lf 95665565229102) (lf 9731940491) (lf 9731940491)) (node (lf 135801968418983) (lf 7600923348458071916596) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526963769417) (lf 8707754990291166740488) (lf 66526963769417) (lf 66526963769417)) (node (lf 16846119099) (lf 129757942218856) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838675991) (lf 1008919577168183374) (lf 5838675991) (lf 5838675991)) (node (lf 17248559293) (lf 7600959383852160712768) (lf 17248559293) (lf 17248559293)) (node (lf 942181) (lf 7969759133148945661972) (lf 942181) (lf 942181)) (lf 3490065)) (node (node (lf 1269903) (lf 7084369458605781860368) (lf 1269903) (lf 1269903)) (node (lf 1044945627757707400) (lf 666607518017028104) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175145189) (lf 9002956955159259398182) (lf 16175145189) (lf 16175145189)) (lf 3342667))) (node (node (node (lf 4764803079) (lf 810737552788455440) (lf 4764803079) (lf 4764803079)) (node (lf 1974417) (lf 117655797940248) (lf 1974417) (lf 1974417)) (node (lf 48933972254741) (lf 15570108479) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727597867093) (lf 120959433146436) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892706443) (lf 100066497560630) (lf 13892706443) (lf 13892706443)) (node (lf 8120606745) (lf 8855364995867386429492) (lf 8120606745) (lf 8120606745)) (node (lf 51133398212635) (lf 6272640659568023879692) (lf 51133398212635) (lf 51133398212635)) (node (lf 974959) (lf 9003074085033454960744) (lf 974959) (lf 974959))) (node (node (lf 84628054144109948558278664) (lf 1008923977362178134) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11953940565910645915652) (lf 1008911877701107776) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925283) (lf 108861583835156) (lf 1925283) (lf 1925283)) (lf 3227941)) (node (node (lf 15101075617) (lf 8265123208911926280208) (lf 15101075617) (lf 15101075617)) (node (lf 14698504331) (lf 891817738975625228) (lf 14698504331) (lf 14698504331)) (node (lf 15772246187) (lf 111062083518506) (lf 15772246187) (lf 15772246187)) (lf 3490135))) (node (node (node (lf 40133852274697) (lf 107214597963800) (lf 40133852274697) (lf 40133852274697)) (node (lf 8929043885775664726162) (lf 810743598760230958) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151126) (lf 7231754255613330292744) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443539636) (lf 9003074065242245660740) (lf 16443539636) (lf 16443539636))) (node (node (lf 88520417976457) (lf 107214866645050) (lf 88520417976457) (lf 88520417976457)) (node (lf 102816351084699) (lf 1080962874669400116) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057755) (lf 8560136003903971360780) (lf 68725987057755) (lf 68725987057755)) (lf 8658067569)) (node (node (lf 12684845197) (lf 131954482544752) (lf 12684845197) (lf 12684845197)) (node (lf 118210990497927) (lf 8855446071655795523656) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 8560262109091584475156) (lf 15638241477) (lf 15638241477)) (lf 3277107)) (node (node (lf 127005875364007) (lf 864790088797028376) (lf 127005875364007) (lf 127005875364007)) (node (lf 129755929673868) (lf 9932890132) (lf 129755929673868) (lf 129755929673868)) (node (lf 7584210991) (lf 107764085456946) (lf 7584210991) (lf 7584210991)) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 892971) (lf 102260219002904) (lf 892971) (lf 892971)) (node (lf 47834460741651) (lf 882810542942093372) (lf 47834460741651) (lf 47834460741651)) (node (lf 16175194345) (lf 9002893916859104002108) (lf 16175194345) (lf 16175194345))) (node (node (lf 13624254603) (lf 927848737299611694) (lf 13624254603) (lf 13624254603)) (node (lf 134702322573461) (lf 7084369478396991160372) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287348809) (lf 9002812823478508863496) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121131097) (lf 118761349382226) (lf 8121131097) (lf 8121131097))) (node (node (lf 7748434236364146507923) (lf 1080969474624847936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565801365684) (lf 100063880609846) (lf 105565801365684) (lf 105565801365684)) (node (lf 12987084341976450695256) (lf 8707836057283482812428) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3350935)) (node (node (lf 778273) (lf 783705508053106704) (lf 778273) (lf 778273)) (node (lf 57730333745161) (lf 131949449314388) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870068535266164902) (lf 7969876236634862157862) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293509))) (node (node (node (lf 172037) (lf 3391869) (lf 172037) (lf 172037)) (node (lf 11745419407) (lf 109959216431128) (lf 11745419407) (lf 11745419407)) (node (lf 64327403610195) (lf 1098986074036666436) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443662515) (lf 9002983988851651575868) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187981) (lf 837768497676632116) (lf 1187981) (lf 1187981)) (node (lf 1107989974220161190) (lf 8265006135112823734324) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 103971162662587912732344344) (lf 118756383326216) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 68727329366109) (lf 8560262143176444936274) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159251) (lf 113262784872526) (lf 12282159251) (lf 12282159251)) (node (lf 581699) (lf 8265042170506912530496) (lf 581699) (lf 581699)) (node (lf 13060808272824844976194) (lf 7453331363877431509012) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3277077)) (node (node (lf 1564815) (lf 864770301345923088) (lf 1564815) (lf 1564815)) (node (lf 1663051) (lf 882810539452432392) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 97867943788586) (lf 1925227) (lf 1925227)) (lf 3539279))) (node (node (node (lf 10134560903) (lf 927831143100301328) (lf 10134560903) (lf 10134560903)) (node (lf 11289920813158069854226) (lf 123153356161048) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 64327672045589) (lf 15839256684) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329169461) (lf 7969939303522319876164) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7600842263877932630150) (lf 981891933365026870) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1405189058061565976) (lf 1008905279020630068) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 104576584825608357357895706) (lf 6936741460621285212172) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105591)) (node (node (lf 3959644171) (lf 1008926176385433690) (lf 3959644171) (lf 3959644171)) (node (lf 1630279) (lf 927851480038883400) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 115458653700116) (lf 7315726437) (lf 7315726437)) (lf 3162407)) (node (node (lf 160535408967684) (lf 1080943083460100112) (lf 160535408967684) (lf 160535408967684)) (node (lf 14832722117) (lf 945860934504169484) (lf 14832722117) (lf 14832722117)) (node (lf 7584194667) (lf 127554758180906) (lf 7584194667) (lf 7584194667)) (lf 3359067))) (node (node (node (lf 9740205143287027277830) (lf 13086916632) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 434227) (lf 837765193840148526) (lf 434227) (lf 434227)) (node (lf 119311441748119) (lf 6272559592575707807752) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147479) (lf 120959567364166) (lf 8121147479) (lf 8121147479))) (node (node (lf 720655664502898824) (lf 1080966176089964602) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9224227824150620029082) (lf 837769591886659638) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1567305453124927572) (lf 7969876222341210996748) (lf 1567305453124927572) (lf 1567305453124927572)) (lf 8658034785)) (node (node (lf 14832378005) (lf 13087244408) (lf 14832378005) (lf 14832378005)) (node (lf 127007486173319) (lf 1080973870054113352) (lf 127007486173319) (lf 127007486173319)) (node (lf 1099008067021611204) (lf 8707908119275567382548) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3277113)) (node (node (lf 1908873) (lf 981883680853491736) (lf 1908873) (lf 1908873)) (node (lf 1695823) (lf 1062954525352886292) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 115460666966066) (lf 16175194347) (lf 16175194347)) (lf 3195235))))) (node (node (node (node (node (lf 548869) (lf 3178857) (lf 548869) (lf 548869)) (node (lf 32438747488267) (lf 837769590141796376) (lf 32438747488267) (lf 32438747488267)) (node (lf 12322920488879339945998) (lf 860290894329774122) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911055) (lf 134152364916786) (lf 16040911055) (lf 16040911055))) (node (node (lf 13490004101) (lf 13087211544) (lf 13490004101) (lf 13490004101)) (node (lf 7852171315) (lf 900815588623450158) (lf 7852171315) (lf 7852171315)) (node (lf 135804116066455) (lf 9002677715489687502856) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 9002956972751445442630) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570453523) (lf 900827140743299136) (lf 5570453523) (lf 5570453523)) (node (lf 68723839311931) (lf 8265006136212335362102) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810651) (lf 9002902897670079692812) (lf 1810651) (lf 1810651)) (lf 17248952545)) (node (node (lf 14832607381) (lf 864770297587499024) (lf 14832607381) (lf 14832607381)) (node (lf 8486466157489704943750) (lf 8855419053356566134862) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274535) (lf 8707628905994274553894) (lf 7047274535) (lf 7047274535)) (lf 3350935))) (node (node (node (lf 1597579) (lf 3277173) (lf 1597579) (lf 1597579)) (node (lf 892941) (lf 105558753935384) (lf 892941) (lf 892941)) (node (lf 102158438020456222074355730) (lf 1062954528037240892) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153054011731837160) (lf 118759872987196) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13624500363) (lf 981880387217866798) (lf 13624500363) (lf 13624500363)) (node (lf 134153036538004) (lf 7084387492795500675124) (lf 134153036538004) (lf 134153036538004)) (node (lf 66526426882073) (lf 7748515291257270468616) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389615707) (lf 120960775323736) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182981059645083369476) (lf 107215269625920) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1581247) (lf 900822185693216826) (lf 1581247) (lf 1581247)) (node (lf 141302345441441) (lf 7231871355800711905300) (lf 141302345441441) (lf 141302345441441)) (lf 3326217)) (node (node (lf 778255) (lf 7600869285471334072336) (lf 778255) (lf 778255)) (node (lf 119310502125705) (lf 1008926171352268890) (lf 119310502125705) (lf 119310502125705)) (node (lf 13282160193960349040712) (lf 111061815083046) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3260743))) (node (node (node (lf 13221568645) (lf 3359103) (lf 13221568645) (lf 13221568645)) (node (lf 8781505959233624260750) (lf 117653516222488) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158341) (lf 14093639762) (lf 64327135158341) (lf 64327135158341)) (node (lf 16309182643) (lf 9003074060844199149628) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301739535) (lf 1080962877555081268) (lf 5301739535) (lf 5301739535)) (node (lf 3691421721) (lf 900818887158333492) (lf 3691421721) (lf 3691421721)) (node (lf 15034163414) (lf 9002956938666584981512) (lf 15034163414) (lf 15034163414)) (node (lf 114852675792889672658419772) (lf 9003074072938827055186) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 963870385950048390) (lf 123158389325908) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1663171) (lf 981890277923520576) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 107762072190996) (lf 1876131) (lf 1876131)) (lf 3359007)) (node (node (lf 4362346513) (lf 8265069165716397735952) (lf 4362346513) (lf 4362346513)) (node (lf 12175328513094792527882) (lf 1044909887320743944) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040960235) (lf 8117414162626811232298) (lf 16040960235) (lf 16040960235)) (lf 3293523))) (node (node (node (lf 11208417415) (lf 1008895936393117712) (lf 11208417415) (lf 11208417415)) (node (lf 102816485367955) (lf 6715425586424339398702) (lf 102816485367955) (lf 102816485367955)) (node (lf 48934106587207) (lf 1098993770618060882) (lf 48934106587207) (lf 48934106587207)) (node (lf 112434676543674628493180980) (lf 8117540277710028996676) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10035172900632860393480) (lf 100066497888310) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 94905178124558541550665754) (lf 8265123228703135580212) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675210) (lf 8560054939110678544396) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2056415)) (node (node (lf 1794203) (lf 119859854671962) (lf 1794203) (lf 1794203)) (node (lf 98531217785703672605851654) (lf 1080973869248577608) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 134150351650836) (lf 7315693637) (lf 7315693637)) (lf 3457325)) (node (node (lf 1324114369164140550) (lf 864786790262095896) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 15906463885) (lf 1098983321835044876) (lf 15906463885) (lf 15906463885)) (node (lf 16175177963) (lf 8707854088174666743850) (lf 16175177963) (lf 16175177963)) (lf 3277149)))) (node (node (node (node (lf 9518817189505810874372) (lf 3342697) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 837765199679471754) (lf 100061195714584) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1071978770998051014) (lf 11409285162) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1974385) (lf 7305793462074738245692) (lf 1974385) (lf 1974385))) (node (node (lf 5033271307) (lf 819750800632234030) (lf 5033271307) (lf 5033271307)) (node (lf 958517) (lf 1080959575597416494) (lf 958517) (lf 958517)) (node (lf 9076798002144061472918) (lf 7453250292487068925960) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440393833) (lf 8707908146763358076998) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12013707411) (lf 107215269298240) (lf 12013707411) (lf 12013707411)) (node (lf 4362575925) (lf 8855337975369133785142) (lf 4362575925) (lf 4362575925)) (node (lf 778327) (lf 120955675049996) (lf 778327) (lf 778327)) (lf 3162371)) (node (node (lf 990895282853200020) (lf 963849490866044944) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 40136939708425) (lf 1008923970718318676) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 103365233573926) (lf 15638257863) (lf 15638257863)) (lf 3506497))) (node (node (node (lf 872488965) (lf 3277175) (lf 872488965) (lf 872488965)) (node (lf 11142112669538808283150) (lf 105561438289944) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1089990970954113218) (lf 13154115652) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7852679251) (lf 134153036005436) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140957189) (lf 1080959579020197934) (lf 1140957189) (lf 1140957189)) (node (lf 65424633258007) (lf 837768494790950964) (lf 65424633258007) (lf 65424633258007)) (node (lf 66526426865737) (lf 108860778528776) (lf 66526426865737) (lf 66526426865737)) (node (lf 16846315707) (lf 127558113624156) (lf 16846315707) (lf 16846315707))) (node (node (lf 98966046916740) (lf 113262784577614) (lf 98966046916740) (lf 98966046916740)) (node (lf 1581121) (lf 1080966172667183162) (lf 1581121) (lf 1581121)) (node (lf 1153045214564941984) (lf 9002758786880050085908) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3375377)) (node (node (lf 1319055) (lf 8855247882485865283600) (lf 1319055) (lf 1319055)) (node (lf 128107668906121) (lf 123153624793184) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789404873) (lf 127554489745446) (lf 132506789404873) (lf 132506789404873)) (lf 3195211))) (node (node (node (lf 882786900221427845) (lf 10939760707) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 16174817455) (lf 8053751832) (lf 16174817455) (lf 16174817455)) (node (lf 64327672078421) (lf 14967046232) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528306159701) (lf 111063828348996) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 11745239183) (lf 878304194132918326) (lf 11745239183) (lf 11745239183)) (node (lf 8120623129) (lf 900818889842688052) (lf 8120623129) (lf 8120623129)) (node (lf 1794139) (lf 81373255860236) (lf 1794139) (lf 1794139)) (node (lf 1056863) (lf 9003056061838852423768) (lf 1056863) (lf 1056863))) (node (node (lf 48929945329673) (lf 13087244372) (lf 48929945329673) (lf 48929945329673)) (node (lf 11953868501719538221060) (lf 963875881427320896) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892515) (lf 8560172037099036901396) (lf 1892515) (lf 1892515)) (lf 3522847)) (node (node (lf 1581217) (lf 1080943082922999824) (lf 1581217) (lf 1581217)) (node (lf 15772278987) (lf 860285394758287372) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 9002893906963499352106) (lf 16040943819) (lf 16040943819)) (lf 3408215))) (node (node (node (lf 1122313) (lf 107212048400400) (lf 1122313) (lf 1122313)) (node (lf 133602945163411) (lf 8264952088618760306734) (lf 133602945163411) (lf 133602945163411)) (node (lf 47834326425623) (lf 5460866824533992112136) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443654324) (lf 9003002007648207601732) (lf 16443654324) (lf 16443654324))) (node (node (lf 79724190736521) (lf 927843788759089210) (lf 79724190736521) (lf 79724190736521)) (node (lf 138001394393267) (lf 8855446060660679245876) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956382669815962) (lf 7969795157547918180364) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1958079)) (node (node (lf 10403094669) (lf 123156242071648) (lf 10403094669) (lf 10403094669)) (node (lf 127007486189767) (lf 963880279473832008) (lf 127007486189767) (lf 127007486189767)) (node (lf 827461) (lf 8707809040083765051412) (lf 827461) (lf 827461)) (lf 3522863)) (node (node (lf 12282290311) (lf 95665565057048) (lf 12282290311) (lf 12282290311)) (node (lf 15906611341) (lf 882810540257738772) (lf 15906611341) (lf 15906611341)) (node (lf 7584211051) (lf 7231970451485188653106) (lf 7584211051) (lf 7584211051)) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 1335429) (lf 1335429)) (node (lf 8633913991695749628042) (lf 100063880069144) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092016033906830) (lf 12819251250) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200706664) (lf 8117450201319434911804) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9597722763) (lf 864786796906020910) (lf 9597722763) (lf 9597722763)) (node (lf 7852171285) (lf 1080959576134516782) (lf 7852171285) (lf 7852171285)) (node (lf 48934106603593) (lf 8707628889501600137224) (lf 48934106603593) (lf 48934106603593)) (node (lf 8658034805) (lf 129755928952906) (lf 8658034805) (lf 8658034805))) (node (node (lf 12013756563) (lf 981891934036115520) (lf 12013756563) (lf 12013756563)) (node (lf 12953559227) (lf 100063611879478) (lf 12953559227) (lf 12953559227)) (node (lf 1827031) (lf 7969939272735994298380) (lf 1827031) (lf 1827031)) (lf 3285391)) (node (node (lf 270363) (lf 79173158895632) (lf 270363) (lf 270363)) (node (lf 57730333745221) (lf 119854821228628) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 9002857875967457067046) (lf 16577781959) (lf 16577781959)) (lf 3195205))) (node (node (node (lf 1409392645) (lf 3187075) (lf 1409392645) (lf 1409392645)) (node (lf 11745452199) (lf 981894675969933336) (lf 11745452199) (lf 11745452199)) (node (lf 8929206034056095482002) (lf 1044942878508122180) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 8117540273311982485564) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155211) (lf 107214061633582) (lf 1155211) (lf 1155211)) (node (lf 135801968418967) (lf 864790090139303988) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287234073) (lf 111059801817096) (lf 53332287234073) (lf 53332287234073)) (node (lf 1130536563082215610) (lf 134155988795496) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 3691175955) (lf 1008919579315667022) (lf 3691175955) (lf 3691175955)) (node (lf 1153027620231151776) (lf 900825484228100160) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 876647) (lf 8707628896098669903892) (lf 876647) (lf 876647)) (lf 3522833)) (node (node (lf 1564827) (lf 819734305072136208) (lf 1564827) (lf 1564827)) (node (lf 8560262138234951729288) (lf 860280996443275272) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241481) (lf 8707836071577133973542) (lf 15638241481) (lf 15638241481)) (lf 3359055))) (node (node (node (lf 4764852231) (lf 837759150552727568) (lf 4764852231) (lf 4764852231)) (node (lf 131954281660560) (lf 1008926169741606936) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327403610133) (lf 15570821224) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727597867061) (lf 127556503011396) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745222791) (lf 107214598209590) (lf 11745222791) (lf 11745222791)) (node (lf 8120705049) (lf 927840487338524724) (lf 8120705049) (lf 8120705049)) (node (lf 50033349713947) (lf 91268860657676) (lf 50033349713947) (lf 50033349713947)) (lf 909407)) (node (node (lf 1269787) (lf 117660831383638) (lf 1269787) (lf 1269787)) (node (lf 15369576645) (lf 1008911877969543232) (lf 15369576645) (lf 15369576645)) (node (lf 1990851) (lf 7969885233938512265236) (lf 1990851) (lf 1990851)) (lf 3260709)) (node (node (lf 1368227) (lf 981863891926204432) (lf 1368227) (lf 1368227)) (node (lf 15772246155) (lf 909832137485139980) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 115460130095146) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178841))) (node (node (node (lf 9739988966106397196292) (lf 102265520603160) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8929061900174174208146) (lf 7084369475098456277038) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 103367511432038939215052822) (lf 76974940848136) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023543) (lf 111063962566726) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 981886984287633466) (lf 9731940489) (lf 9731940489)) (node (lf 138001260109995) (lf 1080962874937835572) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718605909) (lf 9002857861673805905932) (lf 68725718605909) (lf 68725718605909)) (lf 8658067553)) (node (node (lf 14832607387) (lf 131952335093872) (lf 14832607387) (lf 14832607387)) (node (lf 127007083520135) (lf 1008916275747618888) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443613413) (lf 8707836061681529323540) (lf 16443613413) (lf 16443613413)) (lf 3326259)) (node (node (lf 8486322024707295297670) (lf 900818886352863256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129757137682572) (lf 945860935041040404) (lf 129757137682572) (lf 129757137682572)) (node (lf 7449960527) (lf 7969876243231931924530) (lf 7449960527) (lf 7449960527)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3506545) (lf 1335431) (lf 1335431)) (node (lf 4093992973) (lf 1080966172666970136) (lf 4093992973) (lf 4093992973)) (node (lf 102158438020456222141603906) (lf 12819333180) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 141303419347177) (lf 108864268189756) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11476787339) (lf 95668451049518) (lf 11476787339) (lf 11476787339)) (node (lf 134702859460757) (lf 819754093865517108) (lf 134702859460757) (lf 134702859460757)) (node (lf 66526963769431) (lf 103363220307976) (lf 66526963769431) (lf 66526963769431)) (node (lf 8658034793) (lf 120960372670546) (lf 8658034793) (lf 8658034793))) (node (node (lf 1220629) (lf 1080971125838446656) (lf 1220629) (lf 1220629)) (node (lf 532543) (lf 7379562422871689527354) (lf 532543) (lf 532543)) (node (lf 106390194929471084095537184) (lf 9002983962463372509196) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3178761)) (node (node (lf 221207) (lf 6715425569931664982032) (lf 221207) (lf 221207)) (node (lf 119310502125765) (lf 131949717749844) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908841) (lf 8707745999584586399782) (lf 1908841) (lf 1908841)) (lf 3342661))) (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (node (lf 16040452263) (lf 109959484866584) (lf 16040452263) (lf 16040452263)) (node (lf 48933972369429) (lf 13288333382) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880275) (lf 8707854098070271393852) (lf 16577880275) (lf 16577880275))) (node (node (lf 1155205) (lf 864790095440904244) (lf 1155205) (lf 1155205)) (node (lf 1107989974220161174) (lf 8855301945472603127860) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 103972048137830297584074776) (lf 120955406614536) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 68727329366077) (lf 8707836095766389784658) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429642899) (lf 113260637421646) (lf 14429642899) (lf 14429642899)) (node (lf 614467) (lf 8855337980866691924032) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 103364025614356) (lf 1892581) (lf 1892581)) (lf 3293461)) (node (node (lf 8191210140627507527822) (lf 900799095949033488) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 58829979639883) (lf 891817738707189768) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742795) (lf 9002812842170206535722) (lf 7315742795) (lf 7315742795)) (lf 3162451))) (node (node (node (lf 11208302727) (lf 89619862028304) (lf 11208302727) (lf 11208302727)) (node (lf 11289920815357093109778) (lf 123153624596504) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 64327135043605) (lf 15838576735) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676557187077582389332) (lf 8117513256112264724548) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1187857) (lf 1008906383028650038) (lf 1187857) (lf 1187857)) (node (lf 1405189058732654616) (lf 1080962874132299828) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 121510733439179) (lf 7231889365801174908940) (lf 121510733439179) (lf 121510733439179)) (lf 2105583)) (node (node (lf 6107389979) (lf 1080983770423492698) (lf 6107389979) (lf 6107389979)) (node (lf 47834058006599) (lf 927851482454802504) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852597349) (lf 118757188632596) (lf 7852597349) (lf 7852597349)) (lf 3211559)) (node (node (lf 1368103) (lf 79173159682064) (lf 1368103) (lf 1368103)) (node (lf 15906463941) (lf 972882532268441612) (lf 15906463941) (lf 15906463941)) (node (lf 8389501035) (lf 129753781469226) (lf 8389501035) (lf 8389501035)) (lf 3391835))) (node (node (node (lf 9740205143287027277828) (lf 117658683621400) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 3557187605) (lf 837765196256067630) (lf 3557187605) (lf 3557187605)) (node (lf 135804250415303) (lf 7231790284410349322248) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147447) (lf 127556637229126) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 1080971125435793466) (lf 1204243) (lf 1204243)) (node (lf 9224227824150619963546) (lf 837769594302578742) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1567320846489067610) (lf 8707745985290935238668) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 8658034753)) (node (node (lf 12684894349) (lf 783705503086870544) (lf 12684894349) (lf 12684894349)) (node (lf 8486466157489772093634) (lf 109959485259848) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892455) (lf 9003056024455457079316) (lf 1892455) (lf 1892455)) (lf 3359035)) (node (node (lf 15570616456) (lf 1008905279020367896) (lf 15570616456) (lf 15570616456)) (node (lf 61028197556295) (lf 1098983322371915796) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194343) (lf 118759201898546) (lf 16175194343) (lf 16175194343)) (lf 3228003))))) (node (node (node (node (node (lf 90119) (lf 3211625) (lf 90119) (lf 90119)) (node (lf 102816082649227) (lf 864791188308672536) (lf 102816082649227) (lf 102816082649227)) (node (lf 12322920488879339913230) (lf 882810541734133802) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040911023) (lf 8707836078174203740210) (lf 16040911023) (lf 16040911023))) (node (node (lf 13490069641) (lf 10939760664) (lf 13490069641) (lf 13490069641)) (node (lf 64324987412501) (lf 900815591039369262) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002144061571270) (lf 91268592222216) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781943) (lf 8707836089169320017990) (lf 16577781943) (lf 16577781943))) (node (node (lf 82814444134824463330082835) (lf 927847087293972544) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094124085) (lf 8855301946572114755638) (lf 4094124085) (lf 4094124085)) (node (lf 1843421) (lf 111060070252556) (lf 1843421) (lf 1843421)) (lf 17248952513)) (node (node (lf 14832607373) (lf 900799095143333904) (lf 14832607373) (lf 14832607373)) (node (lf 1646665) (lf 8855446074954330406990) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 97867675353126) (lf 6912794663) (lf 6912794663)) (lf 3375425))) (node (node (node (lf 1335443) (lf 3309941) (lf 1335443) (lf 1335443)) (node (lf 7315365901) (lf 1008911876090232856) (lf 7315365901) (lf 7315365901)) (node (lf 133605361377491) (lf 891820491177246788) (lf 133605361377491) (lf 133605361377491)) (node (lf 1990771) (lf 120958896275516) (lf 1990771) (lf 1990771))) (node (node (lf 7453250302387237781643) (lf 981891932828155950) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499191) (lf 837768492375031860) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 8707745983091911983112) (lf 53332287332425) (lf 53332287332425)) (node (lf 8389615675) (lf 127557845188696) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182981059645284720644) (lf 1008916278633300040) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1564859) (lf 8855337977568157040698) (lf 1564859) (lf 1564859)) (node (lf 1153045214564942040) (lf 91269397528596) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3244301)) (node (node (lf 86441664369572614215221262) (lf 810727103401459728) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 128107668906181) (lf 119855089909850) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282196222757368004680) (lf 115459861659686) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3293511))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 1581231) (lf 119852807913496) (lf 1581231) (lf 1581231)) (node (lf 46734814781461) (lf 14496235583) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056519836713138) (lf 108864805060676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301985295) (lf 98966986260532) (lf 5301985295) (lf 5301985295)) (node (lf 8120623157) (lf 8043681235024925491252) (lf 8120623157) (lf 8120623157)) (node (lf 14564376776) (lf 8707908112678497615880) (lf 14564376776) (lf 14564376776)) (node (lf 114852675792889672658288700) (lf 8707854113463434182744) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 13745439023113) (lf 131952334995540) (lf 13745439023113) (lf 13745439023113)) (node (lf 1728707) (lf 1008911876090396736) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 7748515297854340235284) (lf 1925351) (lf 1925351)) (lf 3408159)) (node (node (lf 6509830161) (lf 927820696129224720) (lf 6509830161) (lf 6509830161)) (node (lf 12175328519691862294538) (lf 1062954524547579912) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846266603) (lf 8560136020396645777450) (lf 16846266603) (lf 16846266603)) (lf 3342675))) (node (node (node (lf 13355901063) (lf 1080953530431176720) (lf 13355901063) (lf 13355901063)) (node (lf 133603213615283) (lf 7084360467899201519662) (lf 133603213615283) (lf 133603213615283)) (node (lf 65426915254343) (lf 1044956072647655516) (lf 65426915254343) (lf 65426915254343)) (node (lf 112434676557187076642734132) (lf 8560262135479863541828) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1224996691971784716) (lf 107214598537270) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 94905178124558541550600218) (lf 8855419039062914973748) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8191345281055680184474) (lf 9002776796880513089548) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2056383)) (node (node (lf 14698111123) (lf 1080987066810892384) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821732469624815622) (lf 109959216529480) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893029) (lf 7969939277134040809492) (lf 893029) (lf 893029)) (lf 3359023)) (node (node (lf 12282355879) (lf 900815587817930776) (lf 12282355879) (lf 12282355879)) (node (lf 15906611397) (lf 860280997248581652) (lf 15906611397) (lf 15906611397)) (node (lf 16175177957) (lf 9003001993354556440618) (lf 16175177957) (lf 16175177957)) (lf 3293533)))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 1106053) (lf 1106053)) (node (lf 1053944579064422562) (lf 1008906378532012056) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 999912930287337614) (lf 990896932791222314) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1657386792662171752) (lf 107764756545596) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5033287691) (lf 878301994572759086) (lf 5033287691) (lf 5033287691)) (node (lf 7852171285) (lf 95665565368366) (lf 7852171285) (lf 7852171285)) (node (lf 9076798001593970114710) (lf 93467615510536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147509) (lf 9003074066341757288518) (lf 8121147509) (lf 8121147509))) (node (node (lf 14161191059) (lf 963875884313002048) (lf 14161191059) (lf 14161191059)) (node (lf 8389140541) (lf 900819989085880374) (lf 8389140541) (lf 8389140541)) (node (lf 778319) (lf 127552744914956) (lf 778319) (lf 778319)) (lf 3187075)) (node (node (lf 990895282853200012) (lf 1008885487810838544) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 57730333745223) (lf 1080981565829988436) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257831) (lf 7748479278952925855782) (lf 15638257831) (lf 15638257831)) (lf 3522881))) (node (node (node (lf 1409359877) (lf 3424633) (lf 1409359877) (lf 1409359877)) (node (lf 11142328850567594852390) (lf 927851479636181016) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 981902380672499858) (lf 945863686705791044) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852679219) (lf 7969939299124273365052) (lf 7852679219) (lf 7852679219))) (node (node (lf 1206973497100812292) (lf 1080971124630487086) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 65424633159703) (lf 837768495059386420) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972287513) (lf 8117459179931387346952) (lf 48933972287513) (lf 48933972287513)) (node (lf 16846250203) (lf 129757136912476) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237015) (lf 981897979403911246) (lf 1237015) (lf 1237015)) (node (lf 11806492703664705601568) (lf 981886981401952314) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1153045214564909216) (lf 7231889370199221420052) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3440913)) (node (node (lf 1564833) (lf 810727105817378832) (lf 1564833) (lf 1564833)) (node (lf 1044953874296258756) (lf 131949717815408) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16175145191) (lf 129753513033766) (lf 16175145191) (lf 16175145191)) (lf 3244363))) (node (node (node (lf 1105927) (lf 89619861536784) (lf 1105927) (lf 1105927)) (node (lf 1581201) (lf 8322187288) (lf 1581201) (lf 1581201)) (node (lf 51133264076821) (lf 14764703807) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727329415253) (lf 115461874925636) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 13892722831) (lf 864791194952532022) (lf 13892722831) (lf 13892722831)) (node (lf 4362510361) (lf 927840484922605620) (lf 4362510361) (lf 4362510361)) (node (lf 51133398278219) (lf 7969660049559096819724) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007735) (lf 9003074076237361938520) (lf 1007735) (lf 1007735))) (node (node (lf 5972893717) (lf 981902379597906006) (lf 5972893717) (lf 5972893717)) (node (lf 11953940559313576148996) (lf 8265123235300205346880) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990891) (lf 8707745989688981749780) (lf 1990891) (lf 1990891)) (lf 3178789)) (node (node (lf 1843361) (lf 79172890951696) (lf 1843361) (lf 1843361)) (node (lf 13893197963) (lf 860290892316508172) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 108863060230186) (lf 16040943787) (lf 16040943787)) (lf 3424599))) (node (node (node (lf 13745036271623) (lf 95668450738200) (lf 13745036271623) (lf 13745036271623)) (node (lf 6863008549520194945170) (lf 8855247898978539700270) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511432038939215151174) (lf 6272523563778688778248) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 134706416615604) (lf 8707908145663846449220) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 9731956877) (lf 927848738104918074) (lf 9731956877) (lf 9731956877)) (node (lf 103916399583387) (lf 1008905280631341108) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810525) (lf 103363488743436) (lf 1810525) (lf 1810525)) (lf 9445859000902036996286)) (node (node (lf 12684845205) (lf 123158389555296) (lf 12684845205) (lf 12684845205)) (node (lf 113812943986823) (lf 8265123239698251857992) (lf 113812943986823) (lf 113812943986823)) (node (lf 15906709733) (lf 9002956945263654748180) (lf 15906709733) (lf 15906709733)) (lf 3162419)) (node (node (lf 15503646887) (lf 95665833492504) (lf 15503646887) (lf 15503646887)) (node (lf 129757137682628) (lf 9932627988) (lf 129757137682628) (lf 129757137682628)) (node (lf 7584211047) (lf 103366038880306) (lf 7584211047) (lf 7584211047)) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 1597573) (lf 1597573)) (node (lf 499755) (lf 864793387331960856) (lf 499755) (lf 499755)) (node (lf 1728595) (lf 11946156082) (lf 1728595) (lf 1728595)) (node (lf 132507192107241) (lf 8560172059089269456956) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10403029131) (lf 878307492130979886) (lf 10403029131) (lf 10403029131)) (node (lf 103915996995733) (lf 95665834098734) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526426882133) (lf 7453286321284087955464) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528306077785) (lf 134153975529546) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161240211) (lf 1008911880586788928) (lf 14161240211) (lf 14161240211)) (node (lf 12685107381) (lf 1008906380142968886) (lf 12685107381) (lf 12685107381)) (node (lf 1827023) (lf 9002956940865608237068) (lf 1827023) (lf 1827023)) (lf 3293443)) (node (node (lf 270359) (lf 6641611572038928285712) (lf 270359) (lf 270359)) (node (lf 48933166948361) (lf 1080987063388209236) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781927) (lf 107763280150566) (lf 16577781927) (lf 16577781927)) (lf 3227973))) (node (node (node (lf 106501) (lf 3219847) (lf 106501) (lf 106501)) (node (lf 11745452175) (lf 1008916274136809496) (lf 11745452175) (lf 11745452175)) (node (lf 51133264076883) (lf 1062957271447273535) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846332147) (lf 8560262131081817030716) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731940485) (lf 95668451377198) (lf 9731940485) (lf 9731940485)) (node (lf 135801968320663) (lf 7896071253637961613364) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769369) (lf 7748542312855034740744) (lf 66526963769369) (lf 66526963769369)) (node (lf 68727732084829) (lf 134156257230956) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 5838659603) (lf 1080977171206242382) (lf 5838659603) (lf 5838659603)) (node (lf 1597507) (lf 7896107289032050409536) (lf 1597507) (lf 1597507)) (node (lf 942183) (lf 97866467393556) (lf 942183) (lf 942183)) (lf 3424531)) (node (node (lf 1237135) (lf 7379562399781945344016) (lf 1237135) (lf 1237135)) (node (lf 1044953874296258696) (lf 801715506838388744) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16175145161) (lf 9002983976757023670310) (lf 16175145161) (lf 16175145161)) (lf 3457359))) (node (node (node (lf 4765048839) (lf 864780748316999696) (lf 4765048839) (lf 4765048839)) (node (lf 1466419) (lf 1080983764853276696) (lf 1466419) (lf 1466419)) (node (lf 64327672045637) (lf 15570108511) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306045013) (lf 129755526299716) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 13892706439) (lf 963870386754863158) (lf 13892706439) (lf 13892706439)) (node (lf 1405158271735988248) (lf 927840487606960180) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 104576584825608357357961290) (lf 7969741114352389636108) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 115457138689183988937637950)) (node (node (lf 3959644179) (lf 117660831416406) (lf 3959644179) (lf 3959644179)) (node (lf 13490495621) (lf 1080969471739166784) (lf 13490495621) (lf 13490495621)) (node (lf 1990819) (lf 8560181044298291658772) (lf 1990819) (lf 1990819)) (lf 3309861)) (node (node (lf 1400995) (lf 1008885489422041104) (lf 1400995) (lf 1400995)) (node (lf 129206509461643) (lf 12818939916) (lf 129206509461643) (lf 129206509461643)) (node (lf 1941613) (lf 118758665027626) (lf 1941613) (lf 1941613)) (lf 3211609))) (node (node (node (lf 9740205138888510980100) (lf 105564055535640) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8929061901273685835922) (lf 819750795330633774) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441748167) (lf 8707493781512778776584) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147507) (lf 115462009143366) (lf 8121147507) (lf 8121147507))) (node (node (lf 10805715085) (lf 1008908582051905594) (lf 10805715085) (lf 10805715085)) (node (lf 7010609527555859234970) (lf 98964368982068) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057749) (lf 107761535320076) (lf 68725987057749) (lf 68725987057749)) (lf 8658067521)) (node (node (lf 10805747853) (lf 131954482577520) (lf 10805747853) (lf 10805747853)) (node (lf 127008023109831) (lf 1008916276016054344) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676933) (lf 9002983966861419020308) (lf 15906676933) (lf 15906676933)) (lf 3178809)) (node (node (lf 1368201) (lf 927840484519739416) (lf 1368201) (lf 1368201)) (node (lf 1062970471896088716) (lf 990896931314827284) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7449927759) (lf 8707746006181656166450) (lf 7449927759) (lf 7449927759)) (lf 3539297)))) (node (node (node (node (lf 1597575) (lf 3539313) (lf 1597575) (lf 1597575)) (node (lf 7315218445) (lf 102262634922008) (lf 7315218445) (lf 7315218445)) (node (lf 102157552558725185994768402) (lf 12617244732) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175177961) (lf 7969885255928744820796) (lf 16175177961) (lf 16175177961))) (node (node (lf 13624270987) (lf 107214061338670) (lf 13624270987) (lf 13624270987)) (node (lf 103366241173652) (lf 8264961099116549947444) (lf 103366241173652) (lf 103366241173652)) (node (lf 53332287348761) (lf 8707709954294892953608) (lf 53332287348761) (lf 53332287348761)) (node (lf 8121032793) (lf 127557442535506) (lf 8121032793) (lf 8121032793))) (node (node (lf 10182836929063844724740) (lf 105564055994432) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 516155) (lf 8043645209526441345082) (lf 516155) (lf 516155)) (node (lf 12987084341976450695200) (lf 8707908114877520871436) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3211529)) (node (node (lf 221199) (lf 6862999522521609830416) (lf 221199) (lf 221199)) (node (lf 128106595147973) (lf 8322482260) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500755017) (lf 9002893904764476096550) (lf 66527500755017) (lf 66527500755017)) (lf 3162439))) (node (node (node (lf 565253) (lf 3441021) (lf 565253) (lf 565253)) (node (lf 16040452239) (lf 1080977167783411736) (lf 16040452239) (lf 16040452239)) (node (lf 51132995625029) (lf 13556768842) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880243) (lf 9003002003250161090620) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171471) (lf 107214463991860) (lf 1171471) (lf 1171471)) (node (lf 1107989974220062870) (lf 864790092555223092) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709622509769) (lf 127552476479496) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727329235005) (lf 9002984000946279481426) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12282159239) (lf 113262784905294) (lf 12282159239) (lf 12282159239)) (node (lf 680003) (lf 900825486644019264) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 7748479269057321205780) (lf 1925349) (lf 1925349)) (lf 3326229)) (node (node (lf 2214797329) (lf 900799098364952592) (lf 2214797329) (lf 2214797329)) (node (lf 50033081278475) (lf 12818907144) (lf 50033081278475) (lf 50033081278475)) (node (lf 7315742763) (lf 7231970447087142141994) (lf 7315742763) (lf 7315742763)) (lf 3195219))) (node (node (node (lf 13355786375) (lf 107212048072720) (lf 13355786375) (lf 13355786375)) (node (lf 102816619602099) (lf 131949449314328) (lf 102816619602099) (lf 102816619602099)) (node (lf 102762974726248130400632900) (lf 16376127604) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 112434676557187077582389300) (lf 8560235113882099269700) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9346855575561) (lf 1008913531129298998) (lf 9346855575561) (lf 9346855575561)) (node (lf 1531963) (lf 98964100251700) (lf 1531963) (lf 1531963)) (node (lf 138003542139091) (lf 7305676342096147333132) (lf 138003542139091) (lf 138003542139091)) (lf 2105535)) (node (node (lf 1269907) (lf 119857707155546) (lf 1269907) (lf 1269907)) (node (lf 56630687948871) (lf 963880277192114248) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047258181) (lf 120956211920916) (lf 7047258181) (lf 7047258181)) (lf 3309863)) (node (node (lf 1324087980348203014) (lf 810743593928343576) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 13624713357) (lf 990896930777956364) (lf 13624713357) (lf 13624713357)) (node (lf 7584194661) (lf 134151828045866) (lf 7584194661) (lf 7584194661)) (lf 3490139))) (node (node (node (lf 9731907719) (lf 117660831105048) (lf 9731907719) (lf 9731907719)) (node (lf 7852171315) (lf 7379562416274619760686) (lf 7852171315) (lf 7852171315)) (node (lf 119311441649815) (lf 7453151213295266594824) (lf 119311441649815) (lf 119311441649815)) (node (lf 113038991888536552793096246) (lf 129755660517446) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 3422724115) (lf 102265521111098) (lf 3422724115) (lf 3422724115)) (node (lf 9224227823600260169882) (lf 7379562420672666271798) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1567320846287716436) (lf 9002893890470824935436) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 8657969249)) (node (node (lf 14832607393) (lf 810727101253746704) (lf 14832607393) (lf 14832607393)) (node (lf 7896134315035445444742) (lf 981897974504915022) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449944167) (lf 9003074038853966594068) (lf 7449944167) (lf 7449944167)) (lf 3391803)) (node (node (lf 1400875) (lf 1080962874132037656) (lf 1400875) (lf 1400875)) (node (lf 43435743043599) (lf 11140587558) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194319) (lf 120958225186866) (lf 16175194319) (lf 16175194319)) (lf 3260771))))))
set_option maxRecDepth 524288 in
private def p31385 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20d43de46d790961b5a3ffc8490dad1ff642286d68cff20b433f453b8ffe14ea3fdc7fd0a751fe63fd853a8e9b1fe429d474b900614ea3a4c8010a75069e3a581a68e8b1d240d347378e9a069a38cc745034d041e39b8106801b1c6400647178e2e0032388c71100191c36386800c85c70c7c17142e5863e0b92173c31f05cd136628584d888df143423744738a1a11ca238c50d08e111d628684748807143c20144078a1e101a1e1c33d07850f1e19e83c687830cf41e04423867e108a28ec5090a39146e284851a9f3f075c7d24f8783923e7a1acc34106b114be288852e9f0b075c7c34f57868e3e127a7c1c71ead3cce3228f4e9e370ce478d4f2b863e3cca787c33b1e55144e2b98f0e848b0cac12244158a2e1052106c1d7041908460eb8210841f075c10744e58a2613921ecc34507b1103e28b840e881b145c20644138a2e104a15dc32905750afe19482be85830ca4160442d868e10b217fc32705fd0be619382f885ef0c9c17b41f583aa07d2109c1d704253b8e04e8ee284df0764137427383b209ca21ac347086910be1a3842e87070d0c1c1448f8a2a123a246c5150919122e28a848a85730ca415c42bd86520af213bc1d904ed09c60ec827084eb076413a421583ae08521c2c34307090e061a1838086fb0d0c1be437f86860dfa219c3470865121e28a8486891314542444335864a0cd2295c5110a553e8e2ff8ee689db144c27644e98a2613a2273c51309cd13ae28984ea8a53144429445278a22149a296c5110a593dde1a18fa29e3b075c7bb4f158a2a3c520c9c1d90325367e1948f1c9a5b15c433547418fde20c43a047478e8e069a695cd2b1a5a36dc2298d9e9f1b13d456f47d38fea1f4a694cd291f193e9611b809d0421209e39e88269f4701a42cc83849f430354068802a86a30ce41a84f9f8a121c0c28e4d999b3210ec22a84511a8d36666cc8449088a35226cccd6708ba396a218c347086134ae6cc8d9b08ba34aa6ccc45508a23492694cf9f1a5211746cc4f9f889211146924f9d8892397272fc45d0892397a0cbc6fb0a1a3e6c20c87db0fba211c41e87eb0f9a3d8c0cb84729f1307247c44f9b82ba1aa420c84d88a4314242904359808a0d627ccc4b10952125c5284f978bfa17ec2ac482f906220ba7cac235041d3e4e6a88e6b087a398a7c8cd791cda111c76044318c8a10c27c7c5150d0a0dc42464f8d9a5a36cc2238d9e886304642184f8b94560c0c50f4f898a121c0c28e8f371dc93e1e1a285d30ab10bee19382fa9f0b043c2194f838a2a14442624f818b2e164c3774f7f868e043c2184f7d868e10c2780c0791017202c391c7e90e451d9e78087669ef7030c11942fd864e0bf27bcc163031d3dde2e980a504253dd637886550d8d3dce2af85a69ee3181c30185588a5f1c142974b6b89722daa7b7c4a5093e128c5ba4aa38732157c1a849f1961227c47b78a9b05aa2a8a7b7c2c9059a2afa4f8cb09140227c416589f29edb00e47b5c56506a51e6e3f4879a8e7b1fa439e4f698aea19aa39fc7850e7d3d9e2a385490d693d9629f85410d691b9637186e506d610327b1c4a90a393d86192870903a60cd27afc7090a593d762f98323018608c27adc83b107a2052197c6f5063a0724187832e9eb317cc2f086109eaf142437f851e9eab1c247aa476f906a1dba7aac51103a614ba7a9c0cf01f53d467a88e570ad23ada7a8c5630aca39627a7c11908693d3638f87949e9700cc1a74f498686018c06c838484db00ac775826d05793d1e2148b7e9e8b1454776802b02be06f27a1c7871e83211c3b34f3f835e06ec07d4f3d8dfe14242f884070c263cee78087b49e73173430544118a2e03642084f378f1a1fce3fa87f29e6b011c085802a9e671aa40ae82e49e630c9c35885fb0ddd3cbe28983270d661bba0c9c645023209ca0c8c1910352064a796c56103b53cae2c3805706cd3ca603b8f278ea21c7e41b871e9e4b1c3c3c94f238d76116c3324f2182da05dc0de480f9056203a78fc2930d7a199278ec68902860af23d5c7ab106a1e4a78dc569007a11741a94f1988923c5e08081249e2b1a240a1848a8e771d54408873a9e2714442974f119d2a0ffc73f4f0f86820e9c1ac4f0d8ab2182c31b86ee9e17000c7834efb813208d4108410b821604240de475b8b0a3bfc2d38efb0eb5104630484109e13145c30484149dbf076414d8ede9e0f18bc12d47618a2e104238dc71b0ec13c163af87a78fd21e9a781c6d70c262114780c84710251e7e41a87aa8e1f1c3c3cf4eff80023bf62c281e29df720d440247c38f421eb238ac7150f85201e2d387138e26201a32ec5a70a6e19723b9c7150ee51e8638987a09df30d041ac475d8eba20dc3b84ef78de6184a77ac8370eb93bce41a875a9de316142d34eef8fe21cc640d87309ddb04f40a0802a9dd704fc09d802a9dd3030c0744ee78a260f2c20841a38346067c35382e70d921df442388389dcb0c74197467380fe020c015466d8ce615043364b099dca2c2416982c7140d2c267728b09058a28aa772c2d105860b3c5094ee383aa09041064ee1895612a42498a529dbf043431d82729dbb06ac0d8818e9db706b40d9818e9be30a246f84ed9851209ec6f74df1851a09ec6f84ed78dbe1b640b182fa9dab018403281bc869b0ce4229834c98db00c401d803718d9) (ReplayFast.packedGroup 6 0x70c82b505f821a09ba82ec1430919416e4018768a0b313dc7e150578956415628e8f6b0d8d068e10081a29ef71bd47bd5053868e0d14273504b84023d7482582e6a0a30f4c0b484eaa06f17c439687330f6a207481b504d87964132827c06d01d1413636c86dd09d606cc3b04b2f8d4e1a94597504b8efe1da27e1c5e11f8541260d984eaa0131c4c3fc4fe38b4e3f7e38987949f9f073c80b4fbd80863c7c0154f8d818e07fc8154af78ba61d82577c595070529c61b7840e903f207c05d8a70957f0434556c043025929c657b8f8d15de29c45568abe9f1b29c455f81c91f9d2bce0b28503031d2b5629f854f0cdd29c6127881e935f1f3c3f7484b83fe0bf240fc9af103e2bdc4258abf038a1bdc1878f8d01523fc47f78a71018a2b542088fbd15de073c7ef852d0e0a2bcc2f083e51c553f7e57b884b157e26bc0e2830f0dee3e340548fef018a2b547f88a7108223ef42838aee9f7b3ef42798fe29f1b2bdc4258abf135e07147e78aad15dd212e0e68af710962bbc3848fde90973e344d7884b2011411e0d483349f1b09445794ae98fba1fb2556c1cf103e141c0c78f7902ca2ab457483051f1a389a822c0c501cd410e8018350a08317c40628adea07f1fcc28f503d82be0584339503b8ece184281cc15f02c200aa81bc407071e184a81ac165031d409e31c8f7e8e8b1cc43a247bb9026184239ac5f301861eec3da87350eda204c813484b8dfe071c819884b1e9d40ce2f980c30fd61fc47a087311022409e7ae902701cd40c634086eea05f17e4202502d8c7e1bba815c5f9046140a60e68f78a04f087c3084fcf861e3f3a812c5a720471c4c3a850218c5e1d3280fc78d0fe6148280ec6b105f9406e06185f315bd406606180e6a02f1c1429650158b96083a500c5791df1207e40f82531401403e37b900a9403207c500900d8e0a3f82805cee50d92200c3c44a01935e2bbc5008af69f6b08041734a0194022afc0e383011f9d2806128881fa01e141c0e78af71f6a26bc40c8abf049229c45798301106e207c3c78fc5038228027dacaf715e60c047da81c520162afa7dacaf315ee1bcc8078507060217848068abf06363f140b187890f16200c40886111f6a1b445748f8d0d9140368068af2a02701cc0744fd382ca3f4a808c1c91f79403e57b8aef15e60c04807824f157e072480884ef09e62ba40b28fc51f663ed2808cabf03920c047de4fb19f621842807caf715e62bbc18089af038e40347e78abea01b0c04805c315155a3ebc804c24714e1401e1dd8404a00b076c801c7590f3903ae03984b501d6400677785209fff030c10080e71eba3ff67a0872c9ff73bac15f4ff9818e101a7fbc5e115bd3fd635984ec9f7717c47dd4ff3818a101c1c986129fe3030c7f7cee51f82039a7f6c0a9044a08641fa8f1d1bb93fae1128ce09fd3057435482e69fcf338c1128de29fcb09a415c4fe387962ba27bdcf7b0a3d3f860e78fdf8a0e14b27eec16509d53f6e2f884049fb316641c14fd7836603ea7eac6a509b53f4e1e584ea9fa307442964fcf90963ef27dacaf70de60c6c2f086b30c2213ac2f88fb49f9b0f3c0534fcb879610427e1c6f31f863d3a7d7c6a7106e17cc10088131e821df47d7823083471a9c36481a310723d041184fc982d61acc2754fc786d6103a30ac6e90919183e30a86cb0c1d3f0e3f687f1100620447e14fc58e023b927e1c6c90da218427e0c7330f193efe3818ee49f7b1c0c7728f370a3d3eee06284049f731cc40744fb78dfe17c47d886129f6b0f2c56a4fb38f1e207a7d8cfab0a413ebe0cf82e69f5b147c7d5c7f310392a8e55180e89f531ed43964fa78bf208ca7d2caa30c253e6e38a87989f2b1a9426c4f5b9eb61b227c9c51d1ef71b247b5c8030fd93d8e7a78f5f9dde03a27acc0bb03153d2e3fe87ea9e47027405287609e3f016402d81bc9df71c5c3a44ee9834e1ffa56fc0e70c222a8e39a881e909713dc56f48498bfe1892423c0c501d1211608c864504e909b6194826c8cbb157432e41978cf6065a41ecd991f2520ee37d8f62906f1bcc7ac48358ac63c8a418c56b1e3d20b62858f9a905700cc551482583aa3e5240dc3231ef520662888f5e8feb0ce47b547e986723d2a3efc1d71df508c6191823087930cf41e44791838a3ba228fc5090a3d0d8619d836086cf0cec1b34233864608ca116c32304590f1619e83c4845f0c8c117434f86720d3a1a6c03d06990d2e19c834a86a70ce41a94421867e10821b1c33b06c50d9619d836486d30cec1b4441d867e1072212c33f0849107e19f841e89b7142c26d44058a1e101226bc50b09ad1cde3c887368f1f1e443c747838f221e0a3b6c7910ed91cd63c88734834f1fd40d347b98fea1ee23c2c7f50fbd1cce3fa8732801b1e1400647598f0a1d62395c7850e551c963c287248eeb1e143ba47178fd21c5a3f3c7e90fcd1f663f487d88e531fa439447c58fd21f12408c81b10311ede40d87b68ecb206c3b241079062041a3e4c8310f911f3e41887ce900720f441d47dd907a1f723bfc83d0efd1ff642387fc8e33211c38c47db908e1f6a3e5c8470f951ed642387b48efb211c3be467f902219fa400c81110491f9640887e48ef720443bd47e390561f8a3d7c82b0f5d1c9e41587268faf20dc3eb4779906e1de23a6c8350e991c3641a870c8f7b)) (q (ReplayFast.packedGroup 6 0x2ec260dc051029601d2603c32b064a187c12a483198120c9c194914720be153c14b883117a2306c8918217180d20c6194832720be09e401f883118d744244144831807e0ca4193905f04f23b7c87c883117b62f94632c44503b61d5c3cd835290630ca4193905f052e09e48a3854f0c4e3b7c87c883118ca448c6358665224e301435f8183181d449e10b81fb1845449616582d513c131ae0fd8c6aa2470c9c195912c98cb319422284570306318a632cc65087e060c6344831807e0ca4193905f052e09e48a385410c4e152476f90f903b61d5c3cd8831069d317e5de81dd03f920c68918387177a07740fe85b90c3e317c60e883118b5448e621844518bd44460288078981343e41938329185600fc6048edf228e417c31382791e5a1d544008c4318be111488e4c0997e230ac6049110a23b1a643315111807e3cb487c8c430eae1cf4080844702493026193832904f20a54138863b18bd3006193832b0b9644b25e3c4cf078d2ef66008bbd007e00c45e3912a977b30048a88c09177a44742b08c5b182a302c898821904f22f5c79683eb03ee1d5c6158bbf0f360e641a74c099802086c8a88c0a977b30048a88bbd17ae08646054bbd977a30048a883eb18b6086c6054bc7980230248b283eb07be44a45e34c099802454410c912698071a7c2d34bbd980207dc8b18c2b180244742b09111177a0d3c5df879d0eb230048a89163223a158488891251e5a3024601821b2245459660081f71761458e60081f700622efa88ed11d18a9437637686df21b945862c185a4a2bf18e47be515d82a242c28adc1db20060d3a8accaff059a2cfa8abc101064e0ca487c82770c7631928aac28d03b5454e01983511e9a01da5dec38b07322ef28a8c32706520cac886c20f221a08328a7c723227530d62b0856d1869453615291470541452e603821718354526082870ca28f0c9c1949145821a09da8a1d0bf0ece206a8a0c639227f15d4334513d89ba10b2899c03f2266076a89dc05300f144e6194832513e144de34c881ea26b00ec0a590ae980709e413d8c029823003c00d812c980744c4193832521de300c10b831b1821408e81185a2a2671d4438990dea087410c0ed5131864e0ca4195827104de1524897c01b03e943b61938329187643b4609512d81320852895c1f717752f1e0fb8bc6a2531b9c19386ed06520cac89485470baa07d400c820ca2530c9c195821b041e449e0fb8bb4a24b00c42c1839300a60cac192879d0f2a1c9438980770b4a03743068254a2473cb410c828305022f8c5fd8181184944862e980a50429431e8638834a01340242d3511fa04616922dfc5bf0e9944760fc8c00a04b15841459024a2371584812d0251e5944662b5828503b5445e0fc83b6a22b143c06381a6a22726041658984a2230ca4195910f8b3201a40fa50e780760a2c0a590e6a21b151c00c81f4a2170e841ac51098eb2076a883c15100f10d862c18360a20b11dc881c05f0705440604985c3078d43fe34b84550cc543f63aa88010cbd29d653a82cd13c943ee31c8668a1f30c9c19490f78232191413b45138096144a87ac2cd145943ce5ab82cd160d1db63b686d6a1e30c9c19590e8a1df0c9c1959014904f048c4138662a1db18ec13850eb8c7219c2874c0990419439e091873b1e5943961c9858306cf014c1b350e38af20d62870c03b02461cec0ed50df8716160c7b950dd8c4a436e195832504a9436623b8f7ea1af11dc1d190d58b1a0e0a869c633020a1082868c043219f043c09649fb93f613cc50150cd8af2432e1d48358a193198c863c8010ea9430e1d590c2a18b18bc33150c38ae60d62860c6391ead42fe2f98610a143129485050bd863e1a9c3fe50bb8e023fbe0e28fee9a5f00fc01d8d2e885710ac247502d8c8640b285cc7051fa142de33d84a10d41413e2ce904f076940be063902e880b071c06284050a4142d605d81cb031d42ce1ca8f72a16300c42b5828d215f01e4856cf2703b542ae0b586b309d1415637a9054a1530324065802a9033074c40c50a78dea13cc28f50a583a23c4a822c1c72089428e0e38520a14304cc33d8472a13715b41a850919dd600ac13082bc9edf17c43084f358132075c79a4b8d8d3e1a6c7694b6b894a12c45c64a5196d6296c51b84a114a12dae7b78b6b1745129e8488a4d094e28ea24dd09b096a126a84fc143091d42763528f7aa137426c5b684b71465426e24e849f1475126e259849b14a5426608b81130379425e0c78f79212b05841095093896a12ac5b35091896612a4518508f864e058c0de508d8a0614b2845c16305f9422600d801d003e00640e580bb0ce6032c07d508782ca0f44275508589ee12ac7c446c98dfe178435284f30d91420e0f38244a1030b2452d4af78422180457b507f8c1203642094fcd82c2034c7e6507d816a0f3c1f8507b8b7207f283cc179021541de025812ca0eb0b9c772877f0f1141ce04c8fbe9fc73f8c1a74fbf8b9608423b2c1c91f7d1d8e3be82e68453080418182290ec61d947a0878b04621b2c77250718c7619ba837c1b31f3e0bf2825c6a920951eee3fe87baa0db3bbc07350418dfe071c82047458e8a039a835c05103c941a62e88212a0cf1a9436450658dc21a0c3448f7f09d1418e0218088a0c304ec15c47b781862a8c41b4405880a1edc3f8505789ee) (ReplayFast.packedGroup 6 0x472e2ba85e89803110c60051c980720d4a88ac3232229424e25b9092a033071480c483b8a1220ea8e3c56d238d46ae09f91aa97a300fc5e8442b8d0210aa846c1cf2119421e282908695e7073c5794fd38a0a3f4a7b6c3391ed920ae19c882aa38f00fc1a751c58b0616146d051c3863647060b182fea37f15a41cb8350a37b0f3c069840ea377010c2bc83a11df109662af8258a0bb1a2482e51b98b12162c3774c6584f631928dbc5031f9d46d60b284e88a53073c29444278d56109a8d9c06706fd109e0b284270a0a13a22e6c5cd07b146c62c88380a35f1bb43748515028212348d6c063037946ae0f682bea353072c06581bc994332848d491a1072639528d4d19f194532868d4919f194146a68d08e46a34f3a041c58eb4a34b2fb463a51a381fe2fc25fbcbf705060a547024bf797ee35928d0c399071a39f28cfccbf071632b243fd02d04e9145e28b80cf037921f643e887f0ab1467627f87e30f81466e0e481c114b52e8e7708a5b1dc212645d14ff38be203143c6878b0e661ee44088ff301d146663008558a09b14041e5904d0a5a06a40d684eb0dc61d828cbc5e10de618428cac0c50be2101a0e9c1d30e1214aa8c9c63b0cd1464604c8212a103073419a4f8385964202600c101180131367c18c4ca31f04048704bf180762fc28c6c2e90419462e2ba9130a3130a2c0ed51878aea3da42a785e8a30b026411a820c986b133c61a8bc6a307158414590e7001244d28c0d11f03b5402e01d900aa2ff0e1c77c517d8892198a407c01b04e51e5e3cb85e3901e178a821c03f072a410a38ecef30e3945ee0869179808e04b28bbc03f208545d604c8210a2e7172c3ef51718e4a1ea2857c03100a242ba8b7c0491df116fe2ad85bea2db11345cf50b3872a42cc8b5cfdf069d45a63168662a2cf15d48385165851a207a8b1c5cb0425455e06281c7200203a2390c0e10e4202ba403c8071045452e2678b94a28f043413a51318b9617a2896cfab0c2144ae31d810d053609d2390c72100ed0d9602b858706c92dae25b8b6a80ab015438651298b7a133c1e051278a9209ca091c1230f3911b605285d307b111ae236846b07fe0ff4774512385d20c6a87fc10d025943e615e82bf04c640ae0f785588faf031c815472789761f5c3ca47218e4e1c82876cfab0c25427e087842e9e670d1c799500b852a076a802c05f06fd3f66359816b05f93f5e37b86a520153e8e0348fd898e73f7c2d24c6983523f5a633c55d21fd318e02b81e2978f02345e34c398432325261ac539084530ce2c683809863153c1094c2f85d23c725facbf50701309e374862498330ba41094c13846a3efa5fac3fb17e9303e76982251a41022e19f810301161c32605c16509d92ff61128d6297f30ba413a4bf7850a34da5fac08d0b7a0f125f6c22519812fa62c1839300a60d925f3c58520d52f965ef8d1297c3160c1c985a697bf089475b47119dea1c425eececb044a3462091c73f02452f6e2108463098d2f56344909e97a70df41c2805f07712f4601b803118e52f3614d907097773bd43a84afb8c7213747ab4a998ada096601f81da840b20c454c820518262f445f6803b050603fc12c8c3115f62eec3a781db0ace30d461c80bb180d2eee5de81bb06560c94779876f04b614dc313863303ca30bc027805100ae2eec61380f5074a11dc12a842d1f460dfa5e5c56b0c5e076c12d8bc98ede1d3a5d8cbb10e9e076c299853104b61d740f04bb19de61dbc5fb4afb9062304c1548bbc84b32f444188c1304b22fb42278187186509665f68bbd06520aa457d4205953220c45de8329007e15b45f08bcd17920a0c07f820517960aa40ed874f1de61dbc12d85370c4e18cc0f28bdb009e014402b8bb117a609645ee845315f7053c5064259864e0cac1d2847707063df42a380210429081657d80ff050615b401f844708b2114c22e8bdb17be2f745f28639177a0aa40ed874f1de61dbc3cf825b04b214e429b81e103ca0814027805100ae2ec45e983a508ee0dfc21683fb099a13741e48bd497c3302c5f08be908b2061c60c4be198162f9c6078be108b2115c21f8bf917fa30545fa4be198162f9c6078be1088e11740c38c6918ce318c60ac57121f5303e5de85850ada00fc154827b03b61d3c779876f03c20794004820104b12f9e8788be708b2061c6074c0ba1e2302c57d8c149e2f15b401f900495f72ef4154832706520cac57d820114ed3076082863308452a6660e88311531319615482da9887053403c4a99853e30545de832706520c9414082a915312a6e12e87750e952a6654c8303153530ee29f8c098a9e19a2600c4cf08452fee38d879c97ef078429b825a97d71c3439c4bc39042197a418c257106215b42b5856717a243b461d8c39053230048a54831985620c46048bc317d643e45fb844718852fde01f8bf7052a076c3ab879b1e352fde01f912305162fc60ed87570e7a04925f5cbf917e22fac603822317f52fc687c832706522fc431d829904e12fc65fa803f17fa0a346324be1830e2fda5e1c83117e22ef406e8c2b007e302487c828b03b61d5c3918c1b17c23c5c22380f517853c5e5de803f01ba0a2c0ed87570e46306c39e8f16a24703f48ab4f17851600fc07a90f91e2e2f0a884c2cd05aa2c0a5f0cbbd007e037414581db0eae1c8c60d8be103f6))) (q (q (ReplayFast.packedGroup 6 0x18bc33252f38c5a1992915d22b191d4bc664e8e290732383a637c21b18dd282e1658a0aa5df08646f44c39987231da976c0511e513f9e10d8fe6a5d7159c794c0311e52076a79cc4091e714ba66e582171c314b9e10b8e389d8b3b147348e7308763982762d2e70872114476252e79d9e111475e52e58c5a197a954c64525514b8e01d8c7ca5c3159c0ed52df8ac244d296ec05300a23682519c49514654b4e37f90eca3db08043f58f410fad2c061668b00968f47b45a392d299e7089467952dba5b2089467752d99a2238ac10e8ddca4db4264217509385960b545084f8384021f5a5b6c5a10c25294e0e880fa946728cc5298b6709322db257ecf8315fa0b5450748e3a4da238a256cd69088a352a03bc56d00ed129e2539093146e29242568a5aa5a74b4c51352a5891a126a936d2a505aa49b296bd21525ab3eac30752d389522892968d093094e289a967c1c31f631bfc7d852cd85aa0b2c4384f3783921c0c2908f370ec94b2e1f680fa97232e4424f8a4ca593161488d52c79f663f12522ca4514914b1605980b91dd543e692b90f8a057495c0a1920b249640aa961c1ab036e03ea960c45120854afe3808610962f0d0c1a083b095fb3e0c58b4a1f943e0b2457e48e391c6221258dca6305922c6a95ec4ef1ef1415632984a909ee415295dc84517a94ae602b81e4a56f06ac2954f8f9f1e156295ac36b091d4ace2818fdc86e70dcc24752a18dfa4a82958c2911ac94abe75586991d4d2c7e3528b1ea55b072429052ab90061b0a946d28d14414aa608c8432a54f4a9c95489bb05a62612954c2cf05a2264a953c81f13420b544bf52799cb23a041c68cc2a227097c93c82fa936b010404449b3936a444c16a82cd136526d64dd8993059226d2849c4a7212612e42588b62a51b0b4c5584a17a51a32ea502ca1705962812952d26d059621ca951c037199d4a863788b5491c7248416488e2a53f00fc01d8d48a53b11dc1d9529b8b220e1294cc36b09894a5e067840ea1e728441658a2896332c6487952958ace44d2949ccbb1cf20e4c75351f5967a2de416a8a3896bf46ac8484ac7959a2b242798ac694a712c42528b5e946728c451984971475125624a84a3097212bc5c84495a3ea293424a8a52a52332ec728838d1cf14a3e65d8e5107323a9a946c14b1ab94a2e82e849aa3ef47dc55e406b8b220df200ec01d0032003c0f68eeb00d54a2651b82d516e9294616a8b5c8937126c528426da35609b2943c2d505a227d2942c2d1161d4a0e2b79254812f025c04a81bca503003c00880daa4ff018c1c0527d8b9e084293dc0a10379291624e8a44a4f306c415e5093a1262e642578b74968f12dc2588b46a3d7075c0ec891323d623a282bc6a70616415a93bc019070149d609782c094cb0b3453252738b9e083a938c3a907dd49be18b826723a949b643c926b859a2342934cbd3075d499e00e8380a4cb15242a7860aa4c70b3c40f51a185f2468417d52618582497e0d882fea4bb0dac243525b8b8a17a292cc163062e097c17d525783aa076415d52558b1216e28ccc60523311d063a081529adb35b421c8d4ea4a7141c7e8525183ce098c15d524f868e0d0c243524d83b20d1c3228558a497098c15e524982ca10ca923c3050d4e491632986c6a4870ba45fb5241813a084291fcea71ca20e2c73c523d8ca619544fc523ba46e2a3c91cc65b103d48de32a865314d51d1e3bf8746a46b059428284eaa4670ba410752318df61482917c0210036036a916c25f1b3d48ae6ed83991b9148a60a182c0827304e42395227862609dc15152259a1e1a64689522398ea343c1cc8cf6a4431e9c631521f8dea13dc28e4b1985aa0b2458c521d8396145a6aacd491aaa0e2c6b94dcf9b9e0e2c6e451a7a34e396290dc4eb09ca059c7be52198cf611d290bc6ff0a41485637f851aa15b3ddc1d94075a15a01d2909c5832235484601f83529ddf3bbc660520f85e606f2906c4330915482e0a182bea413006c0444e879cd20e2c743520799823acc1c98e7ea40b02646474e8d896a428a663ccc71cde0e347464eef9cae0e3473f40e5838e12cc2908eef01c9318e2c38c62a40706ac78952019b92373c1c68c8ea3ff0e4473e51e5822a47928fec2e9054526768fe899d12fe0b1c4c0499d859a0b4c4ce51fd936a207c1628992a3f747e440f8aa1059a27fa8fcd1f905a60b1c50851f996320b1452f51f794520b4c5ab4bf985322fe28fac4a1095a29128f9c18707dd47c60228088a3df016c24751e9a3d2297c5cd84ab175147b65158b5309562d2a8f5c16b05fd46fe8df81f480ef014403b51e9a3d229642548a4aa3d312dc2588b96a3cf019c23f8382a3cb0bac13a44a7a126129a774c67d02623ba28f1c6fb038612dc29047a78ebe1e9c78751d38022474a8f0c35d08e9477e0868272a3bb0e4c1cc8e4aa3b71a6476751d983ce0afa03bc03300ee475e7a687e8a3ab058c17d4beb97d604928e9c019011147460e58188a39f017c1c04c7398e60d3a8e6c0ff1e0d46fe00c8210a343028410850b38abe42ca075c1bf01d509b62aa826ca23b157488e50438abe410a5e5c28517954276279909ca28717cc8a151338abe44ca89ac28b2269415e37a90569f5f0c2c7d74ff1838a3fc20cbc49d032d467e22891be9f3346848cf4ba39f322e8a8c4c03b2311) (ReplayFast.packedGroup 6 0x4f3622b91c8a7971e343dc85f1018a401c062878d0f161ccc40880e71ede02a42eb83f4a063145481853c9a05a09da413c62d0202209a9e3c10b02590bae1758276a78b2c6452f536180864d829e1c3a121c52ba60d882fa89b7147c57484daa5ab13bc40c52bd86223f0a50dca1b149948f605490409437286c18c8a4f0de2073499e8f610e0e29245258247278627a282dd2d51e9d286e52789f9062248f437881cd049e0944123898b149627a482d8a1b062a3d8495e8a48a0b7178435382010d8a416c7ae53c3a7864af62f985e10186071c7d78adf2066147c50d80a925794f0e127898aa4f7083404e927aa78312d429050ed8be61bfc876933aa77f1bfc819933aa77b137c21653bba5522f529dcc1f723dd4ede14b8d9f098d4d76082935c979304145e4935ca76b0fc499683f8a7674aa486082a09a2f10e42288d169c933aac2228e9a905b20b472453b18a8e14fc2dc532583ae4c92979c2610571372e81c818899bb33746e5821919f91c4638881e29d7b03d44da4e6182162ab26b6cd6d1aea39a42238ebc9adb35b4229843d1cc13a260e081c5131d096e2c282a90b4e2014779876f03ca002412d4c6b8ad631ac9794e838ade187c2f4482d9d12111474144238c5a108a3eec4f510591f363ee87cc8c0f0cac30386eea75f0c647b041698b1a0df20b3c16902cd4dde02093769087210c36253ada7264e1c27553ab9b3e4ea69548f14a74f0dac9cd53a58c6e18e48da53a382d61acc17d484390861e3c77253a18a8a155c334539f8ae219a29c3c3450aea4e1a9ced34d0c7218d40dc848a82cf059c015539b8912121c0db86e908254e661b6860508254e5e04392c2a72b103420786e9036e123a824c40d081e1b8c8244ff582d63fd292ac61b24a94e4e35586af0ab14e462ff8760a71f033c209538d80963be27cdc5691f354e2e2c586810ab14e263f284faa70f17242ac538580724dac3d5834ea20b186437745c3874a44121e4c50f0a16024c2e183c8a707143c285850d0a122e841b58b82a6c74db49b19378a703102c93f4b6f8a161424282850716dd4dfe1d29062a6fb0a5490a537b897e3d529b5c50f0a164daa9bcc50b0a1213e27cdc44506a23e6c285850d0c5a107228bc0f30a2d4dde04d802aa6eb0264015537380363df227cc6bb09f14dc62868509029a10f425d93670f7a1f529b7c09501361d829b6c50f0a1616f41e043618a1e14341b0536b811a0f0a9b4cf9b26cf142c2868101083d4d961e193638f3e1f828bfc04b22fd4d86087802a9f1f0d041aa8f8e90931c14424535f80a60d8a9aec63304b54d6e34f839b0b554d662de83c6935f485c4d784749e4717fc7918fbea31f031c8c75357a4e644843b0535580d24d5276aced503e94d562cc8380a6a71a14246506985e241a29a8d351129a25ec32c88caa6a348e44a58655117d48e632992388c7b190431e86eea69f1a043778641091d4d3631b86350ddd4d2e35284f50d854d260e29347861e3b929a2c12902563e829a1c1c506063b927d3c0c71f4d4d062b785b8a67f172c8c852198266129490c532384aa03643049322a67b0c64840533b8dfe428a99cc36b20fd4cde37c90a30fde1fc441788110d421b4c309407d8906019c1c1407b80fa000403d5335862e422a999c049266315cc77c532f825602f40c8532d8b920f62995c5950ddd4ca61fa83f1264f15dc77c532583aa0912991c41126433c74122531f838a3bea98ec06306fd41468288f56a637141c806881904a94c660e28ee49fe707143808ff31dc91d9e2f986110ece08ca5b6c6f916d9463e2fc902f231e08ca3b6c50f064617e43b68232a5434a846b053178076076c39d811ea0f707542a6854520f530262ba8c090bd14c561a283410aa2150c2f483eea62715242dc4d7d9afa39c2988c5070a51499e2a69266a61f4c3c558830f15994c3e186831116814c362f88efa894319ec25091e0a617031485d53098c7609da969c53d0a8e17a283ac37d0706018c3b04fc5a3224b4c109477f8b8e17a2173c30304021c042f982e7046206640cf907485cf1da47a0877f0f0e0b9c0ca8fc4a31f1ee43b541278ada111c8c74121824e000c09052d38142063a950cd450716354a60dc02f1835065e2788196a5071bec950526f8c2e4a0a925c6832495494634192509ff317e47fc519f8066467a90ac0311e59482e356926ea3df1a24905442b827a10aa843c6af210d11ae287846a8e4300b43904ba380be47ba5c8d2d3242d2dae37d851c8e83070c3a04a45974629145c88b98948b2dac5224feb9fd6485410c8d1099bb089410d8cdc99b7088c66d52efa5de347a66dc2250436336a983d3071c8e0e3c72a5307872a0e2473e51b180be46c2982cd0b0432375a981c5890c154c061b5905ca5ff20f46cc8453087235ba97ecf1d07e14bee2bb8358a2b708646e04ec38ada00fc8ad4d7d9d86111c6be52f7824a002c0574fe79fce4bda90acfeb1bb944b637f912d24293eb637f8fad0c213fae10d8feaa5f315841c980531e5131be1128c6ea5ef378c10c8d1a9df73bec7e24fb388ae0d4a77dcfb3257d35a621e844f1d81331622a844d087635a2654ccf10432370a652c0571df532162b08ed2990715842b3856d1cdd31f66528c7d190611146424ca5994a11742238cc4994b32a42248ca4a5eb)) (q (ReplayFast.packedGroup 6 0x1bd41878f871ed6419a9dfc343068e2f5412888e2a62b35142228d648943111468944038fd61ed43f787cf09420d740d08402920b0d0c1a3867b12094bfe18a8ae8a57309444bb832d00e222e424b8f61049e25bc43692ab838e4efa43dc345068e1ff485e86a510f549ae2aa85430aa2152c1a183470cf619f443e8bd510e5407e0e486f5203e0cba7fec343068e19ec33e8ffca49f1434285894ea17342e498a49058cfa2412451c343068e223c5ea88a296d74aac3f64941818a3fba24bcb6b092e2502901c3af03f60ec24a0c5510a96150c2aa887d12aa12c44a04e33863a0c8c03888aa90f7256c7fa88f8893317c42f989351c7a22aa24bc499092e129443d48859c6610e470d4499910a12644a54b6ba40612441a183470912493c44281ab0db62dac789896a96d712ac5b55203a40612dc254887aa407480c44084b11289480e248924f0db60d0c1a39203091124e62f98938a3af1a9437b86c69d774fc467d4d77855235dc9ae4e1f80e2227a6bbc7711dea2442574c16305ed247648e933a9277387c1c58e36905b040498b408f86820d0c1a3882d07163aec2228ecc80ab023c02a44258a1a142c212490d825a2432492ce9b088e3572490c25f05760ae43708ae8923315943f448b58be617c449d8e3d116924568eb80789223161c95c490d86820d1c6cc8e6b121335dc2238ebe920b239c5ea895691d70c84191888e91a30944420489786860d1494b48419082249243cc49125fd21660e380e690832104784891909de13cc48248419e12246437a8071112e21e442c80c3038e147c3f88731108202a407348798176210642085d706820d141f94841921a3c2448c88410d92245427989090dea14244758071112e0c8c43c87ff0ffa1fcc3c288390a3e146c36181950876136243cc8d11241210678489190dea210443c89209083243427789091e12246437a850911d601c444b8323108220e43f987fd0a3619d42488493249e2442836c1c720da147a0d1c30b03453c262838f0891d70d141a386a711d52426038889706860d142f585f9081a2422829c343068a503a038c24900e1413e0e38fac9ffb237c5ea89529fb73f6c4b586ff12e53f6e37c86fb12d13ba64bb8903127e25944bd888911ce17c437c831f02ba143c06286a9037e3ba2038c24700e12c5e2f88fb091a30d0c1a3867d0cf623445ea8910923b1fc43989044920b1b2448a48798a0a2454486865326951c46113904480e3092c038441b8a061b22038c91d1c7a242442c905300e2241449089190dfe071c2f880c506820d0c1a3887923c61fc439888110c26413c2628bd524d501c60368e3d121224742f880c504560cdc1a083431ffa241458b83b3092212fc2ce887912422434488806f00e21be4099867b0c26205c40e87cf105e1ccc3dc847521421a840738fdb06be106c4718445011a1c440f38d96920b24140398878a0a738f4484891d0be2216406289251ffa03a4399881d232d3ff60df88789f8b14143644e3d8c1238f2475c8eb0d4a3fd448a4e3d86860d1406c84149bcb06c40d5818c9b8b3ae473284451d9135066a08e3d043637126a0c21704463792364c16520a509361268341068a0fc2126c6c902c623cc0d98fc5128a09344868d410176217a6a0c703015235041818fee849b3f144a280a90d92058c4798343068a02ec42f940b049a227c1008ffd125a503e2ff840c9ffb41147fe87d6a8171b240d980bb10be35047e28945038e02a41a08343068a252437f840f125a17c41f785d715bd3f1605d86c90152058c47981b310be20644868d411f9e25344a48305217535061a18345018603146a046c98d922514784d00d26292dae25b894a8d93252c8298943129a13cc43d81c3096e2dac36482d512191b263f688030d9134ee06c8f088d93073469d88f320a6250c4a684f30aa23f1418586c91b8a2524100824d113d34ee69d88bf28162434a0680250aa2091c108540d85fa1b6499e540b929a414c4a184f30d4a07241a08345061e403ca04c5d707dd501e46a8bd5128135064968f09113d34ee4a6831104f200a400b8d3b128a073c096818c9a77155413c85430ce22534829894309e634ec71f4d3f8496084269dc2790052005c1a28347052a04b469d8d41099e34faa02c15f025206328fed1fd0549500e1829054a8030a2471644e38dde138c9ed49f593ea12e425989fc93eb2b2425b89f4a7ff16543449102a7fb3944755845d1ab94fee6b284471d454fe626f86b4a36317fc8d853f78b8a171c3774d399aee0a1469c520f851a0a2471d4ecf8562483a550caa11d9e0b241628abca7eb0a2c2299176a7e718e421943d781a60f5a8edd1db1d953b3e4ff82c314512c1e1628a7895432a8450882cf160d352e6a8844d1a9535fe7678d7508a235fa767c45308ba3b3a9f8cd171a2a111468e537583ae017c1a1804126e94fbe6a684551ce14fb68c9829ea7d700f41a753e98abe16146394a25943628921ebc3d70ec145de2b69176a7cf21146cf5231838e48c29f2c62f04fe096a914c68924514f8e2c28c02a7c3054489d510780a2441a9efc5991b3e07d29eec0a50ba608429edc63d08654f662a485410b714f5e2bc8670a29f453c3ab53d58c72137421952bba576367a9abc20d01a64d5a9e9c18d07d206229e8caaf06062b029e7c0fd0865) (q (ReplayFast.packedGroup 6 0x256a00bc8b50df604dc09c80e509ee125c2a887ed1006005c36786c704461b0a00bc343068e007c5ea8017092e22d4072813909ee15443f7882f026e1bec28c85550a8619a41a086a10b3a1314735808f1d85007e24b88b501ca04e427b85510fe22044012801f119a0b2c03888411126094441b88fc803f125c45a80e5027213dc2a887f110221fcc37d83050a1e0d141a38ff5003e0c8433e82cb00e2210401487ff0d4a09448cb895c80530944457401f868e0d147fa8497116a039409c84f70aa21fb440181370df6236c35286c7003e0c3c038401f8aaa150c3348137116a1bec09c80e5092e13dc2a887ed10064d2c35287eb0f6a1fbc3e487f30fee0c14287801f066e152c1a1834711d607d444785f9018e40bc7fc87ff077e0ef433a867b0cee19e446c848f10e604bc0e1873709aa056422f84611b66159401e8ca4802f125c45a80e5027213dc2a887eb1e820c140128555005209e416880711082005c13982c7111e23347c692fe802f09e428c8343068e2f5407285550a8619a424b8029002e13144864139804a22d4481813911960b444208315257104e609b88b501ca0d1c1a2802512063fd44b285550a8619a41a1813911ce2f54126895682730b2c4208313257104de45a830501ca009424b8345068e194c32c86570c9a4d4448189051fea259427885510fde1f3c20d83bd026e239c09c89570d9222d209bc347068a240c7fa8965092e0cdc1a18bd504be255c20c8e7708e637ec1af813715350c1678480e50aaa150c3348025116a125c1a08345068e0c1472c8ea31d5610fc2238eb1262a0d2c378840111de24d47fa855112621fb40c1880307e6175c9a5440186860d141a3939509890d2e1a18345068e240c49f8ff5272a259420c8956860b3c2407288b5092e194c49f896f1c7a225c82988b910da4aac4bb40e5804a22d41a28347129623cc4a68ff50de2250c28586a50fba039449687831e122512072cf09068a0d040728e4d01ca125c45a894d068e0d1401288f31fea250c4a284f30aa21fac3ed8fd50d4a135c081850b0de2252c3ee87fd0bee17d419b83050ca2192c3a687490f261f141a5840308410c162aa85430cd20c12072c945092e22d44a68347068a00944798ff5128613cc2a8850b0de21fac352894b0fba1ff42fc889f0bee17d42aa85430cd20d0c1fe840110c63a0445a86f1066e1944325874d0f260d2c1a991c900660394124885e90c70d041a18e468fbb0c741918e1e8d930d0c1a389548aa31bec28d441b86820d141a38e4d088a3a42182c3451d2d093620c8ea2832f1b6484040259e12106c0cb86c9004a25144ad84f50fb900960cb86c9083622d4012824d128613cc18288d5058e0b2c45f83191081009636488b5083615542a1866905be00a4012855106820d141a3865309ee21f47c8830500e209dc10a8e0b1bce0b8471f849983020fc20cbc4ef116a106c37886a7063e125c2828305032e252c4a288d50a1212620cbc4ef0a0a065c45a841b0ca61f74431905724d5218e27788890a121bc4353831f092e218c3ff488990fa01c41a18345068e22249ca88af1272226a444c8d110fb1a9c0e494028fbb22d418287cd91be0b344404197860a106c45a84971112065c4a98ffd12b6237c09c87cd0fb9065e20d88b5060a222432985550a8615442a5819720ae21f2444d24f116a106c37886a7063e125c4a5894511aa12663c1892d10c61ffc2fc897b113d0c1645a841b0de21a9c18f849706860d1c5ea924f0932252c4a28783125a218c3ff85f9113e01c41828f8890c71fcc28d4783892e38f444b9053113e217c4a4933b0be63d2a24cc343068e2f5492788b508361bc435385550a8619a418f83450ca61e0c4a98ffd12b61f7420c87851d323a143ff83fd093224d482989688f07106c45a865306860d1c5ea82a70de21a9c0cb894f02ba0c2c82a86c7039220e4038877d1f6a228a0cbd24f083622d418581970cf6194c37886a720aa1b1c0e381c91072218c03890bd112e229c2fc8930883722d41a18347129a106c5ea89571e1225bc0cb8fc512c9106e45a831f129a25ac473878312de106c4b2888905be141c80690b91dd221b2444c50b120a125c1a18345068e38f482988b912ee258437c87ff0fa604e49ca89568f071e0c4b588b5120a253418f8343068a142437d897312ca13c444487eb0ffa17ac605840d127d25ce45a86fb0a121e0c4b58905063e125c364897309de24fc28d87eb0ffa302e2fc88b9060601c23c1c8e712d622d4482831f092e1e0c20d86c912de13bc28486fb12e624fc28d87eb0ffa17e44bd88b892e70d141a38c0b0dc60d0c206478391ce22d44b9896f12ca1e0c37c900d12ed1e0e4bd88b912c20574285896b120a0c7c36b87831f6925ce4b2850b11ce25ac45a8905129a0c7c37d84f111121fac3fe897312f70b2c038497392c222e2444c83b038622224b5c345068e1a8c3548c0b12c925862fc85f3127e414c4bb495597aa239c1668888929722d41a183471295128667b84a11a1104e620c8138929719ec33e9406915f17c42fc88ae916b3c244a589551fb625cc45a87f1102218444aa89730bc225ea4a5cf0912d6252c7e2896109e225547ed84970a3525564aa85050d9225527c3c16328192556784894b12c2125c1a393bf12aa10642628e9a9ed7) (ReplayFast.packedGroup 6 0x4b12453c01721f1229600b902a9147005c81e401d802e0072450c01716bd227e00b9198913b005c854489b802e424244cc0171e69225e00b8f70912b005c7de4893802e3e5a448c0171e89223e00b8f0c911b005c775488b802e3bb2339c0170ce500ae00b802a8ab3005c2ac48898b4242da0e9c50303a5196e32d84f70d8d220610d822519a521f66c2821919b11f2e3e583f290f713141db4305889a0c1243cc1c3278121ce03493de90df14549ce486d8ac24552136c55704d9219e38192ac90c719049de42eb822a0baa430c5692799217e2b0918890bb0724744485b82764bca428c09920d10f5e30083d69083005c11580e51f4120f601a92f684db1a0c13647dd8dee491a3e6c4551ad11f2e1fc850507b11f162a981d71d063faa3cbc0e5040222ea3c2c15d20951e0e10b8ddc8ef3033c3b0441ba59a106c47044038a12039419181d903aa1c0c3b2878d0f0e069c20187fc8e6f0394364c22b04a915562f986ff20763d7217cc0e503ae15543bc87370d921e0c2a2855305f21e142f442f981ca0be439b86c90f06155411581d725b602ec12a8785a01a23dc27b88f08f071cdc2aa86c905f21e0c47487850bc223ec806901111ed1e1617c87370f0623a42aa86c91c4e141c28288f711ea07247eb47838aaa03940eb87798402370239bc1d903ae2ba22aac6c905f207640eb830f15d21552364c2f9124625e416a88868d431a8c35286a723d519ae3c38f410f1a0c8c06181c510360abc0d3441b85920b2c44144038cea49d217cc1d908360944201866b05f22312335c55703b215143358df085f303940ec81d721021b6417c8faf1175100e350840311c91a860ec81d505760ae42a5c6db0a8706ac19a4403910e0b344bc42df839a40d20b5c6ff0be23e9482240e58a9605ac0728249048e215c125886705be215409c854310c20c0480884f310d50b7e201885b0be207241818efb0bc221aa072c0e50a9605ac201824b048e0b7c48345518436370216fc91b0a8a154c0eb85e912463fac2f0923c81cb152c0b586a105be15440e38703080640443b286c90f16204407280bf264a17ac8cb893c81cb18342a2855303ae039485d455186061a8216fc2df065a1cdc1258551018a1c0c2a2855303ae3fbc072c0a901c91a862a5816b0d421de41808543049623ea3bcc16b0a961a8439b80c50e063fbc054824b0e9315142a981d701c91cde201824b126d1a8638181c708061a8480887650d9223b409c892f09e624f2364c4ef27951a8620183010a8623b4110867d844641022a5c54b02d6100c499824b12ce091c124891710ca19f418083030a8623da33ec1c50be24c2c1128efa8cf33abc10d8dd88cef192c28f467189ee217232bc85d0cab12a490f46518dee4d22326c0a91fdd192e27b890a8bef404427b89468beb07640eb91c08a97152c0ec8fe103ae07540b586dd048a06cc0d68027002a4e84283818d054204b22aac923061623a22a8c91b060623ea2a5c1d91fc21b640eb81d502d61b7412281b305fe1c2412585450aa6005428385290bd2152c1fc8ef9074e14822a5c31b274207640c082a28a8707640eb82f705f206cc37193248a430ea40fe44d5836e0912203c1c52619100e06c8609264905ae45b840302d6225420388a9113a42144374407916e101c2a188a4880f22dc20384f51139101e45b816b112a1bdc20185211dca1e24401878d0f0a13547eb91d70bc222b480688a91f12152c4488317080e222a2a5c8b702ba3e5421d889c8a871484201816b112a403482688ad11321784986452182d622540e0886e89ab135405d840303ae456c2018cee89ab100c0eb84d509af456c67744d582d6225445b86f710a24d243c6873304aa135480688a90c32100c05483e5208a22643b080bf1fdd135620184d5043638aa26ac1d71b82100e0b58895061e22da184c5570a8a19c20b5c8b102d62234166886e82d707640ea922911420aec15c86750dd206dc45b88b10612100c0b588910d4e1bc412888ad092e21bc286816b11220c7c41f88390f9e1ff490c85f106b6104c44c44978de61784362430986020764184888b08374e84150430982d6224418488b68807100c44588b7080f195445844038c92076418c82a082d707640eb92fe827305ac09c44018c0609121dfc1c30956148217dc6e10db60c4c82382fa877b0d743da87cb080e1b4c8f0435f862a3f621a5c38d0ad200cc15489110ebe1e6c1a7434788ee3e8a1a2c2fb05ee17448ba419782c6065c17e43438a6a1e5a19bcd99107a21e44844321a5220cdc190838919590d0675186331c090cde651832187220e5c723430588a210ec72e424d889a112c21b8e62827307640eb86b305fd04de265905c81cb17a47f5408f98de30e2038c7790ea100a618b81cb01763de2012c3152101007e0198914802f005c00f8f0912dd007e784801f01ca22d432986f1002e0c1428785550a8619a40128343068a0d1c47c8e331ffa3fd44ad934b1d0220e443d83fd1d2d007e1a28341003e13bca04401f803e3c2407288b50ca61bc400b83050a1e00941a2834711f238cc7fe8ff512b61a94363883910f617e4455807105aa220200fc8b5002e007c3e6830100523d844204029803e0cb4471401f9e120d0c1a38bd501ca22d432980170aaa150c3348025068a23e44a98ff5049a))))) (q (q (q (ReplayFast.packedGroup 6 0x15ac14292f48bef3c5c90845f58abe00f41a94555953215b480192108a8717c437f8fbb1e76184224ec0c50be23fda249c03b223511a62e58e8288070044010812c85f71fc439888588583272427b89d484671d1c7da422d85f6444c15e86d90a8508a6310910482b717942f3855882b305644f484b7151d056625484ab13d9055e086829b02590556147814b104d04e6470813d0911005609c801510d5038e3a792e0802b04e41198015118d009e10080c30ed61e34013401582720be400a81c50632248a00ac13905f2005418b8900802b04e411980e50186056417c8201058205540ad815d02ae258c18c89230e6e005439687311e821e2c013c2310d964d0a00ac2f90632248c0728201109a030c18091b712da1d943c38f41045a005411480e30062014420140158aae009c00a80a907963f4c282846926510b0607282010186075c2498c0d01ca0c8c0ec81d5034e04bc16082b911c9124e072820105f20c043b5878104621b447da42c18262221a09cc13905820394119885305f208ac18c825485830b0480688648583094442b832f0f1a1fcc43481c90cad04e6119815905f20c04072813904a20c6418a88c511761e5c2f087850aaa230482688c282731cdc80682c1027111a624984e685830b0437b81c505f20c04772878d0e66039406181d51fe203a4054806d0f8a07f2160c64b122d04e639b900d0466056417c80e503ae0b0409c850507963f4c18d86a308d223a41008dd888d30be418081d9038a1bdc772900f0f12175c40183f50d8e0c2423444938dca3df2160c0e505f20c0424982c1117a1a8448b8913062e1bd4474815d1f6a40fc3c0449385f20c04249901112b1124e0e286f705f20c047eb82f9060203941128ff088d3192415144038e2e1d5c970423384660944201887705a2220a201c2d3059e247a1aec73301cd0b060df88768467100c160815905f20c0407281d903aa075c11982bb057225c437081b105fe23fc3c28fd312bd08ce20182f908d20b1416788cf04660c5447f423384660d72234c23308d20d760728201051a0d72234c0e504560be412a8333004a21d2201c28d05a608cc072835d0402100c16382d310e1100e0ec81d503ae0aec15c86e124be21d21aec1d903ae09ec6de430983020be2160c86905a6213a157c0c311c508ce13c830882b303940ac835d093a08cc0e386ff0e6908ce0ac8403093a24f47dd919509260d7424e81c702b21bfc28480e5255640cc28f84d109a608cc112849106b603942f9832303b207548a186110f76207433a8467222a04bc15782c1091a235a119c1c701ca030c37f85090be60c8c82287450e5a40dc2348f410ffa08cc15785a8892712740ac8403127a46547dd835d038e039406186ff0be6124c3b5881d1eba08cc85f86130b0a156c88087b10f5a4aac81987e50e260e3c28f84ff0952169a249c0e5127a071c061873301ce03a437f87f30a3e4cec7dd9195011a0e442fa849309fe1f843cf9359220215522fac0c30be617d44098f411eba08cc88087c31e1d17d62f990bf0c264d643e190e4893b21ac201c15906ba0be4180849d080619c480844038806215a24ec35d038e056437f80e50bc2406c054860d0e910d761ae815911fa0be4072896d062a240a1aec0e506ba0562201c2f901ca0c5442a435d8c1a1b220acc15904a217da0acc5f7120a0be4180815910ca215c808867110d505661ae892312da24f407282f906021c0c7f887650f1a1ccc3c8802d0f0e3d043dc90111e6e17e48178ff90fae3e9c046815909a219da0acc39100a60cf417c83010eca1e3c38181c70a12039406183230dae119c78787a90f4600343d7910102b213c4201866b11a50d7607285f506ba142437a871b120e1a8446785f909391c6e17c83010eca40443c6878709ee13cc3dc8f41125603948178ff90fae3e9c88087b30e3624421aec2f90602039448b89330dee4c643c687330f721e447fc81d503b22374914895106ba249c036865b8b6e07f22fac2f906020394191865b122e24cc37b850f0bf23fc498c878d0f0e1e243dc8f41100640bc3eb876911ee17d409c86a312b2087c3fe906709a619aa3b4c20101c9196e07282f906021bd432d8f370eca40447f8878d0f0e13dc27987330f723d043c8802d125619de8178ff90fae3e9c1c891010f661eb439287a12276127c787465b838e0be418080e5120e196c47481391226429c84e87eb0fe23d0439887d7043e411232dc6f5038e19dc8f680e4893b039419181d903aa48a4487891f093a19ec7a592308bef2414072893712ce0be418089750dea17dc48d8315063223ec46286a704021f5c3b488030cb6251a2fbc96712ea0be418085f6920b0394115931a90ab3ebc42a49039f5e23da47ec7091fc123b6282816511d923e62b785e891eb141405a83d307e123ce03391ac91e322540c548ef915e062a476c1cb1eb123ae06b802a91cf071c82a48e3838e3d8a470c48720ba1a0413948dfa1560f8c7fa48dba5764d548f748d9816603ea3d3c1bf00e62a8c5b645ab8096433a2d4c7a7122114c62d585310b5123560178c4291a3164499548cd83f20912465c3111ee9005e00b9360917f005c9d648b9802e4dda45bc017272522d600b938a82cf005c0b348b1802e372a457c017207122b600b93449157005c7fd48a9802e) (ReplayFast.packedGroup 6 0x323a645c21b19153cf62e8820e9b17014c0288d8a925724ac71c4f3595923e24558491396562ddc4898b409e6337d47988327118a3cc417787469e67367c4f84f31841e08342a39276945f28bc5a0830b163928be1878303165528265178a3b14120b2c5104a5184d20c6a517d15905920b5458740f394a228ba076c0f301d93c861d383f09e3f0a2c1468d649e1b053c0a88c7a9e1317243b04ef197f20af2776c18507e13bae02593269dd30fe476ac50108d93b3e17482710a9e4642583c4b715b5278616682d3153d233e46789e105a62c1a4f0c9e113d93b2e010820c9d3312043774bab8ade2302358c8df07dd19ce37d86f1175503b6076810b0ce51ab650882c714bd0bfe17f86ad0d613a2619b8a1a9af330d46bc4e87a5a64d02742c14b024d39de0a58d629cc31a244504e5d8b1a4d4a721c3270dde340e3cb8d029c7b1bac0dc848c9c6f3aa466083971cad175637085d495ff2bfc44a4e338d323962710ce871d95387e37581b9254a312270bc5751181278616389e09beb17446fa45d58baa2fe2706c8711ed1154e2a985450bd1382e04c83170419051600c81449c1314441c24df585e2083a6f3c63d1ef9373e1e787609a3b4f9c78a4d199a321a6468e48ed91da1ad26e5d1270701203e40783809b7b072c0c54db3a25e09ca6cdc6e105da0af26b7c2e91b3d35a62a48f7c9aa312449454139832604e26a3c459095934e6256845d1f2134ce08d802a8ce32aec3388a269a37171c681c6ad0ab1337e81886850ab133664fe82cd153d334e2798f6a998f39ac6fa8e6712ea366a659c45d1a392d464b98b58969f0dc42cd4b0589ea2d3a577cb0515de2d4a4e8c4f109ee2d42160c2c109e213cc4e84ca583862612639c4f71ef51ac6358855898df0cac4628f48989b3adc34c8eb2971b2e348ed4c43909a3df261cd07f08d930d62298455089e39b2605c6991d020e4c6614bf98d0e1a0c2ac4bb1916e2db60b384ea96bf084c58cc54f04ed1d063a088789623200488e4b0b9afe39a24aacd0119ee0e2c68741458042051200bc01712a92bfe17781bc95ef2bfc1638b3e95df0b34513491b80ce246a460c8c10bd12ba604e80da957319cc44e80a695472a8c721869b1c6d2a8e34c869f1c7529e653c82c913d92a6e01c87da94ff29fc70b838f1c1929fe1c483951c4129960e784ca93eb383c714838b1c39279e44591b293ab373c6ed497b998e4774653838b196525e664e8e29072638724bbc76126aa32824bac6990aba4f921a2c099068a08324b9d0f5161525c6649814b1a6525be0ee8bbd10ae0acc460855892db07745de81bd111a21aa4b5c1b3035a063246fc0990ba63c7446f83d892d30a2c87040658f8a05dc032884e92cf05140de496588ba0a548bb49638b061f6a49fc93f1c591f6e2af8c728d9f29fc4f382d5150d1366086802a88e303dc07781bc88df1fbc3f587cf0fb611bc23886cf033a136248fc57921d5233e40f8a6513bd21de4fa881e8837106c48f8877059a233a4b0c0a70055257e45b84e492bb03fc4adc2a91761255e027808892ab43dc1514953963243cc9e2495196860b24588494f857e162c2dc494d8d821afc75b46e78dce13aa4a5c56b201525264458488928b172c919494385aa28ba142ceab050a37f249fc2951a7924f66858939844a3aa249bc85704e524d649a8d030432374249ac21b044a337a499c2231d5124c66d78d8d0d8236aa497c8b709d51ce608080350cee1ce409247fb908a3f2479946578ac616f419e84cf0c5a1fec29d87af0e2a195a496c2231257088468d43d382ce0f4c05349279a720a541418e0892470a2c13d8d36923712145774917a60e48fa48ad239095213dc764491386063cda487c89d01f524360638f3c8f8f3f64954422d84be0c4c1164775a1a61f1c3ba82cd26b9242e7c285cb07e524261ce8346920f15b49084905912e240e4208244920308d49ee48ff84fe0d3247dc06500c206f247bc39922ed23c6029839311e123ce2ae8ef091e3052c017807891d3016c02c87c491cb03e40de48e3a3de10c2143c287239923860b681bc91bb122c09e812c895b12b446e8d6f08ae351a46ec43f08823542256c4ad1af1235e05081bc91a707340b18315031123462ba8f6915aa18d431b82290bd1231e98986688a23144447948c58a222342461c51111e108a62888228918314449fb44e38a22138a45ec51127b522ee2888ece913314449e348958a2249ea447c5112791181e2888606910f144473048838a2249b243fc511269d21d6288887e812f144404b463d8a2218f2438c511269921ae2888ed490d314448d448658a2246e242bc51120592156288907890a71444847484f8a222262426c5112131209e2888894900f144478f47c58a223c823e1c5111f011e5e2888f308f0f1444447410b8a22042a377c5110ddd06f628881bc8ed31bc4922474988222bda3a3c51111e60e0239bc55d100e198a39ac5cb041e4f747e4471b8c762fe228ac5870e99144662685110a2a291212ec63304b91c5e018911a8dcb16c42ac46d7a2e219aa365c03121363d3401891108d93008410946c795722aec2798ac08d430aa448846778f3e1ef461a434d85524d72091c14f007a048c1a646758b1a0e122fbc56d051617da338c2c5160919ae2328f0e8caf4d6400584228c97)) (q (ReplayFast.packedGroup 6 0x15740aa5277949a289416889f895f30b3457c5275a7ba3faa0b4d00d02d12d2e58a82c9169549b651282cb1419138e23c84e2941f3cdc507526b8036036c69c5265855233aa842c30f21093d7e03981c71ebe21e28d9d08b2289210e37b8842992b0bd49324c899912325259acb3520834a1c820881e996732cc66750bfa5122cea72ec9bf05aa261a59ad28d167d28c636e936e8cb72d9c51882d5166905a60fe81690496187c2d7d0bf1fd505a630f861b0cb6397412985b30b5e46cc8f78169099239e47288cbb1d520c840298565226a357411181811c4946ce1298e5d0cb6187c125825113662a7c50484cb197636a475480730446086c7128f371bae281c87482a905d237f20b4d1ef002a46cc1c1936f001e05a484c4c05836e30123edcf0124d61f6c513526b85a60b3c5a94f01903e2aec16a89fc8fb70b4452d4343869e0d0c3ed4e5d83fa16dc2534afd9e02169245ace5d0ab222d457e52678c7a10b264dc28d04f6326a717ce3b1c2611147175145854245141524169870605a403183cd0ec10b7640f84a9096227f2038c2dd00e2076a932c5d10d69498e9aa91b2892b47bc24a525f853a19b292bc91b0829493e2bc90fa8417082c1224d3b8c1234ec06c932098df3ddc6378400a48f2fe415f51b3a3de0df48d98595057d49167df8ca8a47f13349e752298c1248a291ecea91ed7086c6eb4dc39ed6088c10d8dc2a4530364122521f9efe0a8a8a1c047025202d401542098412450a2a5c4870a96122290cc6ef118a1a2a908cbf9057547b67e492a8a21b178453148e391c643da771ca390bc228f215bc333066237d488692731dc61bbc15b8afea3d734e413b51e180964cc2333c357017302e402646618cce14cc3304f3b9ede3cec8ca478b8f1620448dc51dd825a04346fe51db8132475e11c927c9f573eac8dc51cd913e1de28dbc311236e465a8dcc5e10c1d46de3688496a35b17cc7d84115822a0bf28d4cd3904e9449e68582211c49390644f840c9a93343c1c58d00986b352461a4d1f8442347a679ccf31c8142de2a790b6925b449c1c1492b925608944964ee99dd20fca8cccdef050634f2149c2932561460602081f7120545c62b0915b8b0a46028acc4c5075d45461108d0ca2872104200512f9a1e08947594f978926358a7cacf97044a3e52769c56b1da5336e66d92d899f310ec67c4e1188a210ec7084bcb820a00dc5e551279ece231288ac6092535444e1b683cd0ab144462088f76a20b05fc0ba81bc89db059c27650f982fa05cc0de45d58dd2175281ed3bb0989351e13a926510e934e6088903c895b34e4256845b1a8d434e86991c6a1eb499443850f389ba10ba875d005220618143bc4fb585aa498a30ac6151f69332e01f8ccaa01f1b448074961915e2582766cf7d066d242e2a3853f0a9e242a6b9ce671ae611747664ccb806e00ec66543d9a7460f62323c6e90dc6191c44f50d39e4a0d9285fd3dd07e542ee21f8ebea17317cc96750b78a8217a285ad38707e11a0633490fb0d0142a644f8412a13710a4262509997f222aa341c2bb0d0619a2032d15100c942461c893e082ab11240aa405586760152458c2f91161423e129925a93cf499c4f348cd8c12233246cc0c911b1222637c8888914b1a2445246738df219ca7f2c13b1fc9399601f909a82b7056c6bcc2530029352e2a08432917702140408087002a00aa3e1c1dd0f85065e18a819691370ca445d4893a4ae226a249c5850925166e449859a9a93112c6bc4c359a9230d46a54d499cca39ac22d8d489af311446bc50798aaa3942833c2a305d60a92829d2830dea2d62778c2bd24ae2232731cef103aa0ae26a3c4431a8e398a455d2571155412e1698b4aa08f0b441678a4ca0830b3c51d503f96fa28f416a8b4095ef40fc57b4afd8c7a122a340c681090d2bbe16a82cb14292a7e57e8aee8ce319c4507ca9f13fa0b0c5074a9f85920b3c54f503f85864a1281ec11503793e7617c889c92bf18f44af4f918142085269ccf911a723e742564b6b8dea2dac28f503b997a394c1cc8eaca073132c6245037997a052c6af4cdf99be1bba81ac0b1016e00aa818c129025600aa816c1cb017603ea815d0b5017631a280dc29705711f0e5de87c288e305cc238500b8db21b8c312500385f2063c0c88043115d3ff60b384e68dcf06d4373473988861ce27fdc2f520293fe680684c4980b06c4053888c92cf43bc60240a38042028c4b34ff7a5e2085c9154ce388620cda654cca90442085c6714ff18aea3ef2602cbcf043230123b6c0c70ed93e4e37a8f929ea702ec6decc691b79291e5238a4909e6293a704cc691e7e3d4c7044fdb99ee08646e44967900e259a7ebc2191bb13f5645492c29f8b3c8c7df801907093ef643886689f770e5462a4fb590fe4d4c2ac4b4f8ab21a163428b4e9f4b344c10c8dde9b8f088c10d8dc680eb00c403a4f758dbe1bb43124d818436088c6c04c959eea32526e0c21b04463702613c6db184d3e8601f93e899cb086c1128ce4826f04dc2644c898436088c6444f979a220884715492d925a33c27cac22319dd3e3629e85490cd13e2673f8e5707163aca7c0c53f1df1055601781549eeb085c64f4f71851a45da7b5d2e71bc53d8e6ee82171c553d666c282171b253d3614692ea9e97372410d8e569e9347bc2634f458436) (q (ReplayFast.packedGroup 6 0x15bc85b870b1d061dfc92d913118de4e2c2008f912289379612a8c0503f60f8420883e702be4b4c9de9268980b0f9c0af83b90ade2c025a2c29323be37c2580c3ed2759228660292468f8b346c84544d5a65e22848d580b516890d561318bf9057e225c26a415f82be1f147b084bf002a095485b81cf0a0e3f8499794050db21b747be88411602172c8988de51d060d541f880b5267e22ec015885300ce0eca580d335061a4512541c2d5160129e653c8a8286df0dbc979528d9d86394a940c1b1036e4a327c3cbf92725241613389049afb1f1c2e5924c8f8b1f14262815f002a42dc1528247025635f405a90731f0e39848a24d7d8f8a057c85b92d3098a0054940857707ce0e7494490291afa4512940c15f04f246ce1c3914d9d863f667078ba7844233da4f0d33d0db242dc2b781f9226247bc8d947c582be2e9c26289e1002a4cbc05a888b04aa0a941958015115a1f124f0c15f174e06440948edb265e005412a8fd91e4227840fe83a907e13f6638584c504aa0cac0af8ba7032204a4997801526c2379411c84e2974f42dc1f683e1098a057c00a82a50542453412a817b82f604a49a988ad04ee4a441038ba696473b0c707415f82be3d845914b45915e063a591c15f216e2c8c0e785071fc21b6c7ec8047025a04340848b449fb33b747ec8b45857a27c2591c015039e141c7f0939d031a1b6c05e88af235627c20afc27102bd0f668ec81b721050c466f283f0861b079c4814307a3ae1bba0b8c30d060e0c44591415f82be05c402383e5016a05dc262812d021a367c4f8801b064a2d14085824701b505c60b890b702be0fc42e484c508064d8478e93dd26a64ce48ef83d89bcb3c7405293dd21564cb4015836f20fd278611a81e912c105c685b815f030605ec201817123be4d848b18ed7066a27c20b8c4c5065205c46cf43738b9223e20b8c10d098a04b40b8817b0a0a4d4c0a181bd26924a02138c3eb0aee4eb208ac273022a09c20afc015277e27842628191017a37940e69081216e063436d815f02ca22bc219837293c30a4c9df84c50922091c4f04b459f8e0dac0d6840d0dba0cd24f0c81f07da0c944698b45039a42dc8d48d9f278a233c8fd899d255627829e2c9ff12fe27f495589dea78329cc57a89b125562bc29dfc4c504aa4ef69a989f0a75b44c49b046438212123a137c10d23be190c137539d8a0e06429c9cc0505794e2e6cf896f23dd121624281bc8d931b243775377829e0544640536f83ce09529b0d35109ad090e1219240a6a7079c8f74b0785ba2c1c4fc53518442085c670534f9222391a856c1f703f242b29a6c69911e54d2e08080ff1bf5397e36d8e5ea69313141b5903ca68b0a34a005343903e4abe957869b0d3e3ad29a0c5b50aee0ee2995cd1b05f938ce7198e54a64b07d40fe532197f2229a95bc2bb05721b6c95b531b8dd2240a98cc1f923dd4c562d881ef03f94c4e55e82d513fd4c361d9901da21e07f27c8c1b32039257e206840f0dba3e420ddc1bb0dda1d821b6c3931cf505861b686050819029e0b080a68dcf1524373895ea60f1d842078605070547b68f688449d733ae422d84411ab54bfe475889f913e1d82966d1e50315427e01d803719993b2675c8e9d0892357a75ccd651d46110c7584d719ae23b242248eb89c27427c0b292cc93974d5420892ce85830b044e54a7f9d4a3aac2208e9a927729fc49d8e12a5ef05e40b78806a413004c90452f58a461c2a801c1cd20054bce47584129faf3f5c68652e7864e09ba6e7c02b11d6373a132c26511754b6e2aa8e0ea333221c0c44f91835a14b2708c06301b52e9e095888b25350a068cc8291050234da5d2c6d11f59274e0e688b09397274c4e54b95974e2eb427a8ba493b313cc5ca49d393b213d44e94b07960e207a17dc2fb0a35184637c8610910b38444424e998c7a3a6210ac85304293de60c78f791f21444688883b2a5b31a5c32f52cf9f463c5488752cd9efe427c2a4892e96ff11dc2184b45836606b40c449c996fe27245a2840717254a3e94792cd072a0e6c65152cd9caa0e5c65f52c58d7e31aa95dd101046119ce33986f50dfe2eba475c0d311d54ae60308412a5633ad472c839919854ab60e38b16a54b0a4c8a38df0a53705ec0b881bc8c8319049fc4e999eae137c74c8304a52305c409581bd251b029c44550bb9caa3a7c2228eb486730ce419f8e4e9d8327e4738c2d5156938ee7528eab08ae394270ace3b1c2939ae16089aa8c87190c8454ad98ada15ac2b08e70860b18f47bf424d849a0c1249fcae109e62b62126c24d1cd6115c49f4e6b849a42ec73544f189e213dc5754e3b9c76112c2268e1a9c7738ec22b8e129cdb1b6c9464dc59e2a2912182cdc5060a39b421c8ec09c2b38d471f84511c292d560b284e6960b2c145aa490584ca2412946c6e10dd2337a7ddcfbb25513f660c88f79228d3eee7ec88449e0b3c144884e5f8dc21ba43758cde9cb730ac7dd8c48927f110472d47c78f8e43da149c293127d35f681e8d9e9ad735f472f8d6b088a3532364c5d105ea1b244474afd80a2161457e528b8d361a7c6905289a10e109c2ac4ba789ee13c45d35287903e2ad41658a9c8e8f14440de874701a600aa942c0532529235e04e88d6a4fb3b0c6154753843634c22f1c5e30ea52bfe9208afea4f7043443a41558d32) (ReplayFast.packedGroup 6 0xa249f48c2298072ef40ee8c03189207f407a93d1a1b6396e80684ca9807456c601915b24fa0ca41928af69807124472d452b8dbe06bc86683e9189214ac5224baba01a436a552c39b0a6e14cc60146178dda1b743748617175504e609c843082e305c49e882f786160c3c552426f82c609bc17b4243881a090c2075421846a07f28f9d1f307e5507e672893507163372981c2392605121624286eea83b021c1dc541b9c521a6471654198526207aa0bd08b04ed068e2f985e10345498614b82ba840f5024103825f0dd21b8c93054158ab2225c1055413866e2d9aa08c14511ad45f6316917c9cdb245c8e7928e890f39b4243540d821a07640bc890ea81700240379316a813008400882071205501e2bc916ea80721cc7d14e8585163a12635c85f029631aaa00c5710b71048e13e80ff02454ffe1cb9176a2ab15ac018915498d73c9c03d402f805e0a5463553f9830620629fbc04500be0e8404453ab8aee432a996d3ff057511ce2b981a7873e4e32045c7d3034e022c2394c138806304a93bc39322c11cee39d812091cb03c4472504b99be4cb2823c49127562912738d2771ce2411c8254e719ce2207a7e3c8eb1f8d2166073885913714b369668190a7e307a412a53ed84aa4f9e11d81fca7cb4e740de53e1a4122ab292bd26317a943f62b5828d21fa076a75dc1b724ad2aee55d8eba9633440c58c44eb891a122436d86e109d622f29efc1f724514f6e7be824ca79f04ac02653cd9a76095284ac1b302c642529e5d1fd22c53ee60fc816883431fc40d08fb88f4f030c2f987a6877b031442383bd0e59274e4e983b8a793084466d5245a48a24aa9e3c31905490c1e8348306a78b097c1094cd184a606141f883f90b92472a664ccc90436334246ec27911b941e63aa88010cc643143168dfa9c933944724907881c73bcc07148c78ae2231a86ad0d5163108ce18f80c3046509061208064a783061429452b9a21e4ae40fa4d17a7fa41e267cc45122ed046e0d9811a9577345c67c8cfe93fb11fc26441c9839227f40e08abaa3ab084410685d123a93e760e5818f025204ac7ce53bf8d7a31aa9dec5f31df5450e9699131228549d61c084bf07093ce693a83f48b23164479c4ec999863ad41c98e809d733ae476453bb9d5e089468653b1872634020e4c1c3039227ca94ec4c5253a132a9cec47b1885325642b8c950ddd4e4e77981e58b0a07929c5c2251b5d3e760c28f9d25354d2621b844d1d454d1e67182a2a12b42541224cf9a7e233e2996c8c507054cae9dd8d9ea64b01a41d181fca5ff094c9d8824922e94bce2208e9ea44f489c15252ef874e4cca973c1d500d200aa948ce7f19824be475951b38436377a8adc5792719450e17c932aa167153c8a35029967a3cdc5b94fcd96ee3cdc5a04f91811e33741cc8ce496bf028469c82f316bd30c605082f3186246a27bfce5f091d3b4e94790d506413b06107854723cd01ae7d18245245201aa70ac6e10db2385a709c5490a8216e49924b199f4607f2357c2e9163248ca272d0ab1e3a084c35784e499cb33949774ca583b64b847694a279d66086c6ed485d90ba32924dcc85d144e06fc4dc411b836e046c4754de5a7ba336a673c21b19cd289e42e8ca5144d36fe10d8dbe8bfb17f43424139a0ba04e26b5c36b1c813016689829519992b6656c8c04994b071c6524d33a2ee30aa49bd2e7126d30d604a80da980b35ac8ad8d288c0f1a1c303449f95c6127c5784a0b9416288a3e1c7c303e92c0634f90b28d871bc43614ae9915e34ca55cd0f703de4932541d2af268a207a321c12d219e190a538c24115d1274e33a83b092ef4fb4152496f8202110c5f8496d8e46002403c496183f207dc1dc495183223b6c094896084e309c42788af109ea2b924a3ca8312a11276379849c81af035c538493f816a3f32320c5c70c8119ce28c86728def1bdc9a3420b81a2082a466c0d91199090e2e7824289b3076426c4915802a094c4a348bf986a4ff2443c38712ed1d060418ab88caf12d43a044d583aa25b2213c4410cad0cae0ec896e8247114c09143118aea22fa138c93f15b505ee71d907882bf09c40bd815f002a109c15282a1021a0c4485b84d507ca011c8a1816d0102221a188c15f084e0a9400a825506560c448a1817702da020428883b08623109c0bd83f10b920a94150810d02be005499783112766191447a891516010c460bd82a50542043400a831126c124562b786e486df0dbc6e7442782be05ec2138247180a41cc7aa9081017a1b644e9908b241e207c9e090791c2a24541858aa8980b057c0bd842707e217246024c6f960e32a2602c325039a3b6c0c8810b08063a0c580c8bb0771109e0af817b084e4c445808b0713a6011c1494b01a41e207c71d8ec0884f09540af817b26222c045838a4513a60a4c6f8933926a600449da842723bd2c0671d920f20f1135699e81cd20521b6c26a914493c3384c2a08f7e93a72c1c46ec29321fe37c20bdc3e702f609e41f691b2910f073419283b9076215bc4f0851125fe19d20bdc17b180a0204042815f216e3d5419283ed210207342828b0113a61b6c443853f1eae23747cf8a45195105ee0af93111bca095463781fb05420a941f0841106560fb41f3815f002a4b4c85b817b24d131be0af83e71bca0f8412a8411002a0ee41d885b103f2)))) (q (q (ReplayFast.packedGroup 6 0x90e83f93dd0485251e22b8d648e3b1c7411082251c891c76691822319e91bae316844902022f6a193c2251c7106e60dc910924d906e65a58a4c835f1c74488418f831e141c0dc81ae840b217c3aa880105161a6422d86bb0cc106d634c8d64835f129c81c418f864e06e41028bbd03ba06bc0da81fd0dd6251c70f818e928f1bac0d781b503151bae10281b9064e2ef40ee81fd008a4c9c07a90dc8a5f1d54400917c891b4e342a090d8864f0c9c2468f3f0a5d1b7e14a896c8a5f0c9c5eb8225180e316a246d0c304090c9e1028573037245ba192c947141629020dcc205064e06e41d38c490dd60e7c2468324864f14bc1938bbd03ba437407a81fc8a5f0c9c1f582048a57159c8574327864e01b479f90db064e01b42db8c5e864f0c9c5df4325864a2912193c205075214ac192c6df040a06bc78983a70752317a102c52f185608146128039177a16145808c4904f230ac761838709961b7c9298baa8623157c7f14205864a0814193831a840b08142eb8c250152259a102c205015208944b34205840a0c445e7822317c514be2978c54984b3ee45eb411f81fe047a4b3c22112ce3092297cff503f614ba800c63921b114be79f852e9feb02a47dcc31104093de623b915e9c3f387c0c286df1fa2132c2954e1f830a010c04493f725ee3de436f85271c3d3de6021808927a24bda7b9c27f21893d6e34c8be09e7b088c10b8d349b7f36fc9744f0591d6103a75fc39b11a91cfe1a887950e261e6440086630a6e3dca037c73f0e56047c006806f015d0bee37f82fa8f9b44e43e6845b08863afa75dc819099530e678e93dd274630e228ac33b0a2936fe1118dbe8ea71d4c6b14e49a32e17843798f5a94e34f7444a8f3d24e629c43774e3d896a42e2709d0cb0a7a170a6f2c74f0eaa1c3c40083690a6e20d24b6c03b129643844b6875687a7008c1e940ed862203b22fac4590be9331e0119414960b0cfc8a445cf8b9e4c0a57fc08721d523a618888e8909f0c444274aa183f63ee2538c6e91d7526e64dc885d8a3221724e8c06114e12386043902c91b3021c46c455b8b963e7a105c6030415032e12980ca86ab05dc18888e083b307641aa43438ab60d0a482c1d91209138e2718de687a700641e946159c7a185246ec55d25b122c64e88b048e6b3c141b246e5a4c64172338c5b50dc911fe37c86f316f90a1699f8f1d1bca458a065c28501964c42142d1310196462c23f81fb0aee172c338824f03ee092480a9233050a4abc5848317103d0a160fd808723de4cb424d8917198e0a147614671819611fc8c5867103f62a0a338c0cb0aee150423f80870b96462c13c81cb0176425c28282a5094e3d5c724447f8b963e7c8164215a67e4bf20e4ce1304e5032e12481cb0b9641cc06581c91ef2172c7cf92ca8393032c83981cb0b96075c7df90ef202a49040088019062e4b2c44c88ee819708540439327019607247df850720fa34ca0e4c5030e69032e04382150396172c26180cb03923efc064820f014a0c9c4298ff5216e4e7210ac0111f7d032e0e580190196050410a41c9810e130c83981cb2316072423d92a908fe22c415090ce88ff172c8778afe8393021c12784c3039612448c585cb0bae237418092331f7e43bc80a93dd2482235c18b847f028622649ca8bf70ce22a8450781c9162e2aca46ec08703ae22bc99384c303f641cc0e5918b0b963e7c87781bd11ba11fc800914d094208844fa5001a5b615545d34de580224ca2305c2891d85068e37981a28b8b17143054c8f9bca0fca59dc48b091216541c0492d808a0ea4044492786020642431cc750432323a42cd1b31d6d1816018803b190100be224802e86f70dec37d86fd16750dee5ba8703167d0dde0e3900110b106ee2b0856d1ca90586302840d06f61de40b081bb136a14f41ac83f28377151c29e85e90a7a05841ac8605081a06ec0b0877906f616541148621136a18142068599037605843bc837b06ee1d840d981ad036e094429e85470a92153492383f1235e28cc33488630a0a24b493e818505da0c5c19b8927250d49f68318188a36b418c15251af8c0a10341bb8161098d44e63e68d70a1e30a8c8fe90f697f70e346318bfb0fd14306266935890170e6c9f1880b220d3e4e02f825313693dd613d8e049dc331d49d88d0e9bd73a7423b8ea49a4337ac10c8d209a6711b404c83f098471a942798f92980706cc0d6818a9773367c19591ee80d73e8c914931d00d52ed64458f7e8b37179c2cd815a8b9b1b8c8da85cc90df48b47d182ba90630e6465c46ed9eee0aea275c02b0a22222c8d784ea827f04fc15c45fd872e159400f4311862202ec86d452b83721bac6248a45094e0e842464311977a077418885b703f647840b4431181523dd418883eb10610c4689c8311065306041504311977a43c418883290a2630ac2b6913904f20a742fe80dd03f61bb41c392ed0a551bb636f81af0996060c29645fd86220ca4289852f83f63ee486d452b976a085c5dc432986221bb436f832910de4e7a194cc490dbe06bc7898a448623300c1c38329177a07740d7832503fa021c86d8c23189214bc89c8279153e0c442958ee11a650c4604390db002a2ef40ee81b90dda1b7c0da86eb10de17f424590c103060c4486e4c23977a077460181fd010e436c3068387219a30ac01f818124fa) (ReplayFast.packedGroup 6 0x2fcc4308c4b123e31443f083530a16142427d84430d81247e1a98b6f07b614141ce891f0a0e143c285850d0a122e0c9ca8ba09493014c89a486197e60d4c248886118a229245e093710d8129261a985790a1e142c286850922164c442828b831742247c9cd486197e621845e090c318ae29243a7885e94930d4c3878361278630f2430c49109de14a45f9844f0a12053452444fd97b20d4c27e8c2d22b646ec1cf839d1782315c625802d0f4a314453d88610fc31f843cf8a810c3929ee286850904f23cb43ab869f02a21f6425e47a587ce187227ecc3d06a630b453d8c5706c21e943d187e50f5e2a049b58c5d187e0f6c62884fd24be307a53dc3530a26430c6258bc107921e943d187e50f5e2a049b58c5d187e0f6c62884fd183e0a74430c3530a16142427d84370d83247c62244fd8a16142436084fc884b18cc08284248f630e542af83508e931ebc9b643c98a1e14349af43538e9231845ec87b106a60f24616845d14f50f263a48bd907d21ec21a9c7b10e922f641a983e918590d4e3d88c61079231742b1874917b200fc1a987930f3e4db41f18c3e8f6331841e48c5d18a21ec44308c2d26f2270e3f28799120d218662887b107923174630874917b20f7c9b18c3e8f630f2462e8c610e922f6422d8bf30446060460f448d873a12323a4c3c90c3b089462e45ad811a143c2859365151d0d3e3a4834e879331841e489c30f6216b461644e189c22f8a2d6c569070e2f6401c93851f3630fc62285c907c231444308c570ade23e430b8d790b5a187431e85588f63270c1c383c90f620e9c1ce8bd918ae30f41b087a30f5e2a061ee936b187d1ec61e48c610a1614245ec8c4b07ba0f9c61f8c5126d611349c487b093872a0461689c318c215a454e87ab08ae31445458bf313862a7463085690f5611149c28a91188a2c7c5c38b8518792e1e85b90d8970b0e2c1c68c5703f62f0258fc6210c32187c70f8c57071630f254ec3c917b12a464e18a81079231845ec8c2d189615a422887aa9387270c61f4a8b9502270c1e48a8b18c12a3e285850909f52a369c4879895172f6461f8c2d0ad211743d54a8193860f24630857717b230fc54083e718a12a06285850926d61ec43f2938d17e6116c27d49c3879231845ec89c307ba30b24e1ca8118ae21841f08c5090c300e443089c30f392a062e48e828f574dac3d591c88e7f15a439f47499e4a0d821b1c36317810f266308749079129ee0c18bf287930f941f683eb181a30fc6168c510792115c3cf8793120d27161c5836093871d644364749a0e6092c2eb80a90196270c4e280990b963e7c1f28748938b1b54287819b034a1b3428489c515be2e1a4e1d073019602a42eb86d50a1e142c0cd81a50d9a2a041f2841114f6270c56f8b849503092c8394a7ba67e1acc959434f8aca0d3a1b1c50f0a1a014c1c6836294ef1a9c58f4a6b90a634e2506c163062a06324fcc699204621b24f4cd43071e35324ccc1851ec11e2e12581f48ccf1e2c32842c997ae0ed20acc159151e27a416a866682b30564164825482b32a344f48a0d15160b244cc815926761fc440887ed10062a3c4fc82cd14ee08b453d8a9123720c2c3538699092d27e654689e9141a2a2c164899902b24cec3f888110fda200c53589f91521283654793af05a629aa4fcd23b236d14462888c328ccf094454042cf810e199a164c2491ae90b0e1648a0d058627e2164c2cf05922a726bacd7513d20b5454750138bc20c3c77d4fad8bc23eb26bac24f04922a026b3d3530371331678e83f48f9b359c3e68cc51ac935c61128cc8994b3cb46524ccf9aea089466743d987b209526b3c7cd1ae235942208d669feb4854018914e94e3269c56e8ab526162b3a0c7c18f14e13fc60c791ea89d7063c2754fe3831e4872242c18f09093ef60c794108147063c0514fb9831e4bda46bc18f11ad3e760c7904a91cb063c4724487831e121a15bc18f056d0c1e0c783069e7f063c7ce4b5f831e2d7a618c18f18613a660c7939c992b063c64a4e45831e3fc2364c18f0d9138e60c79198860b063c1824e1f831e3a6270bc18f2535138e0c784e29c2b063c93d48b5831e22d2706c18f24cd1d1e0c787469bcf063c90c4d47831e379a69cc18f2351348e0c78d389a07063c88248c1831e230266fc18f1c29310e0c78c4298bf063c87c4c5b831e43d262ac18f1c2d31260c78cde9857063c7de4471831e11c2612c18f1c1923ee0c788fa91a3063c4684511831e1442462c18f1189230e0c788c28453063c11448bd831e22f244cc18f113122560c78894911f063c4474517831e145a441c18f110521fe0c7887e90eb063c43a4097831e025a31ec18f0c7921c60c7887090d7063c4354869831e21a2432c18f10c9215e0c7885690ab063c42a484d831e2132413c18f104d201e0c788069123063c4484787831e1e1a085c18f02151bbe0c786ee837b063c0de4c07873647fa5f1c18f27c92f6e0c7816d206205dc2884bd7876e45ba5e7c0c506ed2efe5df8099187650841084bbfa73e19b461d920b23211ac612186b0928f11644a34bbd831e351c010926a964b16845624a85937a2d945928b610f0a2a125d5c1bf20252d2e1ca93f4942f4ddc50b40db831e304406d889896031b846814a0b802609a4778489fa226227a4b6c45108a635924b3c8af27a5)) (q (ReplayFast.packedGroup 6 0x2d427547cd8fea012418c87e51082317c0c39333074e06041ef8173002a15cc2d8892f0546061c0c0801500924aa405a87cd111a06e23fac18726660e9c0c0831903f20a8c42d81190f9a06e23f2c5b304a9158e2b186610cc61aec3168e9c8fc738ac3f0c6bb1c4d03a606180e91f5240ba3eac88110f91f062d994008f7f30243ddc6190c4239123d9c1cd141913f617491910132153c27e817d1a711ebe9b080cb1f291eb61d194008f5747bc0f78bb88ddb367c1c285950dd91ea650282d515f11e9650f8b2086070c3c18182d516611e8e75786bd1d611e869888a448f333a6c75584491ab908ce0ae8232827f07b409f447188e204ec81a479594f2449453a43bd826606fc03983bc8f2716144fc4787886247bc0c946df8aba1b7a3a4c69700760a544a5911b0eaa14dc4008c66888311048b447458c760a6c9eb40cf80b2016c70b40cd84a6033c06687868e4f310c19b4623959a178456543b5817a02d431142c9876a15e4164406180c230d2311ca0b005516de63b822318e1105602c84148b6716cc2db862304a6005439384a714661c147898527035606b42808aa10c363be41ed88b5001e004c3b0854f08662cea393c72715420fa4311861f12791cae1128d0a8e4f2a8412585b30b6e188c30f916f07ea4f747f347198ad601d22f1c56712961aec2f1471584a600546e746d584f635da366c03125c5188e2db86231fc2132a360c2a3062e223a337c253002a0c6c58091c28c3b00ec4a587570e7a0a5478c4607a11605c22d6c9b50acb05cc0be88068a67011c0f681431b3e025c26c45178ad23eca212c42510ea008427e8d228a1f36047ac450d91ca07f2285c63b053219ba284c607198d140e7508d631cae3a1466044fd846e083226ec4911b8912ee2489301094d0dde0618376885708ac0728896884b08e4939408b9e7a34f2006c00d011508ce0068232883f00343dd43c9801a3c0a1b1c00d21790d86006874486a7003438c4351801a1ffa184c00d0ff9069626c8ef08337016c831403d82be132a01cc24d037100d645d9102801b003401a8039034a4bbc6164039807a312c1a4803506a20e8c1a985710b1a2a842dc4035806a30f401c803d1896315c1848c2d07320d8c1e48c4506c210fc0cd8bf2879300f46258309185a0d4c8008f7917e603f422c90e686c7315c01c803d18960c24616856106a60d8c622847720023de42188bf301fa248c1b4c14b262d0d8e1b08362861300341a9804901db0e745004039978200f4625800d0082315c1b4803506a630f41d2805f01da2fcc42f874f0f7a00e462284771ef2401408981170a2e0222076c00d20c60c2405880ec875703f44b4436986a606945e090cd18590d86223936910550696625803d807a2f041b0836908a60e5c0a681a4807b0d840fd8c57029e0d841b48453007a143428483950e4e1ec21b4c035187a30b41b0800d0a1a14241f48c51089e0da41c383a11782053425d87d507d60f7c3cf8c5d26da30fa1b0cbf3001a02d41a8800d03020be45ed866d06a50d4601a8c3c869f23a483141a58a1a14243938e648337157c01983510f2a1c4c3cc87e50f261ef400680a90daa142c0cd81a50d9a14342848c45083e1074004853722a606040c185a515be13ec1118c20806b0d841a98c2d006a15c462b838b138a1c3c3c991c6806b0d4c1a7803486c30d841b4c3530af245bc0064361801a0e1c1e483ab18ae0da41b043c9801a2f041e4836987d60f7c3d18c5d0e9230fa1a7c369189600341a7804906a64334500842517820e1c3d687a107910d3e1a78c2c86d30da421b843d06c50da61a78c2d06d21f043d78425801a0fa4628850f07d60f7c62e9129187d0da6285850d26ce109420f80fd001a0d4c5f98047025a0a6c60b434f869e10fc223836397e600340c18c50869f0d8c3c9870f069d0d8e1a9850f0a1614341b19367084a107c20e8003001203f429985370c4e0d441b4838b071a1ea43ac842b17662edc5e2829b1a5910ae5f98aad04f22a621b1c7bf0f420d3e4e2836303f6315a01cc44726cd003601c800d069e06145f9400d88563144006850b0a12270c27d442b88563174628803917e600341a9843f188a18e41a7829d1ed10d3e60f822117b100e65ec800d0072142c284850318ba0d3c6288459151a1fd21a7c00d0a0631742b2835309fa311431c8bd90a1e142c2d68c57069e30f430e8c4b08a60e543d58c3f27aa44f426e8f4706d62d8230ec50318ba16b462b834f187a0d4c27e8c45001a18e41a48477227a0fca1a7cbd9001a00e41c5834e8b5b0d4c27e8c151889140e27e8c4522820d4a27ecbd9001a111c9b387c10e2a1ebc3f187991eda3174285850926d630fc1f084fb18a100365ec8353001a0e1c616915b0af213f45f98c5721c63be45e0850300260e4c6258c3d1ef231142d687a518a116b622185ad187e0f7430e450397820e6c62b44fd801a0e1c215835318ba187c463442b844a2f62057c50302ca073c0c5406f9876121a006c4fd001a30b201ad0fb1889003600683530af2143c285850d0a122dbc1ed85050a0e0d5c4ac8b8317424e0c7e3842b1ad50036360827917b22fcc01a835318a2064414c8317182e03fc3f08a8107ba1ecc61f872b067a02342d6800d015e01bc227804f01ba2f044968c4a8fc33fb45ec46c197b2) (q (ReplayFast.packedGroup 6 0xfc40c282cf121e09a4276437f84a615bc3bf80cb2116094c043856f06fe2304127870b26224bd4815437f8db6494c03b8253216e23e443492a5019602ec1bf8c6e90d3153c7b442618fea06e203bc0bb167a287c0438c692586094c2a983870196037412781f9062e072c43488e111b222d481883e7151e0a8c44e88e304c206e46948c7d00ee3f6a59ec087017631a49618c30943f094c604437f8746094c1bf85070a0a093c262932b13e10dfe1b98f2086fb0df41bf854926e5227e2c689c48b17162c4e2460196f20b5459e44ed849e27c2207c10d20ed103644f90a885830c0479b40d7919e350c4ce92ab23f5027e06b85c920fe34e447c83b3237a0f2c1f08081010a22ec20684d907660ebc12a881903ee4184248838702be027c20782710582180427691f88c03287c1698b95173113b695588ce881f20ac946440d9a72035c2e488f90766021404083e107ca41fc00a815f11de046e198825481af34e42eb840f081a034c300815f11f242dc1d783b3010a22ec6b48185081a0ebc6b486e301ae005408d8501213613b208dcf1f081a0ebc6b484ef0dba1ba420781b702364aa495a8fe10989046e20686e30bd61ba420781b70486005408d82bd0546470c216881f26f633626b4c40d0bd61ba420781b72092257c1f88181098a123c99592a905462fdc40f827119b333644ce904f23f5350e66c881e9a7315dc1ee925b0819347e8868a5e99e7091c0ac436386c6204a678c68b118133163368e048fc71f8c7164979a40e088c4bc4a7fa41e33123fac7f514fd33167128cbb1d4a3aac53f8e9b00624b12188c5850eb60c42452c253002a4c8445281ab202e1312142c285198933264f08b5498af113421d8e9c97e70f3c1f94327864e33c2546d1ab11251c0e3819052813f021c04f44a384fe2a321dec4a307791c562ff87148dcf15747ad42b7846a0ada2abc5570dcd0f4e00883d28227044c62b4a0b80222fca0f9c54d03e51eb62c687ac8d9b00fc366461b8042282a2e7c61b0b9d06a60d981a887b306cc1ec40a3836e028a659cc5b0ab1254617c895090df097c4374c77870e39b2618cf3f23a12d7e02f93248f8b0be43e24b4584f22d12373c5410dcd22c64b68cb2835306a45af43d9835230c2051c1ab1d31027e7dc9063074a00540218129005605e40c28319062e0a5c13c818106024eac03691bd11ea0fc410a83bb013e22c460b8fe11f9e028c36d86dd07b122c61c38491098a26e46cf928d01d2359c54f8f37116103a63ca89b301d20c92638c25f0571137e31086190c7a10cc26f8d46926f24dc159888e90eb0ccc99e802510ea09d430c854124b5319e2b0807098c3302489f87050c3221c262ed11f10bd137e26f84790451166e2a4861f03e2166a62bc4831ad201f2628d1031f4605a2625c3131ec131168078efa98873ea48224c3f8dea3a3261ec219245530d602990b0985b3aa41118f369843023c0a5892c983f0c3c8084c17897e4c42606d1c326c121f643e8d528b6f16dc1128221193d2fce010809912052f666e08f62979315ac2b38eb6978b3ed453182d114052f0614582891a792ee6020818111d20d12527c69b1b851ec6512830f149d157e2af87b0976f4d3c6cb4a4386b646545214bb3a3ee3ed44ff82d114bd2e860e281bf14512e1e1c38ed283e714f42a381f324212e162a4838297071b846cd82bd052e3852585cb0b1afe353c22a8e7296df00fc01b8cf696c300dc63a4b4f83962262598c03b25452be62298554951f02f40264745839e141c0c64647881a3c1408686468aa32be42a88a8f07420ea48618e2503ee0fac67783871c52387435b8d8d006e2a049648e2d0e8a3b622a8cb2119de2be44748e2b008a15441a2c2f9013205b40bb84d900560d1411b810a964302a47ca4af99a7a2a3c1d083a9070e430c57c4b1f9c82103c31c863b02352be671286b715f12a861528aa0960325dc3364af99c523874145803b24252a865519418879b0f347204a8f951e438c152829321862a76a0d881e951f2a3c548c0bb069d2a3e02293271f2914be297894a951b1dbc77982a91e0e00240f24a7b99e6088c68f441580be105235bc69f1c5119763aa875110021c4c32e85310b4e1ae435b8a7a951715ac146869b219245524b4d0d90a9225a486b80631c2d2a061468699242529ee2bf8581083d29e679692131fea29d61668bc894bb0e9c3e0cf8d0f8129562c68968948f16342dc497385aa25ca2c9c5930b891ec61ca93e31fbe1ec250fca4714aa13d452e49d993b22e62506cf6109952816010940904e927162b785b893872fdc151881e92d30e8c8f3416f82de05e40de49598a8e14fc2dc492f848e4c4c40f48659ece2192496cd711992086469a46d794be2de403989da8723015c1c886d711a9247e863894a916b40c40c540b18162223462f436d997a0db47564117822e492244bc2b103f905566af8e9d197a3ab40aa8eb0911f1bbc17688749103358c1498d651a7a4efc6ad487d872635823e9c7d306a1218614b91de90570a347ba47ffa5a642dc85a47fd84aa07e420047cd9c1a18f45a745b98b6616e23d4ca9f12a63edc19244eb817613aa3d2c7a90f4913ae3e684eb0ae625da275d333074e1f342d9815f002a13ac4998e248feb4d2474e843b1d6113ae1f483df00921e840bb812902da) (ReplayFast.packedGroup 6 0x243454f41238192008c0108019206a294a050c5b3003219d498c809706b6167404ec3251366254c2f891950f6a204c77b86130e022d4204bc571019a16cc011858d03f6291c2dc838712aa091c1278097003219d43d481f9024648f42e78099014202742e8892b02360ccc2424123902a05444b38bd91e96142c2fe812324be1d4a4b3c0991215205666082250436481463a47a98ab232cc31b863b066646841078bd8812f163412383d70ae216e41b5824f019a3d540fc8955004616cc0668571012d0f360fc85710d061f041e685b30b3a1ea406693108f5329143d443cd92aa07e42d980cd0ae23d541238097948a0f34285811b24223ef40a280971fcd1f064aa81f90b6603342b8859d0f8220541f4804907be42642948a450f52091c1e6818106660c6458f8c5b1a591ea612a89b920fe1ea240ac9550cda3e547f5831704251f060fd85b3019a0ec446347ad9e1a25c2358cdc303023f9a326c64d1fd5125e40a8803092d17f66c38df31c0601442fe45039b22362421c8d8e879b370c8ba892a86df370c874892a86bf38d41118ec680df43ec037430785f201244b340cd860e16cc3d687c10ae2033400a835f0c760eb41c38a5d12aa0dba1afc3cd0ce10c1e33683070ae2464c3e083ad070e305452e85b30f5a2554281829d06bd140e4aa8bd886bf140c0fc835f01c50c1e4aa87c114ba0c1c1f983ad177d0c1e35887c10b6216cc3d685711f0a3b5431d86350cda029461c8f1d06261c2c18346b1982a29742d987ad12aa1ac41fc4915a42227c246fc24311bd03364aa87c1074e16c405d939707f2094c3d681fb0ae243ec3348c3b274218d47bf84c514a6148c06648cba1f6131461d8bb48dbb0c643364683a3261a0a32bce7719811476651814b1a890dbe1fd81f906de147473f90d31b5d1476761827b0436090c6dd436f81c6395a1afcec31246142c5e040e39946365c6f98031055209ec0718bb686a709e47614323a7b6093408788be843b3ebc0ac4131949631bc1918b9b173a1bd40988b6519b2273425990a30fe21cc459e8a4a8263292c637832318de04c45c0851919b227340df824702b247a45cd91e30fd61fc47a087310fae3e0c82281ff043a087c596835f173a308c5c94131990a2d2428c8cf315ba0c648f4824702610c8e47e8b968263292c5ce86f519b227340e3851902b2030c1918b9b06de13bc282851d17261fac3f686a51006232c56e813106a60574596822d059a2c4a1b7cb9b149624541b782d315b90dbe0e69405265e420436e836e8263292c098813316262e3c6cf930106d640f42828ce68343071c43c81a10cad33ce1698b9a99cf0dac1e5904899b3292c1278c6f98de2d22642ca4b18df0b545cd4c6991c612b2630ceb50c3a3a7a1bec47706f930c64b693fc9757333410c8d3097073ab41b691611cf52da61238a68948f15cc1cf8a46967b2eac0618cf2825f04bc23a4ab9993a38a41cd8e2495330bb418d4a1f958e3cd2506cab911c527d614c866c93ab1d6454c49558b663022349c6930b02446a487c2251c0523662548b68819f033c83148b58a7e153c2e48e40913b22742cfc59f0b7e221412a459f994207dc45a822b0cfa2214650838711b2167c0dd8b6f11da076c3a78ef3121e39f46d08efd009e418c8e98955044a3e224aad163181247f22cfc22b0376221465083870b3e4f84950459f8b7e4624145874f103e3bcc4878e7d1b4216842cf8abd05960782487cc631b5a0e2c6cb48ed8cfa255245ac67d116910162f886ff080923664428ca1070e0a2414588d913e916fe442891719420e1c2df9063019e3aea2dfc247194207dc1288387110a328490492a1121e469c47691a703764a848c487550ef620043a7828b065a207c16c89c322fa0a9415386af0626489c4ea90f70c4e42dc19c8e9f1f1247142df490f910a0e1c65091d30cfa245c2658c61187608447f548ed9c66117434c85f71ca9236626b92a08cfb22741c38ca1122e22141a791d3008202a490485ad13ea236483f824711da058c3a284c926a626cc54f89530cfa0c92476c24702e20a9414f863b04ee2a349a986db1fc2132246ccca1110a0e1c48b85ad113a283412a489d922e0e1c72d4885913a4e3c94b86dd11b20f847e8888491b3328407a82431fd5227665080f5113a032c45ac9d51fb608646a4489d994203d44428ee91fd522161c384cb122d21a626588be8b8b24ac8c88dc28b23221471744ed9d6e089467344d79f72418a23ec20d1ade443a12dc59d255e096c6d8437f8b0a160c6d142cf8ace32120e8c57700ef0d64014c0bb06fe094c85b92d300ee021c9cb824f049200a4167941d07660fc40e885c90b221314385847d0dde4c348158b8311d90b3e014837f04a6154c06585770efe0d5c127808709da0b3c0b884d689db021c63481cb2112236445a4029810e093c634837f04a6032c276857706ae1dfc8a18029059d13b6043837f04a64b4c03b941d07660744262929d06d642ac9da81cb11b10dfe12992d300ee021c06583e707da50741d9939703a2093c12484c50e160dac23e85c511824c3437785051eca366c9b041d1810e305c0e88e08859f470c87f8f5280ef01dc1bf82cf049e0c6a167c37f04a6021c2b7877f00ee0dcc85b8553019647040e580bb059e0f9c1ab940d25990b3e04380bb0396)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x328c85791550a3a05443a78e511de60e8c5db82cd0552207c14b8df285b3091c435407d8436395c72a82171c1e01f42ba850b1be609ec16c8339103e0a740fb8d450a3a217c3ab87550e461dec60482db0496107219cc21b1cae085c707807d0aea142c6f9827b1caa06ec87d8e4f24be351442f874f0ede4d74166882c85b3086c72b82171c1e01f42ba850b1be609ec72a81bb1b2e161415490fb0672393c319935d0ee21dcc77a853b0406078203ece550376085c7078e591c660a3440f84bb1b2e07f403e8805101a128c3ac8df323120f3203ece551b2e396410d8e57269a227402f8e33037616142d1860d070e0b64727828d042e383c0ff90b725a6170c881838100fa39448f79229097a37cc25184d390420f5a25ec29705d60324286825487af128c15490c50eee12bc16d42d99caa161410d828d0376085c707852f1a8a0a5c6f984a307ae0aa43bb880510420b6416d85a30882070462244bb9caa38cc72c828d0376085c70781f7194648543aa88010976393c8be84411a8a061472944bb8436395c72c8e331caa07dc65184d3051a48543a887130dce391c3aa88010eae1f64391881f0976447425e8387077214c423b860d086242dc90f44bd9caa07dc65181bb042e3e8c1a384631ca24a3c9ad815100f6416425e44bb9caa06ec29b8aa50975134e72a828d242a1d4438986e71c8e1d544008031037643f49728537154a393c25dc5a71ca20e1c1a344858052057a235c69b02a20b6a20ec2a70552365c88781f71c8e23c465143c98d1e1a5434c83c887af18bc2518bc2879b0a5c6a243c381523faa1e0c69f14f50ec6691874087273b0444a41359a963be2091c103005a02342b581db0ea21c4c37383e70aee048c9c693271d72354c007801308ee2e147be41238d3215ac0ed87510e261b9c3a7879f070e0e7438b8e7b0a6a14dc1e384f521f9041e006881c820702341b5802d0ad6076c3a887130eaa20043a7879f0aee175c081911d0d3214e429b86290c56048c2d18661078a0e1c37985f1271a2fbc20f4103811a0dac016856b03b61d3c3cf8ef3067a0f9c2eb8103082e0e446af8d61074e4cc430f800f03f204c486b92dd1a4e183c6a9870d18c6244440b8813026a17cc15481071e82067c26992ba87230f9c1ee85770a264e34014801513c211ec11082191c52376c2ad816e82070dac016856b03b61d54400874f0f7a1e7c04683e70aee0e44289938d070e0e746298ead1d3e39f42678677178e110431680530786107408185c10d2a1c8423543919ac20e9c1bec9591d050dae2bb90cb03490d7e1ce837c834b330c10083e7034a320422d8cbc834b080478f81a507ce0f741af836b190232f439c8cb886d731fc30e8cb686bf0fac1008f1f0ad606941f383dd09220d7c63f91a3192e08649548c8d1f92172c41288e286bf32f4640808d18da3c7c2b581db0eae1f9c394873d0e9e1e7c41e91a319324aa426683c309fe13ec35c915685bb24240fe4201834a15dc9c6839d070e144c1f383dd198600dc2b5828d03b61d3c3aa879f100208046588caf19561a64046911b0a6a14dc1e3911d09ea197a100c037150232fa0d2c3eb18e9051626683c0827331846b041238ac21c5c29b866281af0e4c7fa40c9854a0a8c18990f681734abc415881e813b409c21882a0812f3d8404b809d1822100c02584d9048e37c48ea82dd248a0fac358409d9ec20a4c16e8097048e02741f583df07d20d7c1b78fc904e10276128892b0aee44c4654409780de093c1288f611822100c84081cd048e1b6c04b81a5008e02746f8920f09ba04e432284311f761e1c25d848313a229aa04ec2dd2489025e2018097021e064c8bc8df123aa0b7465440978b220a2416e80d680df4ff46188e5908aa3512031c5d30801008e2d988c7012e008c2b881f9019a1a0c9d090fb0cda19a461d81fb053a0c6418b8063148e01bc3e08571019a4e8404b81f90d0643ec3348c3b03f619b413c829d06320c5c0318a470046084c4aa838701ba09240dc87a50f2a08043d6809d0172324c648843d18f502e602992eb1b0a34d46f183911bc102766e88d830a56322a031c9550ae2142c01185b303f203341d8835b00c606dc47085b303f21674991809c80c70ec431a848b0172018c62f8d0307f102e64e98ae901724c8a04bc0c9012e0be401185b3019a15c4463866d160207ec5ed83b08193025c0248571017630ec01190fb019a291c17c89490799025e06680971eaa25541238c8f12aa03342b88a4721f6152c0a240978ae2464c17c85b3019a15c42ce88c721f619a461d81fb03f218d4908809707620d6c064925d09164b0c04e40c992aa0334988836a812f15c406682f9148e01bc4aa8c3b00460f3412493c8804716cc06685710b3a008c04b81fb237a048c03791930cd230ec0fc9211064a254c2f89311016a1e8454f80c910ba2e42064c2490192294c3858c5a86d703340a2ca451255048e066824f012e008c2b8806f18760f32069cbd9014345d47ca409781420f5c04b8955148e07ec066812301a62fcc04c88cd0fc9034e06990a51462294a091c0230b1a15c42ac85b303f218ec90889530b720dac0a286350c6e0064008859d153e1c2c52286ef222a1e5487689b3115e3f8a050c0970b6607ec1ad80190b3a19d498c80a10492048c19289530f2a) (ReplayFast.packedGroup 6 0x754025911d089a00dc73d810f216e1dfc03490510055044e6618eb50062054438b92150ac201c42bf87570ea21c8c389807b263e14c201bc43b18ae0f9c7504005801a069c0d782f1000a36b45ff8db10aba1a5c089828d026a36bc1f38dab089a19740ed803707d6335209ac005044a080a089c005034e36b41cd8c87071e368402f838705e236c434b804b051a207c14b825b021e4e3409a81130a8a059c47293f684b70a3434b8da708760d9401b820383023352002c2f10922069c19f835d0ac20f3413c8297255e07f40028e0505520d0412d8387071e3a0499682028683381415486270682043c7be846323de080c58785a907423a02101cb15095e284a002c491255e0a5c13c856100960014313862d0c5e380c6fd810f1efa080c1c3838f06b237e429e8545239e120c475816e840709e4964821b044a1d6c6dd8ceb0456382a002c491255e161422188dd07ae23cc9648713000a00dc3ad87f90456080c2dd85dd0839110e2c288211052208c77987590e2632942d18005006e3bfc3a6822b040616ec2ed841d9bba45d468843d78cc611341eb8e031bfe0fa41128cea879b0cfc1e6869722c90f36178835d03022f921aec33f05e212440d383e7255e07f41ee835d0b56207c3fa8b55051a3ac474b914b1d450d761f38279052e0d747588dff0aba128c269897486bb0a5c13c85770b0a0d74702841d1de63bac1c3911b07d60f3220ec80522fe4d321aec2790aee0d742b082a9083a1d3c0ed803707d6344a20ecef31222442c740435d8b0a1134317917f0e6d0cfe1788491034e3ad42b5835d07ce4abc19f8ead051a0a5c2268e01218a0aa441088290ede1d64785911886bb069c0c0912e867f3ad4957916485e30a742d5915b070e012c0ab81a705e207f48dd833f0ac21a7c9f188050e1e3bcc0c083cd259209ec1ae43cd800200dc93281e4867f0cfc73e435d9bf619ac6fc42f1834e012c0ab8d871b5a0a7434f827b103d06be00681af05e206048ad8eeb17c90a160c28284867f3a7c36a8e0085e30bc40d3852085e3069c0258ea71b523aac8ad829d0b56055c74d8dfd04f60aa46bb935d1cf21dc41d08ef517ce32ea13fd19d183906be00681af052e103a0d7c1810c9200340d381af0b5620ac13f8e011b0e33ac6fd855d0d32161401b833f0c5a4b2487e89f903b60e1c3a78eeb0e9a1764701427f834e16ac13f8dad1a1e3a7c1548bca84ff09fc89b41af801a09e40d381af000200dc66a8ceb1a1e0aa4785875d03c906be2b58279034e076c3a88713035e38046c38ceb269a0e1c775890e835f09e42b581db0e9e069c0d7852104f2069c775856b03b61d3c3b78ef305e236b415488ff12223a7c2468e7c85e315ac0ed874f09464e2c66a41af9d4e128c6d441a78ae6144c1788279053a0a5c27590c3035e36a465d8eab1bfa4554154874f1de624440d38e78835f430c0d7847306b90d962b5907903b50d761ae8c87193232b463a82a9006e24445dd911886bb1a6c018856b03b61d5c391835d212236821aec56b03b61d543bd87570e4605448488c651bf106be8618cc31b62381401882a9148e3a040d7909085eb218441542f185ea0bc219cc69b17c90bd601185132622103c4158b0685e316ac289804b1b523a6c01190c31d5632ec8aa874f0ede23fc8ee41bb893e280a071c5790a1501f638391d70c4900360508e5701c601f46e4800d04f20a2470784fd04f637ca006c2f1030e003472a82f10142395c72981811a8a06ec1028e58837701f46e48bbf05e201f46e48bb91a8a026402080a1001a06ec0eb856502fa061c0158e5307de03f49ee8bf1046e110c4268e4e85e3028472b82231c1d0aae61d9174814300340508e3300fa37240f1c5cb0f76472a050c0a11c1e2e9c0f182ab05ea1d3c779800d1caa0bc403e8dc9019641cc8b9822b2842365c02092c91dfa0e1c4ab42f180fa3724018803b05e10bd60068e5500fa37240dd918903b64854178cd4516de2ee465140a183c60aac00681bb014246240ed8d4503022dba050c07d1b92078c1748df30556207c189800d1caa06ec3a787510e260bc430680a10afa168a178c07d1b92032c0068e552316095472c82350946365a155c07d1b920a2413d8e0f05d237ca0f1c00d1caa01f46e485cb01964cfc80a9163104a2dbc12594211b2e078c146918b1cb1078e964838723a5031e17a82f1054102862e5860d1a7e092c29880191e460e1c1c0889c801b07ec19c80231cb200342a3858d0b1e0282006c00d0a7e0aac1158ca303f2365c02885410672395c0118e590ad6031c14691551ca21d3c3aa869b02a23bcc400877b05b631940f182a71be614dc545865f00de1af44308e0e85570ce472b807d1b9245d4071c22519ed031e65180231cb245543a7879f1de601f46e4800d0a7e3e7c19c8e571b2e01442da80a114aa031c11581df054e0aa46f981a914ca06f2063c07d1b924f7410891751c9a00645fa8cf68143365c65191550e9e3bcc72b807d1b92391c0718c63045648cc050400d994600c419c8e570046396403e8c290b7207e41c38d9700a23d348ae90b122aa06fc72881490e9e0e8c3878ef31c8e2edc2c3836706ca318c15587d7018e1dac006835c867301f42348dc880fb086c72b82171c1e01f4011861f1cb215ac14692d3138a07e40fd83871b2e)) (q (ReplayFast.packedGroup 6 0xdac982415f87d60f9c2bb91310efe0f743df82a308ea057c7ee820282bf00a440c91c302bd11ee30f81fc88eb11ec5fb827908ea461a23dc47504f2461c6f88349011a3baa23ac2790c321884612882a88e7242c3e544219e3e357c7588e9d059f15ac29741478ad60b3a017c55d08920404316829526fa00bc36f852f0e9e1d4437881470d1a1ef438984230842169435284750afe1f4a234c4791a8d11366b9896d27dd110e8f7843120c23df221fc00d087e115c4a38ea321b249e221dc05125ba0e8c6d44437a34a0e64897441d974a2daa1ebd2c70c1d045e23d81bd022e153c84a43d5854647f476586ae879b1784489439196ba250c599436789c210ca1b2c01b027a2cea1aec221044a35b40c2892b1c3210e471843419d8a089455d4305853619b217bc9991031068603981a0850b4abc5ac41f18f7e00a41ae83eb0f7e0f9c13781f107524abc5cf8bad224e12ac53141f180960f9c3df857704de0f7417c81f1076e4abc0fe8a8300ba16645cf8bb127661fd2137c0291f9e057a0f8c39d07d615dc1ee87bf00520f9c17c804b02be179430c86211dba131472f864310fe07c40ad425d84ba1efc12e826f283638b41f38e27050a2e7c2268e2484df00a430f895502bd09762a88c9d070e0974712815104de0e7c01181f91c5a362c858426f8aa232740a886b714c509767158551193a0e1c1d3839d1c5238740188a8105ee38b201bc123070e0014006825d006e0e9c1d4839d04de32747148e1d050a38ac18282f78af2160c8c990fb0cda37bc711827900624b8438b8a7501ad0a161d48c9d07d633bc016839d1c3a0e9c714838715020cfc716426f806e09740918005001a0e741d483a7070e012c142857700520fac1ee833f268a057c2f286210c320d040ad826f03e30a840fe88a50b2e07c4364895084df094417b81fd262a304c13743418c32188417c854910ae0a8412882f70496346c8d0433f8aee0cfc3344285821215e48c990fb0512088c7598cc11cfe380c750803114f100de12e800d000a048c01b82850446389c7128551193a00dc14283050af20e1c8c990fb1f1a19b46f78e2304f210dc0a88567006214ac0ed89310e9e1d5c3b7872326ba01e4153804f03ea091c0dc430582121f8471640378f7e0f7401493110aee012c1f58341060a00dc1aec61f02bd00de17c92af03fa0edc02e859917624aa43fa803713b24542182c57707d61efc01482f921860e8454180811dba057c80185e52642188430c8615060a09821a0c7bf07d615dc1508a830c3e4eb219fc6370c6a08a485b42f1874207f402e85991eee10440fa42859c5604242bc82850cd2042414d8e0304f23abc75486391d4210dc29493a50f421ec44ec84630ee90a16336810884bb00340028284820b041412e428587ce060c7ca42018c4e19a2091c00d000a012c99381231f2905e60fb88e28247036c0259327271a14fc2898bd917721f7c0fe40db8402048c06d915b02f2389c35d8eeb1c55080609180db22b638b40bcceeb0211036e06d812387ce048a06dceeb22b6012c06d85511c4a38b434d933115722df206dd15b01b6088c75b40db9266012c06d933122b64abc8b68eac81b7036c2ce816783fa2f645dc8f94821325343d140db83ee456c0b391e115060a84086804b1df214fc29e80db276604248ad82a1021a0be402580690702373c1e586e32469042654182a1013a41743e38235237d036e77c853d264e036c08487f502470fa47ca410992f22d9a06dc06913960e041e792e6806f32747128e2d1c4618b45454005801a0014046803701b6012c9938ef91d5214fc39587df2479036e0c080da82071a6465f40dba71a14f4025818502f24ca406d88992702042206dc04b264e0c5c1428fea811b003400281af05e20f74014857724be0e740ea804b011a16ac83b84030c8e05e442a823b01b502361ee83eb03f2497c1d4820107ce0e741c381d504f20a5c04683dd07d60f9c08e81231a1e3ab4749810307224bca091c56b0062076c3a88713067e048c3738e74867f48945f08d00811b3a0475a8e051a263a5c029858300624854046874f160a1c3c751836708c62782178c00503023fac11a93dd030a0fd212dccc31d02035c75a41098096103c2d59077080630440c281790212215412d84c5103214b436d8ef113e1096e5ea848f0db61b8411d87c2840709c47eb41af800a07dc002800d03f2017401b8c471d4e0e1c0ea804b19760edc2cc81af0bae15dc1f393111d4a0f742b08bb124be3aac9579155172a19720d7c00d000a00dc754803703021caa02ec05d00d20eda0b3c135255d00de92f8037092207e49574037806e0e1c24893c1094d04d62b9858f0b7104b614b90fe822715cc2dc4037806e07dc089849127822912089c12d271a12440ea925f222e0e7c2cc804b26224a24823910f022608ec42a4113830206141fa92e707aa044a096c5730a7e497c025811389220604089812d062e20947f54113821a04a405c40378922012c01b81f90cda43fc05c403783f20a5c14e827907ce175c0fb8301022600dc7008ead197e18bc2268a8a806f157414b827907ce07dc01b85a70e2e202464c8cbd100218bc226911c806f09e40fb80370c1a14c41f58135101900de13c83eb006e20a409ac759242a2d8443640378b0614dc1f385770bae) (ReplayFast.packedGroup 6 0x28e31086191c8a096c9d5800d06d63c7c8bb8f1f04b607dc30c862104964eac1d78b6f06da16cc1b582530c1a2b6431e84df014600849178fbf1a064d821d7c3ed06db3f3c02e84ca86d7096c074836b0b664eac44e436b8c3e03a448b8577070e0d6412dc25b0b6603a465083e701d216cc1ba929305da32841b687bf1d920e140a5836a870b0a141764375980e32b41c78cbe85db0e1c7cc812310fa3202142c28b08b61cec4a5425b80ba396c12d805d04a218841a4812307ce0f742d9857704a6175c50b8527147a288451d8a3713720c3c957909d21f62d5451a425b801a05a431086191d8609e4468815b84f23c7c4159345021a24da074c15b04b609e40748387073a08a6761800c81d30a149aa847b050a473c29e815b2196165402f825326fe096c128822905da03a415242ed850a3e348e7425b82b6096c2bb839d21960bb212dc28502b6096c0b483a504a2498c4f842ed850a4d549318169264e3bac00780131b96120a142c28503ee056c14283a505da131a19fca0f0d8d0bb617691ef0c42056c2ff828504a2094c02f937f074a39144f886c123690bb60ad828504a60e9490442858b6607f412dc05d04b63e8a137d0310545056e02e815a82c30a94541415b82b6187c12986190c4209bc7d1828502c205a402f8c2b236a2a0a0b0c26f0c320f7483a82ed02c24012176c26f1f4611ea142c53d0aee3142137c15b04a2094c12d91ef08f6017c1378575236a27c2137c25b08f6017c12990630c3218840ad861f185625dc541425b8bce123a0adc05d02b505c642d8a5120c1056e0ad92fb0c42056c8d8825100be094c00a85e70bca3e7461580e882b7092c02e861f03fa3e8c967848102b618849aa85ff04a2092c3778a992805056e0ad82971b3e092c887415b83ee0944240861f0496123c11494030aee15d41768641251e14a4434865a8277241c8e383951a163334263844708ee3422074c6d91fc2094c074805d0c3e04ec008801923a623d405a871502d24d5465081711a66056a0b8c6e30db2061426588bd066e196a09dc0e900ba41a409d815b8996129c982413b84a600542d680bd02fa05cc0b488fb005503a637080e90636186c4f840e980ba094c90481690036008400986e1112603a42a4878a81d3006c01080130dc2224c02e8253241205a40ad858f0b323284504405d8bca094c00a85d700ba187c30c862104a205c4074854902761664462837506e205a43518085074a4c444dc825b06023914522826f10b606e454f8f3718e60a12137c02b062e23d435a425b82760174074859902d20e949888621118a0dc40b8824b0c32096c1f68e45148a0a847fd8ca884b704ec02e80e90b3205a41d293110c420dc40b882790c32179c6158a4502f504ee074805d0c32187c1d983af03ee1a147fc40e982e20174128824b0c4218642f285e704a600542ac885710e20a8c150813b02d24844036808104b6403481880b5030a26e48de83f1077603a212dc05d027605a41d2813b0c4218642f285e704a600542ac8857242205c443882a1054618f4128818504c104ee02e81710bca179c12980150c3e092c0fb896107660edc9868b5f091e0e145fc88a702764f3c38a41718bca179c12980150c3e188430c805d04a205c40b4808504b6215c0ad868504de0cfc5fc9247115606c40d581b7016a38e219fc25113e109be18d900d05da23148ac425b82e217942f38253002a094448a41718bca179c12980150c3e188430c8c2500ba0944125838703ee0ecc986848f0b322fe47e2832b1c8619bc0b88df11645017619f805d08520ea412d83e704dd10a602e83eb07ce0f742f28253002a4c4421481911fba3b7466486ab1f1d017602e83a904b60f9c7e7405d86ae0f9c1ee83490bca179c1298015262210a47e4805d000a080c0408a0d1ff910a630f835707d60f9c1ee85e50bce094c30c8621067e094412d83a9002a07dc3e6826117f2228464a921087a70d240028eb884b7096c02ec3e707ba3f24125901500ba0e7430c86210aae056c30f835707d60d242f38253002a3f745aa887b0dc21eac214859b04ee00ac10183d3011a3b6a12dc33f0496188430c805d073a0d5c1f583e707ba16cc2f285e704a6005443d8c49093e37d49408f7f10fe4aa435a8f57062e2fdc12d449f83223b747bf887f1ead01762d983dd06ae179c129801507d6179402e81fc876f179c0b4859900d20f941f683b7098a123e125910f0c3218843d543b7a4ea405c0d6939080bb188430c805d076e1664125855903ea215c6cf8fc51f0d0bc61ce82f0891b4d5444f81fc88eb3bac101c48308ea0ea43df82a30406057a23ac15f0906187c3df82a308ea15dc310825b076e07f42cc8251049621cc7e2866f15421f140b8425b84a60f74310861f073a0f9c1f5940f103e092c128836b091a48940fe81dd01c2096c2478bc51581123e40f86f1247248dc5678927156a3e9c7a18ee484b735940a5825a891b26c44d3848d24723b4497c8e8a891b26c44d384f71fc226aa241c15f201a057c26587bf0546080e30f80b882bf1efc15185770efe44c41f5815f26c2093c8e1415f82be0fac1f3857722621dfc1ee87bf054611d4606881926c20c047ee87b31fae2b1c73583e71032091c1f5857722620f9c7eb820315da2b94554878514d9080e4fd84b500e6))) (q (q (ReplayFast.packedGroup 6 0x88c67790c318ea4cc400790d71a02014c00985730fce1c8c3cf84912552133409b8d0707b60f44686924d123e379427c858f0a7233542f18405183504de2668645077644041fa8ce10a020ba409b827683df15cc02e820307ba4aa468384cd220244c46704179870e048c666894b0e9e1ef467b86eb1a12167426384771dc205e49d58d1082f307bc2ce8387024633344a5874f0f7a33dc14a875510021bac6848d011dc20cec2c1822319de05e468383db1a1a1aec48f86610a7216842f141798f3e15ac2de874d0c5e33ac95484cd220205e467041ef870e048c666894b0e9e1ef467b856b0dd6342422d8d0d07b60f9c6838d11067a16f40f7890908ee33542188585204233aa0f7c3870246333467b845b1a1a0f9c688894b0e9e1ef42b586eb1a120f6c68385bd044633bc19e859d1a023b842c1874d0c5e3fac675817985d205e20ecc03b0b3a0ebc68987491a1633dc1ce803b1e5a1d3c3de859d0dd6342470982dc820300ec004810103b234240f78c7503e6342c06684771a1e3b8496f41f398ea07cc7968f271d7d07be67b90cd2786438c8618d0b1a020e1c687869f2425053667b8207029a31d4866814f1a15053610381ef029a342a103d0e10ac207ce0118d0e83df03348738d0e83b303f4080915f1a11056e0eb871b05d20a64009801b021a0c6c0e688ee81cb40fc0d580a30d9e03945048faf02b6496458e415b8356028c0ad86cf1f5e282416a92591431056e36781ab0be62cfc51d81c1202640fa072c0a314121b8435186e30d9e0394916825f10de0af415d903f036e07740d585e102b62cfc51d81c1061e4ef20d5c02723e9056e37885e102b60c3c3b381992779056e59b867b0eda104c59940e58d9e1a8c01380e502b6180416a8b1d1f5e40fa0adcb3f16f22a1c1738b2881cb288451c82e71431028e0518a0903ce08ac07990bf03b206ac0ad80e50dd249820ecca0903ce028c11580f3217e216c9289353004e097c49081f301ca060414e8e870226196c2638f7d0681056e11580f31412028c4ac815b217e079c10981ab210603940db901a82b708ac079815b217d028e50481e703fa282405181ef03ce08ac0798207217e0394490821303b1081e12491d283df079c42d824903fa066c02191d918e22104374908323a6084a051ca0903ce216c12493530a8e180c10580a303fa01b40cd804322060d3c15c8c7112060a5c14d8d3b22c61c741c88a7b207e1a6459f825b137d028e11580f3014642fa0ecca090146079c42d824903fa418c021931b235506ae504822b02b64d4c0f3895903f6008c10982a100d607642b7857303dd028e50481e701ca2484115815b04924d4c013903f0356028c51d8a21130e28e450c8ee3038a199c3538699108506ae013860108fe40fc50489210146178469e814b03560e4430492291a76084c8b18f1d0a8e327c20a8382835706ac2038e5c835717c459f8b37163a184433d836281cb28240f3822b02b609240d580e503fa47c402291ab027e0164374825f21063e0410940e583ce08ac07289590ae648449e281d8835706ac50481e724a209249a98a0910b6196c2638a331efa0cdc14c82bb256e07f436d86e91c8a16b41ae8cfb199e111c68a41ab9412079c42d925126a6008c32d84c71d99056e50480e5166a4944124935303ce00648e980d1040e082c0ad86e9222a10ac8ec82bb035607f411c926f004615cc0f782970cb6131c39341ef94120a9c2878dbf191200cc0518d8b03be1d7c3919107098e17120adc1cf1412079c12491d30022216c1868a0b04164d4c46b815b14120aec8e98011004e07f40118e870cb6131c21893310681056e36d82b517f207f42b882a305420614263852681e71b3c59a8a0926a6079c28c80270492217424d80a31f9a03a4991901f20520f3458b8b3281d30c5c49040a3860224845174027a01a017412586cf01d2009c05480a3217e132424d82c1125503a611580a3201a132459b8b3f1442129401380a9166a16cc02e8a0920163f9c92c9121041a083c1f980111f01009e59a80a30b6601741298a09004e2cfc4db8a21166e06fc2528133201a0dec85f8bcf1666092c367900b16823f4c92c8b3914ee2c745178232804f2cd42d9805d04a6282472e80e904961c1442486cf01e6309c3129019018617e42fd872d0e66034c7a080270602206c7f781dd0dfa0aec12f8b2881d3094c72e80a306f642fc24d837704961b3a051c5b300ba094c5049353166a1b3c91680a31cba030c074884906f64d5c517864c81d3094c0518e5d14124d4c36791ef03ba367c02e86e524ae12440798fa7231e1dac1dd87f30e66219c80c90bf01524aa428083f4814728249a986cf04a62cfc07480a3201a42fa074c05d0b66212485f8a09166a48b458e8253136e2cfc5a086a70616239c32d40a3936e47bc0ee8b330dca3e9c248876b0fe648c202ec61f0c42017405180e90bfe104c0db907f04a6005445a940f0bce0f7444e800d03de4ae42a48ec304f23da40ad41ef9cc607bc195405d81d2028c2ff8413036e094c00a88b5281e179c1ee9247113a0034761825100ba2bda051c7bb0145096e0e286511f82211a051c0a30c3e4abc1b5825b00da094c128824b00ba2cfc5be89bf150e0db63c88fc10ca1028e12d825306da028c02e80ce875f34046878a811a25) (ReplayFast.packedGroup 6 0x1dec01982d7054e007c0828d01221e33541548ceb00e248949ec889f1a22088c677886102690486003856d06922dbc0278d13051a00cc1968071244a07ec0278d130066001c2b6834916de0a3419680710d36342c0ed87550ef60b5c1539225002a007c63a81051a02443c1d18a55113e163466a93d91a220aa4675822319de046c43082eb199a01343a3845d0755043e68792250299013e604801f000e0d242d7401f800e0d245b78033009e342c0908d010712007c66684531cca1e74392810f227631d200fc04f1a16001c0908d010712007c68984511ee1007e09081510046007a0a8c22b009e048468081f71a163354003838918c648843af846308ca1e6c6848e65204e11446894121809e342c003856d06922dbc0878c75072e4fd4666812108a2112c21c8d131a1a342457d84110046343c1dc880b26aa3352090c0071a1631d41cb93f5199a00cc9ff86cb1ee209ec66a8d1319d6079c76f410f809e342c00381fb1a1e2d2c6668043021e07dc66a410f800e2d2c666869f072a0d245b792c9051209ec677812d19d504161c68c34809f08ac0278249024231d41238007020a03341d181f91a264f6466a915500a21d3c77981df054e043c09acccd08ba06e2087c0070692436425081b8820b08ac1248121048e001c1a4922303fa50840f38ce1141204d46668b09000e0d249118d0f18ea15b45b781db11ee1d3c3b781051a2648942508151021e11dc68690f3222104168008edf1a1233ac08282e124be33ba09ac00705163b0a090c0070ada00cc0fd81f700be4dfc6878cd5199a0a2c8c48585024e1d3c6848ef308ee07841548120809f340411580070692091c0278135113a04ee0518b34803f001c1a4889d1a0215b40198c7500a6007a09ac0070ada00cc06681fb03f2344c63a8cd5051a0e34857404f892200cc1c3804f019a0eb40fc8d1318ea10ec858404f870e34040038349076607dc66a8c630ebe1e6c8e340338066001c1a48b6f0ada0b4c0ed87570f3604d40278d0a826b12e42588e64809f013c09a80cd000e15b41a48b6f00660b4c0ed874f0ede0b340fb8c75029633340bc83b3200204ea0bcc0cd1a1e00cc169800718ea052c666856d06922dbc0ed874f0ede1c3c16684c708c643946808347027734249ae830519d5013e09a80cd1a1e001c2b6834916de00cc16981db0eae1e6c3a78ef3059a33540fe81e51222013c68083a5238e04ec2d0937f098e094c12791ef12a504d6019922503f600cc689869b1a164894003856d06922dbc16981db0e9e3bcc1668c750296040666681350b66001c1a489111a020e8c9ec90d909421552019c1011a1605e40668d0f0066001c0ec885f04b209e413d8ccd080633ac0218c1109b107be26391ef0371076600380cd1a1e1d4438990df1a02017c1d287570f361d3c3b781f719aa07640219063200203c46848157169e33ac13c834c83b30e940668d0f0276001a0bcc03303f6343c01981011a1605360038d130ad200fc146886d22661d3c3aa8d0110020e9409b834708ee33542518121886233aa019c101000e0d2463a814b199a04846879223029a061400380331a1a054492f8d1282a30a3422b873e829b001c1a492230c1633ba090c1211a1504de68980070692342425091688243033468991550eaa2004003856d069204846758f7308ae128468689691a020d2c09ac1f919a904860668d13051a207c14b8f950ade33bc2d9913126a104060a88c75029e33340808d13000e0d245b78043004607dc6878cd5072a157c964843904f2433c6844101800e0d24228815118ea2dbc0fb8cd50abe07ec6874007826a342c09b8ccd029e04dc66681351a16001c689894b0eae1cf460284550241001e0118137199a343c0bc814d0202001a0a6c137199a0a0c1488ceb03b233ba003c1ef1a2233dc09b8ccd007604d46858f2d029a1d3c3ab843d089e1e7c39190e3140234246868c7500260f6c1cd88d527e6341c00390c083df04dc66681351a1633dc1f38d0d0516113c080814c82f3343c2b08cf70af204dc666803b026a342c1c3817900ba080c014869f029e0a2c038911b09260404196857d19aa053421e936f0a1635f468441d981c633da0bcc1791f29056e0ad8fea82f333dc2bc8137199a04d4685850b19d603fc141814d087a43ec6844137800a00dc67b8137024504d667b81ef199a04d40668d0f0ac233dc8668c750516052c0809316826b344c67b81351a1205e428983a7199a252c3a787bd0dd505e667b8d0f02f207c413c840f180905e6689817919ee20ac0ec413599ee04d40f882790b5630120f8cd131a1e05e467b81d983b233340f7c005024600dc09bc1f11f2904d667b8d130a260e9c8619331199a301463a800f0026252c86b874f0eaa34043878ef3100207bc21892a90c8a118c23c8135022633542be858920d63c3c153813704ee116c7978d0d0a46132a0f7c3a72662003c86b8d010a2633342b58ceb040618bc68888351a1a0f6c68385bd0a2a04d466a4137870e048c6668d1319ee05e468793310026252c3a787bd0dd6342409b8f7d0a92044a09bc387024633346898cf702f2343c4a5874f0f7a0a542b5875510021bac684879f0ede118c0f7813719d603fc14390c5059a438209bc387024633344a5874f0f7a33dc3ab82950dd634240bc8d0f1a22)) (q (ReplayFast.packedGroup 6 0x492016c9bb16a600b45a1407d80fa4334a0f410385e6225203ecce51fce0e3c49a406587aa0a92019d3fb088a11746ad4027804e017401985b300ca009c02e8c271d66289c04c822300fa38a40fe8099008222ac1258e0b13e101960818065004e01740fc8eb3044638a2081c02700ba07e48974065804e01740fb85b304963acc5138cbf21d206042b382e91ac23804491814b01fe4c5a027c1090fc5009e125805d009e3fac013804f00ba2f640068181030e1d4c33c8459120e1e743ac885e804f0194027802700ba15841a483e90af22f6410d8679000a34c4081896f21f63752081c34900ba2f64002802704360a2c6984065809e009c03283df0436040a08fd345021f060478f410380ba2f641a480270c1a00140c3810e80cb0194027802700ba1834006803f17b2086c0c38102821f34c46ef8dd91ba616f42f141039bbe376435d834280cb0e1c02780650692048c013805d0206061c3a98859040a19e2081c05d17b101962ce867d070e3e4c013859d043648aa027c59d00ba309c129804f013245d48ed93dd0a8e01941c3810f03ee04d408f800d0cfa4a3c62892b1110e00fc1cc910f068e11f4081828d035a14cc63e8cb9059e220208fc38722ea43a400a83490246047c09091fd1816207a09ac2ab009d043e02791751876167402790e922ea017403a81210a7e4f7401381fd23fa207c95782232836061c86583ee80cb1674027805d013201f48748c2722ea1e5c382853f0b764f74013900b00ca01d40908135021e48d4111855105d20c5c56a80b909220ea450f4135804e1584306860525c245c43a787570ea236946938c870f7a1e6c38989190b4a003429b83e91b56178c6008db121f6369a090c27915aa490c1494075977207f2032c59d009e017404c807d21d2309c8ba87970e0a14fc9ee900b04a600540fb810f07d248d408f824300c20194013859d0ac21834302807525c21d44111871322c238746568d5317060c5c8c184f10fb5047e03483b5221d043e02e800d07de3b0c0c1807584f23c7c8388922809f0404013404b86ea4a4a017c66d04f22752016c70322ad009e2ce805d184e013c0068027005a01d46608031005e358c0918005006e012c12e839d1f2a2f641448e7f068a026403e80d7242646ac4b9402f80ba01d4660802d004e013c0068561005e043c6d74075805a0174013804f001a16741d490cd03ee048c6268f1f1f2e36ba016c05d004e013c00685610c1a0e1c0918d63007600b466090cd03ee3adc3c98dae805b013c006802d00ba013c1c381231ac6009c2b08121023e36ba013c05d1d52013c00685610c1a01d4660839b04a24d6c013880d0eb248540828289000a00dc12e407580ba3aa402785610b3a18340fb8daf0d3e16142d1880d0eb204140028166809f158402e860d007e013c75483950d3e45ac298404f826a01d41a48253009e05a402f83a51369013e02e804f073207dc660404f809e04d602e8e7f069201d4054859d11da00fc3068962824f06045ec404f80ba01d4034804f074a049c6b18047030238ac1a28782824f01746608561051644d4a058c6a805f01742b0802f1d6e049c5248e7e824f0e74a03802c805f017462c84910c1a252c4b28751001a1c4c8b08e7f005e2424750412180da16741c3920707320d1c0068ea1280e187475b411f80ba01b42ce810f070e481c1cc800d280e3adc30e8ea106be11dc42484c0821f16143068c5c805b017401680338b6644ba016c05d006646941a48f95000a001c1128d6302960a2c016860d0ac2217c06b87570ea239fc39e871326b63aa4416811f1d422dfc701407580ba0d2412585ae809f094401340338b6601740038033070e013c0068123008a07dc9c5805d225e158403a858500ba18342d1880d0eb20404082d1891ac50406112800680eb017489783870d3228045f2404f80660d2444e805d070e46c43128705225e0e5402e805f04a6001c1128ea926fe358c2fb8459277601741298ea9019e13046b18477088e3a82019c05d0c1a001c7ca912f03ee4e2c2c28a9b000a01743068561044a31746b1400780e231d40278d13003e094c01980070692008c6878075113a0e5402f8d0b26fe333414581271a123e342e14075809e344c00f80231a1e01c463a81f719aa18347d0800680e3013c689806d003e017430680070ada0d245b780331fd6008c687922315fa335448083f2809f0a340278c75003e001c03a88f700e101d60278c750c92007c3068033000e0d24228845d08ae12846858ccd1a1a05a408291551a021d441a389690e260e1c68792250a61013e0278d0b000e0a3403a92c11a1d01d62d9801e80e316cc687404f8c92007c2d9810e803f013c68980070ada00cc146801f00e203740fd8c7503f201d40288cd4803f001c2b6834916de013c689828d03b61d4438987550ef6007c0198d0f244a4b0486f82db1a163404153810f203901c603881fb18e901c6003856d06922dbc0278d13051a076c3aa877b10021d5c3cd8033020a467c6808d0b074601c416d8137068e33541548b7f19d501c6003856d06922dbc0278d13051a076c3ab879b233e342c038874f1de60b2c0808f1b000d01c609080070ada0d245b7804f1a260a3401980710d36489468581fb18ea041468083a3009e344c14680070ada0d245b781db0eaa) (q (ReplayFast.packedGroup 6 0x355a06eca2b16860ef45a6403f8aa224ea000c49100020374714827911a2154470c8e311b2600fc21c855e800303740fb8e290aa201fc2b0869f01de36249f192c9100a000477981e5054e0aa476f8dec81df00fc82192c90a0503768688279008638a42a881f702ae01fc2b085511d8636246f6869f27c60aa4964880500024e4a069c5e10161015e154805703c9032e12a87b321d102ee26593a88167089c83640b1804e01ee5bc813114722dec32981ab05a60b345658b0d063208b47b08b2720ae2dca03bc02303f901963858de680530b0c5128b03058a2ad200fc06504a601dc00680bb003e01ec0588029019608647619201113e48aa058c0bb049201dc2d7407b84f201ec3368f1e80f7019405d824904a6007c146807b004620ac9a2940d002208648c68dde80f70a3412980bb003e01ec1128eb701963e9203dc28904f602ec129801f00ee02cc112807b030a05e4014815b1c0501ee03b80bb00ca0a240fe80b304f601ec6f780b11dbd02ce0328cd125e101ee03280bb00ee0a2c14682891902330c6688c9c80ef02cc03d80d300ee008c0fc8f1f01b901de129807b016603bc1458249049e02ec00f859d01a601dc11282190f5e088430788131e821df407882a304ae03d44f283d7032a0b8c18b89e281eb01dc30788131e8201942f98231017e072c07d40f193e6277c9de85f3033208c2077c02300f5037603280dd1902349c6b280510e3102ce12980d300f615cc0328a17074e02cc8b7801f043234c40658bfc816703341d3857300ca052c0d2916f00ca469203dc0d300ca09240fe807b01ea03c403280f9009203bc07b83e9016640dc081814b197e05441c38205280e330a081c753044645d48748d3d0a8e0bbc26a40f981f203c207ac06501960fac5d5814b10c501ee05d807b01a603d47f5407b80ca07f40ee824901a601dc0ff80cb00f617cc1178f411026040c02480ef01ee02648ba90e90a8e058c26a410380ca1814129801f17fa01dc2f980f91d66184495f828b18cd03e6129814c80f70194065824901a6094c07c801f225e4694065807700f616844f6407b8ac2037403d871f0ea2089408240f980ca07f412480d3009203bc07b809922ea43a42a384d50362040c1778923053e277a07ac06507d605a2078c0650cad034e06980bb000d034e0548349000a1eba043c023023d020e48f85390bc501fe1ca800c80cb021c07a807f00ca07ec03682532622141c1fc92d30aa6228c06988e523ce221203fc08701e203d407c808300fe09249dc849b09924c1c9ee93048107094c04380f5003e0194006807703f601b4041807f049e0924069870b110a106c54f8b090f2a17cc45788e513fa246c0ec8c550432032c7d28dd72582376a07cc08701ea03e403281fb00da094c127824901a61c2c44291cf25a61ebc7988fea80cb03c40eb80870996074403281d701ea021c129801f03ee47bc24d893880cb075c12781d501ea01141a4808704a627c420d8953153e01fc09180f9049222bc3ca85f300ca076406583dd0762080a0ecc7af0602094c00f808703f644bc49c85a1096a4b4468f919b1df5075e07a824926224eac2838f3880cb43349d580651fd505460a881d5810e05e6127812482a3034c1a4815100520fac091816987ce36f20b3c223193905460a880ef205905461298bed003d0536112801e81a7034c09bc3530019034e00680d3026e0544014814c82a3093c59a414da34a3b0c0c0828b190104de12780871669034e06980f50f5d034e64e860b001902de1118cc0816338a406e8c6b1a7a2c8c76c82b3021a02c406580bb26c102c617c8e2b2356089481a8006811b3d146604077849e01dc05b82531766254c09b808d035602c41ac82491fd64f740eb8253003e09e406e92c32642492c4ac91cd24c60542058c25301ea01241ef907b016622a45468e6126421ba43438959098e41d4025408d826e094c4a98bb300ee09240a681d503da034c04680ef009202c2046c08704a6053412480771766254c0f680d303f2075413c80b701ba007c7f592c327ba492c8e6808d05321bb40a8c225252102360a68253049204dc03b8feb12a62ecc04392c3069207b4069808d23fa072c44a414d810e0e1c09b834904a62ecc03b81fd00460e7c1d384eb234a3e545f292dd011a285c8584137801a094c4a98bb300ee092405b8137035605340ea81f903ee07b421b847101a5053612491ef029a07f42dc858d098e0c820a6c1fb01ea22147f593dd15fd04de129800d176609e409ac3871d85034e3d78bd901ee03bc874889b109e0a7a03bc0cb005202dc1298bb312a606ac84781350f5e3a1c069834907ba0f9c09187791fae080c93182991f4a01dc431838502960bb2069c253005202dc4a981ab1766423c09a8e87003e032c61e80d3110a07dc041807f0a9a498c42d8dce826b00a412983eb01ea03bc83d813503f23f544a7413583fa0f9444340b78a7a04d405b8029019615dc06980f503fa15dc06580290a8a094c4a981ab03da11c47fb40d384a6007c4a981ab110a30f49dc9102816f14fc1298249016e034c1078317176502de29f82530492034c2a28feb01de02dc4a9413584a609242a285730ade16d409a8953026e3fac07780b7816e02c209bd3dd25fe0fca09ac95901a504960728b348243011c1a241098016) (ReplayFast.packedGroup 6 0x64c8ef82730066006c1c0889d1589028606d85770ade02e49a29263113a02847b0930f1539036e02e80b92262045406d83eb26c1045602e848481b7017485b80590efe44c408a80b9268a498c743889d040e2b0c050807b26c203147b0847f0152181c7f78ab08173459c02cc0b90026016423a80db02e3148c7f040db8172206402c89f1166a498c44e89c50b16163c15d40b991a2016405c8003091902e602e805908ea20ac0508e8711390286009849100ba175c03d820715924ab4561405991a20e1c02e848510563b0c05080050405004e00988d100b2036c1c381f902e202e40d3820282e3017406d88d1090905ae46880131055036e02c889f00264c4423a800311a20c8405cc82b0451016646880b90027017402c8013216e09ca014c003138a07f2009c0590026006c02e802925a607d2014c24713e1004e06d8013264e01640c9810d01b60c340fe8023066e062401440dba2ce01644f8805900ba121408681930662348c0bd805d2622167412383ad274e47ec52288cf055643b478f8d4280b3017402c80db048e05c40b58013004209a408c810d115619b436d848506620e0c04f817b03f60e7c0c4ca171d1105c602e82b303ee4d048b388c1066612120b5c05900ba036c0b5857510ea12120b5c05d01b6056413a9131032d056602e90b681b70164468805d06d647bc1288485216e0b3c0b880db0aee0d5c92d890281b7036c0c28ecd1ce1036e1918e7080b34c44001916700b20fb41f280db22e613f48f787fb268a21dc53f4059a2ce016206dd1670006036c1f683eb06fa07f494781ed02b243540cb8d1c82b335447558e3b1ee2394206dc00307ca0fb41f580a900ba09441b59353245207f403b806b0ff61674190824d00f6072c5ad816b16c50166001805d00b2172c0ac80db0b9601741088019004207220acc05907b2172c7cf800302b207347418897037905662e5800300ba094406dc8f928410166001805d00b2036c1b58e8703f9036e02c800300ba073496990b7138a07f41588a6b0366036c0cb914681b7017485b8003048e0734966818911a60f9c28283011a3a338c947838480b3000c02e89f1048e4b4c85b89c51b6607f2001c00300ba42dc7b480db071a07dc18684cb0006017485b8059059e09cc8f7849b260901660fd84cb0172000e02e81fb0996000c60492ae80071efc02e92d303f6036c265800303360a5c091834903ee0ae40ac824700b231dc504405980b241fa0acc05d0632094202cc05f06c5000e02e81fb0996036c036805904be0edc00184ef07ce0f84037841102622e640cc82af02b10ede02e80c921e24f7c128425f80ba270c12f81f702c30c64160405980ba4b4c0fd84cb1386036c8e783b700b21b9412f849b050e0e348b1930480b307ec0b08059079a10821dbc00307ce2274a09416180ba07ec06490f102c217a42bb842082f73c7c9a1416184a207dc20040db8f7e036c0fd84cb02c1036e02e84cb03362a4406d836300b2385c1db9345094e05ea211c5a125ad108644e80a11e3e3b0a20dc05d06d51056958903b051a10fc2aa43dba5163462167c945048e448a142c4f31f85027e04f83db239509be02e85e924b63c2212cc255037906d647192a907be3f22065c003027209bc0da4003800631842b080031d723c7c21080cb00763cb43aa88010eae1e6c2b082cf0ac63a8412c800723920a14006814f27563a6a12cc3eb0bea0032001ceb91e3e35946af8d611ab61574220882110521ef43ac8f2d04b2000c84f800d08460f7c2678d58881b3c7c40f840d036a3582206cf1f103e09be78f81390ac21a64065cea312de3ac200fc01f019500b600f802c802b005413743db802a22d21eac01f1c210f4600f937e819f007c06743cd803e47c21dec01511950ede00a87fe876b007c26b43b1802a32ca08dc01f0235027e00f809e875f005458f43ad803e48ba1d5c01f0ff90e4600f87e4871f007c36b438d803e16b2030c01f00c1066e00f819a8713007c538403d803e00f21c2c01f15090e0e00f8bbc86f700542064377802a40c21bac01517b50dc600a867086d7007c9b74363803e418a1aec01f27d90d3e00a8f7e869b0054243434b803e4fc21a3c01f27990d1600f885c86870054940433b802a2db2195c01524210c3600f920885ff005447542f9803e2722177c01525110bae00a82fe85cf00544a442e3802a1752170c01511dd005e00a801685bb005446142db802a22e216bc015116d0b3600a9386858b005445742c3802a22b2160c01f26450af600f92a6856b007c4d942ab803e2672143c01f23a50a0e00a882684af00544484255802a2232129c0151115094600f8254849f007c4c5424b803e2642124c01f134d08ce00f899e845f007c4d84221803e2682103c01f1345081600f89a883e7007c4d541f1803e25fa044c01f011100ae00a802a83cb007c4c141e1802a15620eec01f132d076600f89c683af007c4c441d5803e26520e8c01f13ad072e00f89bc8363007c4e041ab803e261a0ccc01f139d065600f89a482f3007c4d64169803e26fa0adc01f12f9055e00f899a82a3007c4c7414d803e263208fc01f1301041600f89928207007c4ee40fb803e276a07cc01f130903de00f89ba802b007c00a40f5862a3b5c01240f19eee4d541b8927481df35544f48389072a))))) (q (q (q (ReplayFast.packedGroup 6 0xdf2067c3a9008a033c1b188e92651054e55a815307f6006c0138abd1582178433692391d6d054e0138abd0442207c0aa8ab10b42057c4f989f1037e01cc25c9353156e04cc0bd90a102d61d0c41981531112112455a416b804e05ac55e417b804e2af43e8816b902246e4560415f903e009c55e822114ce1e9c4f94155804e2acc4f8825100c7182406c81e7210610449cc82c100c602947f288bb02aa16d4a10415583c209ac195413d804e0942078cc432329027e02e809e81d30554014406980d203c206dc05d2261034602e925a818f017c1e840bb80ba4b4a05cc27902d5029e00193ab2621028e60b8002814316cc1d5403d852a247a01ac92d08ba13b2014d3110005005e00692b121761114418401399fe08646e640038142004c02e92d3002e0c5c0b1922d228615dc2ba856f090a00f400181fd251e28240e682d8802f028402e801704a20c6484086d90db6073485b8013227e00a41f283ed017a02d47ee940504a610cc01e848a8053017485b80a1002e094489f831921021b6c0e68013007a00a4a028edd05be4832014c0a100ba005c1288319216e141489f805d090a0284009914501760a8200bc2470142004c00b935300ba42dc89f9144802f004c02e9353006a42dc050817f030a005c11b918b1fe20a8a00bc03507ce0f840c283ed0026005c0db813d0686029c06d8a8e802f00d40c2801300ba4d4c85b8d0301aa034411d8029070e028c1f380a104f244fc00b80b8814700d4681805d00264d4c27785d706ba16744a98a9f20b60ad201ac2470026028405180c700ba03a492d92d305de17a42e4803502f625dc050838704f2057c95482030451057e009935301420e1c13c8229014201740af829904c105ee09482c30256240c0fb81e903f20ee41bb83eb014d00d602e8013014203a42f485c90f7e00f418c870b26a6230423c81b907a6126401a40e98aee0e1c09b80a0818f028c014823b047a000c02e90b7014209e400980c701d215d42b7817b08260de449f8377094e003411484151a2d05ee050827926aa00340b0c89d1d8503a600180a104f201742f481f90b92221c11440c780ba42dc1a483eb07ba11d4091841103f206449aa83190532106c87b827706ca3ae409c80fd034a049487382ec8147017489885770429004e00980a080cb29841858a1c8027017485b8012806b1efc15283d30959004e89f8013006a017418c84848027004c216913f0986000c01a80651dd60f9c75c8a1714350196001803506fa09e418c82a5251e3b0c091403580ba094402e870b00ca00d485b92d3004615d466f842b2262230434581e710b6420c28488bb27cd019602e870b00523e8c85b92d306d6271434588c10aee167c504402980ba4b4c0144035806a017496990b70e160194856836b0aee33c2032c03500ba4b4c85b870b018e01948b180e910b6028a074c8bb03fa185c4818357017a4f3a032c03500ba4b4c85b8065198d031e01a805d25a642dc38580e901471a2c46080658aee1314051403580ba4b4c85b870b01b2182483f837b0ec215bc1e78065058248a40fe80c7006a216c6f3406581b2182402e90b706f614fc83f801300ca121418b86b482ab01741ce8d38814715bc93440138146004c08a850500ba4b4c85b8cdf059a486a009c505014613140aa920302aa2584009805d25a605ec3bf86b30ade05845e9417b82aa0174969817b0ade4d045e9808501020f2c19d417b80ba421c2f4415580ba42dc1ee85770efe486a051c505014615bc02e92d305ae42dc1b9921a8147141402e90b70146171c2e4921a8147016402e80a3000617a42bb81fd1f4600342df83528147000c02e825100b207f47d190870bd215dc44e80a281b722ec0014065848e079c03240a18026016402e801b2532027a03dc89d01710166336805d00263a1c969805901b6227403d92b10996017c2e1850706c6103203dc05d00263a1c02c80db216e01ec05040db803615dc1f583e7271a300c13740a18922003444e855508ae111426584c70a0e37aa03dc0131e3e20ac9a2840f000a06141da841480b30164103881f00ba01ec0098491014223f456480bfa5562da2050c05d00263a1c969801b09224c3c128941b20fe03647e5831b23ce287c0e7885280b30174969801b00260164128907f01b2479c78f816f2689016647e84cb0025006e0508577001a006c02c8ec281730034019917680b315dc2b785410a7a01641c3889d24c6203a00dc0a100b2459c78f854123be04342b78aad00b2006c8b38f1f021a01740fe836b0566079c1998593111d028602c801b22ce01742f485c90172028478f40b980ba006c02c85e90b92028402e801b00b2459c05c83331182496c00980bf07ce003406d80330aa9036e08c8468817f016400d805d0bd2172405c877f1fba2064198805d216e47948b38013092221d40c581191a4602a475c80bf04e204c412482fb15b502e602c801b22ce017489890b70bd217243bf925b0602004c2488251246a028478f80b927560fac1f392cd1806073c1d5908303260cfc0aa40b980b2006c8b3801300ba17a42e480a11e3e1dfc91a83010922175c00680b90a0e4aa401982f915b62b846698ab481730fc405491ed1d720e22050c40f03023bb200dc0b900ba121406d8577001a15bc02e90b725a602e49a280590142) (ReplayFast.packedGroup 6 0x30bc491405587c60f940c6896b039a015408c8c3917b1015604d88df03ee04f483f85cd0489013e042808107520e1c0c4818121fe19b46f88228807b00f40c08183003e49c201ec3a9070e00f40068ec3030e2f0201ec3a507520e1c938800312be00de09b801a802f0034761828b0ea5002e0058017003f1efc08a40178052002c00b83eb0aee036c9b040178006002c7b08059002e055444e80e4802f0164005889f002e000c7b080e4802f000c0058f61002e15dc1ee80db027a02ec068841102d5005e05d8059002e473c246401784f202ec0ac800300163d8409e800d0822102c2048ee7059a0a8415292a9018e005c2aa400b800623f409e800b070e1efc00f806301d205641698228803f006c09e801f06920fac2bb83e7000a05ea00fc01b04f2002c1c3822880170df43df800b027a02ec00f81f7014e48a48e7889d02fd007e02c8029001604f402e80e5113a01ac23b80171acd002e014813d06fa5084143916305d2078c26383b527963cca004c3eb003e433400483490c0a00142bc8bd9179a02648ea8241009d002600f90cd07d6002400581671981002e004803d003e501c1c3804901da433401183df07d6002c6b18eb31cfe38ac0a5829101ad002e01b8d3d250a3872004c03d003e501c1c3804901da43341ef83eb00123a546ac8cb5250a39d2004c03d003e15e42858049124603b4866802307d60cf40048cc1197e32b42b385bd25c2160c3ac82010e95002600f85790a1600f4a038387009203b401183e907d602a449180550016002407e80570ac23cb4794874f0eae1d44387879f0e461c4c03c81bf0106484c5f490e522c20ffc1fe84630df2457c56f934b1ab64d642678d5e8107354c07f8df880ab0fac02a8e7f1aa6159c1b44055867a0fac054805300ae158479692f901ae484c3a781bf0e1e1c3402a90e50122039c099872f06c21f3c5f78c4f12de428202bceb3252a358201ec01f280e012407690cd0af20d241f483eb000a2f64050809910320ef201bc0a904463a547598cc11cfe15842c180530512446c79481db01ae1a740df874f0ea21c3c3898be90b4a3c441fe8ade803f0d241f5803d1d6e007c01b80050246088c12e401f807a015c1f583e910b208d400f4057807a0f7c74b8d6507d20fac75b82231c5a00ec78f92e10e9e1d5c779879f0e7a015c04981091bbe3ae40be91db003e08dc428884d022e3f742174057807a36c41f58eb707be3a5c2de83e91d620f1c1e284cf07f63a8c1af81b525de3a0470280571d6900f61f58349007a00140bb816d009e23ec0908bd8809f144c1ef80cf03f900f61ef83e900920fac01e86791d5e357c04c801f046e088c713861d10a205f462f8e9d1fba094c441403d87be0fa402483eb007a1d4c6ac8d630132007c11a823704461aec6938d3d10a205f462f8fdd04a609544418eb91ab6133c213827f0b0a34dc09c84eb1d9d00f61ef83e900920fac22d8bc9052a252c3a787550f3e200404192ef007a3a547598145009e05cc05a817d17e2468c07e8e03005623ec0da403d88b60a544a587570fce1aec01e862717e248fc27f408388b600ec14a894b0eae1cf4084875510021d3c3cf861d03d63a8462085bd078e020c2b183c509a217c41e441458262316433086650c961be434685390c56380c20f92a90be205120f5cd590c3a3a420dcc35d0429028605081b900460ecc011813d284207ac0be8bd883d701dc16f8049016a00ac07e82c500460bb41b28579027a07aca1083071a460bac18d8279027a50843a98a27011a15841b4436582ee062444c41b981420e1c0dc8181027a4d145ec94210a2608a20dcc1b9070e028a0dcc13d01420e1c1d383e92842289c33c88590ea6023422d918281473c7c11440a180060fac05183e507660fb4066856f12be045406d801b03020a8c21884ad03f2000c40c8e83014206b40db852d0db60afc0dc435d845e2bc448e8ad686a73c5c9f542f583aa178412540d381a606c2169cb4505ea3c7a0d8ca3d06962ddc0d8903f1ec20c4c56682d316f906c659581b106962ddc058903f0e123d84180824715121e148468b7086972df446c81b101624aac54480f3848e03ca032c6db1519009e013806480c7009c031401f804e007a098c02702610d1e01383b08237009c08d4343804e347a19fc02717410cee0138bb2866f009c356432b804e24ba191c027071d0bee013862285f3009c1c142ef804e0daa176c02706b90b7e013834a85b3009c1a342d7804e4f62167c02726250b0601386728573009c62d42b3804e254a157c02723d10aae01390928497009c1254275804e2aaa139c027143909be0138a6e84d7009c4f54269804e2b4a132c027171109860138a3e84bf009c52f4251804e29620bcc02702f1093601389fe847b009c5ab423b804e2bb2110c027142108660138a9481f7009c07d4215804e2bd2108c02714ad07d60138ba883db009c51441e9804e29820f3c027175d07860138ae68397095415c4033801a4a7401941c980761a7c81240dd81ba03da0d2c14118bd066e2db839b1255066617482970635065e6e1814f0115064e04c826521d1062605a837682ff039402c405d80b2000c02e83eb07ce15dc9c6881904a205ee06880db02b2000c0e78c030316420c833416ba6aa49fc122415f87d6001a0aac023022a)) (q (ReplayFast.packedGroup 6 0x1964254804f04f219b4019805d01061fbc02b92a90f92105c048845f09ee0212048c11d128e14147584057858e367c02b403384f219b4027811d0a3200cc1638056810712a40e3933b0caa07a202bc11f0442285427b92bc80672f5478a84cb002e0e741d18032809f12a432c804f00ae0d1441d87ef0fd61f243da8461058e105c041809101270b4407c40918a320b4450381ed0d12050c5ea8f1506b6132c8ca92b5144502161688a2c810712a428c84c50cb209e43368eaa80af015c02ec1d5009e196425486fb0496146c3f687f1100620448db40578cb212a402781c710761fbc163805700ba088202bc04f257a015a02ec7c908c2105c13c866d1aca100c28c8eb11d56132c262868902862f5470b92b5048e0f5202bc6590952013c0e3883b0fde1f242308417058e1fac3da82790cda359428c8a151d62061402b84c5012d015e78a868902862f5426592b51485013e25484f703aa07a41688a2d2556091c4f7403d809e054c47e803c809f015c196804f13e2018c09e404f8106013c02e89f6809f021402780910bc2101a048c81f065a0b3a042c30f010701745014057903e015c16a8a0280af015c02790410b42199a02bc04f01620934039821506560db4137404f807a3f8438482bc807b015c027803d02a6020c10a90850261020e027824c807b013c126881f00ae091c027817904de030c0e391e30fe21cc407380a9007a01660018f94809f024c0488057009e0bec11781c70dfe280c04280eb096a40cc1138f37010629ca027c09100ae08bc0e386ff00b23d3c8198a730fee1e3c3f8873115c2024c50184ab009e2bac04d8ad7267241fc571835b083211ba04dc22f0e221d94041404f812208bc01e80570006013a02cc09115c208bc02b81c70dfe00f4001827114060164255903314e6013e7e58ad70372101405483bb009d024e02b8091045e071c049809b25562c5c5398ad71f9609c204dc0910149024e04f80570136071c37f8f4f2066207c04980f314d1027e02b809b1e9e413c2f885eb0da21b4c0e386ff2066024404f86ff14e62b5c7e5933920fe03645758ae306b61d844d783bb033a136a04fc0570136413c2f881c70dfe3d3c819809114e62b5c99c81ba8137024411740938966108a048c5e100ae00f400180911c560c3c1858153012608cc0e6809b013e070c0f8409fa42e2c5c8d68fb10fde06540ee86d30f9e41fc06c933906b6214c09782048137015c0f884ab0491024602b8091040e07c42f086ff038621e425a87f7235a1e3c0ee832f0105024e0018057007a178471586ff038e19b44a68eb71e9e40cc123923a8123178401e8057000638ac1878153103e21dc04880930d7e4cda049c057103e21dc2d080be8123207c02b81c7083a416c91c8b24809f14140b2809f032100f601e805701220854180831504ea1a9c0bc813111ce207a01ec093045e024c02b86ff007a013c04883310602000c18a8aaf048e29cc3c28fff20662bac054851f02ca13bc1e5809f0315024e048831500ae0c04049905901360874553409b848e0242049c03d00ae0c042f08091062a08cc3538c73049100f60488057038e05e418a822f007a091c0ee404f81220c0402b804f02f206542f88315045e08cc3538e4909ee0922027c09300ae0c0404d804f15ae4164567404f8136013c054805702ca024419880030a0a062c04f83bb080a150c2f080a580ae280c25b881e813f139c2d583f6809f026c048831500ae071c24e8aaf1ffe013a04dc091062a015c180827504d2085404d84f70261026e37a80c50d4e071c28f906d1ef61fac10f8f410fae091c137409380ae071c0488301062a024c13a826903c20854353815d018a1bd485384f3213a1fac836821f0ec5024e02b809315ae0a1456840938be2026c40e8093232e2baa04dc0570dfe071c3f982710a3d024e06285f100ae1bfc0e38781103a465c7b7861311922abc2ef85db063e05743548fe91e560d4410f86310b0206e407883610a761a4423382ad0cfd0246180805702a61d943c687f3160e219c02b4085869621e4501405989ee0efc50140579e02015c02c8af1047607cc41b8faf10262aa47a0908102c63d7436c884a80b3016418a8aa880b308ec02c8af08107091c0a9407998220d8a02ec2d5103d01667d78057848e29b202ac3152745013e1238a72807b3ebc119403b96a22bbc58d40379ac2114c753401f802e4abc78f801700520e1c00f8037007611348bb8e6680774a7c78f911b2592329429b81f70eaa34ac5888db6806f007c00b838707423aac7538e791aba00ec540401f806e007c00b8029028e00f478f881f054a0c640fb83a11aca0e1c09e822b1aa6349c3ad8a80807b007c6b04037803e359478f8017103e0a8c0148147070e00dc01e91771a9900f640f801700520e1c8218d4f03ee34949648ccb0eb6086c11581931a5d00de00b80290af63c7c40f82a31b324d1c04281f723de238c06490f1120a04f200fcf1f002e0e1c01d8037003e113496481f71a55007e22a83870742007c75a4037829e293200fc1c90e9207dc1bf4017874a0ea41c38017003e0fcc04f8036803f005c1d283a9007a007c66d8243014a11ca01ec01707520e1c0068ec300160fe47f5818500ad005e0408085074a0ea41c3803d07ca0b6c162804f00aa0034761801700af) (q (ReplayFast.packedGroup 6 0x340c7dc828703f6004c8f782bf04da1b8437482450e3630bc7ee8435019500b6012801300d22a44019809f005a1254186863b04ee058c3a284a6805b00bc0348a91013e00cc31d8041027a004c1868287005a460437486e31156505a016c02f027a01a475e805f20fe2a4404f81fb00da0094005808b007e025c0e7802d185a0c3c5d64097827a035402d8013100e214c0d48f8b23de0c0c06e408b80d23af402f81fb004a002444e406980163e52017c247004a23f4017809700d2022c54b8a9313da1bcc07540978152009447e802f00d202b4055808b152e2a4c45989ed0de617840e38c3f096a06847af87eb1f6204740cf80c10efa1b444698a7d06160b9482c80ff04fa2faa045c02500d2030c0458073037e1edc5d686ff1ebd022e52d84a7255501a60e881570206013c2f08e3c805f07d407d821901860b047af8026804b02c401781b1024a1c240128b29048e2a1c96a81a280b30a34276404d802607f2017cb6716ea05a40e389290162034c0d884f720b63eb420e85ef0bda1574327900880372cbc04540138016004c3248097015e02ec0494013814e00bc7f587bf009a027402c8411003609e404d815f014e00bc014801300d2341409a837d1a420e2c761409d8136029c01781f903ee02740af80b51a4231e400983991d8602cc78f40b58f7e02760fb8059027a3d8438480a7005e0134276925f184202d413c8299013a3d541f98c3b1f1a15e41ab839d075e0d1a04ec0a7005e07dc04781f919ca500c04e40b5805e029c33684ec814f016411a80af027a3d84053803d0cda20aa04dc09b016700bc05d80b3016902ee02c823505ee04f205ac02f09da497c66d40b38f7e3e9204dc0b3013602d4057c059046a02bc7b0813c816b00bc3df89f519b502ce04d8033015e00bc7d240af814e0ba415b91228137248c04d40a58cda024a04dc09f007a029c04d809303ee008c3df80a4814f08d409e8313056d0296641802f125a3e441a98cdc8137027c01e8203013604f418982b70785026e04d8059040600bc04981f70046013411a8c21014a104403440a5805e023c672809d81ae24d204dc203013604f411a83c281373d5402cc059013608d409e8315056d016601780588137000c04bc02f1fd5022e24b9196805f002c017808b009a47ca017c09b00c6461404b809b03ee008c0458f610006320c6df8c89013a1fa4017879c813f0a7c140803c8137025c3df809a813b32246df83991b8e38a410b8de881170fac04e808b013704f411a8bd88117027404d800907d20fac031824721d20dbc0cb8d410116113c50d409d812e00241f58023013a018c7aa82b7013e07dc05280e31b3e291491e40a58af200248878bd6813f091c04ec049012e008c026813d05be0bbc0fb93e71402012400482c905e205f405a825681370fac041813d046a049a04bc0970066020c0fb81f905da0b7c0198177021600aa04bc1f703f2025416f82ed0302317c0498111005702f405a802a812b0c64042409385462fdc01e404d8126025400183e507c20f7440c82df03ee01340e782e0812b02541ef800d012a0f8c48080970136116433c409b812624043a94097812624042fb8752812b24047f540939202002c0938fea812300cc18c805c810b020c02e405580aa020e030803d0302020c086866d1be1020e8bc8061808e018c0e6831921024fe40b681290db6000c1238083036e025417f8283151a0dd40308077228a0ca42a785410c8a0d3c52284c50b89020e094816d0306011c0de80b5050600ac12988fb148a131404e807714fd01d637985e11e75018e18a805680bb3c7c01e4057848e058c01286d905fa45d436d8057045a46ac01e8ad502420a4a02bc163004a1b6417e824722ea153c29f854727ba3d8400180f5039a21ac02b824702c6009436c82fd22ea30ec0194057830601d45e691df09d60fba02ac66d00670a4c152803c804f015c0f4805d04a2009c60f81ec804f07340f4805d04a21bd402781c700ae04c412f883b0066194c3f587ed007a3d04401831900aa009c19a82470db209ac99a80c303fe08c436880b30d850156098825f006600f418c8653009e071c82a86a50d4e0844139850500aa1ecc1828e3e80bb23f402b81e90262013c19f81ed0dee0c3c3c687890f72200c02e82110d4a1da412f405d861e141c098804f209a0984062825f0fba1da413986d1200e3f2202bc1e9026213d4108816509ee0944277825f00ae4c447f08819097e1b6c36c81ed09d210c415582ef0575015e0f4813109ee094427a8211209a015c384805d03a64cf4263803d11b60cda02bc13104be013c0f484f704a213d4108904d04c21bc4062816509de07b41878fef059602a41108af3015e0bbc832926105a200f2027c04f007a015c0a881050066093a02bc8fd009e015a02ec3151ec1013e0ea805d027a0ad49a9804e80bb0754082831904960bd4123815b0be63d840a8824f095213dc896404f809e093a02bc105012600f2027c2f5029a015c0f286a7009e03e418e824b0de60414329867b0d8a20fc41c882f061222242f885f3056a06ac0eb806302b5015e15e82b5062e0bbc490404f861e03e2019c659009e00cc02b843104f209f466240578066013c2548519098a047413c866d0f3100ce0198057255209e4422804f023a017428287b280bb) (ReplayFast.packedGroup 6 0xb9c105834c807f003c1d393108077069c7ca400f807e000c8618023007600bc00791a50672013a01fc03b1eaa00b201dc4cb019a478402e8113003204f43848c4b10321404432402f869213ac01e8005800a4d12004c007001200b600c813c803b00740194005800a3c7a00ed309013d001e0048017070e001c00e83a3074e008c050810100163d4409e822b0026028c0168c9d194e023c0cc8c9b1d8500b60068ec3005a0a346dc402d9d862fec1468e8e800f00740168009002e0e8c0508006805b0c040058b20804f002c0098daf244239fa004c00900430084034400980260c54013802d0012083c1068959050e07f2016c319062a009c19981cd084a00f40098017048e01dc106840317ed009e12386dd063200f418a83330042073400580130faa20ac27682f9051e0fec4968e1520be451c1538541004e0e1c00b873503fa0e8c49a402780260ed492a81fc8043091c016803d0106004c013805500420e32016c06321d2002c18c8bd8804f020c0098077278e0212010c01700ee3c7a00ec0170099006600e8009048e003c045822b0016009c00c802117ba168419d800f00162f742d080130d3200b4017807f04f20a746678b3101fe00ec4ad8db48077002c6678b3100260894036402f85320cea016c00b1d6e08941ed4021804e006400981fd011601cc007869f0d36438c04b4019804e0024007800b00460064276869b1fcd0066013801923c207ec004808b0016040471b4019803a256401182d703f60024045801301260ba410980110032008413b91ef26622e1a013c01d004e2564011802d030246441748092805b009c011801d005a13ac087803c805b009c46681fb0012022c009802d048a06cc0d68511064100b601388cd03f60074004808b047e0c8461981a500d5009e00e838d0012022c947800901160f7c013841100ea012c024801d046e02644f38c5e804f0e3400ec009001e022c00e802d005e00ec020808900be016c013924f007e12249888a4500cd009e0078009003a00bc01d80410112017c548808b001603bc49d82230522009c71085a100fa39ba01dc00b078224aa013c02f003a00240458041001e002c01380890972017c1118e20805f022c004801d251e022c004801d005a501c0058a7b0016066a016c01d0012003c0058aa304462e3200ec009001e002c011801d12561a6c38e401d801e022c00481fb005a08dc011803300360b5c090802f003a477c2758320805b008c0058a4f10b10026005802d007600240468023054a0b0c0bb84c706aa05044278bd88013004c123803b005a0e3403b8187062e0604004809318d207ba01dc02d00760234009838d03f900ee01e8087005b0054016803d00f6008c007895905ae091c01d882b0472004c1748a05042500ee01e800b0e3a1964738402d80163e5400a800f00f6091c248808b001608dc0168513013641fc9db8ee90075026e03d8a5502dd00b603d895900460b5c0fd808b012647f41098011004209dc016933100e3002c8d28071044a3bba04bc00b181d01ee03d8014811b01ec0058bd88117091c09d403ba5062a7c15982b5214616847d5803a80f7013403d808b011a2a441238096811b022c186807b048e025c9ba808c812f003c005801314f604942d082b312420cea046c237011601ec04f82f3006618ec18682870472023404b907f08da139427184cb0a4a2f8a04bc4cb20fe3b52046d0cd011a05c4265408d80160fba045c07b050e004c109854f0116027c1868f4904ed022e0058a911f2901ee265807b062e0ba401e83b50cda2fda03dc247061a0e340e78287047208dc78e82130636151c29f854f04f2022c14182dd037a148c1b3835923ce30ac03d408b871a002c0ba83f480ff002c703822519d901f657c8d7a80e7002c03f912e80db33b44ae8cd6809f002c49c8070805f08dc0274025802601da00dc2a11be200f2007c02f004a003c00d806d00e603dc187810280db28ac1878a628037002c00d8025001e0c8c0368e2a80cf002c499404f82ee0d54033884e801f003c00d8c9d001602da00dc01b009e00bc180800f004a002c660807d011603ec11e825b03cd022e2f08b591fe6040a03ec2650bc22e2a027c02f004a0c04191801b00fa03dc02781d9038217c40368efa80fb01cc5158ff31481006e017813d003641fa03ac00b144e02347f5839907360034004923c80db17841a180730205006e007802f027a004c0fe8959005a01b4009802f001e07f44ac859d00ee009400589f1056a006c039808d232206048fe406d805e04f4007801303fa2564016859d004a002c15a801b00e64692016c01323de01ac86a8019183204fa00dc2b505660c0451581c506860f5a00ac00b1fd5003e0fd80250036011444e802d004a00bc00d800f0086011400a813d00da0c5c009922905d2029200ac287061a07ec44e813d00260c6c03692290426151c29f854f163247bc13b8669002901b61ad9263056600ec15a80750649006e016838d050e0c3418081fb005e04f4012800b00260224420805f00b63ee4681806d0126072c324807d20d227c418b82d91e3a3f74159803b064a17c400d406d811200b4017806d01160c5c4f8408b80be00b41868301005e0094009827705b243dc31f8ba301ba0acc15a8ff3064901b6044805b005a00bc09e830d1082)))) (q (q (ReplayFast.packedGroup 5 0x5c0118279000600641c3800700260a9403085b10b6a003a009c00b1fb224ac67c871c801f00240018019054a0434009827900020074095801504ce08240074015800600640038387001243dc00a818300710076004800300320e1c00382a5002609e41318443198e0054023817702da0b0c12c401580163f641a09176800700740048001027a42040e686d9002a020c001807722563b7c56a82b120de214a001cf610006009c01e401d84f20024000801d053604f47b0800300c23d445e881db0eae1e6c010800112561c742db919f1fb1009e146871c803b002400ac033002300040124009802a0a5c00b8023030243fc0088009052e0ba485982128013005414b8009007a02e402c40158002009400e8009002a01740058f5100021b3413c81db0eae1e6c0068e65030e22fa00fc001251d007600a8095070e00b200ac00b001a00741c380071e3e005200ecf1f003a007c0064015802a45da00fc06f0aa9007600b837d045200f4000802d00323fac1898331072601c200bc0010099005645882251615000600a803d003e00745e082890aa20a3400b802903ee07ec6418e290002020c09e822b0cda0e1c5518d950622386a000c01f002a00f400e8bc1051207ec0fb827b051a005c01483270056000455f80268057005c0148bdf19e9009e1128ce8803b005400e803d004e497c4154027808604b200fc01d002a01e200ec01d002a19b200ec05d002b09e400e83871d86005c0148081002a04a40d7802b1f2900760fd801506c6017c13c81230692058200ac1fb002a007c00e85790742005c0138f55005e1a04522402f802a009c1238017003a07ec00f857907420114014802f006a3e5402b836e806b0ccc15c8668805f15e40148243075e0f7c7f34027803a00541d08017070e04f4115907f005e4c445a38a45055e1c04231905d004e0ad41928223044a2502017c015003a0e8409e822b03ee07ec00b8e791b523a9c6ae8c630ac22eec8c4401d802a0e1c09b4015803a00547b0802c802b0e34143801d005a312c123820d00290076001802f006a0f7c0168063008a0c34143838d048e0834152801d0af20b8c5464035805a00bc12390e3050e000c1528313041a132c2538fe6805f0c34143802f00820e340168063267a019400e402f806a0c340fd827900060fe41f984cb27aa00342aa802f1d8500d61438279054a0e34016824706260834001800d006a1552017c037072a2492007c37103f900160118005001e0242002c005001f003c1d381f9004600a4017803a800b003c1cf8391074e07e4011803f005215cc1a4803301260d5c002802f007a0c5c471893d148a) (ReplayFast.packedGroup 3 0x37dc72586a11b3900460078031000e09e40008c8312f6076c761874f0eae1d4461b8cfd1c9639bc38787230e26014c97c927722762fa490990e501c2037c34981490be2041c308400f801e0014008400f802a001400c801d03f2008c007822b0062001c13c92e10e9e3bcc001800d072e36a40098dfc801f000c00d8387000e04f408d83330626003c0c78f30803b0054002801e803300140008321002b00240018017019a006c0c081008027014415481de802304dc003400f801a0e5c7b54009800600440494007807a0004012882b0007000c002c005002d000e001803d0016005c0118009004e45ec01940038012)) (q (ReplayFast.packedGroup 2 0x1e6c3bd8011238e003c0008e36802337dc6ce8e691ce60aa4235400d800a004400b81f90006002400780cd1ea200c4003827903b61d3c3ab879b0ede03346d7800d1d6e380c47f85171d4225a47574011892200140078031000e09e40018001002203340fc8f5103b61d3c3ab8ef30f36004c77791c68027) (q (ReplayFast.packedGroup 1 0x14001801b0302024a002c00b0002469400580090006001400b80230302006a002c00f0062001c13c8003000a003400b81f900463d440ed87570eaa) (ReplayFast.packedGroup 0 0x1004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31385 : (runProg 6 (evenMask 217) (s31385,get4 s31385 0) p31385).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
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
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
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
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h28 h40 h76 h78 h82 h84 h86 h88 h92 h102 h104 h106 h124 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s31385 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3773,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z1025 22),(R (R Z4977 u76 76) u124 124),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1993,(R (R Z6266 u40 40) u104 104),Z1993,Z1993⟩,⟨(R u127 Z2846 127),(R (R Z7615 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u84 Z177 84),(R Z4108 u76 76),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u18 Z1293 18),(R Z5457 u106 106),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2229,(R (R Z6741 u40 40) u104 104),Z2229,Z2229⟩,⟨(R u127 Z3056 127),(R (R Z7781 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4510 u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1500,Z5600,Z1500,Z1500⟩,⟨(R u102 Z2376 102),(R (R Z7002 u40 40) u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u78 Z714 78),(R Z4738 u76 76),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1814,(R Z5820 u106 106),Z1814,Z1814⟩,⟨(R u49 Z2596 49),Z7296,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3842,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 (R u18 Z1093 18) 22),(R Z5002 u76 76),(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨Z2107,Z6519,Z2107,Z2107⟩,⟨(R u88 Z2900 88),Z7702,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z237 65),Z4346,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1336 u82 82) u92 92),Z5518,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2250,Z6839,Z2250,Z2250⟩,⟨Z3092,(R (R Z7821 u40 40) u104 104),Z3092,Z3092⟩⟩,⟨⟨(R Z482 u14 14),(R Z4548 u124 124),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5661 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2479 u40 40),Z7035,(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3353⟩,⟨⟨(R u15 Z735 15),Z4815,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1848,Z5853,Z1848,Z1848⟩,⟨Z2664,(R (R Z7363 u40 40) u104 104),Z2664,Z2664⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1167,(R (R Z5034 u76 76) u124 124),Z1167,Z1167⟩,⟨Z2142,(R (R Z6629 u40 40) u104 104),Z2142,Z2142⟩,⟨(R u113 Z2955 113),Z7730,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z305 15),Z4402,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1393,(R Z5541 u126 126),Z1393,Z1393⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6867 u40 40) u104 104),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3197,Z7839,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z556 79),(R Z4652 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5716 u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2527 113),Z7124,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3434⟩,⟨⟨(R u15 Z764 15),(R Z4867 u126 126),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1892 u38 38),(R (R Z6003 u40 40) u104 104),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2717 49),(R (R Z7437 u40 40) u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4030,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1264,(R (R Z5055 u76 76) u126 126),Z1264,Z1264⟩,⟨Z2159,(R (R Z6651 u40 40) u104 104),Z2159,Z2159⟩,⟨Z2988,Z7757,Z2988,Z2988⟩⟩,⟨⟨Z364,(R Z4462 u124 124),Z364,Z364⟩,⟨Z1452,(R (R Z5571 u106 106) u126 126),Z1452,Z1452⟩,⟨Z2328,(R (R Z6939 u40 40) u104 104),Z2328,Z2328⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R Z4704 u124 124),(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1786,(R Z5769 u106 106),Z1786,Z1786⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z7155 u40 40) u104 104),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3506⟩,⟨⟨(R (R Z939 u17 17) u20 20),(R Z4953 u76 76),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨(R u102 Z1958 102),Z6090,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u22 Z2768 22),Z7477,(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3797,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1064,(R Z4981 u76 76),Z1064,Z1064⟩,⟨Z2015,Z6314,Z2015,Z2015⟩,⟨(R u127 Z2852 127),Z7626,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4120 u76 76) u126 126),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u28 (R u18 Z1299 18) 28),(R Z5472 u126 126),(R u28 (R u18 Z1299 18) 28),(R u28 (R u18 Z1299 18) 28)⟩,⟨Z2237,Z6782,Z2237,Z2237⟩,⟨(R u127 Z3063 127),Z7790,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4524,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1507,(R Z5606 u124 124),Z1507,Z1507⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7016 u40 40) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u78 Z718 78),(R Z4743 u76 76),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1820,(R Z5835 u124 124),Z1820,Z1820⟩,⟨(R u113 Z2621 113),Z7343,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3849,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z5009 u76 76),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2122,(R (R Z6541 u40 40) u104 104),Z2122,Z2122⟩,⟨(R u49 Z2914 49),(R (R Z7715 u40 40) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z247,Z4354,Z247,Z247⟩,⟨(R u28 Z1343 28),Z5528,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2254,Z6847,Z2254,Z2254⟩,⟨(R u63 Z3140 63),(R (R Z7825 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u78 Z491 78),(R Z4583 u124 124),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5670 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2502 u104 104),Z7062,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3378⟩,⟨⟨(R u79 Z742 79),Z4820,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1859,(R Z5869 u124 124),Z1859,Z1859⟩,⟨(R Z2672 u20 20),(R (R Z7378 u40 40) u104 104),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5038 u76 76) u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2146,(R (R Z6634 u40 40) u104 104),Z2146,Z2146⟩,⟨Z2965,Z7736,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z328 79),(R Z4419 u126 126),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u28 Z1400 28),Z5547,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6886,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3201,Z7845,Z3201,Z3201⟩⟩,⟨⟨(R u28 Z573 28),(R Z4664 u106 106),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1712,(R Z5735 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2531 113),Z7132,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3464⟩,⟨⟨(R u15 Z768 15),(R Z4884 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1897,Z6030,Z1897,Z1897⟩,⟨(R u113 Z2732 113),(R (R Z7446 u40 40) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4042 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1273,Z5421,Z1273,Z1273⟩,⟨Z2198,Z6698,Z2198,Z2198⟩,⟨(R (R (R Z3012 u106 106) u124 124) u126 126),Z7761,(R (R (R Z3012 u106 106) u124 124) u126 126),(R (R (R Z3012 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4470,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1478,(R Z5579 u124 124),Z1478,Z1478⟩,⟨Z2344,Z6960,Z2344,Z2344⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z659 79),Z4712,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1791,(R (R Z5773 u106 106) u126 126),Z1791,Z1791⟩,⟨(R u49 Z2549 49),Z7159,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3538⟩,⟨⟨(R u84 Z949 84),(R (R Z4959 u76 76) u106 106),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u102 Z1968 102),Z6118,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2801 u86 86) u126 126),Z7486,(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1072 u86 86),(R Z4988 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2027 u104 104),Z6406,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7691,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z212 1),Z4322,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u18 Z1305 18),(R (R Z5493 u106 106) u126 126),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2242,Z6787,Z2242,Z2242⟩,⟨Z3079,(R (R Z7797 u40 40) u104 104),Z3079,Z3079⟩⟩,⟨⟨(R u65 Z446 65),Z4532,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u22 Z1518 22),(R Z5630 u124 124),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7020 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3319⟩,⟨⟨(R u78 Z722 78),(R Z4748 u76 76),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1827,(R (R Z5841 u106 106) u124 124),Z1827,Z1827⟩,⟨(R u113 Z2632 113),Z7348,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3861,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1153 u24 24),(R (R Z5014 u76 76) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2133 u106 106),Z6550,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2927 49),Z7721,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u78 Z275 78),(R Z4362 u124 124),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1381,Z5532,Z1381,Z1381⟩,⟨Z2258,Z6853,Z2258,Z2258⟩,⟨(R u127 Z3165 127),(R (R Z7829 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4632,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u88 Z1646 88),(R (R Z5707 u124 124) u126 126),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2509 49),(R (R Z7075 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3395⟩,⟨⟨(R u79 Z747 79),(R Z4825 u126 126),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1866 u104 104),Z5954,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u84 Z2683 84),(R (R Z7382 u40 40) u104 104),(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3990,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5043 u76 76),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2150,(R (R Z6639 u40 40) u104 104),Z2150,Z2150⟩,⟨Z2976,(R (R Z7749 u40 40) u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z340 79),Z4428,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u28 Z1407 28),Z5561,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2303,Z6899,Z2303,Z2303⟩,⟨(R u63 Z3238 63),Z7850,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u28 Z585 28),Z4678,(R u28 Z585 28),(R u28 Z585 28)⟩,⟨Z1736,(R Z5746 u126 126),Z1736,Z1736⟩,⟨(R u113 Z2535 113),Z7136,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3489⟩,⟨⟨(R u79 Z793 79),(R (R Z4888 u106 106) u126 126),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1905 102),Z6062,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2744 113),Z7459,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3721⟩⟩,⟨⟨⟨Z152,(R Z4070 u76 76),Z152,Z152⟩,⟨Z1283,(R Z5429 u124 124),Z1283,Z1283⟩,⟨Z2211,Z6720,Z2211,Z2211⟩,⟨(R (R Z3016 u106 106) u126 126),Z7767,(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4486 u106 106),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1482,(R Z5583 u126 126),Z1482,Z1482⟩,⟨Z2349,Z6987,Z2349,Z2349⟩,(R u63 Z3265 63)⟩,⟨⟨(R u78 Z704 78),(R Z4722 u124 124),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1799,(R Z5782 u126 126),Z1799,Z1799⟩,⟨(R u113 Z2569 113),Z7163,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3555⟩,⟨⟨(R u84 Z953 84),(R Z4966 u76 76),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z6142 u40 40) u104 104),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u63 Z2814 63),Z7587,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 (R u18 Z1082 18) 22),(R Z4992 u76 76),(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨Z2084,Z6434,Z2084,Z2084⟩,⟨(R u88 Z2889 88),Z7695,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z226 65),Z4338,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1321,Z5509,Z1321,Z1321⟩,⟨Z2246,(R (R Z6811 u40 40) u104 104),Z2246,Z2246⟩,⟨(R u28 Z3086 28),Z7807,(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R u65 Z452 65),Z4540,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u78 Z1538 78),(R Z5650 u124 124),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2454,Z7028,Z2454,Z2454⟩,Z3327⟩,⟨⟨(R u15 Z728 15),(R Z4806 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1834,(R (R Z5848 u106 106) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2636 113),Z7356,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1159 88),(R Z5018 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2138,Z6562,Z2138,Z2138⟩,⟨(R u113 Z2946 113),Z7725,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4368 u126 126),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1388 u92 92),Z5537,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2262,(R (R Z6863 u40 40) u104 104),Z2262,Z2262⟩,⟨Z3189,Z7833,Z3189,Z3189⟩⟩,⟨⟨(R u15 Z531 15),Z4640,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5712,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2518 49),Z7102,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3412⟩,⟨⟨(R u79 Z752 79),Z4855,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1870 u104 104),Z5986,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2694 u124 124),Z7397,(R Z2694 u124 124),(R Z2694 u124 124)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4008,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1256 u17 17),(R Z5051 u76 76),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2154,(R (R Z6645 u40 40) u104 104),Z2154,Z2154⟩,⟨Z2981,(R (R Z7753 u40 40) u104 104),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z346 79),Z4448,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u28 (R Z1416 u20 20) 28),(R Z5567 u106 106),(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨Z2318,Z6930,Z2318,Z2318⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z631 15),Z4694,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1762 u106 106),(R (R Z5752 u124 124) u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2540 113),(R (R Z7145 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4900 u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,(R (R Z6075 u40 40) u104 104),Z1923,Z1923⟩,⟨Z2755,(R (R Z7470 u40 40) u104 104),Z2755,Z2755⟩,Z3730⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4080 u76 76),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1288,(R Z5441 u124 124),Z1288,Z1288⟩,⟨Z2218,Z6730,Z2218,Z2218⟩,⟨(R u63 Z3023 63),(R (R Z7777 u40 40) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u88 Z396 88),Z4500,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1495,Z5587,Z1495,Z1495⟩,⟨(R Z2369 u38 38),Z6995,(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u78 Z709 78),(R (R Z4730 u124 124) u126 126),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1809,(R Z5786 u124 124),Z1809,Z1809⟩,⟨(R u113 Z2575 113),Z7169,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3582⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4972 u76 76) u106 106),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6158,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u63 Z2826 63),(R (R Z7598 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3774,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u22 Z1027 22),(R (R Z4978 u76 76) u126 126),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R Z1999 u40 40),Z6298,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2847 127),(R (R Z7616 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z4114 u76 76) u124 124),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u18 Z1296 18),(R Z5462 u124 124),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2230,Z6742,Z2230,Z2230⟩,⟨(R u127 Z3057 127),Z7782,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4512 u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u22 Z1502 22),(R Z5601 u106 106),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u78 Z2378 78),Z7007,(R u78 Z2378 78),(R u78 Z2378 78)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u78 Z715 78),(R Z4739 u76 76),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1815,Z5828,Z1815,Z1815⟩,⟨(R u49 Z2597 49),Z7298,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3843,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 (R u18 Z1094 18) 22),(R Z5004 u76 76),(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨Z2108,Z6522,Z2108,Z2108⟩,⟨(R u88 Z2903 88),(R (R Z7712 u40 40) u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z238 65),Z4348,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5519 u124 124),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2251,(R (R Z6841 u40 40) u104 104),Z2251,Z2251⟩,⟨Z3124,(R (R Z7822 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z483,(R Z4550 u126 126),Z483,Z483⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5662 u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2492,Z7036,Z2492,Z2492⟩,Z3357⟩,⟨⟨(R u15 Z738 15),Z4816,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1852,(R Z5858 u124 124),Z1852,Z1852⟩,⟨(R Z2669 u20 20),Z7369,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1171,(R (R Z5035 u76 76) u126 126),Z1171,Z1171⟩,⟨Z2143,(R (R Z6630 u40 40) u104 104),Z2143,Z2143⟩,⟨(R u113 Z2956 113),Z7731,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4406,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u28 Z1395 28),Z5543,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z6868 u40 40) u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3198,Z7841,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z557 79),(R Z4656 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5730 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2528 113),Z7128,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3436⟩,⟨⟨(R u15 Z765 15),Z4878,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1893 u38 38),Z6006,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2719 49),Z7439,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4032,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1265,(R (R (R Z5056 u76 76) u124 124) u126 126),Z1265,Z1265⟩,⟨Z2189,Z6658,Z2189,Z2189⟩,⟨Z2989,Z7758,Z2989,Z2989⟩⟩,⟨⟨(R Z374 u24 24),(R Z4464 u124 124),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1468,(R Z5576 u126 126),Z1468,Z1468⟩,⟨Z2338,Z6941,Z2338,Z2338⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z4706 u126 126),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1787,(R Z5770 u106 106),Z1787,Z1787⟩,⟨(R u49 Z2546 49),(R (R Z7156 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3527⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R Z4954 u76 76),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u102 Z1959 102),Z6094,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2774 u38 38),Z7481,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3799,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1065,(R Z4983 u76 76),Z1065,Z1065⟩,⟨Z2016,(R (R Z6322 u40 40) u104 104),Z2016,Z2016⟩,⟨Z2855,Z7629,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z199 1),Z4314,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u28 (R u18 Z1302 18) 28),(R Z5490 u106 106),(R u28 (R u18 Z1302 18) 28),(R u28 (R u18 Z1302 18) 28)⟩,⟨Z2238,Z6784,Z2238,Z2238⟩,⟨(R Z3068 u124 124),Z7793,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4526 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u22 Z1509 22),(R Z5607 u126 126),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7017 u40 40) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R u78 Z719 78),(R (R Z4744 u76 76) u106 106),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1821,(R (R Z5837 u124 124) u126 126),Z1821,Z1821⟩,⟨(R u113 Z2622 113),Z7344,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1129,(R (R Z5010 u76 76) u124 124),Z1129,Z1129⟩,⟨Z2125,(R (R Z6542 u40 40) u104 104),Z2125,Z2125⟩,⟨(R u49 Z2917 49),(R (R Z7716 u40 40) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u22 Z250 22),Z4356,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u28 Z1350 28),Z5529,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2255,Z6848,Z2255,Z2255⟩,⟨(R u127 Z3162 127),(R (R Z7826 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u78 Z502 78),(R Z4622 u106 106),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5671 u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2503,Z7063,Z2503,Z2503⟩,Z3380⟩,⟨⟨(R u79 Z743 79),Z4822,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1860,(R Z5870 u126 126),Z1860,Z1860⟩,⟨(R Z2673 u20 20),(R (R Z7379 u40 40) u104 104),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5039 u76 76) u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2147,(R (R Z6635 u40 40) u104 104),Z2147,Z2147⟩,⟨Z2966,Z7739,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z331 79),(R Z4420 u126 126),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u28 Z1401 28),Z5548,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6891,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3234 63),Z7846,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u28 Z579 28),(R (R Z4668 u106 106) u124 124),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R Z1733 u38 38),(R (R Z5736 u106 106) u124 124),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2532 113),Z7133,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3465⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z4885 u106 106),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u102 Z1899 102),Z6042,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2733 113),Z7451,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3716⟩⟩,⟨⟨⟨Z139,(R Z4046 u126 126),Z139,Z139⟩,⟨Z1274,(R Z5424 u106 106),Z1274,Z1274⟩,⟨Z2203,Z6706,Z2203,Z2203⟩,⟨(R (R Z3013 u124 124) u126 126),Z7762,(R (R Z3013 u124 124) u126 126),(R (R Z3013 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4472,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1479,(R Z5580 u126 126),Z1479,Z1479⟩,⟨Z2345,(R (R Z6964 u40 40) u104 104),Z2345,Z2345⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z660 79),(R Z4716 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1796,Z5775,Z1796,Z1796⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7160,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3542⟩,⟨⟨(R u84 Z950 84),(R Z4963 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1969 102),Z6126,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2806,Z7487,Z2806,Z2806⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1074 u86 86),(R (R Z4989 u76 76) u124 124),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2028 u104 104),Z6410,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7692,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z213 1),Z4324,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u18 Z1306 18),(R Z5504 u124 124),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2243,Z6788,Z2243,Z2243⟩,⟨(R u28 Z3080 28),(R (R Z7800 u40 40) u104 104),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u65 Z447 65),Z4534,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1527,(R Z5635 u106 106),Z1527,Z1527⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7021 u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3320⟩,⟨⟨(R u78 Z723 78),(R (R Z4749 u76 76) u124 124),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1828,(R Z5844 u106 106),Z1828,Z1828⟩,⟨(R u113 Z2633 113),Z7351,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1154 u24 24),(R Z5015 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2134 u106 106),Z6554,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2932 49),Z7722,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4363 u124 124),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1382,Z5534,Z1382,Z1382⟩,⟨Z2259,Z6854,Z2259,Z2259⟩,⟨(R u127 Z3166 127),(R (R Z7830 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4634,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u88 Z1647 88),Z5709,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2511 49),Z7077,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3397⟩,⟨⟨(R u79 Z748 79),Z4827,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1867 u104 104),Z5959,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u84 Z2686 84),Z7387,(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3994,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5045 u76 76) u124 124),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2151,(R (R Z6641 u40 40) u104 104),Z2151,Z2151⟩,⟨Z2977,(R (R Z7750 u40 40) u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z341 79),(R Z4442 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u28 Z1410 28),Z5563,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2304,Z6917,Z2304,Z2304⟩,⟨(R u63 Z3241 63),Z7852,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z587,Z4680,Z587,Z587⟩,⟨(R Z1737 u38 38),(R Z5748 u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2536 113),(R (R Z7138 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3491⟩,⟨⟨(R u79 Z794 79),Z4894,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1906 102),Z6066,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2745 113),(R (R Z7461 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3722⟩⟩,⟨⟨⟨Z159,(R Z4072 u76 76),Z159,Z159⟩,⟨Z1285,(R Z5430 u126 126),Z1285,Z1285⟩,⟨Z2212,Z6721,Z2212,Z2212⟩,⟨(R (R (R Z3017 u106 106) u124 124) u126 126),Z7768,(R (R (R Z3017 u106 106) u124 124) u126 126),(R (R (R Z3017 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z390,(R Z4488 u106 106),Z390,Z390⟩,⟨Z1490,(R Z5584 u124 124),Z1490,Z1490⟩,⟨Z2351,Z6989,Z2351,Z2351⟩,(R u63 Z3266 63)⟩,⟨⟨(R u78 Z705 78),(R Z4724 u124 124),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1800,Z5783,Z1800,Z1800⟩,⟨(R u113 Z2570 113),Z7164,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3559⟩,⟨⟨Z961,(R Z4968 u76 76),Z961,Z961⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z6143 u40 40) u104 104),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u63 Z2815 63),(R (R Z7590 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R (R Z4995 u76 76) u106 106),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨Z2087,Z6494,Z2087,Z2087⟩,⟨(R u88 Z2892 88),Z7696,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z227 65),Z4340,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1324,Z5510,Z1324,Z1324⟩,⟨Z2247,Z6817,Z2247,Z2247⟩,⟨(R u28 Z3087 28),(R (R Z7818 u40 40) u104 104),(R u28 Z3087 28),(R u28 Z3087 28)⟩⟩,⟨⟨Z455,Z4542,Z455,Z455⟩,⟨(R (R Z1548 u86 86) u126 126),(R (R Z5652 u124 124) u126 126),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R Z2475 u40 40),Z7029,(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3328⟩,⟨⟨(R u15 Z730 15),(R Z4811 u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1838,(R (R Z5850 u106 106) u124 124),Z1838,Z1838⟩,⟨Z2645,Z7357,Z2645,Z2645⟩,Z3639⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3874,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 Z1161 88),(R (R Z5019 u76 76) u124 124),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2139,Z6566,Z2139,Z2139⟩,⟨(R u113 Z2947 113),Z7726,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z4374,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R Z1389 u92 92),Z5538,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2264,(R (R Z6864 u40 40) u104 104),Z2264,Z2264⟩,⟨Z3194,Z7834,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z550 79),(R Z4644 u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5713,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z7120,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3417⟩,⟨⟨(R u79 Z754 79),(R Z4857 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1871,Z5990,Z1871,Z1871⟩,⟨Z2700,(R (R Z7416 u40 40) u104 104),Z2700,Z2700⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4018,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1259 u17 17),(R (R Z5052 u76 76) u124 124),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2155,(R (R Z6646 u40 40) u104 104),Z2155,Z2155⟩,⟨Z2984,Z7754,Z2984,Z2984⟩⟩,⟨⟨Z349,Z4452,Z349,Z349⟩,⟨(R u28 (R Z1418 u20 20) 28),(R Z5568 u106 106),(R u28 (R Z1418 u20 20) 28),(R u28 (R Z1418 u20 20) 28)⟩,⟨Z2319,Z6935,Z2319,Z2319⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z632 15),Z4696,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1765,(R Z5761 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2542 49),(R (R Z7152 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3498⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R Z4901 u124 124),(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨(R u102 Z1955 102),Z6078,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u22 Z2757 22),(R (R Z7471 u40 40) u104 104),(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3733⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4096 u76 76) u106 106),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u28 (R u18 Z1290 18) 28),(R Z5447 u106 106),(R u28 (R u18 Z1290 18) 28),(R u28 (R u18 Z1290 18) 28)⟩,⟨Z2219,Z6733,Z2219,Z2219⟩,⟨(R u63 Z3024 63),(R (R Z7778 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z401 u104 104),Z4502,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1496,(R Z5591 u106 106),Z1496,Z1496⟩,⟨(R (R Z2370 u14 14) u38 38),Z6996,(R (R Z2370 u14 14) u38 38),(R (R Z2370 u14 14) u38 38)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u78 Z710 78),(R (R Z4732 u124 124) u126 126),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1810,(R Z5787 u126 126),Z1810,Z1810⟩,⟨(R Z2593 u82 82),Z7170,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3585⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),(R Z4974 u76 76),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1977,Z6162,Z1977,Z1977⟩,⟨(R u127 Z2834 127),(R (R Z7612 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3793,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1037,(R Z4979 u76 76),Z1037,Z1037⟩,⟨(R Z2001 u40 40),Z6306,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2849 127),(R (R Z7617 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4116 u76 76) u124 124),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u18 Z1297 18),(R Z5466 u106 106),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2235,Z6747,Z2235,Z2235⟩,⟨(R u127 Z3061 127),Z7786,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4516,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1504,Z5604,Z1504,Z1504⟩,⟨(R u102 (R u78 Z2383 78) 102),Z7008,(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u78 Z716 78),(R Z4740 u76 76),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1817,Z5829,Z1817,Z1817⟩,⟨(R u49 Z2598 49),Z7305,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3847,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 (R u18 Z1095 18) 22),(R (R Z5005 u76 76) u106 106),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨Z2109,Z6526,Z2109,Z2109⟩,⟨(R Z2906 u104 104),(R (R Z7713 u40 40) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z239 65),Z4350,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1340 u82 82) u92 92),Z5521,(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2252,Z6842,Z2252,Z2252⟩,⟨(R u63 Z3127 63),(R (R Z7823 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4552 u126 126),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5665 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2499,Z7058,Z2499,Z2499⟩,Z3359⟩,⟨⟨(R u15 Z739 15),Z4818,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1853,(R Z5864 u124 124),Z1853,Z1853⟩,⟨(R Z2670 u20 20),(R (R Z7370 u40 40) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1181,(R (R Z5036 u76 76) u106 106),Z1181,Z1181⟩,⟨Z2144,(R (R Z6631 u40 40) u104 104),Z2144,Z2144⟩,⟨(R u113 Z2958 113),Z7732,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4410,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u28 Z1397 28),(R Z5544 u106 106),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6873,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3199,Z7842,Z3199,Z3199⟩⟩,⟨⟨(R Z562 u76 76),(R Z4660 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5733 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2529 113),(R (R Z7130 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3460⟩,⟨⟨(R u15 Z766 15),Z4879,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1894 u38 38),Z6019,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2727 113),Z7440,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4034,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1267,Z5418,Z1267,Z1267⟩,⟨Z2191,Z6670,Z2191,Z2191⟩,⟨Z2990,Z7759,Z2990,Z2990⟩⟩,⟨⟨(R Z375 u40 40),(R Z4466 u126 126),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1470,Z5577,Z1470,Z1470⟩,⟨Z2342,Z6943,Z2342,Z2342⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z4708 u126 126),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1788,(R Z5771 u106 106),Z1788,Z1788⟩,⟨(R u49 Z2547 49),(R (R Z7157 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3531⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R Z4955 u76 76),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u102 Z1960 102),Z6098,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2782 102),Z7484,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3800,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z1070 u86 86),(R (R Z4984 u76 76) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2024 u104 104),(R (R Z6323 u40 40) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2859,Z7688,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z201 1),Z4318,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u28 (R u18 Z1303 18) 28),(R Z5491 u106 106),(R u28 (R u18 Z1303 18) 28),(R u28 (R u18 Z1303 18) 28)⟩,⟨Z2240,Z6785,Z2240,Z2240⟩,⟨Z3073,Z7794,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z440 65),(R Z4528 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u22 Z1511 22),Z5614,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7018 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3317⟩,⟨⟨(R u78 Z720 78),(R Z4745 u76 76),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1822,(R Z5839 u106 106),Z1822,Z1822⟩,⟨(R u113 Z2623 113),(R (R Z7346 u40 40) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3855,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1150 u24 24),(R (R Z5011 u76 76) u126 126),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2130 u106 106),(R (R Z6543 u40 40) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2920 49),(R (R Z7717 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u22 Z259 22),Z4358,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1357,(R Z5530 u124 124),Z1357,Z1357⟩,⟨Z2256,(R (R Z6849 u40 40) u104 104),Z2256,Z2256⟩,⟨(R u127 Z3163 127),(R (R Z7827 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4624 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1606,(R Z5690 u106 106),Z1606,Z1606⟩,⟨(R Z2504 u104 104),Z7067,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3392⟩,⟨⟨(R u79 Z744 79),Z4823,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1864,(R (R Z5871 u124 124) u126 126),Z1864,Z1864⟩,⟨Z2679,(R (R Z7380 u40 40) u104 104),Z2679,Z2679⟩,Z3663⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z3971 u126 126),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u88 Z1217 88),(R (R (R Z5040 u76 76) u106 106) u124 124),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2148,(R (R Z6636 u40 40) u104 104),Z2148,Z2148⟩,⟨Z2968,(R (R Z7741 u40 40) u104 104),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z334 79),Z4424,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u28 Z1404 28),(R Z5550 u126 126),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2295,(R (R Z6894 u40 40) u104 104),Z2295,Z2295⟩,⟨(R u63 Z3235 63),Z7847,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z580,(R (R Z4672 u106 106) u126 126),Z580,Z580⟩,⟨(R Z1734 u38 38),(R Z5741 u124 124),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2533 113),Z7134,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3467⟩,⟨⟨(R u79 (R u78 Z787 78) 79),(R Z4886 u106 106),(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨(R u102 Z1900 102),Z6050,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2738 113),Z7452,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3718⟩⟩,⟨⟨⟨Z141,(R Z4048 u126 126),Z141,Z141⟩,⟨Z1277,Z5427,Z1277,Z1277⟩,⟨Z2204,Z6713,Z2204,Z2204⟩,⟨(R (R (R Z3014 u106 106) u124 124) u126 126),Z7765,(R (R (R Z3014 u106 106) u124 124) u126 126),(R (R (R Z3014 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z380,Z4482,Z380,Z380⟩,⟨Z1480,Z5581,Z1480,Z1480⟩,⟨Z2347,Z6966,Z2347,Z2347⟩,(R u127 Z3261 127)⟩,⟨⟨(R u78 Z702 78),(R Z4718 u126 126),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1797,(R Z5777 u124 124),Z1797,Z1797⟩,⟨(R u49 (R u18 Z2551 18) 49),Z7161,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3543⟩,⟨⟨(R u84 Z951 84),(R (R Z4964 u76 76) u124 124),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u102 Z1970 102),Z6130,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2808 63),Z7578,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1075,(R (R Z4990 u76 76) u126 126),Z1075,Z1075⟩,⟨Z2029,(R (R Z6422 u40 40) u104 104),Z2029,Z2029⟩,⟨(R (R Z2885 u24 24) u40 40),Z7693,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z221 65),Z4326,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u18 Z1308 18),(R Z5506 u124 124),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2244,Z6791,Z2244,Z2244⟩,⟨(R u28 Z3084 28),(R (R Z7801 u40 40) u104 104),(R u28 Z3084 28),(R u28 Z3084 28)⟩⟩,⟨⟨(R u65 Z449 65),Z4536,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u78 Z1529 78),(R (R Z5636 u106 106) u124 124),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7022,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3324⟩,⟨⟨(R u15 Z726 15),(R (R Z4750 u76 76) u126 126),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1832,(R (R Z5845 u106 106) u124 124),Z1832,Z1832⟩,⟨(R u113 Z2634 113),Z7352,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1156 88),(R Z5016 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2135,Z6558,Z2135,Z2135⟩,⟨(R u113 Z2940 113),Z7723,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u102 (R u78 Z282 78) 102),(R Z4364 u124 124),(R u102 (R u78 Z282 78) 102),(R u102 (R u78 Z282 78) 102)⟩,⟨Z1383,(R Z5535 u106 106),Z1383,Z1383⟩,⟨Z2260,(R (R Z6856 u40 40) u104 104),Z2260,Z2260⟩,⟨(R Z3175 u126 126),(R (R Z7831 u40 40) u104 104),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u15 Z524 15),Z4636,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1655 u92 92),(R Z5710 u106 106),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2514 49),Z7080,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3399⟩,⟨⟨(R u79 Z749 79),(R Z4836 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1868,Z5970,Z1868,Z1868⟩,⟨(R u84 Z2689 84),Z7390,(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4002,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5047 u76 76),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2152,(R (R Z6642 u40 40) u104 104),Z2152,Z2152⟩,⟨Z2978,(R (R Z7751 u40 40) u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z343 79),(R Z4444 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u28 Z1413 28),(R Z5564 u124 124),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2313,(R (R Z6925 u40 40) u104 104),Z2313,Z2313⟩,(R u63 Z3244 63)⟩,⟨⟨Z618,(R Z4688 u124 124),Z618,Z618⟩,⟨(R u102 Z1750 102),(R Z5749 u126 126),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2537 113),Z7140,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3493⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4897 u126 126),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1907 102),Z6070,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2750,(R (R Z7468 u40 40) u104 104),Z2750,Z2750⟩,Z3725⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4074 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1286,Z5432,Z1286,Z1286⟩,⟨Z2214,(R (R Z6724 u40 40) u104 104),Z2214,Z2214⟩,⟨Z3018,(R (R Z7769 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u88 Z391 88),Z4494,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1491,(R Z5585 u126 126),Z1491,Z1491⟩,⟨Z2354,Z6991,Z2354,Z2354⟩,(R u63 Z3267 63)⟩,⟨⟨(R u78 Z707 78),(R Z4726 u126 126),(R u78 Z707 78),(R u78 Z707 78)⟩,⟨Z1801,(R Z5784 u124 124),Z1801,Z1801⟩,⟨(R u113 Z2572 113),Z7165,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3561⟩,⟨⟨Z969,(R Z4969 u76 76),Z969,Z969⟩,⟨(R (R u102 Z1974 102) u104 104),Z6146,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u63 Z2820 63),Z7592,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3831,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1084 22),(R Z4999 u76 76),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2104,(R (R Z6506 u40 40) u104 104),Z2104,Z2104⟩,⟨Z2896,(R (R Z7698 u40 40) u104 104),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z232 65),(R Z4342 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1333,(R Z5514 u106 106),Z1333,Z1333⟩,⟨Z2248,(R (R Z6832 u40 40) u104 104),Z2248,Z2248⟩,⟨(R u28 Z3089 28),(R (R Z7819 u40 40) u104 104),(R u28 Z3089 28),(R u28 Z3089 28)⟩⟩,⟨⟨Z459,Z4544,Z459,Z459⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5653,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2477,Z7030,Z2477,Z2477⟩,Z3351⟩,⟨⟨(R u15 Z731 15),Z4813,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1846,(R (R Z5851 u106 106) u126 126),Z1846,Z1846⟩,⟨Z2647,Z7360,Z2647,Z2647⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1162 88),(R (R Z5020 u76 76) u126 126),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2140,(R (R Z6575 u40 40) u104 104),Z2140,Z2140⟩,⟨(R u113 Z2952 113),Z7728,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z4378,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R Z1390 u92 92),Z5539,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2267,(R (R Z6865 u40 40) u104 104),Z2267,Z2267⟩,⟨Z3195,Z7835,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z551 79),(R Z4646 u126 126),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5714,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2525 113),(R (R Z7121 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3418⟩,⟨⟨(R u79 Z757 79),(R Z4861 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1885,Z5994,Z1885,Z1885⟩,⟨(R u49 Z2706 49),Z7422,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4022 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1260 u17 17),(R (R Z5053 u76 76) u126 126),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2156,(R (R Z6647 u40 40) u104 104),Z2156,Z2156⟩,⟨Z2986,Z7755,Z2986,Z2986⟩⟩,⟨⟨Z353,Z4454,Z353,Z353⟩,⟨(R u28 (R Z1420 u20 20) 28),(R Z5569 u106 106),(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨Z2326,Z6936,Z2326,Z2326⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z634 15),Z4700,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1770,(R Z5766 u124 124),Z1770,Z1770⟩,⟨(R u49 Z2543 49),(R (R Z7153 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3500⟩,⟨⟨Z917,(R (R Z4903 u124 124) u126 126),Z917,Z917⟩,⟨(R u102 Z1956 102),Z6082,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u22 Z2762 22),(R (R Z7472 u40 40) u104 104),(R u22 Z2762 22),(R u22 Z2762 22)⟩,Z3735⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4098 u76 76),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u28 Z1291 28),(R Z5452 u124 124),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2223,Z6738,Z2223,Z2223⟩,⟨(R u63 Z3025 63),(R (R Z7779 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z406,Z4504,Z406,Z406⟩,⟨Z1497,(R Z5596 u124 124),Z1497,Z1497⟩,⟨(R (R Z2372 u14 14) u38 38),Z6999,(R (R Z2372 u14 14) u38 38),(R (R Z2372 u14 14) u38 38)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u78 Z711 78),(R Z4736 u76 76),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1812,(R (R Z5788 u124 124) u126 126),Z1812,Z1812⟩,⟨Z2594,Z7171,Z2594,Z2594⟩,Z3589⟩,⟨⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R Z4975 u76 76),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z1989,Z6166,Z1989,Z1989⟩,⟨(R u127 Z2837 127),(R (R Z7613 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1063,(R Z4980 u76 76),Z1063,Z1063⟩,⟨(R Z2002 u40 40),Z6310,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2850 127),Z7625,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4118 u76 76) u126 126),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1298,(R Z5471 u124 124),Z1298,Z1298⟩,⟨Z2236,(R (R Z6772 u40 40) u104 104),Z2236,Z2236⟩,⟨(R u127 Z3062 127),Z7789,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z429,Z4522,Z429,Z429⟩,⟨(R u22 Z1505 22),Z5605,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u102 (R u78 Z2389 78) 102),(R (R Z7009 u40 40) u104 104),(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u78 Z717 78),(R Z4741 u76 76),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1818,Z5832,Z1818,Z1818⟩,⟨(R u49 Z2610 49),(R (R Z7325 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3848,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1096 22),(R Z5008 u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2121,Z6534,Z2121,Z2121⟩,⟨Z2912,(R (R Z7714 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨Z244,Z4352,Z244,Z244⟩,⟨Z1341,(R Z5525 u106 106),Z1341,Z1341⟩,⟨Z2253,Z6846,Z2253,Z2253⟩,⟨(R u63 Z3128 63),(R (R Z7824 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z485 u14 14),Z4574,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5669,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2501 u104 104),(R (R Z7061 u40 40) u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3375⟩,⟨⟨(R u15 Z741 15),(R Z4819 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1858,(R (R Z5868 u124 124) u126 126),Z1858,Z1858⟩,⟨(R Z2671 u20 20),(R (R Z7377 u40 40) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5037 u76 76) u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2145,(R (R Z6633 u40 40) u104 104),Z2145,Z2145⟩,⟨Z2961,(R (R Z7734 u40 40) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z320 15),(R Z4418 u126 126),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u28 Z1398 28),Z5546,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6881,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3200,Z7844,Z3200,Z3200⟩⟩,⟨⟨Z567,(R Z4662 u106 106),Z567,Z567⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5734 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2530 113),Z7131,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3462⟩,⟨⟨(R u15 Z767 15),(R Z4881 u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1896 u38 38),Z6022,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2731 113),Z7441,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4038,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1268,Z5420,Z1268,Z1268⟩,⟨Z2197,Z6690,Z2197,Z2197⟩,⟨Z2991,Z7760,Z2991,Z2991⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4468 u126 126),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1471,Z5578,Z1471,Z1471⟩,⟨Z2343,Z6945,Z2343,Z2343⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z657 79),Z4710,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1789,(R (R Z5772 u106 106) u124 124),Z1789,Z1789⟩,⟨(R u49 (R u18 Z2548 18) 49),Z7158,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3536⟩,⟨⟨(R u84 Z948 84),(R Z4956 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1967 102),Z6110,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2791 102),Z7485,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1071 u86 86),(R Z4987 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2025 u104 104),Z6334,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7690 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z207 1),Z4320,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u28 Z1304 28),(R (R Z5492 u106 106) u124 124),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨Z2241,(R (R Z6786 u40 40) u104 104),Z2241,Z2241⟩,⟨(R u28 Z3075 28),Z7796,(R u28 Z3075 28),(R u28 Z3075 28)⟩⟩,⟨⟨(R u65 Z441 65),Z4530,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u22 Z1515 22),(R Z5615 u124 124),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7019 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3318⟩,⟨⟨(R u78 Z721 78),(R Z4747 u76 76),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1826,(R Z5840 u106 106),Z1826,Z1826⟩,⟨(R u113 Z2624 113),Z7347,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1151 u24 24),(R Z5013 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2131 u106 106),Z6546,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2921 49),Z7718,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4360,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1361,(R Z5531 u126 126),Z1361,Z1361⟩,⟨Z2257,Z6852,Z2257,Z2257⟩,⟨(R u127 Z3164 127),(R (R Z7828 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z512,Z4630,Z512,Z512⟩,⟨(R Z1630 u24 24),(R Z5700 u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2505 u104 104),Z7072,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3394⟩,⟨⟨(R u79 Z745 79),(R Z4824 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1865 u104 104),(R (R Z5872 u124 124) u126 126),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u84 Z2680 84),(R (R Z7381 u40 40) u104 104),(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3665⟩⟩,⟨⟨⟨Z88,(R Z3974 u76 76),Z88,Z88⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R (R Z5041 u76 76) u106 106) u126 126),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2149,(R (R Z6637 u40 40) u104 104),Z2149,Z2149⟩,⟨Z2971,(R (R Z7748 u40 40) u104 104),Z2971,Z2971⟩⟩,⟨⟨(R u79 Z335 79),Z4426,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u28 Z1406 28),(R Z5559 u106 106),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2300,Z6896,Z2300,Z2300⟩,⟨(R u63 Z3237 63),Z7848,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u28 Z581 28),Z4676,(R u28 Z581 28),(R u28 Z581 28)⟩,⟨(R Z1735 u38 38),Z5743,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2534 113),Z7135,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3488⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R (R Z4887 u106 106) u124 124),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u102 Z1901 102),Z6058,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2739 113),(R (R Z7454 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3719⟩⟩,⟨⟨⟨Z146,(R Z4062 u76 76),Z146,Z146⟩,⟨Z1282,Z5428,Z1282,Z1282⟩,⟨Z2210,Z6716,Z2210,Z2210⟩,⟨(R (R Z3015 u106 106) u124 124),Z7766,(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u88 Z382 88),Z4484,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1481,(R Z5582 u124 124),Z1481,Z1481⟩,⟨Z2348,(R (R Z6985 u40 40) u104 104),Z2348,Z2348⟩,(R u127 Z3263 127)⟩,⟨⟨(R u78 Z703 78),(R Z4720 u126 126),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1798,Z5779,Z1798,Z1798⟩,⟨(R u113 Z2568 113),Z7162,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3553⟩,⟨⟨(R u84 Z952 84),(R (R Z4965 u76 76) u126 126),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z6141 u40 40) u104 104),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u63 Z2811 63),(R (R Z7581 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 (R u18 Z1081 18) 22),(R Z4991 u76 76),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨Z2083,(R (R Z6423 u40 40) u104 104),Z2083,Z2083⟩,⟨Z2886,Z7694,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z225 65),Z4328,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1320,(R (R Z5508 u124 124) u126 126),Z1320,Z1320⟩,⟨Z2245,Z6810,Z2245,Z2245⟩,⟨Z3085,(R (R Z7802 u40 40) u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z450 65),Z4538,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u78 Z1532 78),(R Z5648 u124 124),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7026,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3325⟩,⟨⟨(R u15 Z727 15),Z4799,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1833,(R Z5847 u106 106),Z1833,Z1833⟩,⟨(R u113 Z2635 113),(R (R Z7355 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3868,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u88 Z1158 88),(R Z5017 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2137,Z6561,Z2137,Z2137⟩,⟨(R u113 Z2943 113),Z7724,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u78 Z284 78),(R Z4366 u126 126),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1387,Z5536,Z1387,Z1387⟩,⟨Z2261,Z6857,Z2261,Z2261⟩,⟨Z3183,(R (R Z7832 u40 40) u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z525 15),Z4638,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1659,Z5711,Z1659,Z1659⟩,⟨(R u49 Z2515 49),(R (R Z7100 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3405⟩,⟨⟨(R u79 Z751 79),Z4849,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1869 u104 104),Z5979,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u84 Z2692 84),Z7391,(R u84 Z2692 84),(R u84 Z2692 84)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4006,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1235,(R Z5048 u76 76),Z1235,Z1235⟩,⟨Z2153,(R (R Z6643 u40 40) u104 104),Z2153,Z2153⟩,⟨Z2979,(R (R Z7752 u40 40) u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u79 Z344 79),Z4446,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u28 (R Z1415 u20 20) 28),(R Z5565 u126 126),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2316,Z6927,Z2316,Z2316⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z630 15),(R Z4692 u126 126),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u102 Z1751 102),(R Z5750 u124 124),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2538 113),Z7142,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4899 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1913,(R (R Z6074 u40 40) u104 104),Z1913,Z1913⟩,⟨Z2753,(R (R Z7469 u40 40) u104 104),Z2753,Z2753⟩,Z3726⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4078 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1287,(R Z5436 u106 106),Z1287,Z1287⟩,⟨Z2217,Z6729,Z2217,Z2217⟩,⟨(R u63 Z3019 63),(R (R Z7776 u40 40) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4498,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1494,(R (R Z5586 u124 124) u126 126),Z1494,Z1494⟩,⟨Z2360,(R (R Z6994 u40 40) u104 104),Z2360,Z2360⟩,(R u63 Z3268 63)⟩,⟨⟨(R u78 Z708 78),(R Z4728 u126 126),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1808,(R Z5785 u126 126),Z1808,Z1808⟩,⟨(R u113 Z2573 113),Z7166,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3581⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R Z4971 u76 76),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u102 Z1975 102),Z6154,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z2823 63),Z7595,(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3832,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1086 22),(R (R Z5000 u76 76) u124 124),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2105,(R (R Z6507 u40 40) u104 104),Z2105,Z2105⟩,⟨(R u88 Z2898 88),Z7700,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4344 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1335 u82 82) u92 92),Z5517,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2249,Z6837,Z2249,Z2249⟩,⟨(R u28 Z3091 28),(R (R Z7820 u40 40) u104 104),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R Z480 u14 14),(R Z4546 u124 124),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5658,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2478 u40 40),Z7034,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3352⟩,⟨⟨(R u15 Z732 15),Z4814,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1847,(R (R (R Z5852 u106 106) u124 124) u126 126),Z1847,Z1847⟩,⟨Z2655,Z7361,Z2655,Z2655⟩,Z3642⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3876,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u88 Z1165 88),(R Z5033 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2141,(R (R Z6603 u40 40) u104 104),Z2141,Z2141⟩,⟨(R u113 Z2953 113),Z7729,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z300,(R Z4396 u106 106),Z300,Z300⟩,⟨(R Z1392 u92 92),(R Z5540 u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2273,(R (R Z6866 u40 40) u104 104),Z2273,Z2273⟩,⟨Z3196,Z7836,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z555 79),(R Z4648 u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5715 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2526 113),Z7122,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3420⟩,⟨⟨(R u15 Z763 15),(R Z4866 u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1886,(R (R Z6002 u40 40) u104 104),Z1886,Z1886⟩,⟨(R u49 Z2707 49),Z7434,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4024 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1262,(R (R Z5054 u76 76) u124 124),Z1262,Z1262⟩,⟨Z2157,(R (R Z6650 u40 40) u104 104),Z2157,Z2157⟩,⟨Z2987,Z7756,Z2987,Z2987⟩⟩,⟨⟨Z354,Z4456,Z354,Z354⟩,⟨Z1447,(R (R Z5570 u106 106) u124 124),Z1447,Z1447⟩,⟨Z2327,Z6937,Z2327,Z2327⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z4702 u124 124),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1782,(R Z5768 u106 106),Z1782,Z1782⟩,⟨(R u49 Z2544 49),(R (R Z7154 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3505⟩,⟨⟨(R (R Z938 u17 17) u20 20),(R Z4952 u76 76),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R u102 Z1957 102),Z6086,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u22 Z2766 22),(R (R Z7473 u40 40) u104 104),(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3739⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z4100 u76 76),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u28 Z1292 28),Z5454,(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2224,Z6740,Z2224,Z2224⟩,⟨Z3042,(R (R Z7780 u40 40) u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u1 Z414 1),(R Z4506 u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1499,Z5598,Z1499,Z1499⟩,⟨(R (R Z2373 u14 14) u38 38),Z7000,(R (R Z2373 u14 14) u38 38),(R (R Z2373 u14 14) u38 38)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u78 Z713 78),(R Z4737 u76 76),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1813,(R Z5818 u106 106),Z1813,Z1813⟩,⟨(R u49 Z2595 49),Z7172,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3591⟩,⟨⟨Z1023,(R Z4976 u76 76),Z1023,Z1023⟩,⟨Z1990,(R (R Z6265 u40 40) u104 104),Z1990,Z1990⟩,⟨(R u127 Z2840 127),(R (R Z7614 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3771⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31385 ok31385)
