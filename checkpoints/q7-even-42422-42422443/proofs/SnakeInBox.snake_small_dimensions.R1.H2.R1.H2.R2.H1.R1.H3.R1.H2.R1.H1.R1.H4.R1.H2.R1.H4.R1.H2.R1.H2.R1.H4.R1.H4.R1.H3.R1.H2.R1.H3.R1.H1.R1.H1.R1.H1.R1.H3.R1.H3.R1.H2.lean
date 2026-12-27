import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s23002 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100066497314840) (lf 90117) (lf 90117)) (node (lf 31338833174537) (lf 16912449580) (lf 31338833174537) (lf 31338833174537)) (node (lf 8634058123378647646346) (lf 108858631249990) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7852679251) (lf 9002956955159259398182) (lf 7852679251) (lf 7852679251))) (node (node (lf 2885902347) (lf 14362632278) (lf 2885902347) (lf 2885902347)) (node (lf 8929061900174174208146) (lf 9298077853035035983936) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327403610133) (lf 765686708007419912) (lf 64327403610133) (lf 64327403610133)) (node (lf 2056315) (lf 8707836081472738623544) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 1080963973643681816) (lf 1220629) (lf 1220629)) (node (lf 66524279136297) (lf 891787499385962504) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766861) (lf 747678906567671828) (lf 139103053766861) (lf 139103053766861)) (node (lf 3219847) (lf 1098999263142936668) (lf 3219847) (lf 3219847))) (node (node (lf 14832345237) (lf 12214255656) (lf 14832345237) (lf 14832345237)) (node (lf 1564735) (lf 909832139498405930) (lf 1564735) (lf 1564735)) (node (lf 66528037642281) (lf 9002758795676143108132) (lf 66528037642281) (lf 66528037642281)) (lf 3260741))) (node (node (node (lf 1204363) (lf 112161125400616) (lf 1204363) (lf 1204363)) (node (lf 102816082649227) (lf 819754093865517108) (lf 102816082649227) (lf 102816082649227)) (node (lf 129757137707210) (lf 118760074444888) (lf 129757137707210) (lf 129757137707210)) (node (lf 68727597867093) (lf 945849385739649066) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13758603409) (lf 1116971880478474256) (lf 13758603409) (lf 13758603409)) (node (lf 31339638464533) (lf 117661435084876) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 972852292208787464) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70926889492541) (lf 972888576092618812) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1237015) (lf 837755296490520604) (lf 1237015) (lf 1237015)) (node (lf 136902151184567) (lf 81370236354580) (lf 136902151184567) (lf 136902151184567)) (node (lf 942181) (lf 7969795161945964691476) (lf 942181) (lf 942181)) (lf 3375389)) (node (node (lf 1237135) (lf 136347495596072) (lf 1237135) (lf 1237135)) (node (lf 1153027620231119008) (lf 97863514972210) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15772246187) (lf 828752498369429540) (lf 15772246187) (lf 15772246187)) (lf 3490139))) (node (node (node (lf 1351813) (lf 138546786959395) (lf 1351813) (lf 1351813)) (node (lf 11142328850567594819598) (lf 7084387493895012302902) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7583948817) (lf 6567707497755597504520) (lf 7583948817) (lf 7583948817)) (node (lf 1117027414004498612) (lf 97863514685490) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 11745239183) (lf 10469212184) (lf 11745239183) (lf 11745239183)) (node (lf 134702322458773) (lf 1117024657037197396) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777878) (lf 9002902895471056437256) (lf 1777878) (lf 1777878)) (node (lf 1153060609606975708) (lf 990902974870536260) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 48932092846089) (lf 9150404801462079504412) (lf 48932092846089) (lf 48932092846089)) (node (lf 102816351084699) (lf 860285396368900132) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990819) (lf 945837291111743508) (lf 1990819) (lf 1990819)) (lf 3244331)) (node (node (lf 352291) (lf 981883680853491756) (lf 352291) (lf 352291)) (node (lf 1035941177349128326) (lf 6375899196) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139104127639757) (lf 8117477209723059650596) (lf 139104127639757) (lf 139104127639757)) (lf 3195253))) (node (node (node (lf 13356032135) (lf 864793393975787578) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 9150666024534118629430) (lf 1466419) (lf 1466419)) (node (lf 8929206034056095482002) (lf 8117306057544056471560) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 990893079265771576) (lf 2039929) (lf 2039929))) (node (node (lf 10805715081) (lf 5637505048) (lf 10805715081) (lf 10805715081)) (node (lf 135802102669479) (lf 12818571324) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407790235) (lf 1098953083654569992) (lf 138003407790235) (lf 138003407790235)) (node (lf 2023615) (lf 134148204068932) (lf 2023615) (lf 2023615))) (node (node (lf 14698111123) (lf 98959536521256) (lf 14698111123) (lf 14698111123)) (node (lf 33539064438813) (lf 105014501015590) (lf 33539064438813) (lf 33539064438813)) (node (lf 134156258156708) (lf 8117540251321749930004) (lf 134156258156708) (lf 134156258156708)) (lf 3211577)) (node (node (lf 1368103) (lf 12885426220) (lf 1368103) (lf 1368103)) (node (lf 7046995977) (lf 115461539381316) (lf 7046995977) (lf 7046995977)) (node (lf 16175194287) (lf 765703200681836582) (lf 16175194287) (lf 16175194287)) (lf 3359103)))) (node (node (node (node (lf 155659) (lf 810737553593761820) (lf 155659) (lf 155659)) (node (lf 57728185999397) (lf 6715425586424339398702) (lf 57728185999397) (lf 57728185999397)) (node (lf 6241755211) (lf 990902975072010314) (lf 6241755211) (lf 6241755211)) (node (lf 7718199347) (lf 1062940778773151782) (lf 7718199347) (lf 7718199347))) (node (node (lf 1400971) (lf 16107462768) (lf 1400971) (lf 1400971)) (node (lf 31339638579237) (lf 1135012667535818816) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 801715505026449416) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599019) (lf 9003002001051137835064) (lf 16980599019) (lf 16980599019))) (node (node (lf 46732801187861) (lf 1116998268757737496) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524816023605) (lf 105012488110088) (lf 66524816023605) (lf 66524816023605)) (node (lf 138553297944780) (lf 6567806583544469602324) (lf 138553297944780) (lf 138553297944780)) (lf 3326211)) (node (node (lf 221207) (lf 1135009369000722472) (lf 221207) (lf 221207)) (node (lf 516143) (lf 105014769811498) (lf 516143) (lf 516143)) (node (lf 1925227) (lf 7969759141945038684196) (lf 1925227) (lf 1925227)) (lf 3195211))) (node (node (node (lf 7158066364012550996100) (lf 138549404860456) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053937981793255562) (lf 9297996781644673400884) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131405532717199) (lf 1062968266563772504) (lf 131405532717199) (lf 131405532717199)) (node (lf 112434676557187077582389300) (lf 1062942977796112426) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 112159850840196) (lf 102264245534736) (lf 112159850840196) (lf 112159850840196)) (node (lf 64325524299813) (lf 13825114190) (lf 64325524299813) (lf 64325524299813)) (node (lf 1777753) (lf 1098953083654209544) (lf 1777753) (lf 1777753)) (node (lf 68726792364093) (lf 118754235842620) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12282159251) (lf 810733698323677212) (lf 12282159251) (lf 12282159251)) (node (lf 1116998273120780468) (lf 945860935041040404) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1892581) (lf 828743699323617300) (lf 1892581) (lf 1892581)) (lf 3522845)) (node (node (lf 2214830105) (lf 16107044904) (lf 2214830105) (lf 2214830105)) (node (lf 680003) (lf 105015709040696) (lf 680003) (lf 680003)) (node (lf 68727060930637) (lf 972867685371576356) (lf 68727060930637) (lf 68727060930637)) (lf 3162467))) (node (node (node (lf 2617319431) (lf 819754099167117364) (lf 2617319431) (lf 2617319431)) (node (lf 11745419407) (lf 9150422830154240180278) (lf 11745419407) (lf 11745419407)) (node (lf 925713) (lf 7748299118475156291592) (lf 925713) (lf 925713)) (node (lf 8121147447) (lf 990889780730953778) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222791) (lf 98959536488472) (lf 11745222791) (lf 11745222791)) (node (lf 1098977826827436180) (lf 136353804124246) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2031833) (lf 9002920909869565952008) (lf 2031833) (lf 2031833)) (node (lf 1056863) (lf 990907372917112900) (lf 1056863) (lf 1056863))) (node (node (lf 84628054252200188107210760) (lf 9297996768450533867548) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 855786745484361882) (lf 90166329376804) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7852597349) (lf 1062930883168206868) (lf 7852597349) (lf 7852597349)) (lf 3359023)) (node (node (lf 1400995) (lf 864791188308672556) (lf 1400995) (lf 1400995)) (node (lf 5973270597) (lf 120959097602108) (lf 5973270597) (lf 5973270597)) (node (lf 139104127590605) (lf 8117513238520078680100) (lf 139104127590605) (lf 139104127590605)) (lf 3342709))) (node (node (node (lf 2751602697) (lf 1135009371618508858) (lf 2751602697) (lf 2751602697)) (node (lf 92487031319406406334308386) (lf 9150449853951027707962) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 48933972369429) (lf 6272640657369000624136) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905775554777) (lf 891813885987291192) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3422773267) (lf 864786790262095896) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651925158) (lf 12818645087) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 6567779561946705330196) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067577) (lf 1098987168515031110) (lf 8658067577) (lf 8658067577))) (node (node (lf 8043618171440365453450) (lf 112155286667304) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221977629) (lf 945860936248999974) (lf 35738221977629) (lf 35738221977629)) (node (lf 6912794663) (lf 990873288862040084) (lf 6912794663) (lf 6912794663)) (lf 3506491)) (node (node (lf 88859811084653856798556166) (lf 13690830892) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159817) (lf 120959097602116) (lf 7047159817) (lf 7047159817)) (node (lf 16040911023) (lf 7969822193439333613606) (lf 16040911023) (lf 16040911023)) (lf 3539327)))) (node (node (node (node (lf 1138821) (lf 927831143905607708) (lf 1138821) (lf 1138821)) (node (lf 10920940896786378424328) (lf 9297978763947629002798) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 59929625469003) (lf 972892981051457618) (lf 59929625469003) (lf 59929625469003)) (node (lf 16443662515) (lf 7969822195638356869162) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476885643) (lf 810727101253746704) (lf 11476885643) (lf 11476885643)) (node (lf 33538661834773) (lf 136352327729216) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311441748119) (lf 828737102253850632) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846315707) (lf 111055641018428) (lf 16846315707) (lf 16846315707))) (node (node (lf 99516339626131) (lf 13825064984) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953443865) (lf 860277698713649172) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826911) (lf 7748398204264028389396) (lf 1826911) (lf 1826911)) (lf 3178773)) (node (node (lf 1319067) (lf 1135012667535654952) (lf 1319067) (lf 1319067)) (node (lf 1564847) (lf 860288695843356722) (lf 1564847) (lf 1564847)) (node (lf 16040960235) (lf 801730897652367396) (lf 16040960235) (lf 16040960235)) (lf 3211601))) (node (node (node (lf 4630585349) (lf 102259078152236) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964965) (lf 112162266251316) (lf 59926403964965) (lf 59926403964965)) (node (lf 1071978770998050958) (lf 1098999268176199772) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 136905641320629) (lf 8117540263416377835562) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1171471) (lf 9664364560) (lf 1171471) (lf 1171471)) (node (lf 101716973740181) (lf 136353267253326) (lf 101716973740181) (lf 101716973740181)) (node (lf 8120901719) (lf 972852292208853000) (lf 8120901719) (lf 8120901719)) (node (lf 139105067245805) (lf 129749620686908) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14429905047) (lf 10469343260) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 990896931314827284) (lf 1531963) (lf 1531963)) (node (lf 1876131) (lf 828743702276407316) (lf 1876131) (lf 1876131)) (lf 3195173)) (node (node (lf 4362346521) (lf 1135043453861691432) (lf 4362346521) (lf 4362346521)) (node (lf 5704884293) (lf 945860937456959544) (lf 5704884293) (lf 5704884293)) (node (lf 110016824881924623630630988) (lf 1098968476816998436) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3178861))) (node (node (node (lf 9597689991) (lf 12080930868) (lf 9597689991) (lf 9597689991)) (node (lf 16174817455) (lf 105565330604086) (lf 16174817455) (lf 16174817455)) (node (lf 102158438020456222141603906) (lf 9002677715489687502856) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130791) (lf 8117513246216660074546) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 112155286634520) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 138553095848026) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825607806998102042) (lf 8117540244724680163336) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2105595) (lf 990910671452045380) (lf 2105595) (lf 2105595))) (node (node (lf 6107144219) (lf 112160655638556) (lf 6107144219) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 972882533879054372) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 909808495569223700) (lf 7315693637) (lf 7315693637)) (lf 3277107)) (node (node (lf 88253503491431971867082756) (lf 918836583665713196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 581641) (lf 129755190755388) (lf 581641) (lf 581641)) (node (lf 1135039063399416012) (lf 8707836070477622345764) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3449251))) (node (node (node (lf 79174032212100) (lf 1080969474624847936) (lf 79174032212100) (lf 79174032212100)) (node (lf 100617462112403) (lf 113262180548666) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327135158341) (lf 747672309497905160) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303956283577) (lf 101162049634360) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12013707411) (lf 98961684070424) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 860278797419986952) (lf 1515577) (lf 1515577)) (node (lf 68725718605909) (lf 7453223277486374420500) (lf 68725718605909) (lf 68725718605909)) (node (lf 8657969217) (lf 990907373722501202) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663781805736280084) (lf 138546786959400) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723839311901) (lf 91266445205542) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577781927) (lf 1098959680724336660) (lf 16577781927) (lf 16577781927)) (lf 3375425)) (node (node (lf 819750800901554310) (lf 688172) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385788735498) (lf 6980100164) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211053) (lf 91266444918822) (lf 7584211053) (lf 7584211053)) (lf 819744752043212816)))) (node (node (node (node (lf 1138823) (lf 1134996726765027356) (lf 1138823) (lf 1138823)) (node (lf 90067113590792198824411146) (lf 11677630510) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59929625468997) (lf 1062964973599031378) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846315699) (lf 990885382684377130) (lf 16846315699) (lf 16846315699))) (node (node (lf 13758505099) (lf 85771570872336) (lf 13758505099) (lf 13758505099)) (node (lf 64324987412501) (lf 13690896460) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211661586583) (lf 8707691939896383438856) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298289549712696230074) (lf 6979878972) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 98966516703378) (lf 16107044888) (lf 98966516703378) (lf 98966516703378)) (node (lf 94300641405253634983526424) (lf 860288693830090772) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1827035) (lf 801722102096216084) (lf 1827035) (lf 1827035)) (lf 3408153)) (node (node (lf 1269911) (lf 1135019264605519912) (lf 1269911) (lf 1269911)) (node (lf 11806492703664705568800) (lf 945860937054306354) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943819) (lf 828752495416639524) (lf 16040943819) (lf 16040943819)) (lf 3277139))) (node (node (node (lf 1122437) (lf 119857706909740) (lf 1122437) (lf 1122437)) (node (lf 25841409253391) (lf 119858847760436) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583948877) (lf 134148204068959) (lf 7583948877) (lf 7583948877)) (node (lf 136905641205941) (lf 828760191998033970) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3154239495) (lf 136349106503696) (lf 3154239495) (lf 3154239495)) (node (lf 134702322573461) (lf 14630469716) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973385241) (lf 1098953083654275080) (lf 5973385241) (lf 5973385241)) (node (lf 141304224653533) (lf 108858631045188) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 18143619751945) (lf 98966515908636) (lf 18143619751945) (lf 18143619751945)) (node (lf 32439015923739) (lf 1062954525352886292) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892515) (lf 972858889278554132) (lf 1892515) (lf 1892515)) (lf 3326245)) (node (node (lf 12953329809) (lf 837768490630152236) (lf 12953329809) (lf 12953329809)) (node (lf 118211393151111) (lf 101162049855544) (lf 118211393151111) (lf 118211393151111)) (node (lf 110016824868412175078228012) (lf 990882084149559332) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3285391))) (node (node (node (lf 11208351879) (lf 981884785264377910) (lf 11208351879) (lf 11208351879)) (node (lf 16107700398) (lf 1116992771199762486) (lf 16107700398) (lf 16107700398)) (node (lf 133605361377491) (lf 6789140484234552836104) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880247) (lf 101159633649720) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956873) (lf 136347495235608) (lf 9731956873) (lf 9731956873)) (node (lf 101717107957927) (lf 105014501302310) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139083) (lf 990866691792273416) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056439) (lf 120953259130948) (lf 2056439) (lf 2056439))) (node (node (lf 10537361547) (lf 117658213859356) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311931) (lf 1098983323445657636) (lf 68723839311931) (lf 68723839311931)) (node (lf 6778560549) (lf 8117513229723985657876) (lf 6778560549) (lf 6778560549)) (lf 3424567)) (node (node (lf 98967120789636) (lf 1116994970222805036) (lf 98967120789636) (lf 98967120789636)) (node (lf 860229) (lf 108858027065412) (lf 860229) (lf 860229)) (node (lf 7449731119) (lf 9003001990056021557284) (lf 7449731119) (lf 7449731119)) (lf 3375485))) (node (node (node (lf 9664798852) (lf 13825761358) (lf 9664798852) (lf 9664798852)) (node (lf 102816619585683) (lf 131953878499386) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672078421) (lf 8707610875103090622472) (lf 64327672078421) (lf 64327672078421)) (node (lf 1153058410315284664) (lf 7969939296925250109496) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013756563) (lf 837769590141796376) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558569) (lf 105012487815176) (lf 35737953558569) (lf 35737953558569)) (node (lf 51132995575837) (lf 738671709728833556) (lf 51132995575837) (lf 51132995575837)) (node (lf 17249018097) (lf 8707854113463434182744) (lf 17249018097) (lf 17249018097))) (node (node (lf 14832345243) (lf 98961684070440) (lf 14832345243) (lf 14832345243)) (node (lf 68723570745373) (lf 860288695306485802) (lf 68723570745373) (lf 68723570745373)) (node (lf 62129454243881) (lf 7969741127546529169444) (lf 62129454243881) (lf 62129454243881)) (lf 3522881)) (node (node (lf 8486322024707295297670) (lf 14362001452) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 134153237332036) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194349) (lf 91266444984358) (lf 16175194349) (lf 16175194349)) (lf 89620666875928))))) (node (node (node (node (node (lf 155653) (lf 1335320) (lf 155653) (lf 155653)) (node (lf 57728185999399) (lf 1117024657037197356) (lf 57728185999399) (lf 57728185999399)) (node (lf 8634058124478159274122) (lf 122608834904134) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 972868785957175334) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033517067) (lf 14362894422) (lf 5033517067) (lf 5033517067)) (node (lf 8929061901273685835922) (lf 113262583201856) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045637) (lf 765686710423339016) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615707) (lf 9002983986652628320312) (lf 8389615707) (lf 8389615707))) (node (node (lf 29139004497941) (lf 1116992771199516696) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279136281) (lf 972882532000006152) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733389981) (lf 7748380189865518874644) (lf 121510733389981) (lf 121510733389981)) (node (lf 3285391) (lf 1099008059235991656) (lf 3285391) (lf 3285391))) (node (node (lf 990879889489084564) (lf 1116992771199516712) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 532543) (lf 945860936517435434) (lf 532543) (lf 532543)) (node (lf 7584161833) (lf 6789167521225479897124) (lf 7584161833) (lf 7584161833)) (lf 3293509))) (node (node (node (lf 1335435) (lf 119857706909736) (lf 1335435) (lf 1335435)) (node (lf 129205167055019) (lf 7896026217641687826484) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695823) (lf 118754235899992) (lf 1695823) (lf 1695823)) (node (lf 68727597867061) (lf 972870983906525226) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13758603397) (lf 9664036880) (lf 13758603397) (lf 13758603397)) (node (lf 64325255864357) (lf 119860458373196) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061571222) (lf 990866690986704904) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329366109) (lf 990902974870536252) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691192343) (lf 864776894657396764) (lf 3691192343) (lf 3691192343)) (node (lf 136902151184565) (lf 891794096455729172) (lf 136902151184565) (lf 136902151184565)) (node (lf 876647) (lf 8117369114535909539860) (lf 876647) (lf 876647)) (lf 3391773)) (node (node (lf 1564823) (lf 138546787287080) (lf 1564823) (lf 1564823)) (node (lf 565315) (lf 1062954527366152242) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 8707691955289546227748) (lf 1941613) (lf 1941613)) (lf 3244381))) (node (node (node (lf 11074183301) (lf 138549404860460) (lf 11074183301) (lf 11074183301)) (node (lf 11745452199) (lf 7527109351664846848054) (lf 11745452199) (lf 11745452199)) (node (lf 925773) (lf 666607515668217864) (lf 925773) (lf 925773)) (node (lf 1135041812513980596) (lf 1062947375842558002) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13892722831) (lf 1080949679992307736) (lf 13892722831) (lf 13892722831)) (node (lf 828761849185206420) (lf 1135039055815114836) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16644776150) (lf 7969903241739952013320) (lf 16644776150) (lf 16644776150)) (node (lf 1153060609606910172) (lf 111057654333508) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 84628054144109948558278664) (lf 7084387479601361141788) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 138001260109995) (lf 860288694903832612) (lf 138001260109995) (lf 138001260109995)) (node (lf 8929278100447367282850) (lf 972858889278619668) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260715)) (node (node (lf 417827) (lf 12080021548) (lf 417827) (lf 417827)) (node (lf 1035945575395639430) (lf 111063492804668) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104396091621) (lf 8707773020082839044132) (lf 139104396091621) (lf 139104396091621)) (lf 3228021))) (node (node (node (lf 7305658333200028598407) (lf 927843788759089210) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 32439284441139) (lf 7527136375461634375738) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133264076883) (lf 738665112659066888) (lf 51133264076883) (lf 51133264076883)) (node (lf 66528306077785) (lf 101162049568824) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1204243) (lf 360472) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 12818571332) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 9003074032256896827400) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958111) (lf 1099008059235991620) (lf 1958111) (lf 1958111))) (node (node (lf 12550627467) (lf 100059182366760) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860077) (lf 105014501081126) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047274567) (lf 972858890352525332) (lf 7047274567) (lf 7047274567)) (lf 3277113)) (node (node (lf 30239724216359) (lf 1116998268757737516) (lf 30239724216359) (lf 30239724216359)) (node (lf 860249) (lf 115455096930372) (lf 860249) (lf 860249)) (node (lf 16040943823) (lf 765703203097755686) (lf 16040943823) (lf 16040943823)) (lf 3383707)))) (node (node (node (node (lf 548875) (lf 819744752848519196) (lf 548875) (lf 548875)) (node (lf 57727112224777) (lf 6862999539014284247086) (lf 57727112224777) (lf 57727112224777)) (node (lf 7315497035) (lf 111057654505546) (lf 7315497035) (lf 7315497035)) (node (lf 16577896691) (lf 1098969576328986662) (lf 16577896691) (lf 16577896691))) (node (node (lf 1663115) (lf 16912769148) (lf 1663115) (lf 1663115)) (node (lf 31339638579221) (lf 117660629778496) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215151126) (lf 801715507442368520) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599003) (lf 1098979471933636664) (lf 16980599003) (lf 16980599003))) (node (node (lf 83417800140907063963435012) (lf 1135012667535654936) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339638497305) (lf 74773770788872) (lf 31339638497305) (lf 31339638497305)) (node (lf 121510666272924) (lf 6789167512429386874900) (lf 121510666272924) (lf 121510666272924)) (lf 3293449)) (node (node (lf 778267) (lf 918839882200645672) (lf 778267) (lf 778267)) (node (lf 1581247) (lf 93465468461098) (lf 1581247) (lf 1581247)) (node (lf 7315742795) (lf 8117333094534983532580) (lf 7315742795) (lf 7315742795)) (lf 3244363))) (node (node (node (lf 1089541) (lf 98966985670700) (lf 1089541) (lf 1089541)) (node (lf 1053944578863022218) (lf 864790090139303988) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405532684431) (lf 1098997069152944216) (lf 131405532684431) (lf 131405532684431)) (node (lf 112434528969722038816768052) (lf 1098971775351947306) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 112160656195722) (lf 105562780467216) (lf 112160656195722) (lf 112160656195722)) (node (lf 64325524299797) (lf 117661569302606) (lf 64325524299797) (lf 64325524299797)) (node (lf 5973401685) (lf 891787497708224520) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658419772) (lf 1062968266563715132) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14429642899) (lf 837755296490553372) (lf 14429642899) (lf 14429642899)) (node (lf 136351858475188) (lf 945837291984273428) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925349) (lf 828743699860488212) (lf 1925349) (lf 1925349)) (lf 3440927)) (node (node (lf 2214830097) (lf 16643981352) (lf 2214830097) (lf 2214830097)) (node (lf 1630403) (lf 101161445654584) (lf 1630403) (lf 1630403)) (node (lf 68727060930605) (lf 990882084149493796) (lf 68727060930605) (lf 68727060930605)) (lf 3260771))) (node (node (node (lf 4764803079) (lf 837768497676632116) (lf 4764803079) (lf 4764803079)) (node (lf 16040452263) (lf 9297996782744185028662) (lf 16040452263) (lf 16040452263)) (node (lf 1513271052682756112) (lf 7969660047360073564168) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 7986798647) (lf 97863514751026) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892706439) (lf 100059182333976) (lf 13892706439) (lf 13892706439)) (node (lf 1098979476296204436) (lf 138552827412566) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1794139) (lf 7969939270536971042824) (lf 1794139) (lf 1794139)) (node (lf 1007735) (lf 115455700910148) (lf 1007735) (lf 1007735))) (node (node (lf 84628054252200188107194376) (lf 864776895999770652) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1126004372998078634) (lf 891817740586237988) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047258181) (lf 1098959680724041748) (lf 7047258181) (lf 7047258181)) (lf 3457327)) (node (node (lf 1466531) (lf 12214255660) (lf 1466531) (lf 1466531)) (node (lf 7047012421) (lf 120952655151164) (lf 7047012421) (lf 7047012421)) (node (lf 9298240007368016167116) (lf 9002956954059747770404) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3252619))) (node (node (node (lf 2751668233) (lf 927847087293972544) (lf 2751668233) (lf 2751668233)) (node (lf 92487031301390908245950482) (lf 9298023806540972556346) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995625029) (lf 6567788562548890320904) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775554745) (lf 945857082321043512) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5570453523) (lf 1080959575597105176) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 129755190755423) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 6789140490831622602772) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067569) (lf 8117540285406610391122) (lf 8658067569) (lf 8658067569))) (node (node (lf 1286173) (lf 360488) (lf 1286173) (lf 1286173)) (node (lf 68723839311925) (lf 972882534013272102) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040911047) (lf 8707854076080038838292) (lf 16040911047) (lf 16040911047)) (lf 3178813)) (node (node (lf 100617059360903) (lf 1135019264605519916) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291233317385855918146) (lf 120952655151172) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040714415) (lf 8117396146029278461990) (lf 16040714415) (lf 16040714415)) (lf 89619861667856)))) (node (node (node (node (lf 1204357) (lf 10940022812) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 9297996778346138517550) (lf 1400875) (lf 1400875)) (node (lf 6241755205) (lf 990907379560972370) (lf 6241755205) (lf 6241755205)) (node (lf 16577880275) (lf 8707691958588081111082) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624369291) (lf 79170474541072) (lf 13624369291) (lf 13624369291)) (node (lf 64325524299827) (lf 138551351017536) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804250415303) (lf 828737102790721544) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846250203) (lf 115454224400444) (lf 16846250203) (lf 16846250203))) (node (node (lf 99516339626117) (lf 688152) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524816023593) (lf 860278798225293332) (lf 66524816023593) (lf 66524816023593)) (node (lf 778331) (lf 765693307493105684) (lf 778331) (lf 778331)) (lf 3277077)) (node (node (lf 1319063) (lf 13690830888) (lf 1319063) (lf 1319063)) (node (lf 1581121) (lf 105015306321970) (lf 1581121) (lf 1581121)) (node (lf 16846266603) (lf 7969795170742057713700) (lf 16846266603) (lf 16846266603)) (lf 3260753))) (node (node (node (lf 2483200005) (lf 105564055535660) (lf 2483200005) (lf 2483200005)) (node (lf 59927477723179) (lf 113261777895476) (lf 59927477723179) (lf 59927477723179)) (node (lf 1071978770998018190) (lf 129755190755432) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104664576181) (lf 8707836073776157229098) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3154255887) (lf 117657408552976) (lf 3154255887) (lf 3154255887)) (node (lf 134702591025331) (lf 138552290541646) (lf 134702591025331) (lf 134702591025331)) (node (lf 5973401625) (lf 990866690986770440) (lf 5973401625) (lf 5973401625)) (node (lf 139105067245789) (lf 134148204068924) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 963870385950048390) (lf 1134992876326191132) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 33539064487979) (lf 990873288258060308) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925351) (lf 8707691946493453205524) (lf 1925351) (lf 1925351)) (lf 3227941)) (node (node (lf 4362346513) (lf 837765192095219756) (lf 4362346513) (lf 4362346513)) (node (lf 97926681115943859833552900) (lf 972882535221231672) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 110016824881924623630630956) (lf 909817289648930852) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3244397))) (node (node (node (lf 10134560903) (lf 1080962877555081268) (lf 10134560903) (lf 10134560903)) (node (lf 16174669969) (lf 9150449851752004452406) (lf 16174669969) (lf 16174669969)) (node (lf 102158438002440724053245970) (lf 6125057697579801018376) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130775) (lf 9002956961756329164850) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140973577) (lf 5637472280) (lf 1140973577) (lf 1140973577)) (node (lf 65424633258023) (lf 136355548954736) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439179) (lf 972852293282758664) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105591) (lf 118754235842628) (lf 2105591) (lf 2105591))) (node (node (lf 6107389979) (lf 113260167282716) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026805) (lf 990896932388569124) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315693605) (lf 8707773011286746021908) (lf 7315693605) (lf 7315693605)) (lf 3309875)) (node (node (lf 88255274414894044227608610) (lf 102260219002924) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 7047159879) (lf 129749620613180) (lf 7047159879) (lf 7047159879)) (node (lf 1135037413930598604) (lf 9002983975657512042532) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3506553))) (node (node (node (lf 79174032212100) (lf 1135012670153392192) (lf 79174032212100) (lf 79174032212100)) (node (lf 133602945179827) (lf 12482936890) (lf 133602945179827) (lf 133602945179827)) (node (lf 46734814781461) (lf 7969741112153366380552) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641107641) (lf 1062950674377506872) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14161191059) (lf 963869282075574296) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558581) (lf 860288693024784392) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133398294557) (lf 7748371182666264117268) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050873) (lf 9003002015344788996178) (lf 17249050873) (lf 17249050873))) (node (node (lf 10478164998020239958042) (lf 819754091852234792) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 33538661785629) (lf 1062954526560845862) (lf 33538661785629) (lf 33538661785629)) (node (lf 15503777959) (lf 6272640672762163413028) (lf 15503777959) (lf 15503777959)) (lf 3408193)) (node (node (lf 1035927981531652258) (lf 131948912214060) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120410416455883) (lf 14966128708) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584194665) (lf 1062940778772791334) (lf 7584194665) (lf 7584194665)) (lf 864780748316999696)))) (node (node (node (node (lf 1204359) (lf 10939105320) (lf 1204359) (lf 1204359)) (node (lf 90068884532267570048622626) (lf 9150666020136072118318) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 14832738507) (lf 1062964968028889170) (lf 14832738507) (lf 14832738507)) (node (lf 16309182643) (lf 93465468174378) (lf 16309182643) (lf 16309182643))) (node (node (lf 13758603403) (lf 79167790317584) (lf 13758603403) (lf 13758603403)) (node (lf 33538930286629) (lf 1080976068271833164) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804116164759) (lf 74771354583048) (lf 135804116164759) (lf 135804116164759)) (node (lf 2072701) (lf 129749620391996) (lf 2072701) (lf 2072701))) (node (node (lf 98966046916740) (lf 16643981336) (lf 98966046916740) (lf 98966046916740)) (node (lf 94300641436780481642561560) (lf 828743701672427540) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1827031) (lf 7305712375291212873748) (lf 1827031) (lf 1827031)) (lf 3424537)) (node (node (lf 1269903) (lf 13825065000) (lf 1269903) (lf 1269903)) (node (lf 12953526433) (lf 972882534818578482) (lf 12953526433) (lf 12953526433)) (node (lf 16040943787) (lf 828752495953510436) (lf 16040943787) (lf 16040943787)) (lf 3293523))) (node (node (node (lf 10000343173) (lf 1335340) (lf 10000343173) (lf 10000343173)) (node (lf 61026049810471) (lf 131953475846196) (lf 61026049810471) (lf 61026049810471)) (node (lf 5302231057) (lf 1099008064269221996) (lf 5302231057) (lf 5302231057)) (node (lf 139104664461493) (lf 7969822200036403380274) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5301723143) (lf 138548129792016) (lf 5301723143) (lf 5301723143)) (node (lf 101716973625493) (lf 16107044948) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426865689) (lf 7969885227341442498568) (lf 66526426865689) (lf 66526426865689)) (node (lf 139104664527069) (lf 1062958370958917700) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 31337759285257) (lf 9297969746852769595420) (lf 31337759285257) (lf 31337759285257)) (node (lf 67623924949035) (lf 1062930883168428052) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990891) (lf 81370840268820) (lf 1990891) (lf 1990891)) (lf 3260711)) (node (node (lf 105563922071696) (lf 864790088797028396) (lf 105563922071696) (lf 105563922071696)) (node (lf 127008023044231) (lf 1062954527768805432) (lf 127008023044231) (lf 127008023044231)) (node (lf 110016824881924623227781164) (lf 90166933356580) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3408241))) (node (node (node (lf 13355835527) (lf 12215148598) (lf 13355835527) (lf 13355835527)) (node (lf 16107552912) (lf 1135007169977679926) (lf 16107552912) (lf 16107552912)) (node (lf 1089990970954113218) (lf 738665109706276872) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781975) (lf 909828284765143096) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805715081) (lf 98959536521240) (lf 10805715081) (lf 10805715081)) (node (lf 101717107957911) (lf 105014769737770) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733373595) (lf 8707854069482969071624) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056431) (lf 1062970465587003460) (lf 2056431) (lf 2056431))) (node (node (lf 12550643867) (lf 119857237147676) (lf 12550643867) (lf 12550643867)) (node (lf 33539064504365) (lf 860280998456541222) (lf 33539064504365) (lf 33539064504365)) (node (lf 16443613413) (lf 945837292588253204) (lf 16443613413) (lf 16443613413)) (lf 3473719)) (node (node (lf 125355399856260) (lf 1135009369000722476) (lf 125355399856260) (lf 125355399856260)) (node (lf 565257) (lf 122608834625604) (lf 565257) (lf 565257)) (node (lf 16175194347) (lf 1062939679261524004) (lf 16175194347) (lf 16175194347)) (lf 3391869))) (node (node (node (lf 1138699) (lf 13826023502) (lf 1138699) (lf 1138699)) (node (lf 6863008549520194945170) (lf 138550948364346) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51133264076821) (lf 9002758780282980319240) (lf 51133264076821) (lf 51133264076821)) (node (lf 1121531563521802424) (lf 8117513249515194957880) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161240211) (lf 864791188308672536) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558553) (lf 74773166587912) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718556701) (lf 8707601874500905631764) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249018049) (lf 9003002018643323879512) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805813397) (lf 12080021544) (lf 10805813397) (lf 10805813397)) (node (lf 95507501207548606221221916) (lf 105014769451050) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8121032807) (lf 8117315080136474017828) (lf 8121032807) (lf 8121032807)) (lf 3547567)) (node (node (lf 31338833174565) (lf 14630469676) (lf 31338833174565) (lf 31338833174565)) (node (lf 8634058124478226456770) (lf 134148203995204) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 17248952557) (lf 1062940778772856870) (lf 17248952557) (lf 17248952557)) (lf 10939105304))))) (node (node (node (node (node (lf 286725) (lf 89620666974236) (lf 286725) (lf 286725)) (node (lf 57727112241161) (lf 1135039055815114796) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 945866978798223434) (lf 1679437) (lf 1679437)) (node (lf 7986896947) (lf 990883184466690086) (lf 7986896947) (lf 7986896947))) (node (node (lf 1171595) (lf 14631067738) (lf 1171595) (lf 1171595)) (node (lf 1482805) (lf 12885590080) (lf 1482805) (lf 1482805)) (node (lf 51132995510293) (lf 8707628889501600137224) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615675) (lf 990893080071340088) (lf 8389615675) (lf 8389615675))) (node (node (lf 46731190542357) (lf 918839882200645656) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953542185) (lf 972852292678778888) (lf 35737953542185) (lf 35737953542185)) (node (lf 139103053766813) (lf 747678908983590932) (lf 139103053766813) (lf 139103053766813)) (lf 3293443)) (node (node (lf 270359) (lf 864793387331960872) (lf 270359) (lf 270359)) (node (lf 516155) (lf 972882534281707562) (lf 516155) (lf 516155)) (node (lf 8121032745) (lf 765702100633337892) (lf 8121032745) (lf 8121032745)) (lf 3342661))) (node (node (node (lf 1597579) (lf 1335336) (lf 1597579) (lf 1597579)) (node (lf 837765199679471754) (lf 7084387492795500675124) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405532717255) (lf 122610042863704) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528305913909) (lf 990885382684442666) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 85771571773572) (lf 98965710602256) (lf 85771571773572) (lf 85771571773572)) (node (lf 64325255864341) (lf 131955086458956) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061472918) (lf 74773770502152) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329366077) (lf 972892974139195452) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838675991) (lf 10469310492) (lf 5838675991) (lf 5838675991)) (node (lf 105565532897460) (lf 909832138022010900) (lf 105565532897460) (lf 105565532897460)) (node (lf 942187) (lf 801722104512135188) (lf 942187) (lf 942187)) (lf 3440925)) (node (node (lf 1564815) (lf 14362001448) (lf 1564815) (lf 1564815)) (node (lf 581699) (lf 1098983324385181746) (lf 581699) (lf 581699)) (node (lf 62129722712141) (lf 9002839860469435924516) (lf 62129722712141) (lf 62129722712141)) (lf 3318163))) (node (node (node (lf 1105927) (lf 138546787147820) (lf 1105927) (lf 1105927)) (node (lf 11745452175) (lf 837769591886659638) (lf 11745452175) (lf 11745452175)) (node (lf 630801) (lf 666607516205088776) (lf 630801) (lf 630801)) (node (lf 1135043461982748852) (lf 1098976173398392882) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 11745222795) (lf 1134992876326060056) (lf 11745222795) (lf 11745222795)) (node (lf 1098979476296319140) (lf 119861129461846) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16644776150) (lf 909801898499457032) (lf 16644776150) (lf 16644776150)) (node (lf 1139548161054703836) (lf 1062960569982206020) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 84628054252200188107210772) (lf 837755298235498524) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138001260109979) (lf 105014366797860) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876069) (lf 990873288056537108) (lf 1876069) (lf 1876069)) (lf 3309867)) (node (node (lf 1351843) (lf 1135006070465789996) (lf 1351843) (lf 1351843)) (node (lf 8486466157489704943750) (lf 115461539381308) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507057823949) (lf 9002920925262728740900) (lf 132507057823949) (lf 132507057823949)) (lf 3277173))) (node (node (node (lf 22541666230281) (lf 12483584058) (lf 22541666230281) (lf 22541666230281)) (node (lf 63225878470707) (lf 864793388674187322) (lf 63225878470707) (lf 63225878470707)) (node (lf 48933972369477) (lf 8707601867903835865096) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528306077753) (lf 1062950674377441336) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3422724115) (lf 131948911886360) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418967) (lf 118760074371160) (lf 135801968418967) (lf 135801968418967)) (node (lf 8191345281055680184474) (lf 6125057704176870785044) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1958079) (lf 972886378143219782) (lf 1958079) (lf 1958079))) (node (node (lf 14698111115) (lf 102258474057768) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860061) (lf 891817740720455718) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274535) (lf 8707836061681529323540) (lf 7047274535) (lf 7047274535)) (lf 3359035)) (node (node (lf 30239724199943) (lf 1135012667535654956) (lf 30239724199943) (lf 30239724199943)) (node (lf 729097) (lf 118753631862852) (lf 729097) (lf 729097)) (node (lf 16040943791) (lf 8707628905994274553894) (lf 16040943791) (lf 16040943791)) (lf 3441023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837759151358033948) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 810743596075876398) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132458688581) (lf 1062960569982378058) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846332147) (lf 828755793951522858) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476787339) (lf 1135039058432458864) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864371) (lf 119859653066816) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038939215052822) (lf 8707664918298619166728) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980598971) (lf 9003074058645175894072) (lf 16980598971) (lf 16980598971))) (node (node (lf 83418980840614172431630340) (lf 13690830872) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279119913) (lf 122604674154504) (lf 66524279119913) (lf 66524279119913)) (node (lf 138553297944732) (lf 765693305077186580) (lf 138553297944732) (lf 138553297944732)) (lf 3244303)) (node (node (lf 778263) (lf 12885426216) (lf 778263) (lf 778263)) (node (lf 1564859) (lf 1062954526829281322) (lf 1564859) (lf 1564859)) (node (lf 7315742763) (lf 765702103586127908) (lf 7315742763) (lf 7315742763)) (lf 3293515))) (node (node (node (lf 1409359877) (lf 100066497314860) (lf 1409359877) (lf 1409359877)) (node (lf 8633913991695749628042) (lf 7896071253637961613364) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998051014) (lf 120953259155548) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 112434676543674628493180980) (lf 8707773023381373927466) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 112160656146564) (lf 112159850332176) (lf 112160656146564) (lf 112160656146564)) (node (lf 64324987297813) (lf 119860592590926) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526426882133) (lf 909801896486141960) (lf 66526426882133) (lf 66526426882133)) (node (lf 114852675792889672658288700) (lf 1098997064119550012) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282159239) (lf 864776894657429532) (lf 12282159239) (lf 12282159239)) (node (lf 136352328261814) (lf 972882532805312532) (lf 136352328261814) (lf 136352328261814)) (node (lf 1990885) (lf 7748461254658811691028) (lf 1990885) (lf 1990885)) (lf 3490079)) (node (node (lf 4362346525) (lf 16912449576) (lf 4362346525) (lf 4362346525)) (node (lf 1663171) (lf 891813887665029176) (lf 1663171) (lf 1663171)) (node (lf 62129722466349) (lf 90166933291044) (lf 62129722466349) (lf 62129722466349)) (lf 3342691))) (node (node (node (lf 2617368583) (lf 963869287243235380) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959233624260750) (lf 7527136373262611120182) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 666607518621007880) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 1062947375842623538) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892968591) (lf 102258474024984) (lf 13892968591) (lf 13892968591)) (node (lf 1499191) (lf 131956025983066) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 8117513223126915891208) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007711) (lf 1062964968028782660) (lf 1007711) (lf 1007711))) (node (node (lf 1269787) (lf 105563585773596) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078618) (lf 909832139095752740) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047258149) (lf 891794097059708948) (lf 7047258149) (lf 7047258149)) (lf 3162419)) (node (node (lf 1351717) (lf 1135007169977434156) (lf 1351717) (lf 1351717)) (node (lf 4765294601) (lf 12818645052) (lf 4765294601) (lf 4765294601)) (node (lf 1135039063399416036) (lf 8117540260117842952228) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3375481))) (node (node (node (lf 79790579942186610048679940) (lf 105558753960000) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 92487031319405306755432466) (lf 112162668904506) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672045651) (lf 6789149491433807593480) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775325369) (lf 972878680487919672) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10134659219) (lf 819754091852234776) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 860268901815189512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 738671706776043540) (lf 1810525) (lf 1810525)) (node (lf 8658067521) (lf 8707836095766389784658) (lf 8658067521) (lf 8658067521))) (node (node (lf 33537319477269) (lf 131948911886376) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738221912093) (lf 990896932522786854) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040911015) (lf 9003001981259928535060) (lf 16040911015) (lf 16040911015)) (lf 3277117)) (node (node (lf 127005875364007) (lf 13825065004) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 6979878975) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8855513644349823500462) (lf 828753597881057318) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 89619861700624)))) (node (node (node (node (lf 1335429) (lf 1080953531236483100) (lf 1335429) (lf 1335429)) (node (lf 32438747504683) (lf 864786791604420654) (lf 32438747504683) (lf 32438747504683)) (node (lf 7315497029) (lf 115461539561554) (lf 7315497029) (lf 7315497029)) (node (lf 16577880243) (lf 93463052255274) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624500363) (lf 9663873040) (lf 13624500363) (lf 13624500363)) (node (lf 29140480991253) (lf 113263388508236) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441649815) (lf 7969822176946659196936) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846250171) (lf 118753161936956) (lf 16846250171) (lf 16846250171))) (node (node (lf 810733704834072708) (lf 14362001432) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524816023577) (lf 860280997248581652) (lf 66524816023577) (lf 66524816023577)) (node (lf 778327) (lf 8707628896098669903892) (lf 778327) (lf 778327)) (lf 3293461)) (node (node (lf 1319055) (lf 1080976068271767592) (lf 1319055) (lf 1319055)) (node (lf 96718788228421268288241696) (lf 105015306387506) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726091) (lf 801730900605157412) (lf 15906726091) (lf 15906726091)) (lf 3162451))) (node (node (node (lf 4630683653) (lf 112161125400620) (lf 4630683653) (lf 4630683653)) (node (lf 59927477723173) (lf 12080283700) (lf 59927477723173) (lf 59927477723173)) (node (lf 8781650092016033906830) (lf 129749620686943) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028069) (lf 8707854088174666743850) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3154239499) (lf 119856431841296) (lf 3154239499) (lf 3154239499)) (node (lf 99517816152213) (lf 981902372551442516) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882073) (lf 74773770567688) (lf 66526426882073) (lf 66526426882073)) (node (lf 139105067180253) (lf 909835981346619460) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 13745439023113) (lf 6862999529118679597084) (lf 13745439023113) (lf 13745439023113)) (node (lf 33539064487963) (lf 105013293416468) (lf 33539064487963) (lf 33539064487963)) (node (lf 1990887) (lf 9002839851673342902292) (lf 1990887) (lf 1990887)) (lf 3260709)) (node (node (lf 10805813393) (lf 11677319212) (lf 10805813393) (lf 10805813393)) (node (lf 1630279) (lf 1004421476508172344) (lf 1630279) (lf 1630279)) (node (lf 110016382146554406048989228) (lf 945846087204765732) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3260781))) (node (node (node (lf 11208302727) (lf 1135006073083625524) (lf 11208302727) (lf 11208302727)) (node (lf 16174817425) (lf 113261912113206) (lf 16174817425) (lf 16174817425)) (node (lf 102158438020455122562727954) (lf 6272631650169745866760) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130743) (lf 8117540267814424346674) (lf 16712130743) (lf 16712130743))) (node (node (lf 1224996691971784712) (lf 327704) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 93696104730989123407855638) (lf 138554572243056) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139091) (lf 8707836055084459556872) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105583) (lf 1062968266563715140) (lf 2105583) (lf 2105583))) (node (node (lf 85232590957988797898440714) (lf 10469670940) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738222026797) (lf 105014367158308) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852564549) (lf 9002920916466635718676) (lf 7852564549) (lf 7852564549)) (lf 3326259)) (node (node (lf 88255274414891845003001860) (lf 981886979388424236) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047012361) (lf 134153237332028) (lf 7047012361) (lf 7047012361)) (node (lf 1135039063399366860) (lf 990882084955062308) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3187075))) (node (node (node (lf 9195012228) (lf 13691543628) (lf 9195012228) (lf 9195012228)) (node (lf 102816485367955) (lf 1135009369000935482) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327135158293) (lf 8117315064743311228936) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303956054201) (lf 1098979471933341752) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12013723795) (lf 12080021528) (lf 12013723795) (lf 12013723795)) (node (lf 31339772813353) (lf 74771019038728) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718605853) (lf 7969732111551181389844) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050865) (lf 1098993765584797778) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537361557) (lf 837768490630152232) (lf 10537361557) (lf 10537361557)) (node (lf 68723570810925) (lf 1098983323579875366) (lf 68723570810925) (lf 68723570810925)) (node (lf 1108016365720617126) (lf 6789149506826970382372) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3440961)) (node (node (lf 1035923583015338118) (lf 136347495596076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129206509478091) (lf 129755190755396) (lf 129206509478091) (lf 129206509478091)) (node (lf 8657969261) (lf 1098969576328626214) (lf 8657969261) (lf 8657969261)) (lf 10939924496)))) (node (node (node (node (lf 1335431) (lf 100066497314856) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 6863008549512073887796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906480331) (lf 1098993770618060882) (lf 15906480331) (lf 15906480331)) (node (lf 9224480056519836713138) (lf 1062942977796046890) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537279621) (lf 79170474672144) (lf 10537279621) (lf 10537279621)) (node (lf 33538930286613) (lf 1135019264605585484) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804116066455) (lf 891787497708158984) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727732019261) (lf 972886377069330492) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 810733704834072708) (lf 16912449560) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115288719541) (lf 105013293056020) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827023) (lf 7453286327881157722132) (lf 1827023) (lf 1827023)) (lf 3490073)) (node (node (lf 1564827) (lf 688168) (lf 1564827) (lf 1564827)) (node (lf 17248559289) (lf 990896933328093234) (lf 17248559289) (lf 17248559289)) (node (lf 16846250187) (lf 7969822192339821985828) (lf 16846250187) (lf 16846250187)) (lf 3342675))) (node (node (node (lf 11074084997) (lf 131952334995500) (lf 11074084997) (lf 11074084997)) (node (lf 11142328850567594852390) (lf 136351522422836) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 925775) (lf 6051198663690790535176) (lf 925775) (lf 925775)) (node (lf 1135043461982863588) (lf 9002839868166017318962) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301985295) (lf 85764591550488) (lf 5301985295) (lf 5301985295)) (node (lf 134702591025317) (lf 16643981396) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901657) (lf 891787499989942280) (lf 8120901657) (lf 8120901657)) (node (lf 9445872513900345131228) (lf 1098987168514752580) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 48929945329673) (lf 6863008536317934354460) (lf 48929945329673) (lf 48929945329673)) (node (lf 94905178124558541550665754) (lf 860278799299035172) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925315) (lf 1098959680723976212) (lf 1925315) (lf 1925315)) (lf 3424553)) (node (node (lf 303139) (lf 98961684070444) (lf 303139) (lf 303139)) (node (lf 1035945575865442498) (lf 1098983324787834936) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 139104396091627) (lf 1062939679261229092) (lf 139104396091627) (lf 139104396091627)) (lf 3482023))) (node (node (node (lf 11208417415) (lf 1080963977066709046) (lf 11208417415) (lf 11208417415)) (node (lf 131954281660560) (lf 117659958689846) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089988771729391762) (lf 738665110243147784) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577781943) (lf 945857082320977976) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187977) (lf 100059182366744) (lf 1187977) (lf 1187977)) (node (lf 135802102669491) (lf 105015306608690) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855819) (lf 9003001974662858768392) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056383) (lf 1098999263142838340) (lf 2056383) (lf 2056383))) (node (node (lf 14698127515) (lf 131951865233436) (lf 14698127515) (lf 14698127515)) (node (lf 33539064504349) (lf 860285396503117862) (lf 33539064504349) (lf 33539064504349)) (node (lf 15906676901) (lf 8707809040083765051412) (lf 15906676901) (lf 15906676901)) (lf 3506487)) (node (node (lf 1026919682161262724) (lf 105558753935404) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7047159877) (lf 111063492804676) (lf 7047159877) (lf 7047159877)) (node (lf 16175194343) (lf 1098968476817358884) (lf 16175194343) (lf 16175194343)) (lf 3416479))) (node (node (node (lf 2885804043) (lf 1335380) (lf 2885804043) (lf 2885804043)) (node (lf 8929061901273753084066) (lf 112163071557696) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327403610181) (lf 6789167505832317108232) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153058410315055288) (lf 8117540271112959230008) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14161436819) (lf 100061195714584) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023607) (lf 122604673859592) (lf 66524816023607) (lf 66524816023607)) (node (lf 12839492372788973043788) (lf 9002749779680795328532) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 17248952513) (lf 1062968266563846232) (lf 17248952513) (lf 17248952513))) (node (node (lf 121506840682645) (lf 1135006070465789992) (lf 121506840682645) (lf 121506840682645)) (node (lf 95509714830349899919687724) (lf 105014769516586) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 66527500754985) (lf 747687705076613156) (lf 66527500754985) (lf 66527500754985)) (lf 3178821)) (node (node (lf 22542605918217) (lf 16107044908) (lf 22542605918217) (lf 22542605918217)) (node (lf 8043708269824413548682) (lf 972886383981690950) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140753663541484) (lf 1098969576328691750) (lf 140753663541484) (lf 140753663541484)) (lf 13086588952))))) (node (node (node (node (node (lf 548869) (lf 89620667007004) (lf 548869) (lf 548869)) (node (lf 31338833158153) (lf 1135043453861691436) (lf 31338833158153) (lf 31338833158153)) (node (lf 5167996997) (lf 972888583004946506) (lf 5167996997) (lf 5167996997)) (node (lf 8255332403) (lf 9003001991155533185062) (lf 8255332403) (lf 8255332403))) (node (node (lf 1269899) (lf 14631329882) (lf 1269899) (lf 1269899)) (node (lf 33538930286643) (lf 1116998268757901376) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327672045589) (lf 9002776794681489833992) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599027) (lf 8707854095871248138296) (lf 16980599027) (lf 16980599027))) (node (node (lf 46732801155093) (lf 12885426200) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953542169) (lf 1004421473286946824) (lf 35737953542169) (lf 35737953542169)) (node (lf 139103053652125) (lf 9002758786880050085908) (lf 139103053652125) (lf 139103053652125)) (lf 3318163)) (node (node (lf 778273) (lf 12482723880) (lf 778273) (lf 778273)) (node (lf 516151) (lf 990896932791222314) (lf 516151) (lf 516151)) (node (lf 108807751488355205487820840) (lf 765702101170208804) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3162443))) (node (node (node (lf 1335443) (lf 131952334995496) (lf 1335443) (lf 1335443)) (node (lf 1053944579064422562) (lf 837768492375031860) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 113813078204559) (lf 1062968272133914712) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329169461) (lf 93465468239914) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 918820095555354756) (lf 9297969740255699828752) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 33538661720085) (lf 136353133035596) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798001593970114710) (lf 1062924286098374664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329235005) (lf 990910671452045372) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838921751) (lf 1134992876326158364) (lf 5838921751) (lf 5838921751)) (node (lf 1116998273120780468) (lf 909808494965243924) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 106994141370981130044981282) (lf 9002812830075578630164) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490077)) (node (node (lf 8191210140627507527822) (lf 14630469672) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 614467) (lf 105015708975160) (lf 614467) (lf 614467)) (node (lf 59930564993069) (lf 90164517371940) (lf 59930564993069) (lf 59930564993069)) (lf 3514795))) (node (node (node (lf 1006706695) (lf 11678277678) (lf 1006706695) (lf 1006706695)) (node (lf 16040452267) (lf 8855274924974350483510) (lf 16040452267) (lf 16040452267)) (node (lf 7583932433) (lf 7453151213295266594824) (lf 7583932433) (lf 7583932433)) (node (lf 8121147479) (lf 972875381953036338) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706443) (lf 2953117720) (lf 13892706443) (lf 13892706443)) (node (lf 1098979476296319124) (lf 131955757547606) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16644776150) (lf 8707773004689676255240) (lf 16644776150) (lf 16644776150)) (node (lf 1153060609204256988) (lf 972892974139195460) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 84628054252196339615170568) (lf 102265050841116) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 138001260044443) (lf 105014366863396) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315726437) (lf 81370840334356) (lf 7315726437) (lf 7315726437)) (lf 3326251)) (node (node (lf 1368227) (lf 837769590141796396) (lf 1368227) (lf 1368227)) (node (lf 581701) (lf 118760074313788) (lf 581701) (lf 581701)) (node (lf 139104396091597) (lf 7969939285930133831716) (lf 139104396091597) (lf 139104396091597)) (lf 3309941))) (node (node (node (lf 1677860873) (lf 1080966176089964602) (lf 1677860873) (lf 1677860873)) (node (lf 92484965266054652776169490) (lf 105565599039546) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327403610195) (lf 9002749773083725561864) (lf 64327403610195) (lf 64327403610195)) (node (lf 113643749955258445145505848) (lf 1098979471933276216) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5570207763) (lf 136347495268376) (lf 5570207763) (lf 5570207763)) (node (lf 135801968320663) (lf 120959097626716) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675162) (lf 6272631656766815633428) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445859000902036996286) (lf 1062958370959196230) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698373275) (lf 105557411594280) (lf 14698373275) (lf 14698373275)) (node (lf 35738221977645) (lf 909832139229970470) (lf 35738221977645) (lf 35738221977645)) (node (lf 7449927719) (lf 9002983966861419020308) (lf 7449927719) (lf 7449927719)) (lf 3473723)) (node (node (lf 56628540203047) (lf 112155823800364) (lf 56628540203047) (lf 56628540203047)) (node (lf 860169) (lf 122610042732612) (lf 860169) (lf 860169)) (node (lf 16040911055) (lf 801731997163995174) (lf 16040911055) (lf 16040911055)) (lf 3506559)))) (node (node (node (node (lf 1106053) (lf 864780749122306076) (lf 1106053) (lf 1106053)) (node (lf 10920940896786378440712) (lf 7084369475098456277038) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 59928551710789) (lf 1098989372571549770) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443662547) (lf 828755794488393770) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624270987) (lf 79167790186512) (lf 13624270987) (lf 13624270987)) (node (lf 33538661834789) (lf 131954281152576) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441748167) (lf 9002812823478508863496) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315739) (lf 108856349327420) (lf 16846315739) (lf 16846315739))) (node (node (lf 83418980840616371454885892) (lf 1117004865827602456) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524279119897) (lf 1098983321566609416) (lf 66524279119897) (lf 66524279119897)) (node (lf 138553297830044) (lf 7453250299084138692628) (lf 138553297830044) (lf 138553297830044)) (lf 3490065)) (node (node (lf 86441664369572614215221262) (lf 1116998268757737512) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564855) (lf 1098983323848310826) (lf 1564855) (lf 1564855)) (node (lf 7181262891) (lf 6789203550022498926628) (lf 7181262891) (lf 7181262891)) (lf 3178833))) (node (node (node (lf 2483101701) (lf 102265520603180) (lf 2483101701) (lf 2483101701)) (node (lf 33538124898341) (lf 9298023803242437673012) (lf 33538124898341) (lf 33538124898341)) (node (lf 999912930287337614) (lf 1062970465587028060) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104933028083) (lf 8117513241818613563434) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 112160656195716) (lf 113259361976336) (lf 112160656195716) (lf 112160656195716)) (node (lf 101716973740197) (lf 131955220676686) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106603545) (lf 945830694041976840) (lf 48934106603545) (lf 48934106603545)) (node (lf 114852675792889672121417788) (lf 1062970465587003452) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429642887) (lf 85767544471580) (lf 14429642887) (lf 14429642887)) (node (lf 136352328261812) (lf 972858889748545556) (lf 136352328261812) (lf 136352328261812)) (node (lf 1876163) (lf 7969822183543728963604) (lf 1876163) (lf 1876163)) (lf 3178789)) (node (node (lf 2214797329) (lf 1135039055815114792) (lf 2214797329) (lf 2214797329)) (node (lf 1728707) (lf 909832140437930040) (lf 1728707) (lf 1728707)) (node (lf 68726792233005) (lf 1062939679261163556) (lf 68726792233005) (lf 68726792233005)) (lf 3211625))) (node (node (node (lf 4765048839) (lf 981883685752750132) (lf 4765048839) (lf 4765048839)) (node (lf 12953444497) (lf 864791189650931766) (lf 12953444497) (lf 12953444497)) (node (lf 50033618231379) (lf 8707529810309797806088) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130803) (lf 1098976173398458418) (lf 16712130803) (lf 16712130803))) (node (node (lf 7600842263877932630150) (lf 105557411561496) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772796967) (lf 136354072559706) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 9002956938666584981512) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138689183988937637950) (lf 1098993765584617540) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959660571) (lf 9298023790048298139676) (lf 3959660571) (lf 3959660571)) (node (lf 1126004372998013082) (lf 945860936114782244) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7852630117) (lf 8117477200926966628372) (lf 7852630117) (lf 7852630117)) (lf 3227955)) (node (node (lf 29140078370853) (lf 864793387331960876) (lf 29140078370853) (lf 29140078370853)) (node (lf 860231) (lf 6980100156) (lf 860231) (lf 860231)) (node (lf 1080994218402152652) (lf 972867686445547556) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3424633))) (node (node (node (lf 79174032212100) (lf 12886237248) (lf 79174032212100) (lf 79174032212100)) (node (lf 102816619602099) (lf 9298077849736501100602) (lf 102816619602099) (lf 102816619602099)) (node (lf 51132995624981) (lf 747672308961034248) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303956283609) (lf 990893079265837112) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10403094675) (lf 864790088797028376) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 860277697908342792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398294605) (lf 738671707312914452) (lf 51133398294605) (lf 51133398294605)) (node (lf 8658034753) (lf 9002984000946279481426) (lf 8658034753) (lf 8658034753))) (node (node (lf 51131384569877) (lf 136347495268392) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311917) (lf 105014501376038) (lf 68723839311917) (lf 68723839311917)) (node (lf 16577781959) (lf 1062930883168501780) (lf 16577781959) (lf 16577781959)) (lf 3350935)) (node (node (lf 127005338427527) (lf 119852807913516) (lf 127005338427527) (lf 127005338427527)) (node (lf 99740291233316286277107722) (lf 12818645060) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1974385) (lf 990883183661121574) (lf 1974385) (lf 1974385)) (lf 810737552788455440)))) (node (node (node (node (lf 1597573) (lf 1116982328255512604) (lf 1597573) (lf 1597573)) (node (lf 58827831894059) (lf 9298023799943902789678) (lf 58827831894059) (lf 58827831894059)) (node (lf 7315628109) (lf 115455701016658) (lf 7315628109) (lf 7315628109)) (node (lf 16846315731) (lf 972870983906459690) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537279627) (lf 1116971880478343184) (lf 10537279627) (lf 10537279627)) (node (lf 64324987412517) (lf 981896874993287244) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164807) (lf 828737105206640648) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846119099) (lf 120952453627964) (lf 16846119099) (lf 16846119099))) (node (node (lf 85771907383428) (lf 14630469656) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279021593) (lf 860285395295158292) (lf 66524279021593) (lf 66524279021593)) (node (lf 778319) (lf 801722101559345172) (lf 778319) (lf 778319)) (lf 3326229)) (node (node (lf 1564833) (lf 1117004865827602472) (lf 1564833) (lf 1564833)) (node (lf 11806492703664705601568) (lf 97862910771250) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906726059) (lf 9002812838871671652388) (lf 15906726059) (lf 15906726059)) (lf 3227987))) (node (node (node (lf 4630814725) (lf 117658683621420) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 117659824472116) (lf 1433647) (lf 1433647)) (node (lf 647245) (lf 134153237332072) (lf 647245) (lf 647245)) (node (lf 139104933028021) (lf 1062942977796407338) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5301723147) (lf 131951059927056) (lf 5301723147) (lf 5301723147)) (node (lf 134702322573477) (lf 14362001492) (lf 134702322573477) (lf 134702322573477)) (node (lf 8120901717) (lf 1062924286098440200) (lf 8120901717) (lf 8120901717)) (node (lf 141304224719085) (lf 972886377069330500) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 31337759301653) (lf 7084360458003596869660) (lf 31337759301653) (lf 31337759301653)) (node (lf 67624059232307) (lf 81370840555540) (lf 67624059232307) (lf 67624059232307)) (node (lf 1892547) (lf 81368424349716) (lf 1892547) (lf 1892547)) (lf 3309861)) (node (node (lf 12953329821) (lf 819754091852234796) (lf 12953329821) (lf 12953329821)) (node (lf 127008023109831) (lf 105015709335608) (lf 127008023109831) (lf 127008023109831)) (node (lf 110016824881924623630434348) (lf 972867685371641892) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3309933))) (node (node (node (lf 13355786375) (lf 837769597188259894) (lf 13355786375) (lf 13355786375)) (node (lf 12886327440) (lf 12214501430) (lf 12886327440) (lf 12886327440)) (node (lf 102158438020456222074355730) (lf 6567779555349635563528) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880279) (lf 1098976173398753330) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187983) (lf 131948911853592) (lf 1187983) (lf 1187983)) (node (lf 93696104730989123407757334) (lf 105013293342740) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439131) (lf 9002983960264349253640) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105535) (lf 1098997064119550020) (lf 2105535) (lf 2105535))) (node (node (lf 10537361555) (lf 1134992876326518812) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026781) (lf 1062954526426628132) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564517) (lf 7969939277134040809492) (lf 7852564517) (lf 7852564517)) (lf 3359031)) (node (node (lf 88255274414894044026257412) (lf 12482723884) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 729157) (lf 108864469516356) (lf 729157) (lf 729157)) (node (lf 7584210991) (lf 8707854084876131860516) (lf 7584210991) (lf 7584210991)) (lf 3219847))) (node (node (node (lf 9664798854) (lf 13691805772) (lf 9664798854) (lf 9664798854)) (node (lf 133603213615283) (lf 117660227125306) (lf 133603213615283) (lf 133603213615283)) (node (lf 51133264076869) (lf 747672311913824264) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153058410315284696) (lf 891813888269008952) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14161207443) (lf 1135006070465789976) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813337) (lf 74773166522376) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718556749) (lf 8117306064141126238228) (lf 68725718556749) (lf 68725718556749)) (node (lf 17249050817) (lf 990910672257384536) (lf 17249050817) (lf 17249050817))) (node (node (lf 121506572230805) (lf 864790088797028392) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570810909) (lf 860285396771553322) (lf 68723570810909) (lf 68723570810909)) (node (lf 66528037642343) (lf 747687702123823140) (lf 66528037642343) (lf 66528037642343)) (lf 3506497)) (node (node (lf 1035927981061849222) (lf 138546787287084) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314784459) (lf 129749620613188) (lf 129207314784459) (lf 129207314784459)) (node (lf 13577380161132323242088) (lf 945847186716393510) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 1134996725959720976)))) (node (node (node (node (lf 1597575) (lf 102265520603176) (lf 1597575) (lf 1597575)) (node (lf 90068884532266470469812234) (lf 7084369478396991160372) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15906611405) (lf 990910678095855704) (lf 15906611405) (lf 15906611405)) (node (lf 2007157) (lf 909820588183814186) (lf 2007157) (lf 2007157))) (node (node (lf 13758505093) (lf 9664004112) (lf 13758505093) (lf 13758505093)) (node (lf 64325524332597) (lf 8043744298613848326220) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798002144061571270) (lf 909801896486076424) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70926889558125) (lf 108858631045180) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 98966516703364) (lf 1117024657037197336) (lf 98966516703364) (lf 98966516703364)) (node (lf 136901614297269) (lf 105013293121556) (lf 136901614297269) (lf 136901614297269)) (node (lf 876645) (lf 7748434233061047418900) (lf 876645) (lf 876645)) (lf 3277083)) (node (node (lf 1826971) (lf 131948912214056) (lf 1826971) (lf 1826971)) (node (lf 17248559265) (lf 105015306682418) (lf 17248559265) (lf 17248559265)) (node (lf 16846250155) (lf 8117396144929766834212) (lf 16846250155) (lf 16846250155)) (lf 3424599))) (node (node (node (lf 1220741) (lf 136350381572140) (lf 1220741) (lf 1220741)) (node (lf 11142328850567594852366) (lf 138550545711156) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 647185) (lf 6272559592575707807752) (lf 647185) (lf 647185)) (node (lf 1135043461982863540) (lf 972875381952970802) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 81605370723237347941498886) (lf 85764859985944) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 134702591025301) (lf 16912449620) (lf 134702591025301) (lf 134702591025301)) (node (lf 16644776150) (lf 8707754990291166740488) (lf 16644776150) (lf 16644776150)) (node (lf 1153060609606975724) (lf 972888576092618820) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 48932092846101) (lf 7527091322972686172188) (lf 48932092846101) (lf 48932092846101)) (node (lf 94905178124558541550600218) (lf 860280998322323492) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925283) (lf 909808493555908628) (lf 1925283) (lf 1925283)) (lf 3162411)) (node (node (lf 319523) (lf 963869282075574316) (lf 319523) (lf 319523)) (node (lf 963883583311200390) (lf 12818350140) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 132507057873101) (lf 1098968476817063972) (lf 132507057873101) (lf 132507057873101)) (lf 3178869))) (node (node (node (lf 13355901063) (lf 1135007172595253302) (lf 13355901063) (lf 13355901063)) (node (lf 16107700368) (lf 119858981978166) (lf 16107700368) (lf 16107700368)) (node (lf 1089990970752647314) (lf 7969732104954111623176) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577650871) (lf 972878680487854136) (lf 16577650871) (lf 16577650871))) (node (node (lf 1319057) (lf 105557411594264) (lf 1319057) (lf 1319057)) (node (lf 101717107859607) (lf 105015709261880) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 1062924286098735112) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023663) (lf 129749620686916) (lf 2023663) (lf 2023663))) (node (node (lf 12550627475) (lf 138548935098396) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860085) (lf 860288695038050342) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443547813) (lf 9002956945263654748180) (lf 16443547813) (lf 16443547813)) (lf 3522871)) (node (node (lf 1026919682161262724) (lf 963875879145439276) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5973254153) (lf 111057050353732) (lf 5973254153) (lf 5973254153)) (node (lf 16175194319) (lf 765703200144965670) (lf 16175194319) (lf 16175194319)) (lf 3539325))) (node (node (node (lf 5033287691) (lf 1597524) (lf 5033287691) (lf 5033287691)) (node (lf 8929043885775664726162) (lf 9150503900445091135552) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972254741) (lf 765686707470549000) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153058410180837560) (lf 972878681561825336) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 7748434236364146507923) (lf 12214255640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772715033) (lf 891817738707189768) (lf 31339772715033) (lf 31339772715033)) (node (lf 105181121517887267174711324) (lf 747678906030800916) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3162371) (lf 1098997064119681112) (lf 3162371) (lf 3162371))) (node (node (lf 14832378013) (lf 864791188308672552) (lf 14832378013) (lf 14832378013)) (node (lf 95509714816837451367415836) (lf 93464864260138) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8121098345) (lf 8707610890496253411364) (lf 8121098345) (lf 8121098345)) (lf 3227973)) (node (node (lf 57727112241189) (lf 16643981356) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634004080183119200394) (lf 108864469794886) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1990771) (lf 945847188192903206) (lf 1990771) (lf 1990771)) (lf 98966985670680))))))
set_option maxRecDepth 524288 in
private def p23002 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e527cfc3af1f3d07660e281d89f0b163c7c241ef819207ba1fec3ad07f93d961d68f649e730e8c79c4f69875a3da279ac38d1e693c6e2828f1a9e57010c795424d87220932112c1c9044908a60e48228844f072411344e38a32138a201c3ad08050fee1d683fa8c8b072c322442f8a3a10ba216c51d085910ce28e843285d30e3c17442ed871e0bb2177c38f05dd116e1d7845a86a30e341a8434b871a0d2a1a4c38d069107de0e381f683e7071c0f941f9838e07e2115c1c9045509ee0e5827a84ff072c13f4461875e11820f8c1c703e10f0e1d583c2894f146c25344a58a361292251c51b09450bae1c782ea8507072c141427d839609f2140c1cb050108b60e4822c878b0eac1e243c187560f021dec3ab07790efe1d583be87ff0eb41ff4401875a100222fc3af08bd127e28d849e8943146c25043a187160e8278bc5df1e2d13ae28c84ea89cf146427344e58a321392274c51909d138e61d68e389d8f0eac7634f3f8aba3d8a772c1c91dc907762af81dc8eaf146c3ab4d03871e3cfa38dc7d10e3507d62b981f48e7b1f4439e47598fa21d62534cd0314d13ebe122808d04513eb638a87c69f5716f42e185429d8f01842b983c4818b0324062802888cf3b1c233848108fa3502763cec708ea11c46a14ec79aae12247634fa98d161414360445d875e1172681cfa91a0612246fb4fa988ea11c46804fa788ea3b227d2c48908ea3b2a394c77b0e5133de346834a897733dc6da8cef08de36e2256c4bb095a24527d0ced31ac6121477b4ef38bba176c2a147cf8fa21f3a180c3011de6233c17e88ca9de70c54181897e86030c5c180831311f5380601d806e9bfb352c76b84691d9d341e6b68edd08e63bca22ec61b08b9240e7d0890294d3341c70084731bf9117607e845c93b329a44f1835713b13e8e01f8078869b0e341a647478ede1d1a7d0cfa106220bec4c14fa1931e0bfc52949039206236417c89089f3f03cc22f4f9d803601ba110c283005208840b1834e9f3715c42b686e684d7070c1354f9988d211cc6584a6986c20db45344f97875e03cc22e4f958d1a0d32666cf95199a11a46684f9588f611bc6654cf79f2a33cc2358cf69f2b12142398dc89ebf1bd47af4f938dee0e827c8c3af08b93e3e2ae81da8e171e943854f8d807601d21a7c38d069d3e2e1c6868d069d3b962d08095045517962f485e50a853ade7728ed307aa3ada772c3e1079a3b92685cc7d1a1604f47084f898db21b4433e4f878dd61ab2383c3a70b1e1c1c7c2c1c10106087a0efc1c503bd3e0e2a883b28f071e943c147158f4a1c520efc04103bd3e063c287178ede1c5a7bfcccd19ba11c46594f7d8a6614d434c4f198ae63c627bdc10902e107be36e86db03de09327bcc6f70d851eee3ed87dd0f753dde376839483bb071416081dc9eeb153c35285b89ee71a1c37986e69ee304f4240810c843b020c10e4d8b8c061204072862d1b1609b23a6c7d50e99077602181dc85ab0e1c16a4f6f8756016c06683c483eb071c030824b03e90ff60ae815907f93db628d85d50052055c0d347498fc61d22391c7dd0e451a1e34486870a8502be2cc85ec815702ac00880ae9ed7071c0fa4f6981160ffa78cc1c71e313d9e34585050d8510c628e80cd08613d9604584009ec701040ed4f61807e3cbc0144f5f8bb61b9a7aec519071a1a5c3734f5b8c16150c32886409e9b149c7a685b89eb30a6424480e5021d3d5e2a681d49eab03740374f53855208d40eb41d98082076233fc68d0dcd19ee33f86d30cf51af637a86bc9ea306040564f4f840a37a27a6c7b10faa1ea27a5c6a3090e18b27a4c03901ba02a27a3c1bd055208bc0eb47b38f961eca2f7c5ef04b53d16298852b04513d0e1548f418d4a18b279ecf3d1cd91c0e38187c50c593cfe32f813105d53cf61ec8e7e9e77060408b4f398aaa00d424483b28f9b11d4073810e8eaf197c09884a28e271ee438945bb824a191c0a486670e3a1e9c3e945b7870e048c32482d70cce1d5c3f187cc823f1a2c2734119823e004c08c40798112029203bc079001e01da28fc5bb0a3e16da79bcf2f02293cd634a834a9e67022412182289e6304540108f2f01be0292797c0ef01da069a6c5c74d0faa1efa218c5eb086110d628e85eb08691b1e1198d8a8d8b1b1436886c69c7b072c15c8e3c9e5b14742184f258486096a39fcf250e7d1e1e3ea8786800b001400182931e59387e3ea873e8f5f16342c58e1e8f331c0c3cc47018e021eba796c3330c0609b23a8c7030ea13cae0e282bb03b13ca63c587cb0f2d1c1e1f687070e893c9e3c38f258faa1ec2791c55d1dbd1e360e281d88e0f1c1c3c641db838a076a790c74f0e831f2c3a04f1f838a077a2eac12b025e00a22e8c5d50a56174278ec12d025200a278dc68b02ba139a78cc06103ed3c5e28c83f308613c563b287e30fb10e5e1c183968c8b0ac4078827e8c7f1914296863e9e273c4c1b3835313ad3c4e533835b13c13c461ad8a649e1f3c3c23184771cd53c3e736846b1cf138f6078861104fd38e60ac815d0801363e6c78e391c7a36c41448e449b1f363c14f82870536365a786c6d70da2056c1a64e3d851a0a8c6c84e399c72363e71e82930552363a71ecda5051e38f271ccd991c720a5c7334f0b887a2a52784c445086e22ba783c03f02393c1623284771ab1) (q (ReplayFast.packedGroup 6 0xe2c4b3475da01e2d820dec16f16c102e620a85b8816b1c5480f900d167a00cc0de828b050a2b641c68381071e0e441c5810d021e06a45448a65142a293c4368637029e048c5438fed0eba063c05c80b50e092d9e3018b6716b9407e07380e516d22d7480ec38d071e406e07e861b05052d9e1c6838f0bfe180414180fd16d12d6e2c68b6716b50c9e807832680030004001821f1e4209b2807d00d167a08d4117900e864f0e341c589cf202a0c9a80cc55f03b5405e06e8256a02b0e341c88ff8a027089c112852b0022076a808c6d70dc219e2807cb7320162d6a806c6e50dae0e441c582591e7e17f2805c38d07223e0a802c2fd05f604347d6862a9fff184413e4b67871a0e442c4858b045a02545b34ffb871e0e2c194c67306513fde0c08f069f2f183c35d86429413123c7cb428d81e6046a145c28d16ba3fdc145428d851a2cf41c7838b1ff60a2e1c78391051628241c68a1d136e08545ad8ff981120892146cfbf05190c9e1998b5a851b3ff45ae8b6320120a2c1c7838b16ea0a345899005006a12241938a1f0c0609ac3a9874d0e2a1efc086862b062a3fe27fec38d071e09f413d852d1e3f004c78f43279fee0a645ae428d96ea0e341c7838b1fb23ffc5ae828d16be3ff4193500996de152c5b1428b871e0e2c192828aa00f180c3155005871a0e3c07180e504f62d72145c28b07162d7c801d00305f20bfc477500391920bec4bb5001871e0e2c1924fff96ea0e3c1c58b6f1ffa28f4193866516bd3ff636b838f0dc20e2c192867885173fdc5ae838f07160a2c59e8ffb85123fe2145cff716ba0e3c1c5828b16ea0a347fc428b9fee2d741c7838b03ba2c4c1458ff9864a2d7a7fbc38d071e09f413d8fd90a5a18440098b131e3e2dd41568b3c9feb0e3c1c8805503e1176630c85d88d5f1a143574ff382ce1a5c273433d829e1a1419e4fb186f208547d84ff19e3a00a413882ea9ec302240e48f609a67326409e8d329fdf13d42798abe9fdb0c0c091864905ad12c67f6891b096224527f6c4b3097a2b227f5c131094d03de07d80f7034d3f161c6815b034d2b4e0ad834e956308a42f18fc491732b4c45c844115613fa62f580cd08653f9e044859704513f9645c843f15613f8e0ad8f949fc318443204faf83363ebc1a74fdf807202927eec1a105dd3f6e34186ae9fa73f4c0b84fd981e209ea3afc13109491b3e3af86ce9faf056c0c14fd19fa205227eac19b1e591ca639481729fa71c9c3b44fd18e361c227e7c7290d593f3601f80a49f97066c2744fc98e0a1d127c6c0571f191c7638e83988fd33cbc08d403b80761fa40144def8fd201ba651cca31bde07f46d54fc78e361dd41cc4fc58b423cb27a3c68b1e8d3f0e2e385fc9f8314ac29d86409f7f157c0ef4f458f1a077c0088f449f7b1b0c36d85fc9f770e5c0b987270eed3db604e8f6c867f053c19f415782ae0564014433f86ca0cfa7dccfa903063ede3078f9685c7069c171824c9f17056c7c54fb58da61b6436146158cae1b9a2ecc6150dcd08fe2ec823e9f67010c78f46958d2a0d3a38cc3710e313ec60a7833f8d0a0cfa7c1c597044d3dde37687ad872e1dce35787ad0ee53dc60ae8f469ebf1ce43c2471d8e3a05227accf1d05d9193634b84ea824f1934093848c8e531ca43ef47198dda0e5a0a1c71902853d5e2ae81de9ea705742744f4b8ae60f0a7a3c3f309d13d0e1f984309e670fcc0b3869709d13cc608281709e2f1bc41cb4dfd8bc217f26c5c43104b5240e0618f168e47022c05647198e461c6238ec71d0eed09062ec82408e8f1d1c38647e980a2014c0d347e7831e1ea23f2c5df08651f8e01c80a5003201ba3f0c5df0bf91f7601e878c8fb71d9419e47d781fa186c1404221839608823eac03f1e611f460e18d8a8b7712d42dd47cb88ce37f23e2c02d1ee116de18185b68f7b153c7a545578aae3d0a3dcc6891ebd1c1e041870686030c04481438387063dda3d3c3a31f0508762c7821c8f4b155c7a347a1837a3d5a3bdc0351eb10fc60e48f3284cf070c13341d1837a07421ccc383073108fe1c4823e8437070410d421f8382087a1c3c3a707e10b5e1c382d683d306fc0f44241871209021f6c3a707d908f61c4823c83ab06f40ea41d3837a074a10cc1c10431075e0de81d684db070c1364269838609a21cac38307290ece1d183b288a70ea422944518752114222bc3a908ad133e28984ce8ef31dec3bc475f8ef61d7a0c7c7a7031d1c9e3d387268edf1e9c3d0470f8f4e1c3a38ec7a70e3900363b7800c8e731dbc39c47558ede1d52382c7a50e091e6e3d2879a8e971ef43a5479f8fa21e7a3d6c7dd0fb51cae3f1872a8ecb1f8c3b241558f7205523d5c7b90f891db63dc876c8ec71ee43b140bf8f9602fa3d1c7cb0f451e2e3e5878a8f231f5c3c847618fae1d8238fc7d50e3d1bfe3ea86fe8f2b1f543ca46cf8fd21b3a3d4c7e70d9d1cb63f286ce8e571f8436745278f56149a38fc7a90a4d1c363d68526831f1cb40c747098e56063a0aac71f02a902fe38680be801b1c2400647058e0a003237fc6ff00190e160de854f1ea50cf61c2833c867f0e1419f44d18a261342245c5150915123628a848c9e17110c78543ef874e0fba1f5c3a707d511561d484549e0b11fc7824faf83923eba67bc38d19ed047e28c811e9f270e2c7c94f95871a) (ReplayFast.packedGroup 6 0xaac3e083a916ae30c420f8b5303061a9c0b7893a8f831b7436b869b0d7e1b04316841f0f8e02b438a816b0f9906f60de8ffc8753122401a838d07160aac3528af3145228bc3e38357150d06f64ec8af90e12407414282af037a0ea45d48b1917622dd45d343a9837a0abc14289d915fe2be4384901d016a06fc3e08be1163e2efc80a83a90c022bcc5be87bf0b1a1c7c2b28bee8f830a1405a81bf07461f045948b1d0c0211c480a86a5162a18b42c687bf0e3e159459a47c187461b5c2d186dd0d7e0a141c786e1006a12243e08c150c02039c80a867917122f3411986a515e628443df8a070f920bf44e64b7595e62c263e38783142f105479c4a11871e0e441c58a17200a28423e0c6d70b461b7435f8285016a06fc37085650406199433c87c10c022f1435289b08f8312241d1862b0f7e1f1c3e0871f0f061c0479c85a50b0d06f657f806d07220e2c0de8c3707c2405c58749d995fe276479f8c3a95ff0e341c78611056e09f24eccaf90e1240741c686d70dc20e2c30f8bff1e7e2ce460c80350912039c3008aff17760a945e8867913b230ca57fc2af1ff92be61c6838f056a3f624ecc66513b218ac7d6810e8e131c242a4855517dd1c2603681bd0a9630dc2a5838d071e184413e82b716a906f61308b4715fe0adc5fc406d839a1c2403681bc90db004c01080a88e1700e403885bb803202a22abc03910d9133e0098021014d114e1b8898480db155c8018b3508a6133c80180b5006e03440fd82a103aa1cdc385806d0b752bb60718b7488a7133c2ab90030fa62bb45db8037203a2be45748c15186e0ab422981d495db03741ed8aec95f30e341c78611056609f23e9c0b503fa16ee06e8b08899f155c801901d04c202d45718be1163e00cc5de81bd1c7a304c22981d503fa2be2229c60108ea039c1d480b5037e0e0439787370e6a1e5438a87ab08a611543e6810d0c5618b425a8647024a1a0c27a815103521ba433385bb0fa601243b7818f0dfe01fc2674c1381a200cc60980b49c7b03441308bbd006602d457f8bf905662ea4609c1fb03aa1cdc385806d15f3037457c406d809204ec0364bbd850a0ab457f4af388ea18047a04557a006155c5f747c9816a06fc1c6838f071627244e7821783ce085c38f4557871e0e347ec82b1050a0e441c580370aae1f2439c81d5202e2bca2abc38f071a3f64158828516ce14ec2ff80f11c7a407401f8c13177a307461b862d0aae2dec3538f3b170d155e330838f0716155c1808ba68aaf17fc142862d0d3600dc3d285570e6e1e0c1d98405186630c6296853b0ba530761c68391044d2ef680e838f1c7a03c46098037071a3f641428b670a7617fc05a86dd033a2ef40fd81d50e6e1e0c1d9862b080a30742738c311eca10346074c1d807e3cea609c03f183a00fc23884831e76304a60ecc1d08d63cec6184bbd871e0e347ec82b1050a2d9c2ff8261177a403c3154af3816a07ec0fe8af2a01f0e3c1c68fd9056240741308bbd08e22ec2801c3d92005402620e8a0ea0070f9c57c83910716405a7fac33300012ffe79f8bf496c319845b04bd78c1e3e425dec38f177a38f45c84b7581ce0e341c7901d0506184460e4b7381ca039c5a0901d169d1d1e2c787471f092dbe29985d296db003c0ed47098e1215342a58b468e132fbc2ac8b5483f31d6438440b583f202d25b5c55b0c7a14ec2e54b698a5214cc2e74b67871a0e3c078828296cb1a9c3164b638ab61aec31e4b61871e0e2c180832d16852d7e801897296bb2d2c1e58b5496b70a1c5a24b3d801e006c08d4b13871a0e3c1c881f100360a0c29a81f295ff0e341c78bf91ffe2e520fccaff17de3fd458481f9079a2ffa57fcb1315fe3fd457c4aff83f20f2c7fa8afe962707e41ea83e117ad2bc61c683910b4202541164ad9881616d2553c58d0e3d1f163e28aa0950f1c5408747c5954e12d44864327864e3eb43e243278a920a641934a158a2e02f40c743278c060c9a0fcc38f072215cc03081f8941f16547b2486d80e2006405341bd87220e2c12b40b596c602d458983c707b62d947c68af0816b02d40de8b7509122d8a3aec4d31ec9198e247828b80ae0f0a0dec0b5037a2dac23f8b62837b06f41c7838b0ce60cb20dec0b5020240341458b6308e62da480e82c2816b407c33187350f560a2c142900d167a00cc39b8715021e40244368b75037a2dcc5ad87330f661d7405a8b6106e216e420a8b6290db02d4145828516ce18b41b88b60837b403459e8033203e0a2c14281bd16da198c39b8715021e02d41c686bb16c20d5c1b88a74837b407c8068b3d00660a2c1428663037a1cda331d00d167a00cc331854d16dd198e8068b3d05160a143ae81d6837b1c540de40b5816a2d820dec1bd021d0c9e33184810c5502d605a832716b902d680e8b69142a403459e8b6f0a9a0a2c142875d10da00cc0eb87370e2a407c05a8a87021d02d65078b75201a2cf45b7854d05160a143ae886d0066075c39b8365016a2a1e2398b62942b0e345078b75201a2cf45b7828b05662d7c1048a14941f403459e8b6f0a9a0a2c142875d10da00cc0eb87350f561cdc38a8101071a0e2c30f8b67059240745b487cd08ea18b41b289ce90db2c4c145886d05622d741938b6091d30e3c1c8838b141e0c0c4744a1587162612436cb5f201a2cf45b782090eba))) (q (ReplayFast.packedGroup 6 0x3a6199876d06f606c437683990eee1dc40c7872b01d202043418154865300dc2ac8285037a1cbc3a68e1f01ca0ca4117833304ce09b429283a904351c06142838d0716114c08543a9816a078c1c68964865340541ec8b88837b02d41c8838b03aa07fc3e9825680fb0e3403e81bd162e0a3c5138333023906f61c6838b054e289c5158355137901f61c7838b00fa2c5c244847f174a2e6c0de8329172106f658b8489174a11cc5cc860f090a2e741538559006e02d40fd81d50e661cc43d98701037a08bc1d4869b0d762e8c2c3c58d01710ea605a863f0c8619842ad8b9f174615942f98586837b40545bb407d816a0e341c7838b051e01f408e84730912121423f81bd059e23e20dec79b0ab200dc1c6838b075206f411a858b081e075c39987b30b7226e43dbc35913751e6e8058b8f17062e1c3a2c55b1f2d06f661d8bbb1832309c5c6860f0ce606f460e43a987522bc460e8c0f180e2ebc295853b0ce619021d4cb8f17062de45c38b851702183c3ae8673037b14ac320411da02a2c5203ec28f016a0e341c78391009901160368b41168e06f4022807d16222d1414880b5071a0e3c1c89015167e01361998a0b009a287203ec06d168e06f40228b4516862d041c7838b00fa0a4c5ac8ffb16a204741d4826306a6293a1d4cb47168a0a4c5ac8ffb16a204745a2838d071629941b389d2823b00fc2328477169e2d4c0798181023901f61c68b4500da2d045a381bd008a405459f8333071e287405a8391141601360f18974808b2d040228b11009a1eda027c7ab0f6901365a182bf16b2013c2aa803f050a2d1436e838d0dae0ccc02680e300fa045c0c086c114e901f61c6838b0d4e2d4c0c0894506e22992026c3330c0609b43a9874f0e9a1e6c3a087bf0099013e01f87cc809b18b434d86a50d4e2d5c5a9818100fa3e145a690090996134c22a8b4e808b0a145a28b431682065c0ce8101059201340b58183008a0f5c5a840458ce6011480a8b3f04662d5c35d893c808b0ea434d87c9127a2d5c2a8803501ca0e8c05a81bf066616343e0863d0a5214ac5aa85650eaa18245a7875d169a103c0418f850e0e1d142118705008a013c1e08b4a8ebb106c3ae475584da1d5438647c1806a03943e0493d806a0394805855b167e18f419987c18bfe183c1368b4f0ea611cc54343a981ca0ea45ab900b0ab61aec59f863d066617fc1bf826d07df1d343b543a981ca10541d485890b1a0fba1d4c5510f8211cc49e8b4e809b2d14026848507522d4a49ec4c5091e2d721d4c0b5071a0e3c1c89015167e0ccc1d489c70e1326cc0f18964875308cc03e86bb16ad01365a2838d0716405459f8333009a25141b68a6480fb0e341c5807d12920dbc4a1407d871a0e2c1b6837914d501361c689d2801b06fc03e804d001906f60de83a9168202d4167838d071e0e2c5a29015167e0ccc5208a4b06de271a1d4c3a9168202d416782f1071a0e3c1c58b45127a0b0c16287090c6e2d3c5248a5308d60d5c5a98181128124f614380b5059e0e341c7838b11f3287450f8355136d1c265a28b41071a0e3c16182c50c6e2924384833320162cfa474c03f01e6045a1d4cb41016a0b3c1d4831511d20e3c1c5838d148240544e48215167d0ea65a080b5059e0ea23e6c47109062d3c5a980f31e751f2659f8c1d0a5614ec31e4713871a0e3c1c58a4114960dc449e43a9871a0e3c5a2901507522cfa384cb570dba1b5c0ce80f30c1e117c3848b5309d22bc459f86c3071a0e3c5a286a90666292a384c60f01e6117c5ab838d0dca1b5c1c7818109a62d342078b450e12140431e852b183a2d542fe8b3f0be60ccc5234709871a0e3c1c5893f149a0d5c52143ef983a2cfa1d4c33311f106f65a080b5059e0e341c7838b16b606f45108a4f148a0c5452c83a90c6e2d141ac8a5a87532d045ad838f016a0b3c51082f1058906f605a82cf071e23f2036c38d071e40740368709037a2d1c5a783a9050a0fbc5ac82b90c222c441418aed08e6004c0108713014a03741ed8aee8e271f242ad8b11006a065c0ce816b0306043c35d841f0e261e041d985d30b2a101c5a647c996222d1480a8b3f16ae163411984150f8300d41c6838b07661e143bf87170f66043c2dc837106ca29923dbd015167d0fbe036901d037a1c241d48285168e0fbc5b38b11071a0e3c141801301c600845a784710c021edc5b0862a8f6f00d423887c70e2a1e0c0878f3902d6101405643efa03a2d3c2388601050a0e8c29d8c1d167e1edc5ab87c907de1f3431687bf0f2a11542658f65169a163c3e047cda03a2d3c30084710a76307459f87cd07df101420f841d16a62d34041858f099a115479483ee8f931edc5ab901d169e11c4300828500062dcc5888b450f921e043d5862d0d361a9c5a9841f18611f2629d8b4f08e2180414283a3076610143e4862d0f9b1a6c61847c98f7e00fc60e8b3f0dba06743e0858f169a022c5078f5109cd1f0605a81bf0e3e15945aa47b78a76307459f901d169e11c42c687c100062d1435282330f6e1e0c20a83b28f8314ec60e8b3f0b1a40745a784710c020a145a286a5046618b43db87c30f361ecc22a8f75099610143e043a9a03a0e341c7827b1fb209f400980e3004218441d447b78f6e02e23e0c40f1eca2d321d4cb59169e2d1c5888473006a17fc0cb819d168a) (q (ReplayFast.packedGroup 6 0x2d0633984c8967f19243334b39967236e42088db29673103c20c8dc0966b056c1a64b3188363da2594cb2906d60d4c4ed4b29939e0d7c4f24b25811202a24d7c0f504fd26564b689950b5e26ba58fc05707812c7630180e504d92c664c8837912452c5e072826a95e7006411440098c1200223a3c3a70e8d0136235804c948b0aac57947d185321f42256c4ad148903a62ac80e8962b03747ef4521871a1482588c2bf200101f62a8807c843b151c10e433d86ca0cf238cc1ad0e312c362808f4695ff140c7b847e581861f9228cc5191e352be643c843710e92bbe26984008ebf197c3af46418c220acc32042d58c920b52576c15d09cd2b6675b8cbb078e32c2564cac9087e11245574ac9915e10f445b4aa78ad60f0254bc6e50dbe146c09784a5150f016c0d34a759e1222b421f8a9494cb299445b84431159299622484451549296e21f8a8294b32afc25c891c94a7294c690828f19e9294e15382911b25293e24184891ad129365278a53149a0f3c65a4a5394a6293e1ed8a4e94a729346554a4f87ce0f4475c4a4d87b20f1c65e4a4b8562060a524c0b503fe07ec5db44ff8a3a030c0d344cd838e0eac2b98686809b1034266804d09fe1e8e3d18796948f14545644a45923612bc5644a438bc6150a520c09309b61002074c03701d128a6044822a943b1bcc33b4a15836e0e82135c60304d52846159827e941f02241218224941b10e44cd47038abe1c0a505cf8f0bf927662c2862a89a31d340e1871f04da162426849d5803607da3d4c03d0f5126de158873693670ac40788975807e046a4b2c089045125162cb83f087db11ac20683ec9283015449fc0391ea90f4e1e983cb17cd24f62c5871e91f307042a38aa69063010480c47d38042004408b404380861e323e6c0eb04d91f263a682688af315e438f41e98aca012410281e88f83165c11547ad8a36147434147a980aa01d23cdc5970b990136266804c817702ec5f94703857a077a05dc51b0176130461243c98e061e0205dc0bb0792300a3b7c52916dd1d8e11b80d104ad03a61d98f5f01d107960f287848e8b184414046ff8032029205dc51b0a3a0f7c1df8057161902de05b80bb0dfd1cde078811a8e1b3eb43164701850a3efa11fc0bd047d1a8601e8f8e8d3b15747d943fb8b2a0fea341c057077d19fe34b8167069d181e37686830f5918160308f4a8b6b1be433e45218dea19fa268c3310455114e29d822a87ff1b7c2fe43ed899a2a5a1d4c5970b9d0df632d8542865316541ff43198a663daa168c5a1080108e6264823904cb1be4373423b82ba13aa11cc4c90ca6130210ec58b0be62b6210dc2d903ed086634686be842f0b6413f41e58e2e04320e9c63b0d7d063e32f8fea81d300dc0eb400981d60a3c13680e903ad0006000852103a61cbc70f874d0011000613480010ea21cd40e8416d85723f8209bc60f09a63e7a004c26904ce1494004821e823b09b43bd83650c5903a63a6872e817306b47dd40818f9e1c92026c0eb0c121152022c04500da01345c98bbf163a00dc2ac8295037a1cdc3c1808117a202e420a87a6817302e480a8b7a81732c742448bd508e62f14307847f178e02045e880370ab22e4c14a81bd0e661ecc3978e1f0e720e8c05a81bf071e08c42c680b90d36047416186730c7a14ac0748bcd178607fc2b28f85081e1c342da82650afe260a08ec58d046212245ea8473178a183c23f8bc7006e156414a81bd0e661ecc39a87630e5e1e1c70f873907462b8405a81bf07020e3c1c586430c7e14ac330867301d22f345d38bc303fe15941678083043a3e14207807d0e1a287c18c823b06720cec1f686ed0c0a06c409b8a150f51020601b855917262c7414a81bd0e5e0e8c8058b7b01020474239848509122f145e4874517a905562ad8642823b02d40df838d071e0e445108a27141a099410b4081871e0e2c16182c901020cb2074c473090a2f143ae8bc8810319cc5e383dd179901f6207858b0b710136022806d00fa02040368b95051e02d41c6838f072240540268b7c81032c7c0198b95051e2b8c16182c902da07945fa8553046a06f439787370e6a1ccc70f874d0e2a1ecc0aa876d05e2039405a83810666163408e826d04ce086c10f86a10d3a181416881e3047608e404087a90e02063c0d480e883cb039401980b5037e0e341c7839120162df4117833308a620c44e389b317ba07940418fc91f0905b658f838d032e067434d816d17ea402c35d8b7d17d2060c117833302de24aa0b6c033051e2b8c2a98235037a1cbc39a87331c3e1d343b687b3023a055680a8b7c823b039405a83810666163410d821f04da0df41bf82670b6608ec11c80810c0a181c378816d05a21f9a03ec07d059204741ec8b9e823b00dc2ac8285037a1ccc3d987350eda1cbc3a68e1f0e720ca40aa822f0239055608e833302aa086c10c852506f70024136415586663e1459283a306f62ce42c68155043e0024133437b871a107422989d10d76104c5984155816a079c16982d1047208ec1998ad7037e0e042c6821f0e1a020430381550b660df41bf86f1035a1f9a0aac0b503c60ccc0aa83a906f5114e2ad841d0b2a174a1d4c6ed016a079c169823b06663e145928ad7037e0e341c0858d0d521a7410f870d16621ea404086090ede2ca426884d313a905561c6838b08a5) (ReplayFast.packedGroup 6 0x37c20a5cdb519de11d46df40258a16009452685df07562a9c00e8834804b142c012814b1ec5009629b80250a16037c36d86d50d86303c52683ab0ad6135c5538b35003a3cc412c4537804a142c06f85eb0a6e09647c9863b1ef60c8c25b8fbb16ea3bf411a883a804b009428585df0a7a2be441ac6db0daa1afc0a586331de51b8e43a84431111009636f8b410dc620d42f58b410a161b5425b802517c23d9c3198a60906b2d0428580df0db61b5429b82591f261afc1918633096e20d44758f6714c33d1c56c48eb896e30945538ad8906b09647c983230daa12dc18e814b1ec6178c2f38f7b14c235647b38f651dfa3eec5ba8825046a23ac41a4b418a16132431b8be0966b1b6c36a8f9316821afa012c0251ab23cc254bcde91cfe081464a4a1d91aa12f44d546e38c6e2872285c50b0b921b8c52685eb07562a9c00e8c0f0bc91b8e371850b083e027c05085c90bf2164406f80d70a6e09647c98c0f179a0c8c25b8a4d0ad6150c412888910fa160c7d046e38a16132431b8b348c773e4c5a08b348a1717e42c886db0daa173c31d86c10bf216442e780df0a521b8c29680d70a1617ac52684d7877a2a9c5e28f4709ae2a5a285c5f90b22173c31d852d1e7e062412c8f93063a3a442854a61849609640f9831d1f251b8e2fc85910b9e18ec29480df01ae13245d182590bd61b6c36a86c1149a1b943718b67154e2f0c0d34a1b87b63132480c901040a082c6b949019b1a07f46f148eb91d6110c480858507b2286c53081e318e1240665a8407198923ae035844307ce0f6c48088eb03c637e23adc75b19020f64641475b87ce1d6a7ddcfbb194a0f6464d4fbb87ce0f6c74c4efd9dfa0f9c66a4fb399ea04ec6ce40af884a02ba7d6cdbd1c5208bc74d4f9f845e3aaa7a5c1cb1e953d1e5538bc50036117a30dc61b1e8d3dd60198c449c1f3dd44a64c7d98fa08c462c4d9b9c1e08c46cd4f318db61b5435f814b1e613d4e31d856090ef3d4c43b4f7b8db61b5435f814b1ef53e5e36d86d50d853dee3198a429eeb299c1b089e09cd30f641e78e689ab3005401180ac978b1b7c2b58bc51b6530760d88802951f35642388d4495072a0c54744b7983a244c25b891a9ee31bc41cc4f5f954a0ec455d4ea381e2045a3adc3db1c4d08f616b875b04793a460c08f8b1d21251e751894706aa24c279dc6370cf13a8e1b6835713ad306604c809f1e3917b667b85ed1f29142e2858c190cfe3a4679d82c888133a8c20984091d213a8e75184071d2d3d4e0d881ad118129ee53d835906e2251a53dca7b06ae257a79dcf3b05053cc631985e48faf1f5c0c74c1589f63cc219fcc15067d1d6e3a5875a889f113c6ab4f5188762aba2e5c5910b953d2e79d80289e8f03f422f4c3784de30dc1a64071807201c252dc3b900c522ae52d88aa983b12f460e47cd8c061f325dbc6db0dbe2eda7a0c43d12213cee37286e301ea2e3a29bc3ab0a6d3c6e4a68a6706ca2a4a78ac56b07893ade308827e8a6f0eb429b8e3d818610ba6e1cdc307ba0fa464d4dc39d320f7c6524dc18ebe12c26d9c56b077921de48381a9129914f643b843710f514de29b853c9b27021c04281a69abb016c1e04ce58b3608a2660c091034d32f60ba80ac9977230408488f4987709bc7ca8c3783320baa619c44d1fe5309600780190159307625c8abc983300fc0568021022d305678a86ae844f166c1134c13808201e2607c633166b1b6c36a86bf083e1b0213bc2771669300e00e83c0828b040c1b481a9028a0e525ffc10503620dc427d8383028b1dd43bb871b0e4e05125fcc30714790fbe1f7837e925724ac4948357137124ae1b4835312552fce1ac89c68bdb058c114453d8a7a17b25f7c14f06ba3dea5f4c1c703960ba20c4c59b12c905160c4814497c31b6c36a86be867b0cf41b2814f1fa52f762c885ce9487179c5214bd584ee0d325e8cd5d08ca3522012c017004a02b25e6c6e50dc63cbc08b49f586ee24b2470c8e111ce12e44fa48e1897a12dc47042fd8afe0bf25e4c03f022d2f16251849f025e0f023fec7fb0ffa150a5e1c00f00322e660bc80ac85fb0bf459f4b458afe16144b649a3827a339245fcb4511b6238408488be8c4b189431189a2894b12945cc849e977b02341144bbb9f2213aa5dbc4eb0332129a4bcc6230c4225e25d8c9ed086e27a25d7c37112612ea628386c2974f14147a94ba582620bba5a2cba5168a24a25d2c103020a26f25d1c6d50dbe0c8c33c4b9f864219e25cec41f0ba12e66095845e9727066417742d582460b52274c4e909c605847c8448d8c8e1232546c4ef15192e467978132950710f45414b8f81f2069a5c6c43d13d92e2635486a51d112e1e1f38e1a9707103c3d34b8182ce057c22f4b5382620bb22dbc4bd0b6d074e5a989fe830b05443948fda82971b6c36a81d2828f052c0c28146831306240b84b7b855a12240744b7980ba07da5bbcddb18ca0f846de4a9d8fae0bba54dca9b0b562a725bacb7507ca0f5c62e4b7598be0f6c6db4b399672370c6de840d1bad2dce0308f6a969f01745a749998b5616b44cc4b6f998233841e58cb896cf017c24a83c296c3351c5278d7096bb004400c807496b71ba432481230fcd1bfe00786fe96b30c1c4b34b57861e25825a9c4b513f12d3e16f81f6969b00b462e4b4b804202925a2c107125d)))) (q (q (ReplayFast.packedGroup 6 0x115c3d1847501c6112e5e48b2081a3123c54f405787b217cc28b844b07ce034457d805700e1155e1ec85f30a2e30e43c483e70f222bec22580570aad13f65ec8b490f9213fc1ec85f30a9214545f5841709fa1a8c5f18bfb091e2f7c1f38afb0cc614d43cc8ab515412f661ec83cf17b12a7e28985150836134c54f4c098082029255ac5130a2a123c34183f3156930161f98aaa96930f8c1ec8be48f3b16542a147878bf21b9a228cc0908a230121c3c5170a26020c2c7838686fb173c2e985df0dea1a2c373865706f91c2e06e80768d43037438544ff8f920f641e783e707c62fdc5ec8afb17ca1a845a4873917c613fc23a87868e73123c26044ff81b61e543df879d0e7218042a484ff0f0d2fee2c58c391e4e16c227fc03309fd148e29185b0966f145c28a8aab148e177c593c6f90bf928260458f4893b3006c08b47a1802201ba3ccc46d090e2f8c5048b208a8b022c01f80a8805700ac3e4452f891e116a228c303164d0fae2898ab881b7144c28a860108a100ae298852f0a56151429485130a2214541f583db07b20f5c1e38b0b15d2308c6008b1f16ce015c145848f182e11c430084510f321e0403880c301b60ecc79c802b166e3c2c5fd40db95d210142098407185a302c52080da87d72fc41e78bd907ce2bec1f183eb17c91e1e7c68b2089ff0ab44ec87a087d714a41458b1f00ae2b8c298852f07d601c40618097036a3db21f5c5290516123c5f18b1f0f0e2fac27f85150c02144c23684510f2e1e2c2958517080a13f45fb841d17be10c44b283eb0b1e2dfa3c3c0390a520a2c2478be30c02015c28b84ff080a107c5fb85f30f0e1e3c225855781a201c227fc0dd0aad036e06d84fe814f00e47b284270116136c0d380db014d1e8e0c08b2111d22f0227ec5130a2a180423684fd0f46114227ec5130d4611b427e47878a6214bc28985150f0e1e5461c845717be038c04580289e17364c06d807097f700a406d8f2e8f931f245fd4ef5810a022c7964c398a2e144c2c583ea8f930f6461c41d18d4a153c2d9400183f60b3c0e880010e5e14943e44a33888228ca774c62f0c6a290a759c38f0caa1b9a168c09505a139de0308e769d23194c33c4e85802a008c0544e778ae60f02448c06b00d22242734c5d904f9354e6b58d49081a354a309c6170c261b9a707c46d1b6938262388dc89beb183430586e6835706ac1bc8172976b06cc1b783968483044408980c4817b02f41204bb3976a2ecc0d34df18ca2193c2a14ded8b2e28a26f5c6fb064628526f4c6f91f56193c3178678979b191c25a8666891b049425a848c9417008c200449981ba030c2ef8f2d0fca147437a81b50142027412a8499141614742ef8deb0dea17f480485df0dea17f402285c30a3237a42478fa9071e2c442da830117991266370856f1bda38e47b281a7093214626f6c6f50b2a17f26f5c6f50f721b9c3458f649bd314647b180451f6e3ea26f1c6f50bf9126624c805f078528ae2aa877b0c061c324d8c3bd1b66189e2b786e68c4b189431349a188d6120c77a4627947a268431389b0944f071c126405b80b60efa4e9c60f08b50d4e5158a27137a0d4c4e94a2786ce0d545134a2b93ba3c445154ccf999e3b82601c539180501ce29485330b990146039805100ae10ca6c6cd8d046636b23dbc9b90f6e27124cfc9a10afe267a0c2c1ab06f206122dbc5850b6d2e9e36d86d10bf92a76098875f0eae29fc54e492186b22482482c3ab1209264618882f911fd2616491899106ca261253dca7b1e3529167348e71078e39da474c54f1489154e2ac85528607060447442d586060b5213bc69104ed2dce3458ba696a7197c5a94a7f8ae62dca3aac1c30ea90b8e1c882e2921f17ac2ef825883a7074c47149058ad6150a468c8d1120a243c53f490586260c5c4824d7b840608246bd4d9f9bd63a140ff8d9e921f0c44487472388361c8a6edc43910f1083e107873d0ee936860ff8cce9afb015c5534d758f96119c23f84651abd3366785843715492abe22189a8886f3c2c21b8aae80ab015441a44df8126137c0b44ccf9dea11cc6b84cc788e2122466381ff1ab531e663c81ff1f4a3b8229bccc70a6e33f2663c471091233ca662ceb31bea07fc6d84c7999de34040ff8d46941b26a45068992804b0374012491b8626246a5a0c2af05dd262e5a0898b041607f47024c759e9e32522b6c56d03e5294652882ff120d31be1378cf698db12bc4d24c51895a2672612c967118e0c544b74c0f99a631cc0ff8c5e95f32be47048ddb03fa337a57ccaf918ca07fc63c4af984162be25e6c4b7178b32541f38e7e928f251c7074bc3931a24941b6896a829301ac0a44ba387c20f347744ac18b0a160c5604b75890611ac6674b4198ea31840ff8cd8966b06e47c949978db61b54360498b9baa08146bd48d191a2265c18a898a95f335fc1028dda94c30b2c16c82c88c77298431d8c6318a6080c62c463b8c7608240fd8c768c7718ec64b4a6194c2083410082071af929865308d75040a3682530c20b03fa37b2475c407082a331a2a9c5510a96376a2a6c54d0aa6156476f48358ada3daa31dc1ff18d914f629e8c45189211c4628453d8a7a12242398cce8a7b32e423a8cae8a6f11cc6e5450b990607fc63444d789ae329462d81ff18dd135e26b8dad040a35da26bc1fd0416) (q (ReplayFast.packedGroup 6 0xedc21944e3884a03465ec80d087eb101c1c384c9075a00ac2898673122e22142718433076e11642fe8acd08862a8c1fa85430c7228e42ff830b134d17fe5dc83d91755138e44283ad084a290c0c78639148a297c17b8a38870f101c01585130a2218441c384c90c6219cc51c8d03122e297c17b8adf177237d41e7842517590e1e2188f2d0bbe144c1c38acc88af00ac30786110bfe1e6427143878056183c308853b0bfe110c27183d9172e144c28a896517be2f8c5bf80eb08ae3ca41c344e38a2614546058ba1182e03ac22b87970f1630e41c38c351fce2e2a22cc3ad0ab61e72225cbf71852119423b8c1b09a630ba203c40717ca0f8c5f8440787b20f5c61143958056156c19e837d981a101c5fb433d881610545ef426582c200a2130c26117ca0f6c582426187ca0f5c57d41438336109c275408f8ee60e5202bca0b0a8500ae015805718460f5c5f8402b8a2e144c28a808f00562b1455684310286123c2168e3d0bbe096a0a1c87f00ae1f2460b847117e1029e216842f0dbe0684253402b814e023c0158515028609841d7833d04ca2b2c4458ab484cb029c047814304c20cf42ef83af00560df4181850104ca1b8c55a437d811e029c0a18261067a177c43f80570f9214542478ac708862a84280837c867b1454796842d0336030c24788b3159611145868aa084c3050c053808f00560cf434983ab04c23cb43c9819b11161a2c2754261811e1b6c275823b014e050c19e86930772124c1d5818d02e2112c221844904c2140445d888b0c9909862ef86db09da21fc01586cd0316061c371850f12a229b45328a43004a1874518826117de0d743ed87208897023c36d84eb02c2059405385df02860cf434983b90756063443f87c911122b5401485011ebe00fc5f1847516410cf60c6851515961a2c28084eb1542066c2218f2d0bbe2b1a0a1c4c1011e11640b8802b10fe029c22584a90d260eac19e8f2d0f26030c43287f5088a200c43a81430a06204a19ec02b10fe029c047844b09da11640b886930756124c36d823b067a1a6c28784eb077212a422484e30c9a21944098143100519360b081650756027c014433d8bbe1b6c0c3888914f22574521833d1231138e36d81870fea22644548a43112a0cf630e810506791166015808f014e0ebc260848f08b210b471e85df148611463fa84491111112e0c68739060710b421786db1f95063627184e50db63f52053c0570f920634053414389f6050a0c6c5170a2a2aac02b818d091e03420a1c10502850636276851710fe0c0c5598911011e12a4225850312a604140b8814314e105c60b3864c8287062c0c3818d06ca05c43d181428897145c04780570f322a52181c51710fe023c02b87c916e61a2c0538501152a0c0c27581610a2e254c4888451020a112a181c5170f92015c047887f014e140454a8b7312a62444228810506062c8221bc517152a21ec43c8511086e0ec437a8ef315c61b9a43fc5131572145c554802b011e2a7c43f842d075621f43c9487f8bbe1b6c36f802b011e2a7c43e887f1576290c221844908b22a644588bb709d6187406183b90322059404f8f4a956b11645214a9f8a2a2ada3d1c3db17811e66605840717e111462098471080e1224228433d84c20cf23c9c42d1e5a123c1db819b0d1e13aa3c8c4930dcd1a4e5db842c8d1f1a3c34985428f1f177c79644fd8b5230ba047c4fd011e015c3e48c2d17e2104c2418a9889fb13f41f9808f00ae1f24053cc2d0a2e029c5544557818610ca27ec08f00ae1f242898ab906fb30b4053c48317e1023e2898515011e029c56285170a2a3012132c5170a2a2a845558443088a2b1c3f288b2814f029c02b80d198020f1c5f840a7811e1454550808f075a145c28a80a709b20344555842506fa09942218ac684cb1454440802b0a2212fc6f8826486fb015c57440d18a660fe41de40a78aae023e068837d014e13f404780930836100227ec37d075a00ac3e485170a2614440c98195032e221455684fd0c4210cc24983b7157212242388b2b02fa14347b984c88c431b7c21284a689fb015c24783c71801023e1be85170a262ab427e848f011e06943728432811f0df427e8491091e0eb43e485130a22069c04788851572122428883c707b62c8c58080f3007513f61be80570f9213f41f544ff87b62c2a1bec7c900ae034426984fd0c421f240158057014e034427f83ad0a222a6443e84150f1e0df461a478f871a2bac805806d0f132b6c56e8a7306662b82310c7c900ae029c0688f6909ff134c28b83f309fa2aa208bc015004e045a068c05717e1029e2ce85950b32029c1fb83f901a213fc20a8511086e2b8c11c44ff8a2e2a52053c595014e034602b8c34814f13fc06880a689ff145c28983f5155913f62388c1681a3144c55185ad13f5029e2cc85950a2e144c5668aad0bfa1bd41fa850880af1f2428984ff0be60f645a48bd909fa015c202840b17be034431080a71e120fe422288b4814f1254571851116623d9421384db034e05fc053866387ce2bea310cbdf0b46198c59884250a2a2adc5638b370bfa188437a8aca8cc7145c28a855707f22aaa2abc5130a2a2b1206dc48f09a62bbc29d845a81a30f641f380dd15f5015e27e8bd916921f2427f83d90a2614542ab8bdf00ae1e3c3c987950f5603445f1860101b6) (ReplayFast.packedGroup 6 0x196c130861c830f01c4015818d0476156c3f08abb030e0fcc2218a98830f00ac276861f0d9a062c0c383951532140c2808955157e0fd41bc89f084bb0ebc1d683ab0d2508ee03883ea831b01c42898ab902da08ec0c68303091e101a11dc16d00e200ac28883f3047606942148df504c2196c43e833d153108ee1f983f902da01c4015861d04761b6436d860d0d16097429888750ba61e6212ec02b08b21e6454c423b87e601c411d8413153108ee288802b02da08ec30e807110fa116211dc60f09ce06640ce86211be905b60388a9e82c30c8450a407184ba1984038802b0a261454562816102da08ec4ac83830c7a156c2098496870718343078aec84771454565851109f62b9c11d85df1bea0ec431e423b8a2a2b2c2898ac50d9a062c0c38ac704762a845b584fc84772b2c30f8f3314ee0d941fa416d80e2058412e8661005605b45b1823b083e143a11dc60d0a76156c2898515158a2bfc2e9416d80e214540b08acb0a262b1412e86610056187c366818b030e08ec3f08ac707062a840b68394870713b41f9850312b20fd41b28a7702ce05c422e838287eb1ca47c3423b84ba1984015816100e214545658513158a187c366818b030e1b2431e860f04762a841f9850302e2256453b8365082e245211dc02b02c20974330863d09da101428785130a2a01c4562802b0c1e183411d860b02c22b2c12e86610ee60fd42ef8ac702db16a4261844a82c3144c28a8071158a0974330802b0a221a2c21285050a0205b40b08f2d085a069406181431bea133c7c841618a2a144c562850115420e54282895900561aec34588811106290c7bd860f146e13ac08481611fee12b20b6c51500e2144c562802b04ba19842128501154214144ac86bb02da157c7a98a3702120464256416d8a2614540388ac500560974330842509b61404550850512b21aec34584e9095a05b41a68a7709c628dc1ae8bc1082a2f4a271c5130a2a2b141fc8881110600ac3198f7b09c6150a274c5130a2a01c4562802b04ba1984212850509d22562271c5130a2a2b143cc856f0bfa10cc56380c3088e22ca256cb3b082a2c82212c5130a2a2b1434588811106144421283f307f22a84271895909f22f2c27b811f1fe6064453b835d06ae28dc54583a1122a12b426182bf020a2cba27bc5151f6e2ccc274c1051229138e34586c30ab6057428c860f1f6e150c5218183032a065c3138432884b13a4307818c870f059c1c1c697069909760388515122a01c452385130a2a2b14015825d12b20e0c51b8107084a2b2c28c8fb715ae0e1a212c51500e200ac5238383146e10941ba89f8884b1a6c28a80710056291c1c1825d12b2144c56284e30c8618342128aff0bbe172c5508ac70b522f4a271c02b0a2a156c59b8ac717a614542d589f8884b14445708df48707145412e89590a262b1430f86cd030e1b2431b8deb15962a2c21284e30fbe1de41c183111349138e35686ab09da13dc2d1849795420fcc21044258a2a2b2c1b789f884bb145430f86cd0316061c364825d146e18dc565841706f227e212ec51504ba2a2c1c5810502d6187c366818b030e1b241428119070e2b2c1bb8416870f145444088830a262b14288868b1dd23acc3738a5d0cd60bdc58d425d820a05ac28a88811106144c56286cd0a22062c0c386c907260974565868b1dd218dc51b8119060e2b5c58d866b0dcd097630f841706e20de44ef407184ba06940618071070e00ac2898511110e221445a8acf0ca6112456685df1bea1b9c2fe855b0b26150c1db80d0870f144c038825d018622d40158449159a177c1c383b18ab617f21c3c1a50a2200ac28980c3116a112456685df1bea111455186611f8618f21bec4e309fe2fc219ec79d005501c619e825d00e2098406886d9092e050a130c0c3034a068428886e704c20eac1db802b1d0a1a3c2ad85fd14c9098625384dd085901c63c5833d07e610b412e819b161a00ac06580c3032a194c7ae837d00e209821bec3f3091e19cc0c6850300e23eec1d08a7a867b097421580d084bb0cf41c3861d080e00ac288837d091e124c12e8f2d07e621d41d88ae317e237d422c85fd17ee17cc55243b18a220f6460b8ae908d61b9c26c8c2c84bb101c26483870db6101c19e837d091e1094275816102ca06440b8818d047617ac2ef83b9075600ac30f86cd0316061c36483b10a020974445880310261934432425d875600a40158673013e0972271c3d90cc509761d0825c876321d4774850e867b0cf41bec42f09c610ca19ec3b100560e1c1be868b080e0eac247849307721e44212833d09d606340b281610d761ce401447918d1600ac2888f2d0f321b9c35d819d09cd0ec6202838706fa1a2c20385110dc6177c1d8843315c61e423cec45908251e5e29885410c79104e209879686fb10141c3840700560df41fc878b0cd2138c3cc855b0ba51e6628884130ee61b9c26c879797d61054617478b8992101a3b9cae3082a2baa39ccc1b17ee11cc01f8b3a86fb3cb419e83950bbe172c1be441789f6105a326c4fb06ca105e7e78c148827104c20b8bf687eb144437384d9185a0f645f54387870e0fd4796842f0756177c2f1802b0a2622145668905088611242af855b154622d421080a113f6256c2868f531dd228e456783730afe2f3a1fac40707ea123c068461d8bce))) (q (ReplayFast.packedGroup 6 0x1d4526464386160c5c51e46338dfa2852315c4691d9118962318d408c43037452640eb8c1203aa0cfc19f0dcd0ba632a82e881d703ac30fc33304da3c847c2461582b60d22309c41f015918066588cc3081e33522ffcd6708e63bba2fbc6d90d7d06fe2548d74837b06fc0de45e985c207da2e5c5ab0d5d16de0c883a08b5b06dc7c945918b0e3abc70c82311b55161e2c386c71bad161e11782351c6915be37a8fbc8ab3177c2164435819a10d22a9c34f06921b445258a148a9b09bc11d4545836e060a28bc517055206f228bc51719fa0a4c674451785220aac6cb45118d721ad43734365897a23d219fc365067d140e31c867a89ff09bc19744038126100a27ec56f0ca60a2a27cc30705ee25fa27bc5910b261b9a26cc30f12ed134e151829b1d59128e379867c891736dc6e3847319e911e6307845e889b1b7c36a867c882715342a98dbd0a8e36ea205c62f0c6a150a1c2cdcf0cca374a1c0c6fb0825086637b821886f7352c23c8d44844b08a4112859f06990b0620a840b1d850afe15f837b05820af473f847f1a610dee23e84891ac50b066b8847f1dfd0afe15d82c1057d0b5667c82911b290afe73f847d1d150a5e199837b043d09ae2ef8f1484d3030c3c742678f7617da0fcc1f9113601ac44741f980d2019c46341e78cbe2e920ebc59d09b2100204ac0950b4208a20e6c61308bd06fe14b82a9055a345a0dec1bd052a0a9c72241bd9a7a0a3c69341a5850a18920d1cc330915065e09181f905a904de11985b90e7e3e12086c14f06ca05ca074c5df077210ca036c7d71a05011637b8ba8800b14ac29d8642800306340028c271e7e0002006c0e308bd00060748b5100da2e6c5e3828f000a309c006855b006e156405a81a3034a065c0ce8391008a3f9c5c28333045e00240008c111766183c15f864281d32d440368b9b178e0a3c00680370ab2001461380b5034606940cb819d07221a6c0228fe7037a2e1439a8333045e1db4004800106fe30445d9816b01e60afc783400d98562d445e38005184e0e447f38b8500da2e6c3018297006e156411787a506661cbc39a80091c3e1eac6088f85180e1654804875d09ee2d9460f4005800a01b45cd4005800a30ac80a8b8501d21d0c3a8800d16a21c045e38333016a068c0d28197033a3efc16082bd165a2ecc07282cf04cd00360748e1f0e5e40545c28551006e08c400681d681d303a48068b5081d340545c282310aa200dc00681d70e661ecc0e68045000a30ac2c38231178e0ccc35480091f0a307c6088137180d00360e68045000a30ac0d181a5032e06741448b11176500165e380e916a200dc0028471182240745cd800d0c06187c2a885a3074602d40df86dd071a1b5c1c886a5046a0e1435f872f0e661d343d9807d180e2bc45c2858d066609a438f81e7142503a60028471182240745cd8489165a03cc2418c1f0c3e168c05a81a30dba069436b8197033a1afc5e390151fee06045c282bb06662ecc1678712801b0a4c5e34005800a40545c24005801a0014608841501d10036596858d0aa22b9405a838100da2e6c50b829901ca180c01a83a3037e1df43c287810e9a1c7c38b800d0f5609ac13685670ef60434315862d029e0cec0d48b5a800b03cc002840f0832301c60f84d30eba14ec22f4005a03a2e6c301858d0aa20e8c05a81bf1842159447c85270efa1d441d98005178d03a60748b51089a128c7b140e9871a0e3c11880e9050a0ab414b8b2d1fb22e6a251c1a30dc2128c2948c2107c22c0c1e5828b17f913de23884831822134c60f44e98a361852271c5d90505136e1248f6a87e306d40c1431984860c641f841518dda054427a80b884e7196417682ef04e60cba267c201040a199a256c69117a9125e3468f7888b71bec22bc1b9074111560f981f10a662bca225c6fb1429058637d8160886f05745b985051ece060c214c41d0a89109628386c4882f08940468cc084d3180c199826888270c8432a867c880f135422d43f98dd20fd60f185b687e725e44be418f8c36063a0a3c14703623f1a02ac6df00aa0bb21f5c59508010ebe5c881a6875b14fc29885d2872b1e5c1624383870627ac1ac89d087070dbc1aa8a6e86fb15442a585551e050cf67368e7908e634ba181c5ad0b5e2b0a132c1c9144d09863af8a7f16a509761c78129171e08ee32a82ea831b06340368b95202a2df41998bbe831b08ec05a838d07220634384423b871e0e344e3818d977e40345a38235045e2fd48058b7c83170e341c782b104f5061e0c38d651daa11cc776418797a211fc2348ecc82db16342dc416580321e8208fc3d90175039e07384750c021152068c0d11a4e11c468f40d1891211cc72940a7872217a4373407182ca0992015c4070056029c03880d10a2e0df458f85351afa2aa428a8aab080e124c247816d0a262ab40158511030e18f434584370a021b9c0ce811e830f03440388517080e39dc28a8aab005619cc5a985ff1222295417f899a82db14a403880d1163e0df20a1cabb089222c2038c0710056101c053c66f099101c6015807102da061c306860f031610c405383eb02863cb42ef8abb08ae160c4ce418b80e2144c55c83f30056061c0388a990316177c2218aba8317182c30885111bea3d745788788830f05b4038823b04ba101c43e818714861e4c1fc83f30a86) (q (ReplayFast.packedGroup 6 0x2e641d80b9039607240138cf70162085443240b99076072c0e4802719ee219405c836101ab1e2441240b98e02072c0e4802719ee02c405c88150bae03541aa81b3101e045c59a831d0ff2205c17888051016078c0918649047903563c488048173072c0e4802719ee07140e38255101e1cd46ef8d850e5e2012013c0b1046e009c12b80b91076009c058886f10ca08540d582cd02a2053c0a6823f01720b4c06a883a847f05446ac41ab85a60b3441d85310a7e07242e68e1d0b56222206ac0b10dda03543b887490eca08fc48188631f6220420a8c1510142099a0a8c0b110760e5410a82d303920eb470e81511d09053e05c8865029e0b4c41d80b10392085470c81ab1c3a107c1d641ab8162009c11b825702a320ec16980b1042a0b342d780dd014210ec3948820829f02e416982cd107602c40118015029e203410a80a501ba10ec3948804829f02e416982cd1076009c05881c9072e218410a814f1f6238643b487670eca1c9c3a587d90356172c3f9887106be05421cbc83b01620b3438c87710eca3ec41cac0b910c90d7e00a872304d1054611f886a81730b4c16681cb03921aac1a4877702b60d7c05c885902a2202a05cc1cb03920d240ad86ab059a02e40a6c395102502e60e581c90692056c41d80b106be0b34376814d06961a0416981c5038e02e41cb880503c614521cbcf7703621fe21cac4f511090d7e013886e85a70b3441d8027039607241b783790e66185440742cd9076009c0e581c910e60b341aa836d10d2185440c42cd90520b3438987f6859b02c4013876284cf009c0588265846e095a06acc1d072d00263048ff50011009e05881cb004e071c0e480150eda099c132881b1086078c37580d50c2a0d2c4038681059a17bc41583770206045467f40d58eda099442186eb0162099c40d81e30396071c4178685059a035441582631bcd0b36058881b03c6175c1c481c7022e20fc3fd85810c923fb45b886ce84cb099c3b685310a7e099412a85cd016207140e381c9059a0b4c2d5877906be078c1ca42d3859a099c298853f04ca09542e680b1038a071c0e4882910d2078c10a8ddf1bca08d46b942cd84ce1db4298853f04ca09542e680b1038a071c0e482cd1052078c16987728a2b377c1188d7685a702c413382650a6214fc12a85cd0eda0b3441481e3039207140e380dd0e7e2be41198900859b072c0e4834b0d02185435582cd0162175c0e281c70dd616ac1698731072b35fc1178de485a702c41c481cb038e2f4c6f98e4303c60b4c41188050e5613d43ec8fda84cf02c43b685d70a6214fc13282550b9a072c0e281c703920e5435586150eee2164405881d10be20b427a83790dd616ac6f98daf03fe099a1cac76d0a6214fc13282550b9a0e5442f882d0e8616ac3bc439581621db42eb83890396071c0f383951036210c3fd882f106e1bac34285150ec220fc323872d0f9e160418b8bcc8ec3072c0e387608f1307140e381c91bbe1cbc6c2439584ca1e244148713039607141ca47898a6214fc13282550b9a1db40e581c50b561de41cac0d5022e0c741ca4779816207140e381c91be636bc70e80dd042a329c0fe881e8edb14c429f826504aa17340588827111a20f43b681e310ba1ddc43383630e251dde0e581c703920d2c1a486d917251db60e581c5038e07243b688670c2a20541bc87739bbe35dc1188df28edb02c40e381c9042a0d8c6ef426784ce3f6a3b0c32105d11d0e42f836310ad1cfe0e281c70392314c1178c688e6302c41af837903c6202a394c1c5038e07246ef81fd1b091c3e0e281c7039208bc48045ef8a8214c429f85390ff910ee05881c906c6085463f435f8396072440d837906c6207c30a88048587072c0e4872884cb222c132883b039607241bc836310ca1854409426590762094011801504ca222437e80a50162072c0e281c70392185443282151bbe36140f181cf10b61b744284265816208dc2f741179bd6072c0e28323022e0b0a0d9c1b304ca20bc1b9880c84cb0d6c1ae8806836720ac42583611011035606a882b10960d8c42a40d581aa0d7c1ba882e81ab210c1ad886881632094423826504a61fd442382650bc209443988879107621bc21d887501621cfc39c888a8163211c13281c70bc20724128824d016221bc0d987770e1e0354401473f8dda2ed239cc6f51f85035603280d484cb099443a8889108e1cc46ed426584ca22243fa88470e62110443c4265908e093c38980a104ca1cd4419880f06c2218239ac735100e0d5c417473586aa0db44064733906621cc1b1886084cb072c0e483490696066c36d82648e6303342f582648e5f07fc70d472999060ccc6454713838a071c384c0dd09ad1c0601180150149172e37585ca8d57059c35546dd863a28522dbc6d90da616dc1a646cd802e02740ab46c9891e1812363c34d0692167c4b244bd840a082c6bc42fd897a0bf2357c24304b119be334866f0dcd17fe36f86d50ced119e3288574837f119c3e581bf0bfd1ab61028a6889e713cc27d8ad08d57072c0e4869706a11aa6264875e879b095419643cb8796326c1ea8e9887970f341e58ca48d27367474083ab8462384203acc7d1931007e32a85b4802f007c00b83ab00e91a3e3798f3a8ccf064c1d046658ec21cc2331c65505d9193636c86c08aa706dc0ad855280eb) (ReplayFast.packedGroup 6 0x3a442604813950a241c2578a8a90230104592480f8bc208dc05883910f23170c3c8480d802e0e5a3e5c7cb189e04fc66a480b9ade35241f08c4e901303dc7c84807900e12142438e74900f39bc2448e88900b12242438ed0900711fc240847b1db920061ca83c08fff197432c818a8b3b167432447fd8a5628a2338c66b0ce219223fdc489090e3b6a3fcc59703151fde01081328c8b176432247f58cda19d432447f392ca1fc62958f628fdf0f6c739470d8e1a043a3efc41d01661f7a3f6ce6307ce32423f5c6f90a861e4e169867887970f2c3c98e8e8fd33cb43efce7714991f6e27b85110ba51eee3dd86d90d1d1f6634687ba844b022411247d7810e02923eac55d0f3517a62b885e88f97050409d8d648f93021c5cc47bb8c6e1ee637986be8f5b07dc0ab819f034d1e960cd819503051e8e36c86d10cf11e863d08c5d07ce36ea3d0c3d907b6318a3cec17f02f2069a3ccc79906de0db44ab479995120de44a5479796320db41b789268f273a7c1f08c9c855b399c1568d288f230b4c0d9478b8d6e1c023c4c495077d1e1e1528db08ef31c3c05447778b6a19ec2ad82d28ee703c4014476d81be035c0d340ff8336068407f47678ece228a1b2c3651479129e0cb84a689cf01c42734461803611823b4c0f502651d9e21f89ec8ecb28b447982fb14451d8e2ec827e8ec310f456a474b887a254a09bc58d026d05a634581688e8f0a541508e3a8e87058c0af80288e7f227c21f899a887719fc30d41bd837a10ec67642eb84de0baa39ac0c504990256121809480bb017402c81a68e6703840d3473185322c5a397c72f0e62357c2418d408e6311ac2368d4a8e5f2a3c6b6472d8d1a1b02394c5df1e5a10c45de460b8caa2e7a002c55b02aa0014305860d0baa173225ac4b50e52050409e8cea8e53316409f8c3c896b3ecc62f40bb817612d2393c0bb1bdd00e605d8038872b02ec1ca45d581761752337c0bb0cdd1c6605d8e6889ef02ec27b41cd81760732288c0bb0a210ebe05d83ae8e2702ec3f444178176105a271c0bb09c5029e05d80a684bb02ec12e470f8176364a380c0bb1be91bde05d89b08dcf02ec75945218176148211cc0bb0471176605d85d88dbb02ec7e2423f817608fa07bc0bb01ed00ee05d803a85c702ec17146cf81761ee2355c0bb1f3506ce05d81b28d0f02ec79b468581763cba333c0bb0fa9192605d86e6834f02ec0d3451b91aa31b44ce43d3817612d41e0411f8176071c35886b70b823e6c0c540bb823e0f4c3d68bdb079e02ea1e9c0bb0c92146c26083d28c93146c1f084c107ba2c1a313c021045518260078f6a8a3b3c7c13f4009866600221e9c3d30a3614745f38bdb07d21a0c57e45ef853228aa0f2cf39006a07922a6c54d15511796559843f1175175e29d852d0b9d16ee00785ba829f29240a742eb863a16dc61b82eb0da2199a11dc6fb0cce08ea2eac5fb0f0d172e2df85c5031516062e085c905a515362208aba807300e46f745438c7218c40c5454184aa0c0229fca7f0ebd14c6301854f0d4a163431687bf1c3e1d3414b43c98aaa120c20c86a307921e9a28cc67f050514561e18a4c8a2735847828d448a1727c447184af13f112d602f8a86830b13d40c24451a01210042ce86c2887736c414c8d90886f06dc37b815d0a3214147dc440b94fe10c473b44078882227a1d6c087197905c67f98b3102e10e5e36f86d50cf10e562b58626802f005c2054071802e01c21c4c0171ed9055e00b815686bf005c6f442d3802e37c2120c01704810b3600b8f588587005c7744267802e3062132c0171485098e00b8ff0847f005c7b0423d802e179201dc0170075088600b8faa842b005c77941c1802e08820d9c0171ee506be00b8f5a8357005c343419f802e3c720cbc0170ba900a600b80288317005c2a1415381ca180c3aa41519202142c62a414f816a2d541018b42829b06740cf4145863e153208bc617080d03a606580e881ab03c40c540c5802e08dc05880c481730c1c0a2405783821d1a013ccdb027a35aa011c5510b6100560588015032e20ec10a80d4802b072c0e4802719ee20ec00a835510c900564378017002a02e4050883b004e072c0e48cf7016215040e28531004614fc0e3853904aa1bdc2e788651e923d9c10a835b00ae214401280b3141a045c480873f004e1bdc41d80b90396072467b80b110ce209c1ad81e310a61b7442e41179bb621d2059c0c31e5900560588265032e009c22886f5017202c400e81c5038e072400a80b30fd61fb410a835b0fde1b7403787f103c635cc387873e8167209405c802708a21bd40db84370b5a065c05881c5038e072408b814d03c602cc10a8d731d0a08d42e38de4816720fc41c851302a602c40598389003a005403781510ff5053605880b305e20e240e581c7029a20fc41c882d0a26054c0f38837029e1fea0a6c35b0162085400e81c5038e072400a806f029a1b74400806518d231540ff82c2829b02c405982f10712072c0e3832b109e28f43ff81e70a26054c0d78065109a12d40928fd0822f02e40cb801d002a045c0b0806f029a20b41ad8848829b02c40e581c703c6053441587fb04c60194635414d816208541ad814d0ffd065e0e581c9004e33dc4324151835e065c199814c829f12d409281af00ca3f420a6c0b1038e07240f1806518d1))))) (q (q (q (ReplayFast.packedGroup 6 0xd7c3dd400184aa007400089e082032ebc50040018002219412a832d02020cbc12980dd09921d7c29f8a7f055e049a089c111022600a20a3c6ef0dda281a080c00105e202f63f78253003a27fc4da88e313f2040437781b10c8e0e643ba87710f3e1f3c3a4848d099e0ed405e87e513d9049e60784bd1c0607f46e7410193fe238c4fc86ef0362049438e400184aa00744f0887910c2007400087e501ba2b6433988e300d6049c5d383cf109228043528b6e81c306740a6815b105d000643c86f910c2094c00e800101ba0384339848f136a238c437806b0202049c5d385fd109221cc500837106b224c456989d6824f218400e85f917621ce45008371014224c2080c01d13e219cc37c82f1002a09a42ef87e10a72165429e8101028e1bb43c88a0080030ed443c86f910c2095400e81c50bf20004070866d09fa0ca4050873913f221dc0938a0089fb17e41da886104aa007447189f90362049c50085210932251a070c01d11c601ac43d40018df207142fc83b510f22184129801d16ba13f43418269000226d447189f910de06c409380e10e722802000c5f90df2218400e80010cee238c4fc86490362049c3588a0090f7334c1ec8cb086a302845d841c5838a2e9c1a8436b86d60da44994879803a21d647184b913e1049e178836b0dda270c1cc831f0eea049c4e5486f871e02d40f189ca90d321a44378dad040e3292437c209041a316a434ce631b32082c6484865803a2382430c0dd1f750ca600e8bb081c30384194876e90ab00744b544ff8b7e171427f468f9b3a39fc1058c9486270c4c4f1831111cd0c4e189831711bd150e4b388c705f6258a1afc35f0ca21a3a1cbc5db0bba150c1cb47f783c207cc355c0b50d5514fe29f81e68fdf00740e9469389e227ea00ec6931e7e00723f6c0dd0c7901c603884e48f2f211c49b836f12751b3600a86cd03051bde1b089368daf09bc1a446bf875a0b22349c01d01ba094c32dcfe70c7b3eec3d0822f0eb518861a280f905050d561aa836d126916be2e185bd0bf60b4c3c986b10ba9157e2ad863c89270e3c0cf8029034e03e417743298bf60ca41f580e10fca1a2c1ca40e181b2038419483eb0fca0a2c5b38493034e13842ea45418fee069a29cc3b70fc913fe0028792824f1e7c09343fd91aa263417d89808707190c1c18305061a24221c1c38314790f4e32d857487070c5c18988ee84cf0e340d3401d84a6095431083ff01ba037c0e2801d0df21f842fe86db0bba062413381d91ec6010480c83d3004a19e4157834b07563eec42580a107fa0e0c43083cd87ce0f32133c253003a1be42fe818901ba0eac1334417802a1afa1e6c3db1e450eae7dd82330eb50d463f086f6838b1b5c37285fc80eb2194632401d87fe094c3108a7f00ea017c0e281d9003a2d041e6401d80ea003c00e801901ba0ffc129862114fe0b342a0827390de0f9c1ed8e70838b105c06e81c504cf2ddc43283e710d1071620b80dd0c1207141f38d8c838b08c411a8b8680eb037c06b82530c4229fc12a8075038a07647b180410a52157c1e083c30fc209a442a86d701160cb40cb80290eda1a1407c82c680eb03741ff82530c4229fc12a8075065a0cbc1c782670eda13fc1778273002a0acc3668561042a17f437a884b1f75099e12a8075065a105c310819905b604c4094826b077e0f0c2fe8ef50a721b4437a802906a2131c258809d1096385c6d482311d5501d620b80dd07fe094c3108a7f04ce0bb42a080750fde0f6c6cd426781ba094c3108a7f0c761e5c3f08a1d0dea105c12a86930786131c29c8efd07560c0413385af13591a4e20b82530c4229fc5a984950a821a4a1d5c3ab1b391e5e06e82530c4229fc31d841701be035c12a8c03154e0efc2fe8b530dae1bd42a08a1d178a1e2436687970d9f38346cc82311cc9105e129896507fe3fe480a86cf0a66035c0448ab10fe6037c06e862114fe09541e083d300be056c20b832d0a8218ec3cb87ec90e7339400c8aa690e307142af854303bd0ffe36983fe90df324c1ec8c96882f105c27fc2ed09fe0bba435cd870466369a35fc0170d7d21a671b822f1d6121964328c848d531aa426346098c1231541198c5a90cf1a145e4426784ce2342304c235046231fa1e8c1df0f1a14a430443cf879e3b9c1f38cbe879f0f3c1e88cde90cb08bc65348639f3e38ca430c8eb196d2136709822f1cc9212e425884d12860d8c4a7485f8cbe130a42ec59f0c91216e48d890690670e341a0883290b30d0c3fa478981761e240d348578f463a4437b48558cbe04c417682af03cd0ef61de83bf0a522db2184c8c9119e0c2446c48539b9e083462f48518262197c13782ee909f07ac014484d86aa0dbc4a443838706298c1b18a8090970db41bc836114d5212637a86be908f0d9c1b98375129d210e03388a083cb12240f2483f812208aa41ec1bf122520ee4018d6c907312e451a43ad807e0eb23f7c7ef193120de16986768caf1bd432b86488713025c1c44833834e03d43b1482f89ee1a62416c5c90b821ffa3fbc0190fed195e1ca83c30cae0882305c6fb0c1520ae02e81f090531ffc32448278caa0c7c34748258de61b9a411c4a91b81208635581f6903f192435587ff03ed207617086489037121439748198e5e122468346918b261a440c5481789d2196c0c548158992) (q (ReplayFast.packedGroup 6 0xbd413088d911ae15fc77f82a3054a0e140218d6284c3007c17a8207143a0bdc42d8309061e210c3f7830d0f1a077c1278ad9001e14a413083c2861b0bdc00f8207143a0bd426942f7803e081c50e8f3c840f0bd400f82f706ca3cf451e858506120d946698891040e080412783d107090bde17a801f05ee21bc79e42f7803e12da17ac01f05ea287424f8bc485eb3efc00f82f505ee0d9441c42f78c863efc18681cf096e21544328c5e85eb21cc00fc67b0ae2007c4bd857105ee007e00f82f48ae321c45e244a191c21d7c79e449f92f6235418789aa891b1d5c78c849f094215c45bc425987160962182c6f90c763e241c082510fed0bd67df8838803f12342268f89003e0bd412f86f90c5616d217ac6fb070219f43298848803f0bd418583051076097c00f88fa90770e04423448d9f7e123441cc853040e0824669448d891a0c5428589c31076093c130448d891a20e447a448d9f7e0bd418583050c7611347c4887911f6209424648798df60e0412787f6891b12341ba886885ef235417b88790702260243cc307131921ce25b8f3c90e321c41f483df1ce121c664b83dd192521be3af88550c860c3442d886580d2225a421c30f1085216e66b82a3054a317c0218c4a8ebf1d7c32188e7061a236a42ac64300020c240e7830d123e160c6698dcf0402093c1e8c3d11c05212647a84b305fe288a423c30b05ea23fa41dc83b06160bd446e483b918e0bdc4b1482f81822ef207cc0f9069d18ae37386530c55134e2698da9053e374a156c2ad1b3120166ce8e5f05523a0a3f2c0f505011d9622d844b01550c5640287e5062918ae3b284b311e918964cc89948a27099421642598722095e12c825688f73c14289847b0c49144e782862b0a2520a66a18d5708d63582251c4a306f5206677284308d0714ec34144939032052a0b1c163092520665348819105114de2238f50829714dc0a5482998f229a240dcad51176110455944af92b212bc4604819998e3682135c26b0bf91cbe12b8dfd04bd145e3978a9884b3000412c41638042058c0d341bd8a2e06f2397caa1095e24321b8c9dd06e224ba2f1c2951b5911be35b86b10e910b46168843087eb10bc2ab85e3148103d607a83f488071084219840286530ca4397848708dd19de32a8676902f232c17988ce89f30c2c27c480f8ab613dc35885cc82c70bbc0b18744900b26ec46d831112c1099e07c80f504ce09f2401c59908011fbe32182f713051f96185830511bd1ede185830505ea23ea3afc96f16ae231a323c6f30cf116765b0875f0c8d16662cc859c89b33d0448c4383947628cc452431596b2231a184c3830612136418a8bf889b313644c747938dce20823c8c37906da28ba3b8c4af146d166e2cf859b0ce11d7e5b08a4f090a3c023a5c6f30f251b0637986c08e930e3c414471d894a12c2377c38705a1150e0128510803b00742a146ed9026264428d401d803a272417f88de86b3167c1ac822a8dc322b454a844115491aae3a5895c833b1bcc0ce46838a5a1732203c9a9080e266a336c2650865191e77084871db1173e2ad86b709ee173a298c0131f390a5614a82a7051e349214ace41052a34ea08fc5c9023d0d9e149853086ab0d5449541e3908e078a1aac36706a9188624088048c1f16f440745ef891217ba2e5c611142108ee190823a8a7f00542e545398c3218820c5c5c30b7a00540c544fd83c21aaa17ec6f105f913a632f8a9c84c72fa413144cf886229fa25ec2a7055234d2189c3131849128e23b84a286f712f4401837a897b3b4476b84871a85126624c8d2b08d239aa251c47d10751266232847f1a591236182830b12150fe624683f8809f013c2d9446f88de206c767448d90b60c4418b8a9087f326344d5831511a90b365f482cc87eb03e40d343cf8df219e21abc357079d0ed61fe83b486af26141b8835713110f3e4938921124506b613a8348811f06b404743b5935a23544ce898d17fe2492047c6ed011d0ec65298d391b520a5471f436b9d5232841ea8e9c86d312e4539435f918212e44aa435986860b221a8c09104590ca668388191f4e1cba07bc0f7039909a632984a28443170c37a8221035613a212ac8170c9100164e280051375094e59487b683c70dac4fa89e4820304044f0419d85a620dc3588648829f183c16440e182ba03820a3c9ff11c6272c50083f9136904860978388817b1b7411540559396078c4da401d86220be446e400180022152002c3711251000600e825513c20004430825504a600740028055024202f447189ff136a251c49886ef07ea0da44e589c30cbe30ea05ec005003a095418980bc8243015400e810110c10156002801d04aa0c4c0008253029e048424c88e313fe26d437783f500d616144e58c9702622ec402a87388243053c0028865003a09541898001028e238c0d883990eea1c6c1a881b1036a2184129801d01861f9453f8b530292048409186dd17e627320a7c01d029e1f941a8414f8002007412a8005062621942638e7f04a629fc06e8c74800b0004430801d002a053c0028100829f1be40ce82690cf218bc31a8fbf042a053c2d785fc84d31b842d783fe800b000400e832906a21be4748801504d2177c29c87e10b2a0ec43f58871029e0012194c01d06a21be4000801504d21f842ca84c10eed071679f863a833b) (ReplayFast.packedGroup 6 0x6d43664451811611420a9c29902a500261478008882f1bcc20b44f58a062a121b8c4fd12a90d6e2a688b0811f27dc49789ef13ba0d6c27a808e86b71e641b8427f86e60d541ad894284fb055478340f984fe03e413e446b88d6164c2cf846c8a1f165c2f68f82893b12740d344df86361922168c2d105d912f60cb84c282970d8c0a5820b0a790d162f580cd06890ab61aa8a250dee26ea151c4df1469046e01f886d02350a7e15682a3053e1e1c676429f853e0a7467e42ad855a12f46d282ab19d50a8e150829b054634f2216c50f1efd09ee07a827a843710c453f842c842f085c29a821a8bbb28ec22488a4871b0e3413d45378a6e0f641ed8ce08bb70e3c2ec8fdd1e5910e6237832c885f00c401a8c3c885b10bc21680cb1069080e21c86e082fb05f410145af85b60b741a2c345029a069a0ffc1ff0b5d16de1558cf88b5f0aa467081fd1c1507fe154820b03fe31ea29bccb907ce3b82220c8951222110448c44398a6e22bc21c88b68ae3206c31188b8818f10cc06383ea89c703d427143e58da619321ebc3b707a505f61f283d707c632d20bbc38f04920b7c0be8177034d07d678c81f50e910d160d383450fc914e60cf82ee88d714e423585708b3f082c28745939efe14e4105851288db268423640eb9c92389476480eb1d8115c67078dbe88db3b2c2368ee08a7337647048db88a273c0476c84711de1143e5ba8caf08da32e226fc4df1461142633f861b06960d2430b8b808a072a3453e44e582ba139227ec95f09e2256a0f9cb1303e513be346871889bf13bc51c41f383e620ac29c84fc81f703ec26f44ff98ce37741028d8088d7120c2358dca8527319c1498c5689f7257444c844112a5099e133827e889b3fa478c82ec88770bb478c843487e710ec80d414f8c36053c22f41698bfe1d8c0de40b58ee223d200dc1f309fa1a340f080b503e607c441584fd0032006c0b44363999e3e946ad84711a8d0d0e5b78ba31d7a0f54770431b8b3e0d0c31384e2834b06941f98a3c85d313ec492426b86c6264a080c10104d62a4c1bc894c84d70dbc1b6895e8323406c34b861a82ab004c5a5412d8e1e3f32094c191003a1be418d82e90cc6195409486790e8a18442268155003a0c6c37c8663025a2d4c1358a4c863709cc0c8801d0636005417a838b0b5e1be427f876486370644139801d05ea1be450a80010dfe0bd41c586f90635113629080150bb6177440643978df200543178635042a17f20c8c44d003a0ba437c86550cc6064c1378015072e06841d083950321113612c844c89f30e5c2fe44eb876e1302269cf2d0a26032c1e144cf97123a343538e86889b11342678273038a0ff2233c3870a11113600e86f9099e113433c864f0ca214fc3b2444d899e156c226801d000200541cb855b003e19bc2c987eb08ce13041db873e899f007400a8397164d11367b1863a80eb182403a43f7825e032c52d4395a02a217451443698992007a1b1c445113d0c6e5d38a4d0fc2200200ec4c90039062e3c586b1072a062a189c92506f226b2186c36306d21b3a182c41519350bd617a830d16bd09862c18a02841b25b44b885a912d1075618d866503a908062698804808707ac12b401f808625ac100801f0a0608347b183f68403010c106820106262f12100c04312d6083400e804304022f14130858319a607e4127830484c3239418b8a02841b010c43a401d8086083427586f9089a3e2437384cf04c20072267c001099d13ae10680010086098418984cf83f23252130c20d008609444b5830504010836021820d04c216d2106c04311c1080654b8201041a31ca176c5eb05d9010e021820390f60f9c1ed8ed28403080c1008cd2841b08341008e0287ef20e4347430594fe2b62152c2a510c608d41188e16854b0a946e842ed819a093215bcb5303423dbc32e82ec8323093412b4043808612da09fc24308aa095c1758ff88087010c00a801f0df221c433d86370c720c140ed81dd056e004c2da8f890ca619541698bd70dda37ac1d085b704a20644809813f122611ec287850d07ee13aa182c0430df2005400f867b0c6218e410a85b50ca6195428d83050c76095c78c85fd0b6a194431880010a7e3fa453a41419bd6095a09fcf3f028204fc2b88c3f0466310a22ac24308a912d600789d88957116c12b43d184ae097c060824c86d308cc11a8d8281df0964076cbc90fa603bc076876d1f990d8e4268da2841300fc03c825904110d7e07a8282857302240564043808612da104c0df01ae219a021c01f0cf618dc021891d122612ac48a86530cfa1bec483836f1b85010e27c80430b56133a021c4f91f1219ec1e8801f008615c40ee863b057221a41b7836306f20d7c6f586af0696299a021cf3f0a0619ec31b879b0b9a0da425a8209096a19ec31b85030f36010a1b4c2b910d23cd41b183688413050409f8209189915c63e58d3289f3007c33d863714b1133e25c8aba894312ac489449f899e3b1a0c2c5ab0dd606121e8c8d5097226721c2c25114fd0d9606b8666861f1a0c0aa430d89f2205a17cc08905ef091c67242f58f6e0bd447782f911d90bd618882ff143d0a966c482331b510986329850a840f099405940439a1608bc434401f8086007c2504043840e25ec00f8207143a0bd417b885b0086000442188d48087007c17b8207143a))) (q (ReplayFast.packedGroup 6 0x3e5422e8bc30a8d049637980dd0a062932010c229014e03b42cb87a30de63a442eb80b91fce090c41f8ee50f8200845dd82d1141903b60538fe7048e0e443fa868d1bd902e67f3824f04aa02e412189470f8200447c7870881733f9c053868d01ba090c1278247072208a40e48f3f017203b43b68341038a0cb419782ef105a1afa076c0dd1fce090c12784c7038a04c419640b98fea0712053c0dd173a09547f3824f0d061f541218247072212a411482130b4603b4053898b1352068c09289a5131a1bc44d6892511aa0cfc05c898712f621441da41a3800a0ab41ab412590ee26343788f17135a249446a87750c0e0cfc7bb81250f3e269c4c386cb0345029e12a80a704aa3f9c6f680ed0d061f54121824f048e0e44114863b09ae09bc00240ed9fce0e4412a80ec855b0b2c137c2c9055a09bc2c742d5891e0f1212acfe704aa402c16a83650d6a091c288882510bd0b5616a8365818209540da8229039237b4044809d0d1a1b740cb86c1098d0b5612a8507075215742eb824f0182402c1148ded013a1e743e48f95135e0ab41b280250b1d095605085d0845303742ad859703921e6c114825505aa091c127843885ab09542ad879b0452190416a425588ae156c3cd82290d6e1ac4805859703920954262801e88af156c3cd86b708ae091c12b42298c6e07242ad86f30b2e1ac400b82d50452008475b849f0c0b2cd412b45e7971a27f22a0c761156512f669b83d91a750f3e2f380b300ed0b9e6a583d91ae10ad62ef8238848300147dd42219c963b8414c8d4683bb0054110405b8c0a0bb402d8630807715040ec82bb04b205d40bd803b0072007a01dc1d9057600ec0ee863304b5077601d8256822314a47b5403b83b204440bd8175002a09640ee803b02ea076415d803f03ba00540bd8259022200a402e81290cf200540ec825902ea05ec01f81dd048212f40d341dd811200540ec817b04b205d412081a7056a0aec0ee86a7049a3d8c2948b791a060b9c1e7825f1bd6130a1e7c3cf09851a9e044801503b2090408882bb007e092c2e746979f6a3e5c0d945cf8d26285431986d50b9d1a4e12f82570bc20932267c4cf1cce39843518e648d1f1a4c500448b82de12141d9c035021e3e041d9435186a2122a150c35105420a2468c84651a3d1a1e7668ee308ea352224ec49d0c910fee2aa862c84cf176413343998da60b741c6420f80d606c43788583041e0e621b2c2cb058a00fc0c08ea2818f031c1fd427d850a06f41b2827c8cfb1954323449f8642095a1f4c48f093d0f7e72783d91cad036606c873287bb0f7c6708cb907ba335a1efc3e907be0f8477f43e99dc20fa476b4611900600840e641af8c9219bc7e081ae8bef1b4c2fb428f851e10222c3c68d0d8510d631884348823354c3088d45082234fa206cd1d081e3462147cb39051e161c1178235081a38b22e7c73504b5048600a81208b5f1b7c37289970b9e3e5a234c22f137107ee6cf8d7b03f50e2e1c5803f0d0d099e2d7826686a311a423f835088d336d42348cee87db396c72e8e6107da396226ac1b70716037401c40f789aa03da33ccdeb04bd199e30180e50e190e6618883988ccb19e42fe864f0ca214fa0a4c12509660522331c8bd119a0d84463465d807e06e41c587128c9b21d4093421f8b1a087a253c653094d190e7878e6f1cf6119473e4115807e028408a46398aee18a2053c0a71339189603b801e85330a6458e43d7848604fc7a2405f892a017a1e9c48f07a508861eb82208b1f0cb442c8282811f023c0fc842c89df08144d1420d8c4a083224cc4c9024d0a4e1498ee31d8a35247268e29074e163c19981528923028407644678de62f8427787b8888728c42218a3a84a73eec31e825285530aa46e282ab19e10aa615482a71aa90d760448ab086ab0d544f440af8ad602ba1aac44313f9017e02f813286070c0c54d42ad804209d43e0409185b602440d3427f86aa09fc1ae82ac88c3124440443c588c20f12200cfe308cd0cf624c833c81d739bc74b8e49050e03aa0a6caaf1325024e0498401029911ce6828dff08e637e22ffcac1133d178e40c844c831f063c68144e1800a06f427045479cba399c2388e5889c333dc15642198cfe0864286440189c21002229c24b10390246048834108a61f92287c37d05270a4c770854f1dbd0a4e2a385491dc50a3e11782351c51078e149828f0552323a002c1e300090e3e1c78c8b07b232221c7c3e707b6392a16ac50f0f3500162ff800484c30e3c5a28260852b0a5416a85e286bb273c1ae892c8c63181412682ed1b6518ae36c86d1101d09fe13f82ac83f707ec6cf45b79df23bec3528ea689ff07fc2db84fe871f2d144b741fb9baa07ec7024163871e058a313cf5d05ba0e1a02ac05512d508c61188e148c472be40a8823309ad1066671841919b9184620c840f1a9d1826055817f0ef117fe3c88796871b0e343b145ed883a10c22f5c25904a9124e4de849312c115060aa8bc88a2714f4356836285d30e8c1d28eb4814f0ba44d64017802e0b4c053435188ca33ca116c0710d3102361168351011a1502236c46d0a25167e4c88a5081ff093407f873489e328d451f84f1147100261178008894712a4251447b895211ea1b3c23306cd0f5e2f383d68397072c3b9459383921fe22a6c1c70f59140e808885689fb) (q (ReplayFast.packedGroup 6 0x20638582bd0a6e0b541788285057a0abc0018f3f0e1608ac28784050102038e1ed8c8a81033ce43c087ab0f0a1c5c3be874d0912039430187310532038c80381e507f63ac465286e9035204f43518b3f0102043216ac3d90455038e24480e285270394193422b8e160af429b870b055e0e3c00182c102de3cfc15e82af057608ac16a8edb1dbe37ec20d840b1d76158c1eb829285ab0b04115800302de3cfc15e850f080a1a9416a8ed91bf2106c761813707ae389a16ac2c1000605bc0e1860304560f9c109cf3f057a143c202870b196632dc65a8c71083617cc352840b195a32ac109858b0ac60b52115c6030386000c0b78f3f057a143c202870b045632cc65b8cb5083617cc3528565195a0e9c2c582d58e3e1ec42d8422b9e7e08ac1f38ede8457000c0b78f3f057a143c20282af05761a941f38ed908363b0c1d3858b026e389c0448f630fe614a4295852d086208ac19883870442054c3e8874d0ad23b4c3df8eb911d20b5476542c18e163eea15fc2990662003210ec1c30bde199c3018007005a18b465b8cad196a1eac1b3858b1902149c2b283d718e107a678c82570d2611346ae41d18a9e155474d416d86f6188425184851df504761b382431d89038e2aa80e50c060472068ce471dae3afc1218e2280fb0344240807d1da9034671582331dc501f61198e228007000c15d870b1e7e202a02bc7c90eda1822006c7fd1ec5000e0688041057a0aec173800d0d4a000c2a782af050a087403e82c1081a070c3018057011220447b180ad000214ac0b58a2906623f8c1bf8971108a28143b585a50af1015e30186a50a9e0a1420a8d3f1a1a1ebc199829700ae1ec43df863903a101f610e81e901a20af415d82e7001a1a94001854f055e0a1415f835700fa05b4071407d9a12343c03e8d0c857f01041578f630f9227ac2958f951451087602082bd05760b9c00680030b460a1420282bf084a038c0b6821d1a8e344c03c80dd1435087614282bd05760b9c001800d080a034407186030386168c15f8be10e721a942a7834b1a7e0e9c2c5821d0be63d343da896d0f5615f4314434b850a0af415d82e70006003420280d101c60d2c03ec3a30c06070c352854f0b1601f47a687b50f5615ec31440e385760abc0718d2482db1a942a7858d02da1ec414bce1f0e9a0a5a1abcd251aa2344c09bc333026d0afe20280d1057a0aec173800d0d4a000c15782bf06ae351c1ed836486af000c15e82bb05ce003435282af050a0d5c30180e286af153c2dc87b50f5621144208f4d0c5215f44b8434b9aa234fc1f0870b188d0afe2d185890b1616346a88d0f0be602244b28a29140a00046fe8f0d18110a5e301829683d307a406885a3084107a615e80d10576003400185a30d8a0b9c352841113d503460f480d10116010415d8f63015202b42958e3907e1034606887f10eb909b6020872281a30abc0f480310116075c1a580d100820af415d82e7001a1a94001826d06663d8c05689db0a5614147b2426d85ce3434688841508e2279a068c2bb057a0abc0f480031a32022c173826d01a2120c23e8d231a42036c1e38d1a84db346420a89e683d30af415d82e7001a1a9400185a3055e106c36281e91a46346424189f683d30af420d82bb03d216740f482bd05760b9c30185a308361b14202800d0d4a000c157828507b235142f9851f0f62387c3a6826d1a1a163414b426d8b4228a41c3868e83d3168c15e841b0d8a0aec173800d0d4a000c4fb40e387b23462027c54f009e18b2018c5a10dde28a2006c2bb0979000e15d80031a760aec1c8800386ae0af415d82e7055e0a141eb80031a0234643f98f630c0608dc6a3852b0a5a28a419883870e1631140f4873b0ea209b43e680e308be3502001c2bd05760b9c15780030c060032001c2bb055e000c006cd250e160f84620400387320f8415e82bb05ce0a141cc803107920d5c1eb86a50a9e0abc1788f631a0a35a4295852d14520cc41c380030ad23534006862d0f7e1f1c3a687830f9a2e0c6ad875d1aa100361b1852f057d000e514833101120b9c2a7800306c61d74006858b1aa10e661ec836585761c2c626400383860e8c2a7862d0f7e1f1c38f84d10f06169c00187a6801b0e8c006875486af0aec1ab836504660e4669b870b07c2310a1b2c2bb06ca1c2c61f43898bc6096a1b2c2bb1a1a0f841abcd3b0466344a1a0cc9b0466320219fc33f0002179a19fc2ad04de0cfc1a080dd15f2135c11a87a086830374000833f055a09bc12787f31e561c0c526817d07560ef4247851303b23d8c19183cd0bfe337a19fc24f14fe0c6e3858a4c85d30104056423190d608d411842ad9336000421e89a884df3cfc06e8021000218f42f3426589620ec212ac09702ea067c3b6424385560394301861e82ff05fc230879c81ab0354322423f819a10d2092c6d1024908a612c823e835b1b7c1cc405980b2136a0afc15f0359084e1d382e8804300040104169850a05a20cdc19b080507d613284d2839312a438e41c58cb2176a0d1c1c703e9062e0da8388825b096409641678dea062a092c6db063503b623d88288173066c1fa40b38ab611ba010c0dd0041029e0598cd8804305f426480a70452165c0e480ed004217243a5402181da029c37980b91fce090c127825504523a4433e8021024a0b440b383fd133a) (ReplayFast.packedGroup 6 0x9640e6413984b2144209bc259075d04d612c871282470964387411d84b21c0208bc2590471044e12c85d8821f09640d9410d84b21a12085c2590c91040e12c81a681db06f424940e781ce12e42598ab681cf128448a40e584b2207a071c4cd0345036e23683291c020f9c21640d384b205d4089817b01750346076833d02763332067c3711fde13cc55c4057890a015a05fc3a10ce61b1205bc89f089226a2056c259167a033c389408399b2000453a408186e601f608184bc80f70b2400182c680af120c173404f8c0a096a025c0031ead012600181d8806306dc192402d8ab61ddc10a866e805700ac11a822f1a2900ae67d823319cd008e24f81f0801b1be46fe400b84623eb2003c7dd000700ac08686030582000c011802d000e0a14024854f0d4a020401883e100160034333862d02d61efc05f874d0f2a389414c83610be6013c2c487af1eca022c57784cb01ce3882005c6a50a9e180c11983330b1a0a6414b874f0f621efc3a085b30c52087c2bb800b02a500360068003021a11d4142802300560b04024803107c23884284802d01023894025810502d6063402080070f9202ac3318f63040a14a46f08b4f0ed9012e0068003021a11d40258285004600ac160804900620f840c6802d01020104003807b1c42389402b87c9015602b40428f630a5a1db406f846080af0034001810d08ea008c01883e11c420634020800700fa068402b407d8096008c01883e1031a01040bf852d03b501ee352823301c50036001810d08ea012c011804900620f840c68007055e0aec05f8811001a3d8c00081b502b63f8c13b86c70a5208347eb80c1040a1e740bf8b4f1bed012e14280030046043401582c100921a9401883e1052600b404080071e7e0abc15e8ed1009601ec0b5807d0802003203ece2300fa038a03dc0bf04da01f4068404b8d4a153c1b38667026a388a018c031050a000c0158023005a0b04086804901021a942a7804b00f61f4476940818d4a153c243816f0ccd01ee160810d0092010401580070006063476c804b05321d343df88e91d963d8c02b852d03260684230404b858200ac1988333001a389a024c02307b63cfc15e850f0056043430180230386001c00182bb050a3b7c1498ed501b60a643a98751016e1fec343807b0092022c0408aef1d7616242b183a50a4d01260018023005a00ac07281c31e7e3b141d387050092012c6fd83e91d7501ee15d82bd1e7e1a1c08680030ff600ac142802305263b54003807b05d205e404183d51d75020e0038f3f055e02042478ec5022e020c1a680d2816f000c086802b01b60a643a68f3f057a143c1608023000e0a1405b40db858200ac79f83310666034e0068e28816f0104301802d01ca1c443df810f0c5a05ac0b78379017e3b6c7148723023900c61ed8023800600ac07280070e163cfc15782bd050a04dc0118ca903a2326c24480b7006202fc64f816b081e0eca05bc70b0046326c09b82bd1952000c01a82850056180c1e4848907463cfc0e88af515ee03940e182f118fe163405b8f3903ca0ecc3be878103521d3438f87ab0e620a64316812306760ce434f81730c961c9439087590e56159c16b40b7826e008c3858304804704dc001802b0e160af405b80231972105438582bd0576000c003802b026e02dc011828519723cfc0728c87055e034c19982330aa20ecc29e850913a1034e011828502d6321c19980e5021632e4119804101a5008e14286030d4a008c2448b0907f5008e3528c8106820d9c1998243090e008c6568cb302d609b205bc137000e000c01580e50e163cfc15e8285016e042c35281350bde036a085ccb919ba10642a8848a816f02dc38582bd161e001c7b18811017e14a4295882f0f3a0f745b38342816f04dc003802b0e16000c15e82bb050a180c2a786a5016e1efc3168481091214f4658818d021600347b1881104ee14ac417817e816f00ac05b8002826f3cfc3858cb707b2337a09ac16b017d042e05f8c810682090c1368cac81c70ccc01140db8d4a153c01580070e163cfc00182af050a32cc2438367190200c410e40d38f921c8c1a48cc9081e274205fc041057102de3a682be8103022c06d407f97c2378a023c70b02f900ae157870b071d008e1f78298800f1c2c15e8023000e32e41f38023000e0af4770400780560f9c3858023005615240238c9b0d4a17cc14282af00063cfc040800700fe1ec42768c890c06070c20d8213195a15941d3893c80ff10142d8858b083632b2003cc890c0603943528405084232cc04584870f7a199c1b387bf0f86001c3ad87b30a461342023c0231e7e1c2c65b83e70057008c79f8edf00461c2c65a854f0056008c040840500060abc15e82bb050a00b407184871db23a645f68e4b0d4a070c072860308363b0c1d3858b026e389c09e86290f7e1f1c3e1874d0e3e1c543d982210e62192c08585b106620cdc19a8135027217c42fa8ff90fce08dc06980b7008e01fc05f413d81c6008c00184811da6198426440e3800600b42a7802301020abc1428e4b0cce1a9474c4023810210143858003055e043479c87850e2e1dec07182af0006043404084051e721e1438b877b1e7e1c2c01183e11919008e1608003021a101479c877f0f661e043d584891e7e0af41be82850d4a18b429285f30045043615e870b0a6d)))) (q (q (ReplayFast.packedGroup 6 0x114317863500de096c0508bdc811b005410a406f846e02c411e40458c5e18d431b86f3002a01143468f8b00de06bc11e818880df1bcc02285870a0e3e2c34680891e920bdc0d9801e808b0114037817b007e16b431b802d04be035c09a406f81c2250402285ad011a01bc0228001002a18bc31a86f3009e007c11e86690216043c35981ef09f9038603780450b5a00543178635011a0004027823d07a10236016825e80df011400a862f0c6a18dc3798ff91452022411e85330d1206bc14c801f0a0e3d22022c6730cd61bcc00a862f0c6a18dc02281df005a023411e810b021e0e5435981ef054a03b40db824f01c2026c051806f02ae00a40c1810d0492049c4b540ed864a07b41e840e18de63d9c2288161049e10ec101408d805a18dc31a81df008a19cc7fc825704b60a940b080d71ffe19741d889c2808b005431a8637008a038436d86b303560234076870b064a07b428d866b0c6a18dc37981df0a160e5431140ed8de606dc0b0824f03be142c00a81ab0d12146c7b38a2903de03b4051815700de060c09b82490c4503b628b8451051d023607086890d661bcc7b380450cd618d431b8257036e058404681df0a1600b412d809701420884147851681c3011400a862f0c6a18dc0d9823d042a095c37981610fee146c0ef825b044e142c06e8622808b19cc33586f31ece005431786350c6e129407683251e3203f436d82c3047a08542b5804501c2077c12d82ad01ba188c5d840fd8ce618bc3798f670cd6129431b8635002a03b4192810f076e0cfc07e802d04b503f61288ac881db129409884e90eae08f430d810b099a0bba070c21d082d036e451844913f9035602e81f680af128c1bd816d00ae3582047c4a90cf612da038ca99088a22c2023c7a303e100b61cb8023802a008c02380710c5e16f4358802c80e3011c011855b002a01c42da87770c9e194432985950b7e07d40414071800201dc011855b0df219a40a985d300e2011c29f820f025101c601186690c1a05ca023c0230ce6011a018c36f1155008e37c8001002a17e479f80310046107c20e85bf0cca1714169817300ee01c4047853f0d22185c6f680d50646038459e80db0c7a3eec0fc81e31379038631e80ec81ab000403b82570d2610c46ae8a4c811f01c40008015004616fc2e282d302e617e437c8665106e107401885350aea023c12b843101aa1bfc1df849503ce06ec096807b064903562ba8f3f0146026c29c832501a60d6407f83d300b5023e00085f90df2008c33285bf002a171403b82d302e6171c20e841f00623cfc1cd832304a23f9c04780a301c218540c18699051a1392047c27d01a901c6000802300ee10742058a4c8047000400a85bb00e2023c011824901fa14a429a85730cda29d207ec071000216ec047802304a2251435080ab00623cfc0fb860f063e1854129408f80e2000443680310bf2023c191825700f600fc5928734811f023c03886a1000200c42fc86f901fa095c08985bb064a079c28a41138db2000443680ab0a521dbc0d385211bda1cd4126803f0f4903f6350800100623cfc128811b1fce06f406ac63d1385023e03886a10bf206a40be4071800216ec2fc86f9011d00c62fc86f9000200c42dd8071011f1e8c0f886a1025101c6000803110da16ec2fc86f902261a840388217071a0a040d683210c4e148412b82d10ede0f0452640718bf21be4089800106460c7c12b828300e21484328860e80e30c7c191876f00e2194c28a4071846607a452640318bf21be40898f3f0b46000400a841f083a171c2df86650b8a14fc169817300ee1a040188323063e095c11981ef00e2028c04d802904ea03f4116407185620c7c19182f10226055428c814f0c7a023a018c0010bf21be433280770b8e00c40aa838d06420902018c0150b7e171416981730df220dc2fc8665022614fc2e3841d083e028c04d80e100620b642ba84c1091e0eec038802904f23df2018c0d50062060a144c2670379062e061818a84b318cc12b421186520522107c573149907865d386bc83630cf41a882a105121d1c6904149933a000455d8259036205241888912836306c44894149922609647b887750f9e1cf438d89f100d6160c107843d029208440f08a1915522adc0e782ed018228d401082bb157e037415f42bb85da18742188ee50b42214434682bb082e2af215fc5830b56337a15ec2bd11fa0bcc47842bd860e0bec51042bb92260bf452b4259950a093c50c417f833205fa12ac25904a900b612c802c857309641af42b584b21272157c25905690a6612c869683bb09640ee41af84b206ba07bc25901ed036612c80d884fb096413e429784b21242149c2590c21048612c812084f70964233409184b20242133c25904cd09de12c886684db0964229424384b209ea11cc259068908ce12c84de811b0964046416984b205a2118c25909c5059e12c8166845709643ce412584b20492110c259100503d612c80f4831709640c5421f84b218aa10ec2590b35084e12c8598840b09642a141f184b21e4a0cec2590339079612c878883a3096432b41cd84b220020e1c259104106ce12c8670835309643fa405d84b201720d3c2590fb5068e12c854c831b09643b6411f84b2047a05dc259017505fe12c87268073096401c417384b217520b7c2590cdd054e12c84f6827b) (q (ReplayFast.packedGroup 6 0x7ac07d8823128e13241b540fb85b200540108001069231bc3a1809f0ba103e6000802100c600941e8870b01f203ec36087df0ba103ee000802501f2008403183d100ae0c7c053804b0002095c11b814901f601cc5b4802101de047a07dc1f7096a01ec0c8832881f3087c0d9405780020084031802507a20c94170805701720c3a02bc06304ae08dc07c805701f2018c0258001004200941e8832505b2029c2708257046e1c2c10886c9079503e6053811881db09fc3468004814f02840da806304ae03040008021004a0f445b48b4f020605640ae83eb014d00960318015000203b405085d10b5e009407f832481db012c031825704961c2c07684d7121e000454186ab06da179a076c04b0e16008431e896a80af015c0a440b384ae3fa401082ed00c208dc058805b031610c42ca890f089a02cc0768cf7026e063407d821081db10c420e85d0815b09ac000814c80fb0ddc03e40178de6096c00b859702a61654329823f02d5005e00a825f04b6005c076867a802f1ac400b406980121bcc05685ad064201a403fc02300fd02b612f813f01f2008c05640f98106177c00a8de30b8616f407c406995922994283872d0711019e033806b00d2224a033c89d00ce234a089c11d022505b6218825682cb0bdc2fe4141811e055a09fc5c70012109209aca7b0dae0012095c0af098501361f2804d0bed02ce2ad80b30b99048e18189f3060627dc2d489e6823f095c11b8001004a0f4408f8a6102da0842090c1b702ba023c0c140f38d661432056c00903c1026e180832d1e79023e0bd808f02ea00e40be408f8982023c090812b12ea026c26486751bd6097c0118dfc8137023c095809b12e9023e0ba817b007e040c04780f3051a031404dc1410991023e01f817b0246005404784a70991023e2648135007e05d40c6817b0176069c0918103013602b4128808e815b0054069817b007e02b412d842b019104d601f8175136e05ec091801501a6040c04d81e7064903260118b268137092453f40799b1e13c40fd81a512e63a241ef82cf1c0d010e79f80010082010c054808501162c940ec800300f218cc04d86d50d2605943f4409b8002076403c80030c661cba021c1d90006029404d8042814b005437c802309f1026e03c85c70a0e20c43624043814a3d8c2968529000200ec0ec883100f63cfc03c809b000618cc02083ff174e0324094813f15a6010c4ea82828087010c13140c9800601040bf80c8822305740cd40c99e7e20c4020803b1eaa0324021822b0602058440384cf157d029603c81d90006096203cc1d90006000437f807904a23d8c0888037025101e60208001014a021437f87d700f2076400181351ec6095c34985290bc207dc0dd82e2802f1bcc00b411f8d6e047a0bfc19302fd03de36880f68243064c09040938426024a01bc0dd0fc500be01b802e83572b4c0ad8619069105a633b81688353082c2774189906608c207bc6db01ed04860d0812082c7020c2ab8a64802f18d400b41519ac23bec6e68b7b1da1032e0658427079e0f0a08ac0150cd9043601184c881c320d42fe40af8caa0b32022c04514c9018e02480630e160cfc061824f035e23844b580af03560382057c1af00c625ac470870b067e030c12781b9015e0c74070c1ad093102be470800104c21c2c06180150656270c14a82d905b60b7409384d7098e0d5427f83f7013e058a031c70b067e030c12781af064206b4031864d12d5018e19f80c3049e0c840d683230352108c1ce81af037200043398063021a04541aa406393861c2c00a8001031206f41aa86db048603d42028099013e0cc41a780290332018c057896b01c2054438382a8835f1fb4127833f01860d720d6ca7f0ada10ca0d5c31d002a06e401f8255071506a6127835d067d069e00a8fa3011205d40bd81cb00520894122810c834713ec082844082d709bc564411f823a047a089c6730abd02e6358816a811f0bb4564404d8d721aec40a86bb0cf601342ca85c10a7614ac00a8207010501360478b350d76044c29485c90aba01341028308809b0004180865f0962080422182c50cbe0b9400f804d051602e40414113811e2cd400a81a3166a023c35d811283471ffc1804113840a044a047c6bb0346023c79e41a38d721aec40a4035806e10ba019c03500662d3201cc0dd0071044e089830883130a14144829e82db0fcc03d416b8d6e042a0b0cd2b07b234c20abc1b71fad053e2b98061034504de20e8429075a063209ac0010076076441882c68237167c1fe41138cfa0bd207fc179013a025c0cf818c8087003c00c8043059903f626e829281f30b4c09c40ed89921bec40a40eb81d63e64657847f199503ae6228c4b08ca3122070c04909ad00be0178f7481b318d4317823d1049013606c801e808b156453a40098c6a01143588015001216f416981728013011400a86b10d7618bc31a86370de61a6c0b580e10366042c0d786e70b5a09a432882d30b02164c22c85891f1603e45b989d3009a3efc004404d809a03f4076869d01d503f628b80ed0d3a10241a9864308ca39447178dc9050e0ccc23440eb9d2e03ac6dc822f1c49013615184f51e260fb41798a5708ee118c749400980120a8c7898ea51d2a3a840268e3e80133a9c7688dcd1dee3bac72a8e310a960022076c81308f60d4c15e83ec81c3) (ReplayFast.packedGroup 6 0x18bc221829d05360a1c08d41138d661bcc31b8009023218d4085865302de1b9c086862f13a6044c08e80b51472012c2278a36823b0a7414d828706e612bc08d41138c6e002408c86f30d66042c329816f0dce18bc31a8113053a0a6c143850b0237348428e8cf48227274c31b8009021a04644e088bf0a16113c4df409b8c6e026a038c6f300e10436021810c8203004c3dd40fd80d617f2039c06b00e502fe37980be802701ac009805e802f01ac007801681d7003c080407180e2018201ac04301f900c61a8803101d500ce13681c2805f00d401780328063082c0fe847280030004018410f8002068a022c00100890096000802480270004009410d8002050a00bc001002d01a6000806881cb000439740678002019a00ac01501c9036e00080da8077000401d41078002173a082c01505310406000862481ff00042ee40fd8002299207dc0010ae102de00080b681f300040aa40f5800204b2076c0010b75038e000873e81c3000437f40df80020e0a06ec0010a610366000835a81af00542f540d380023022061c001182502ee0008406816300043b340af80021f5a056c0011e4902ae00081f88153000443640a180022b2204fc015021d027600a819e813300540cb4097800202a2031c00101550186000825e80bf000412d404f8002229a014c01500510136000889c803300044584005912a00060028001009e130400c86e30106062c1dc831a80330284002c04f09920134007805f04ae005400c832510c201840024019809a003c04b87d9063e017c00c8049020203740314097809a0c7c02f8049003203744a3806389ae3c6418d4019815a0134031801880bf018c026401991aa24945e1829700322672027c0dd02f90136026899d009a235402f81b912d6035c027892504ee041459a83130979017e02f8099013e013c02680d701be025c492899d11aa041413b8160812f095c11b80b107fa0fe412e884f015d017e02680ac80b33c3450a404f809a0284056404d81ba007c026804f00b22d4c04e80970255016602680590186017a02cc04d036a027404b814f00b1017e0508082809f013c0268059836a0004050808302c61b541d0890e809f01340da80dd003e3c6431d805903b220c406b8f6300f614b407a82b900be1b72026c0d3009a013c47182ff1395013e05d804d01a60374027824f062a209c0808fba809f12ac05d404d81ba3eec02681c701a6000405d845b02361954070800501da191c06c804e81c3209c42581450332064c03c81348177013406983f90372093c1d08a7f0daa155c05d40d381ba09ca026c0d301ba18ec026845b02022182069c0dd06d100860738020818f01ac5d34043818e1bd4035800100861bfc03b8dfd1bc61d9c17c893f0e7e038431140cb806e007a063c0c70a0e032c2ef8082819701ac6f140c780d615ba060c2a70522315a05dc0010bce1aac05d837906da150459a8a82817703741e540b3819e14344c5404d809a029e31b8fbe809b0134323409b80120462049c2d908a901e602e831880ef01ac3f04071800201ac397400d801a01ae086806a80631794018876680d70004007862480c303b406c87b880b73bdc2bf858313550166030805904ae030402d405980c2035c02c4061802a023c0c0817b02ea00fc01d80610176021406981cb051a01ac12f825b0b5a112c50a82490c7e1b4415b84e700f101ae7c6863304ae0924094406180b2095c02dc17b02ea02ec0818229092a016a02cc1b7011e05d42258103092a130a02bc2d907360e740f940558dfa0592028c247046500960128406809732ec0828107127100ae01584bc808b022c6044033806633ba012c441062e22e2010c4c11e79006e3458f788033041425e4013959217b453240118736040a007c00f083a0044007804b0bf617e4009801b043615640b6802512d600640e283210a7e23841db8020803300944b5801b086200440b6800f0b8e00644e18323028d00660258013003610c410d8019004a25ac26b800f002207e42fc85fb0b8e015463b8c5307c607fc0898126804b006c008800f0b7e1ca4009804b0c79008e04781188043131c093401b8032004439f801b0b0a008c7f2401b8032003c00885c70bca1d9c009804b0036094432d401b8e7e22ac1b78021087e006c44a40219222006e0358ca48027006403b401180322b246c5841d001f006453285fb009600645328083015a003c618876f00e20044009804b003201dc0938023096d004e00c810d14c900462ef8019002a086c5a7805908b210cc0308f19070a29fc2f4826d0126040c07e807708d6052c0bb81ba801f006453280830bbe00542de85c3001e12a40ce84b6801f006453280830bbe1bd42e185bd015a012c00780510022004c0ee84c1024d004e10d80e3018d00462e185bd0dea005434581730e9217ac08b82d30136049c21b839b04a2006a007c01914ca020c2ef86f50b8616f4056804b002a003c008868b02e617ac07282d3097e01dc093401180260044007807114ca1bd404185df015a00541f5813d008a086c3c781d102ce077406586b508d5006602b8001004a006409c8b9c803300040108063004a0f4402b80a70bd2003c00c861280af018c012800100420f4407c832d00ae39dc16f82d90165015e000802100c600941e880f9065a095c38580a700ae))) (q (ReplayFast.packedGroup 6 0x20c4020803b000a00240058179015d002e124810301aa04c430584c48013108404b8063010e1512002c009000a005c010824b0492004c045841b007601047b18045001a14ac0db814f022100160098941000a025403a40058012106c00280950016019a002c005002d002604a80170042092c1248009073a022c03180ed0bd2006c00882208013005c00780951062004c1868a09000a01d4015813b0011003e007808b0082025a007c0130116018c0768561001e005c1ce85e90042084c110824b002a00460eb8120801f022c04b803f008500360228545002d002601a890c800b03bc047844b011e1c2c1b4400380060014077803f036e023c22580590302130c01080f10e6e154c062808901321b72002c0051ec601040ec852905d6002407080c301a602bc0fb834f010a1b6c1268020801300140ec883100f609d402482eb1ec614b429580410006055c6f58a150da200847d781c1045604bc26140058042000c0028157001203347f4822b092a1302004c00502ae020c20d803c800b007403180051e8600dc01284310026106c067805f131600cc2c8400581c6000c00280e1078239dc0128073006e18ec1cd839d039a0034011834703c900167f4802e8007000c0ad8087162a05f2001c003003e1354065800380120014012801100060acc31f40038012008c0018195034203d4024803700c6101400280250cfe004c10c80cf0b22003a008c6c7048a0d22004c0490006002410489b3069100260018005004a00241cd810300220bac16d813104ca0152008c03701f2172c1c3834d069201e407980cf016612dc02d8068801300140048055095a0c7400180e101f200841cd81030266004433f834f0db21b6c1268f190949004600180f901c200140048055063a0e6c0818133073a008403d8063080a00dc01280130126049417c805104460ad424d8433107a06fc0b8850d019e003c00885b7157d004600c8a1d004e328c032823518c1003e470800e80130a140de832b05b60042001c00303b201540048089011e05040db800500720cac011822b01220b7c098809d0762028c0e987c518a200a401a4023848a0082001c009004209140a0800905f2000c20d8f2d005d000e0048021044606dc03c8141045600e4001808f004a004c0548023070e01ec23c8031153201840358af9088e0132011c0a9063a03b409982f9073a000c00981250566158406b4009828206dc009861515a61a5436d80210092002418e815f0072008c025824d00ba03dc016404b854a03340628b31014627a405586008047002418e80210cfe0014011402d8456093424687688047057c56986db0db206ac011824d1e320722011c0cd018a028c0414009800a2b4c36881b70db618541338025004203341248055009218fc071804f0162012c1ba8cc4800b1bec0298321064600140db81410042002430a8ad303561b644d78239005d0026010802303b2015404482f9048a062411583b10802028c04c80e6800b014c191802303b2015419086fb002603e401b805700420e6c17c8033048a00240c48387076201b40028081124a00a614a84d70352073c0608c3c800b00b4002802915f222f2036c93111c601f450040578646015419086fb0692172c0b440538df628540654029800a00a2021c29f05960152002c005123a061448b402580261a347bc8025004200f6218802e806b00b422380048063061c0188056801700ac00584850b21001e01b8007007a076c29587a916ba03747aa8017004203140838053036e02f2000c001008500a646285ab0051009620d8034800300940b08001021d0096000802480d7000455d4069800226a2030c0010245017e00080da80af00041064055800203fa027c00101f5012e00085408087000406c4033800202b2017c001014100b600089188053000446140218002017a00bc00100c1003e00780cf0a1a3bec0a88ea71ac2334477c86a500060aac00b401d816e00063858000803700cc1264001800205f2006c6230161000600080c7055e020a000c001018e003400d86fd04a2015c1c287f704761aa200dc0c704ae178408b4001818e000415780e28003003402480430002177c03b8ef501921bf4196832f098e03a40f3885109ae09c453d80a3005100060068049008601ac05880010112188a000c0b100d6135c31180550001003600f801d0df2003406380fd014a0be40948a7f0fee1304036867f031d005e47b804f00ca25f2004c0090202003c00486f306460392004c009002e01c4305827b00d2006c07f81d904f9006e03f8009811a002402580eb003602340258637001203ac24b83811ffe026c053802d0c5e18d4010866b020a00bc1d880e7094a0edc050402f805a18dc07f402181361c2c053802f0c6e00240758413011a012c24b83811ffe0e4c086866104d200844e980e7107212ec0d880d103a90026046804b0c5e18d4334806f0172027c05f8195001213ac08a40098136002431b810d005a19cc06f84d9021e058418580ba811b00b4030404b811a043431b80090232012c25e408d816a01be317863500de023402f40b58d66043431b80090de6042c0d9816f0ca604640898f3d02c202d408484ae82271acc379810b0ca6043431b8009022602d425783730a15044e08985010c6e002408c86f30d66010c31a816f0dce) (q (ReplayFast.packedGroup 1 0x600b8003141e00044a0863c8003001401d80491062005c010824b0492001c0db839f01c2011c7968000800f001c024801f1ec614a479f8021002e) (ReplayFast.packedGroup 0 0xbe008400b8001005e0bb421880031dc9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23002 : (runProg 6 (evenMask 217) (s23002,get4 s23002 0) p23002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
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
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h48 h70 h76 h84 h86 h88 h94 h98 h104 h106 h112 h116
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23002 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4070 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z978,(R (R (R Z5414 u48 48) u86 86) u112 112),Z978,Z978⟩,⟨Z1922,(R Z6591 u116 116),Z1922,Z1922⟩,⟨(R u49 Z2920 49),Z7387,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4678 u48 48) u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1286,Z5724,Z1286,Z1286⟩,⟨Z2152,(R Z6783 u98 98),Z2152,Z2152⟩,⟨Z3124,Z7680,Z3124,Z3124⟩⟩,⟨⟨Z459,(R Z4988 u76 76),Z459,Z459⟩,⟨Z1403,Z5995,Z1403,Z1403⟩,⟨Z2382,(R Z7058 u98 98),Z2382,Z2382⟩,⟨Z3320,(R Z7850 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u70 Z715 70),(R (R (R Z5243 u48 48) u84 84) u112 112),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1553,Z6318,Z1553,Z1553⟩,⟨Z2665,Z7187,Z2665,Z2665⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4218 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1063,(R Z5514 u106 106),Z1063,Z1063⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z6678 u116 116),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2977,(R Z7447 u98 98),Z2977,Z2977⟩⟩,⟨⟨(R u70 Z288 70),(R Z4782 u84 84),(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1302,(R (R Z5803 u48 48) u112 112),Z1302,Z1302⟩,⟨Z2237,(R Z6834 u94 94),Z2237,Z2237⟩,⟨Z3192,(R Z7707 u94 94),Z3192,Z3192⟩⟩,⟨⟨Z512,(R Z5061 u84 84),Z512,Z512⟩,⟨Z1427,(R Z6131 u98 98),Z1427,Z1427⟩,⟨(R u49 Z2511 49),Z7102,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3451⟩,⟨⟨(R u79 Z751 79),(R (R Z5296 u84 84) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1655 u94 94),(R Z6439 u116 116),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2745 113),(R Z7235 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4309 u86 86),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1154 u24 24),Z5587,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z2040 40),Z6735,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z3015 u106 106),(R (R Z7585 u94 94) u116 116),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1334,(R Z5850 u106 106),Z1334,Z1334⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),Z6855,(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112)⟩,⟨(R Z3226 u94 94),(R Z7744 u98 98),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z585,Z5125,Z585,Z585⟩,⟨Z1490,Z6182,Z1490,Z1490⟩,⟨(R u113 Z2538 113),(R Z7131 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3521⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5335 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1814 u100 100),(R (R Z6495 u94 94) u98 98),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2787,Z7268,Z2787,Z2787⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4470,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1235,Z5650,Z1235,Z1235⟩,⟨Z2135,Z6760,Z2135,Z2135⟩,⟨Z3071,(R Z7639 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u88 Z396 88),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1376,(R Z5911 u94 94),Z1376,Z1376⟩,⟨Z2341,(R Z6882 u116 116),Z2341,Z2341⟩,⟨(R u127 Z3259 127),(R (R Z7767 u98 98) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5194 u84 84) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1508,(R Z6250 u94 94),Z1508,Z1508⟩,⟨(R (R Z2593 u98 98) u116 116),Z7163,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3582⟩,⟨⟨Z917,(R (R (R Z5369 u48 48) u86 86) u112 112),Z917,Z917⟩,⟨(R u36 Z1834 36),(R Z6546 u98 98),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z2841 127),(R Z7297 u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4134,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z985,Z5418,Z985,Z985⟩,⟨(R u40 Z1926 40),Z6615,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u49 Z2932 49),(R Z7395 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4710 u48 48) u112 112),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1290,(R Z5737 u106 106),Z1290,Z1290⟩,⟨Z2156,(R Z6808 u98 98),Z2156,Z2156⟩,⟨(R u127 Z3152 127),Z7684,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z478,(R Z5010 u76 76),Z478,Z478⟩,⟨Z1407,(R Z6018 u116 116),Z1407,Z1407⟩,⟨(R (R Z2395 u106 106) u112 112),Z7069,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3327⟩,⟨⟨(R u15 Z731 15),(R Z5257 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6338 u116 116),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2700,Z7197,Z2700,Z2700⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4250 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1072 u86 86),Z5531,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2019,Z6683,Z2019,Z2019⟩,⟨Z2987,(R Z7451 u98 98),Z2987,Z2987⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),(R (R Z4845 u48 48) u112 112),(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨Z1306,(R (R (R Z5819 u48 48) u106 106) u112 112),Z1306,Z1306⟩,⟨Z2242,(R Z6838 u94 94),Z2242,Z2242⟩,⟨Z3197,(R (R Z7724 u94 94) u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z550 79),(R Z5074 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1443 u76 76),Z6146,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u113 Z2525 113),(R Z7107 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3458⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5307 u48 48) u84 84) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6454 u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2767,(R Z7243 u94 94),Z2767,Z2767⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4370,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1161 88),Z5596,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 (R u36 Z2049 36) 40),Z6742,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R u63 Z3025 63),(R Z7593 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4923 u76 76) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1339 u94 94),(R (R Z5858 u48 48) u112 112),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),Z6862,(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112)⟩,⟨(R u63 Z3235 63),(R Z7755 u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z590,Z5137,Z590,Z590⟩,⟨(R Z1494 u94 94),(R Z6195 u98 98),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2543 49),(R Z7135 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3536⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5341 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1820 36),(R Z6518 u94 94),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2796,Z7279,Z2796,Z2796⟩,Z3849⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4510,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1257,Z5661,Z1257,Z1257⟩,⟨Z2140,Z6764,Z2140,Z2140⟩,⟨Z3100,(R Z7643 u98 98),Z3100,Z3100⟩⟩,⟨⟨(R u1 Z423 1),(R Z4955 u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1389,(R Z5943 u116 116),Z1389,Z1389⟩,⟨Z2345,Z7040,Z2345,Z2345⟩,⟨(R u63 Z3265 63),(R Z7795 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z669,(R (R Z5199 u84 84) u86 86),Z669,Z669⟩,⟨Z1512,Z6270,Z1512,Z1512⟩,⟨(R u49 Z2610 49),(R Z7167 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3595⟩,⟨⟨Z940,(R (R (R Z5386 u48 48) u86 86) u112 112),Z940,Z940⟩,⟨(R u36 Z1838 36),(R Z6554 u98 98),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u127 Z2850 127),Z7338,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4158,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z996 u24 24),Z5442,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z1932,Z6654,Z1932,Z1932⟩,⟨(R u113 Z2947 113),Z7429,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4737 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1294,(R (R Z5748 u48 48) u112 112),Z1294,Z1294⟩,⟨Z2219,(R Z6818 u94 94),Z2219,Z2219⟩,⟨(R u127 Z3163 127),(R (R Z7689 u94 94) u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z491,(R (R (R Z5032 u48 48) u76 76) u112 112),Z491,Z491⟩,⟨Z1411,Z6102,Z1411,Z1411⟩,⟨Z2401,Z7076,Z2401,Z2401⟩,Z3412⟩,⟨⟨(R u79 Z742 79),(R Z5267 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6402,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2727 113),(R Z7216 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4267 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1083,(R (R Z5555 u48 48) u112 112),Z1083,Z1083⟩,⟨(R Z2027 u104 104),Z6698,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2995,Z7479,Z2995,Z2995⟩⟩,⟨⟨Z300,(R (R (R Z4885 u48 48) u106 106) u112 112),Z300,Z300⟩,⟨Z1317,(R (R Z5833 u48 48) u112 112),Z1317,Z1317⟩,⟨(R u36 Z2250 36),(R Z6843 u98 98),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3208,(R (R Z7730 u94 94) u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,Z6154,Z1447,Z1447⟩,⟨(R u113 Z2529 113),(R Z7115 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3489⟩,⟨⟨(R u15 Z764 15),(R Z5312 u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1723 36),Z6470,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2774,(R Z7247 u94 94),Z2774,Z2774⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4406 u48 48) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1217 88),(R (R Z5604 u48 48) u112 112),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2104,Z6747,Z2104,Z2104⟩,⟨(R u127 Z3049 127),Z7619,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z353,(R (R Z4928 u76 76) u84 84),Z353,Z353⟩,⟨Z1355,(R (R Z5865 u48 48) u112 112),Z1355,Z1355⟩,⟨Z2321,Z6874,Z2321,Z2321⟩,⟨(R u127 Z3248 127),(R Z7759 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5161 u48 48) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1499,Z6214,Z1499,Z1499⟩,⟨(R u49 Z2547 49),(R Z7149 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3559⟩,⟨⟨Z885,(R Z5354 u86 86),Z885,Z885⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z6526 u94 94),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R Z2803 u86 86),Z7285,(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4542,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1264,(R (R Z5683 u48 48) u112 112),Z1264,Z1264⟩,⟨Z2144,(R Z6769 u98 98),Z2144,Z2144⟩,⟨Z3110,(R (R Z7649 u98 98) u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4972 u76 76) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,Z5966,Z1394,Z1394⟩,⟨Z2354,Z7045,Z2354,Z2354⟩,⟨(R u63 Z3273 63),(R Z7837 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z694,(R (R Z5207 u84 84) u86 86),Z694,Z694⟩,⟨Z1516,(R Z6283 u116 116),Z1516,Z1516⟩,⟨(R u113 Z2635 113),(R Z7171 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3614⟩,⟨⟨(R Z964 u84 84),(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1897,(R (R Z6559 u98 98) u116 116),Z1897,Z1897⟩,⟨(R u40 Z2862 40),(R (R Z7350 u94 94) u116 116),(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4186,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1044,(R (R (R Z5490 u48 48) u106 106) u112 112),Z1044,Z1044⟩,⟨Z1941,Z6666,Z1941,Z1941⟩,⟨(R u113 Z2956 113),(R Z7440 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z4764 u48 48) u112 112),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1298,(R (R (R Z5798 u48 48) u106 106) u112 112),Z1298,Z1298⟩,⟨Z2230,Z6827,Z2230,Z2230⟩,⟨Z3175,(R (R (R Z7694 u94 94) u98 98) u116 116),Z3175,Z3175⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R Z5051 u48 48) u76 76) u112 112),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1418,Z6122,Z1418,Z1418⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7097 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3433⟩,⟨⟨(R u79 Z747 79),(R Z5284 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1631 u24 24),Z6426,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2738 113),(R Z7227 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4294 u86 86),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1141,(R (R Z5577 u48 48) u112 112),Z1141,Z1141⟩,⟨(R u40 Z2033 40),(R Z6707 u116 116),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z3006,(R Z7567 u94 94),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4899 u48 48) u112 112),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1324,(R (R (R Z5843 u48 48) u106 106) u112 112),Z1324,Z1324⟩,⟨(R u36 Z2257 36),(R Z6847 u98 98),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3217,(R (R Z7738 u98 98) u116 116),Z3217,Z3217⟩⟩,⟨⟨Z576,(R (R Z5111 u48 48) u112 112),Z576,Z576⟩,⟨Z1464,Z6162,Z1464,Z1464⟩,⟨(R u113 Z2533 113),(R Z7123 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3496⟩,⟨⟨(R u79 Z792 79),(R Z5328 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1809,(R Z6483 u116 116),Z1809,Z1809⟩,⟨Z2778,(R Z7253 u98 98),Z2778,Z2778⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4450,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5636 u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2121,Z6752,Z2121,Z2121⟩,⟨(R u127 Z3057 127),(R (R Z7633 u94 94) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4935 u76 76) u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1369,Z5891,Z1369,Z1369⟩,⟨Z2329,(R Z6878 u116 116),Z2329,Z2329⟩,⟨(R u127 Z3253 127),(R (R Z7763 u98 98) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5179 u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1504,Z6230,Z1504,Z1504⟩,⟨(R u49 Z2551 49),Z7159,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3575⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z5361 u86 86),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u40 (R u36 Z1830 36) 40),(R Z6535 u98 98),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R u63 Z2826 63),Z7289,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3873⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z4634 u48 48) u112 112),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1273,(R (R Z5702 u48 48) u112 112),Z1273,Z1273⟩,⟨Z2148,Z6777,Z2148,Z2148⟩,⟨(R Z3119 u116 116),Z7673,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4979 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1399,(R Z5990 u98 98),Z1399,Z1399⟩,⟨Z2366,(R Z7050 u116 116),Z2366,Z2366⟩,⟨(R u127 Z3295 127),Z7844,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u70 Z706 70),(R (R Z5228 u84 84) u106 106),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1520,Z6302,Z1520,Z1520⟩,⟨Z2654,Z7183,Z2654,Z2654⟩,Z3619⟩,⟨⟨Z969,(R (R (R Z5404 u48 48) u86 86) u112 112),Z969,Z969⟩,⟨Z1911,(R Z6566 u98 98),Z1911,Z1911⟩,⟨(R u88 Z2889 88),(R (R Z7359 u98 98) u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,(R Z4050 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4106 u48 48) u76 76) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z979,(R Z5415 u86 86),Z979,Z979⟩,⟨Z1923,(R Z6592 u116 116),Z1923,Z1923⟩,⟨(R u49 Z2921 49),(R Z7389 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4680 u48 48) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1287,(R (R Z5728 u48 48) u112 112),Z1287,Z1287⟩,⟨Z2153,(R Z6790 u116 116),Z2153,Z2153⟩,⟨(R u63 Z3127 63),Z7681,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z471,(R Z4989 u76 76),Z471,Z471⟩,⟨Z1404,Z6010,Z1404,Z1404⟩,⟨Z2383,Z7062,Z2383,Z2383⟩,⟨Z3324,(R Z7852 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R Z720 u94 94),(R Z5245 u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6326,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u36 Z2666 36),Z7190,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4234 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1064,Z5515,Z1064,Z1064⟩,⟨Z1977,(R Z6679 u116 116),Z1977,Z1977⟩,⟨Z2978,(R Z7448 u98 98),Z2978,Z2978⟩⟩,⟨⟨(R u70 Z291 70),(R (R (R Z4795 u48 48) u86 86) u112 112),(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1303,(R (R Z5807 u48 48) u112 112),Z1303,Z1303⟩,⟨Z2238,(R Z6835 u94 94),Z2238,Z2238⟩,⟨Z3194,(R Z7708 u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z518 15),(R Z5062 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1433,Z6135,Z1433,Z1433⟩,⟨(R u49 Z2514 49),Z7103,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3452⟩,⟨⟨(R u79 Z752 79),(R (R Z5297 u84 84) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6442,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2753,Z7236,Z2753,Z2753⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4310 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1156 88),Z5589,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 (R u36 Z2042 36) 40),(R Z6737 u94 94),(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨(R Z3016 u106 106),(R Z7586 u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4918 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1335 u94 94),(R Z5851 u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6858,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R Z3227 u94 94),(R (R Z7745 u98 98) u116 116),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z587,Z5127,Z587,Z587⟩,⟨Z1491,Z6186,Z1491,Z1491⟩,⟨(R u113 Z2540 113),(R Z7132 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3522⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5336 u48 48) u86 86) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1815 u100 100),(R Z6502 u94 94),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2790,Z7270,Z2790,Z2790⟩,Z3845⟩⟩,⟨⟨⟨Z139,Z4482,Z139,Z139⟩,⟨Z1236,Z5654,Z1236,Z1236⟩,⟨Z2137,(R Z6761 u116 116),Z2137,Z2137⟩,⟨Z3085,(R (R Z7640 u94 94) u116 116),Z3085,Z3085⟩⟩,⟨⟨Z406,(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),Z406,Z406⟩,⟨Z1381,(R Z5915 u98 98),Z1381,Z1381⟩,⟨Z2342,Z6883,Z2342,Z2342⟩,⟨(R u127 Z3260 127),(R Z7768 u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5195 u84 84) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1509,(R Z6254 u98 98),Z1509,Z1509⟩,⟨(R u49 Z2597 49),(R Z7164 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3585⟩,⟨⟨Z922,(R Z5371 u86 86),Z922,Z922⟩,⟨(R u40 (R u36 Z1835 36) 40),(R Z6547 u98 98),(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨(R u127 Z2846 127),(R Z7304 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4138,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z986,Z5419,Z986,Z986⟩,⟨(R u40 Z1927 40),(R Z6619 u116 116),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2940 113),(R Z7396 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4718 u48 48) u112 112),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1291,(R (R Z5739 u48 48) u112 112),Z1291,Z1291⟩,⟨Z2212,(R Z6815 u116 116),Z2212,Z2212⟩,⟨(R u127 Z3153 127),(R Z7686 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z480,(R Z5011 u76 76),Z480,Z480⟩,⟨Z1408,(R Z6019 u116 116),Z1408,Z1408⟩,⟨(R (R Z2396 u106 106) u112 112),Z7070,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3357⟩,⟨⟨(R u15 Z734 15),(R Z5259 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6339 u116 116),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2706 49),Z7198,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3665⟩⟩,⟨⟨⟨Z35,(R Z4258 u86 86),Z35,Z35⟩,⟨(R Z1074 u86 86),(R Z5535 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2022,Z6686,Z2022,Z2022⟩,⟨Z2989,(R Z7452 u98 98),Z2989,Z2989⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),(R (R Z4855 u48 48) u112 112),(R (R u70 Z297 70) u86 86),(R (R u70 Z297 70) u86 86)⟩,⟨Z1307,(R (R Z5824 u48 48) u112 112),Z1307,Z1307⟩,⟨(R u36 Z2244 36),(R Z6839 u98 98),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3199,(R Z7725 u94 94),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z551 79),(R Z5076 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1444 u76 76) u84 84),Z6147,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2526 113),(R Z7108 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3463⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5308 u48 48) u84 84) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6455 u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2768,(R Z7244 u94 94),Z2768,Z2768⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4374,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1162 88),Z5597,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R u40 Z2054 40) u48 48),Z6743,(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,⟨(R u63 Z3036 63),(R (R Z7594 u98 98) u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4924 u76 76) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1340 u94 94),(R (R Z5859 u48 48) u112 112),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2295,Z6869,Z2295,Z2295⟩,⟨(R u63 Z3237 63),(R (R Z7756 u98 98) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z591,(R Z5141 u106 106),Z591,Z591⟩,⟨(R Z1495 u94 94),Z6198,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2544 49),(R Z7136 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3540⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5348 u48 48) u86 86) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1821 36),(R Z6519 u94 94),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2800,Z7282,Z2800,Z2800⟩,Z3854⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4522,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1259,Z5662,Z1259,Z1259⟩,⟨Z2141,Z6766,Z2141,Z2141⟩,⟨Z3101,(R Z7646 u98 98),Z3101,Z3101⟩⟩,⟨⟨(R u1 Z426 1),(R Z4963 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1390,Z5947,Z1390,Z1390⟩,⟨Z2347,Z7041,Z2347,Z2347⟩,⟨(R u63 Z3266 63),Z7833,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z671,(R (R (R (R Z5204 u48 48) u84 84) u86 86) u112 112),Z671,Z671⟩,⟨Z1513,Z6274,Z1513,Z1513⟩,⟨(R u113 Z2632 113),Z7168,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3598⟩,⟨⟨Z960,(R Z5389 u86 86),Z960,Z960⟩,⟨Z1892,(R Z6555 u98 98),Z1892,Z1892⟩,⟨(R u127 Z2852 127),Z7339,(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z3982 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4174 u48 48) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,Z5453,Z1023,Z1023⟩,⟨(R u40 Z1935 40),Z6658,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u113 Z2952 113),Z7432,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4744 u76 76) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1295,(R (R Z5749 u48 48) u112 112),Z1295,Z1295⟩,⟨Z2223,(R Z6819 u98 98),Z2223,Z2223⟩,⟨(R u127 Z3164 127),(R (R Z7691 u94 94) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z502,(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),Z502,Z502⟩,⟨Z1412,Z6106,Z1412,Z1412⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7079 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3417⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5281 u48 48) u84 84) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1606,(R Z6406 u94 94),Z1606,Z1606⟩,⟨(R u113 Z2731 113),Z7222,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4270 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1085,(R (R Z5562 u48 48) u112 112),Z1085,Z1085⟩,⟨(R Z2028 u104 104),(R Z6702 u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2998,Z7481,Z2998,Z2998⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4890 u48 48) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1318,(R (R Z5834 u48 48) u112 112),Z1318,Z1318⟩,⟨(R u36 Z2251 36),(R Z6844 u98 98),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3209,(R (R Z7731 u94 94) u116 116),Z3209,Z3209⟩⟩,⟨⟨(R Z562 u76 76),(R Z5087 u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1452,Z6155,Z1452,Z1452⟩,⟨(R u113 Z2530 113),Z7116,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3491⟩,⟨⟨(R u15 Z766 15),(R Z5315 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1737,Z6474,Z1737,Z1737⟩,⟨Z2775,(R Z7249 u98 98),Z2775,Z2775⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4410,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1218 88),Z5606,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2107,Z6748,Z2107,Z2107⟩,⟨(R u127 Z3050 127),Z7622,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u40 Z360 40),(R (R (R Z4930 u76 76) u84 84) u106 106),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1356,(R (R Z5869 u48 48) u112 112),Z1356,Z1356⟩,⟨Z2326,(R Z6875 u116 116),Z2326,Z2326⟩,⟨(R u127 Z3249 127),(R (R Z7760 u98 98) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5168 u48 48) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1501,Z6218,Z1501,Z1501⟩,⟨(R u49 Z2548 49),Z7150,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3560⟩,⟨⟨Z886,(R (R Z5356 u86 86) u106 106),Z886,Z886⟩,⟨(R u36 Z1826 36),(R Z6527 u94 94),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R Z2804 u86 86),Z7286,(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4550,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1265,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1265,Z1265⟩,⟨Z2145,Z6774,Z2145,Z2145⟩,⟨Z3113,(R Z7650 u98 98),Z3113,Z3113⟩⟩,⟨⟨(R u65 Z441 65),(R Z4973 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1395,Z5982,Z1395,Z1395⟩,⟨Z2355,Z7047,Z2355,Z2355⟩,⟨(R u127 Z3291 127),Z7839,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z695 u6 6),(R Z5222 u84 84),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1517,Z6286,Z1517,Z1517⟩,⟨(R u113 Z2636 113),Z7173,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3615⟩,⟨⟨(R Z965 u84 84),(R (R Z5400 u86 86) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1899,(R (R Z6560 u98 98) u116 116),Z1899,Z1899⟩,⟨(R u40 Z2871 40),(R Z7351 u94 94),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4190 u84 84) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1045,Z5506,Z1045,Z1045⟩,⟨(R u70 Z1959 70),Z6667,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u113 Z2958 113),(R (R Z7441 u94 94) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u70 Z282 70),(R (R Z4768 u84 84) u86 86),(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1299,(R Z5799 u106 106),Z1299,Z1299⟩,⟨Z2231,(R (R Z6829 u94 94) u98 98),Z2231,Z2231⟩,⟨Z3177,(R (R Z7695 u94 94) u98 98),Z3177,Z3177⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z5052 u48 48) u76 76) u112 112),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1420,Z6123,Z1420,Z1420⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7098,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3434⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5288 u48 48) u84 84) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u88 Z1649 88),Z6430,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2739 113),(R Z7228 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4298 u48 48) u86 86) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1142,(R (R Z5581 u48 48) u112 112),Z1142,Z1142⟩,⟨(R u40 Z2034 40),Z6710,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z3009,Z7573,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4900 u48 48) u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1328,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1328,Z1328⟩,⟨Z2258,Z6851,Z2258,Z2258⟩,⟨Z3220,(R Z7739 u98 98),Z3220,Z3220⟩⟩,⟨⟨Z579,Z5114,Z579,Z579⟩,⟨Z1465,Z6163,Z1465,Z1465⟩,⟨(R u113 Z2534 113),(R (R Z7125 u94 94) u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3503⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5329 u86 86),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1811,Z6486,Z1811,Z1811⟩,⟨Z2779,(R (R Z7254 u98 98) u116 116),Z2779,Z2779⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4454 u48 48) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5637 u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2130 u106 106),(R Z6753 u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3061 127),(R Z7635 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u70 Z390 70),(R (R Z4938 u76 76) u86 86),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1370,Z5895,Z1370,Z1370⟩,⟨Z2330,Z6879,Z2330,Z2330⟩,⟨(R u127 Z3254 127),(R Z7764 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5183 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1505,Z6234,Z1505,Z1505⟩,⟨(R u113 Z2572 113),(R Z7160 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3577⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5362 u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u40 (R u36 Z1831 36) 40),(R Z6536 u98 98),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u127 Z2834 127),(R Z7290 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3874⟩⟩,⟨⟨⟨Z194,(R (R Z4636 u48 48) u112 112),Z194,Z194⟩,⟨Z1282,(R (R Z5704 u48 48) u112 112),Z1282,Z1282⟩,⟨Z2149,Z6778,Z2149,Z2149⟩,⟨(R Z3121 u116 116),Z7674,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4980 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1400,(R Z5991 u98 98),Z1400,Z1400⟩,⟨Z2367,Z7051,Z2367,Z2367⟩,⟨(R u127 Z3297 127),Z7845,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u70 Z708 70),(R (R (R Z5231 u48 48) u84 84) u112 112),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1521,(R Z6306 u94 94),Z1521,Z1521⟩,⟨(R u36 Z2655 36),Z7184,(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3620⟩,⟨⟨Z972,(R (R (R Z5408 u48 48) u86 86) u112 112),Z972,Z972⟩,⟨Z1918,(R Z6567 u98 98),Z1918,Z1918⟩,⟨(R u88 Z2900 88),(R Z7360 u98 98),(R u88 Z2900 88),(R u88 Z2900 88)⟩,(R (R Z4058 u76 76) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4122 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z980,(R Z5416 u86 86),Z980,Z980⟩,⟨Z1924,Z6607,Z1924,Z1924⟩,⟨(R u49 Z2927 49),(R Z7392 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4694 u48 48) u112 112),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1288,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1288,Z1288⟩,⟨Z2154,Z6791,Z2154,Z2154⟩,⟨(R u63 Z3128 63),(R Z7682 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z472,(R Z5003 u76 76),Z472,Z472⟩,⟨Z1405,Z6011,Z1405,Z1405⟩,⟨Z2384,(R Z7065 u116 116),Z2384,Z2384⟩,Z3325⟩,⟨⟨(R u15 Z727 15),(R Z5247 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6330,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u36 Z2667 36),(R Z7191 u94 94),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4238 u48 48) u84 84) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1070 u86 86),Z5521,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2015,(R Z6680 u116 116),Z2015,Z2015⟩,⟨Z2981,(R Z7449 u98 98),Z2981,Z2981⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R (R Z4822 u48 48) u112 112),(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨Z1304,(R (R Z5811 u48 48) u112 112),Z1304,Z1304⟩,⟨Z2240,(R (R Z6836 u94 94) u116 116),Z2240,Z2240⟩,⟨Z3195,(R Z7718 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5069 u48 48) u84 84) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6138,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2518 49),(R Z7104 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3454⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5299 u48 48) u84 84) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6446,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2756,Z7237,Z2756,Z2756⟩,Z3756⟩⟩,⟨⟨⟨Z88,(R Z4311 u86 86),Z88,Z88⟩,⟨(R u88 Z1158 88),(R Z5591 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 (R u36 Z2043 36) 40),(R Z6738 u98 98),(R u40 (R u36 Z2043 36) 40),(R u40 (R u36 Z2043 36) 40)⟩,⟨(R Z3017 u106 106),(R Z7587 u94 94),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4920 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1336 u94 94),(R (R Z5853 u48 48) u112 112),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R Z6860 u116 116),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨(R Z3228 u94 94),(R Z7746 u98 98),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z588,(R Z5131 u106 106),Z588,Z588⟩,⟨Z1492,(R Z6190 u94 94),Z1492,Z1492⟩,⟨Z2541,(R Z7133 u98 98),Z2541,Z2541⟩,Z3524⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5339 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1817,(R Z6510 u94 94),Z1817,Z1817⟩,⟨Z2791,Z7271,Z2791,Z2791⟩,Z3847⟩⟩,⟨⟨⟨Z158,(R (R Z4498 u48 48) u112 112),Z158,Z158⟩,⟨Z1248,(R Z5656 u106 106),Z1248,Z1248⟩,⟨Z2138,Z6762,Z2138,Z2138⟩,⟨Z3086,(R Z7641 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4949 u76 76) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1383,Z5935,Z1383,Z1383⟩,⟨Z2343,Z7037,Z2343,Z2343⟩,⟨(R u127 Z3261 127),(R Z7788 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5196 u84 84) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1510,Z6258,Z1510,Z1510⟩,⟨(R u49 Z2598 49),Z7165,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3589⟩,⟨⟨Z934,(R Z5372 u86 86),Z934,Z934⟩,⟨(R u40 (R u36 Z1836 36) 40),(R Z6551 u98 98),(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u127 Z2847 127),Z7305,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4142,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z990,(R Z5424 u106 106),Z990,Z990⟩,⟨Z1929,Z6623,Z1929,Z1929⟩,⟨(R u113 Z2943 113),(R Z7423 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4726,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1292,(R (R Z5743 u48 48) u112 112),Z1292,Z1292⟩,⟨Z2214,Z6816,Z2214,Z2214⟩,⟨(R u127 Z3154 127),Z7687,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z483,(R (R (R Z5025 u48 48) u76 76) u112 112),Z483,Z483⟩,⟨Z1409,(R Z6020 u116 116),Z1409,Z1409⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z7072 u98 98),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3385⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5264 u48 48) u84 84) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6342,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2707 49),(R Z7199 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4262 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1075,Z5536,Z1075,Z1075⟩,⟨(R Z2024 u104 104),(R Z6691 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2990,Z7466,Z2990,Z2990⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),(R (R Z4872 u48 48) u112 112),(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,⟨Z1308,(R (R Z5828 u48 48) u112 112),Z1308,Z1308⟩,⟨Z2245,(R Z6840 u98 98),Z2245,Z2245⟩,⟨Z3200,(R Z7726 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z555 79),(R Z5077 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6150,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2527 113),Z7112,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3465⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5309 u48 48) u84 84) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6459,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2769,(R (R Z7245 u94 94) u116 116),Z2769,Z2769⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4398,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1181,Z5599,Z1181,Z1181⟩,⟨Z2083,(R Z6745 u116 116),Z2083,Z2083⟩,⟨(R u63 Z3037 63),(R Z7595 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4925 u76 76) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1341,(R (R Z5863 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2300,Z6870,Z2300,Z2300⟩,⟨(R u63 Z3239 63),(R Z7757 u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z618,(R (R Z5144 u48 48) u112 112),Z618,Z618⟩,⟨(R Z1496 u94 94),Z6202,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2545 49),(R Z7142 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3553⟩,⟨⟨Z864,(R Z5351 u86 86),Z864,Z864⟩,⟨(R u36 Z1822 36),(R (R Z6522 u94 94) u116 116),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2801 u86 86),Z7283,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3858⟩⟩,⟨⟨⟨Z162,(R Z4527 u106 106),Z162,Z162⟩,⟨Z1260,(R (R Z5676 u48 48) u112 112),Z1260,Z1260⟩,⟨Z2142,Z6767,Z2142,Z2142⟩,⟨Z3107,(R Z7647 u98 98),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z434 65),(R Z4966 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,Z5958,Z1392,Z1392⟩,⟨Z2348,(R Z7042 u94 94),Z2348,Z2348⟩,⟨(R u63 Z3268 63),Z7835,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z683,(R (R Z5205 u84 84) u86 86),Z683,Z683⟩,⟨Z1514,Z6278,Z1514,Z1514⟩,⟨(R u113 Z2633 113),Z7169,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3602⟩,⟨⟨Z961,(R (R (R Z5393 u48 48) u86 86) u112 112),Z961,Z961⟩,⟨Z1894,(R (R Z6557 u98 98) u116 116),Z1894,Z1894⟩,⟨Z2855,(R Z7340 u116 116),Z2855,Z2855⟩,(R Z3986 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4178,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1025,(R Z5457 u106 106),Z1025,Z1025⟩,⟨(R u40 Z1936 40),(R Z6662 u116 116),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2953 113),(R (R Z7434 u94 94) u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4747 u48 48) u76 76) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1296,(R (R Z5792 u48 48) u112 112),Z1296,Z1296⟩,⟨Z2224,Z6824,Z2224,Z2224⟩,⟨(R u127 Z3165 127),(R (R Z7692 u94 94) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z5043 u48 48) u76 76) u112 112),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1413,Z6110,Z1413,Z1413⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7080,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3418⟩,⟨⟨(R u79 Z744 79),(R Z5282 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1629,(R Z6410 u98 98),Z1629,Z1629⟩,⟨(R u113 Z2732 113),(R Z7224 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4278 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1094,(R (R (R Z5568 u48 48) u106 106) u112 112),Z1094,Z1094⟩,⟨Z2029,(R Z6703 u116 116),Z2029,Z2029⟩,⟨Z3002,Z7484,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4894 u48 48) u112 112),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1322,(R Z5838 u106 106),Z1322,Z1322⟩,⟨Z2252,(R (R Z6845 u98 98) u116 116),Z2252,Z2252⟩,⟨Z3211,(R Z7733 u98 98),Z3211,Z3211⟩⟩,⟨⟨Z567,Z5103,Z567,Z567⟩,⟨Z1453,(R Z6158 u116 116),Z1453,Z1453⟩,⟨(R u113 Z2531 113),Z7117,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3493⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5323 u48 48) u86 86) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1765,Z6476,Z1765,Z1765⟩,⟨Z2776,(R Z7251 u98 98),Z2776,Z2776⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4418,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1228 88),(R (R Z5628 u48 48) u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2108,Z6749,Z2108,Z2108⟩,⟨(R u127 Z3051 127),Z7623,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R (R (R (R Z4933 u48 48) u76 76) u84 84) u112 112),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1364,(R (R Z5870 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2327,Z6876,Z2327,Z2327⟩,⟨(R u127 Z3250 127),(R Z7761 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z643,(R (R (R Z5174 u48 48) u106 106) u112 112),Z643,Z643⟩,⟨Z1502,(R Z6222 u116 116),Z1502,Z1502⟩,⟨(R u49 Z2549 49),Z7151,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3561⟩,⟨⟨Z888,(R Z5358 u86 86),Z888,Z888⟩,⟨(R u36 Z1828 36),(R Z6530 u94 94),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2805 u86 86),(R Z7287 u116 116),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3866⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4606 u48 48) u112 112),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1267,(R Z5692 u106 106),Z1267,Z1267⟩,⟨Z2146,Z6775,Z2146,Z2146⟩,⟨Z3116,(R Z7651 u98 98),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4975 u48 48) u76 76) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1396,(R Z5985 u94 94),Z1396,Z1396⟩,⟨Z2358,Z7048,Z2358,Z2358⟩,⟨(R u127 Z3292 127),(R Z7841 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u70 Z702 70),(R Z5223 u84 84),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1518,Z6290,Z1518,Z1518⟩,⟨(R Z2645 u116 116),Z7176,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3616⟩,⟨⟨(R Z966 u84 84),(R (R Z5401 u86 86) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1900,(R Z6562 u98 98),Z1900,Z1900⟩,⟨(R u40 Z2873 40),(R Z7352 u94 94),(R u40 Z2873 40),(R u40 Z2873 40)⟩,(R (R Z4034 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4202 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1046,Z5509,Z1046,Z1046⟩,⟨(R u70 Z1960 70),Z6670,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2961,(R Z7442 u94 94),Z2961,Z2961⟩⟩,⟨⟨(R u70 Z284 70),(R (R Z4777 u84 84) u106 106),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1300,(R Z5801 u106 106),Z1300,Z1300⟩,⟨Z2235,(R Z6830 u94 94),Z2235,Z2235⟩,⟨Z3186,(R Z7700 u94 94),Z3186,Z3186⟩⟩,⟨⟨(R Z510 u106 106),(R (R (R Z5053 u48 48) u76 76) u112 112),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1421,(R Z6126 u94 94),Z1421,Z1421⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7099,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3437⟩,⟨⟨(R u79 Z749 79),(R (R (R (R Z5294 u48 48) u84 84) u106 106) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u88 Z1650 88),Z6434,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2743 113),Z7233,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4302 u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1151 u24 24),(R (R Z5582 u48 48) u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u40 (R u36 Z2036 36) 40),Z6731,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R Z3012 u106 106),Z7577,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4904 u76 76) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1329,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1329,Z1329⟩,⟨(R u36 Z2262 36),(R Z6853 u116 116),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3224,(R Z7740 u98 98),Z3224,Z3224⟩⟩,⟨⟨Z580,Z5115,Z580,Z580⟩,⟨Z1470,Z6170,Z1470,Z1470⟩,⟨(R u113 Z2535 113),(R Z7127 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3510⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5333 u86 86) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1812 u100 100),Z6490,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2781,(R Z7255 u98 98),Z2781,Z2781⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4458,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5639 u48 48) u112 112),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2133 u106 106),(R Z6754 u98 98),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3062 127),(R Z7637 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R (R Z4939 u76 76) u86 86),(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1371,Z5903,Z1371,Z1371⟩,⟨Z2338,Z6880,Z2338,Z2338⟩,⟨(R u127 Z3256 127),(R Z7765 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5187 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1506,Z6242,Z1506,Z1506⟩,⟨(R u113 Z2574 113),Z7161,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3578⟩,⟨⟨(R Z914 u84 84),(R (R Z5366 u86 86) u106 106),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u36 Z1832 36),(R Z6538 u98 98),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u127 Z2837 127),(R Z7291 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z4658 u48 48) u106 106) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1283,(R (R Z5721 u48 48) u112 112),Z1283,Z1283⟩,⟨Z2150,Z6781,Z2150,Z2150⟩,⟨(R Z3122 u116 116),Z7678,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4984 u76 76) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1401,(R Z5992 u98 98),Z1401,Z1401⟩,⟨(R Z2369 u48 48),Z7052,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3299 127),(R Z7846 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z710,(R Z5234 u84 84),Z710,Z710⟩,⟨Z1522,(R Z6310 u98 98),Z1522,Z1522⟩,⟨Z2656,(R Z7185 u116 116),Z2656,Z2656⟩,Z3632⟩,⟨⟨Z973,(R (R (R Z5412 u48 48) u86 86) u112 112),Z973,Z973⟩,⟨Z1919,Z6582,Z1919,Z1919⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7361 u98 98),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,(R (R Z4060 u76 76) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4126 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z984,(R Z5417 u86 86),Z984,Z984⟩,⟨(R u40 Z1925 40),Z6610,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u49 Z2930 49),Z7394,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z4696 u48 48) u112 112),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1289,(R Z5736 u106 106),Z1289,Z1289⟩,⟨Z2155,Z6792,Z2155,Z2155⟩,⟨(R u127 Z3151 127),Z7683,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z475,(R (R (R Z5008 u48 48) u76 76) u112 112),Z475,Z475⟩,⟨Z1406,Z6012,Z1406,Z1406⟩,⟨Z2394,Z7067,Z2394,Z2394⟩,Z3326⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5254 u48 48) u84 84) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6334,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2669,(R Z7192 u98 98),Z2669,Z2669⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4242 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1071 u86 86),(R Z5525 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2016,Z6682,Z2016,Z2016⟩,⟨Z2984,(R (R Z7450 u98 98) u116 116),Z2984,Z2984⟩⟩,⟨⟨(R u70 Z295 70),Z4825,(R u70 Z295 70),(R u70 Z295 70)⟩,⟨Z1305,(R (R Z5812 u48 48) u112 112),Z1305,Z1305⟩,⟨Z2241,(R Z6837 u94 94),Z2241,Z2241⟩,⟨Z3196,(R Z7723 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z531 15),(R Z5072 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1442 u84 84),Z6139,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2524 49),Z7106,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3456⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5303 u48 48) u84 84) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6450 u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2763,(R (R Z7238 u94 94) u98 98),Z2763,Z2763⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4354 u48 48) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1159 88),Z5595,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z2046 40),Z6740,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u63 Z3024 63),(R Z7592 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4921 u76 76) u84 84) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1337 u94 94),(R (R Z5857 u48 48) u112 112),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z6861,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R Z3229 u94 94),(R Z7754 u98 98),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z589,(R (R Z5134 u48 48) u112 112),Z589,Z589⟩,⟨Z1493,(R Z6194 u98 98),Z1493,Z1493⟩,⟨(R u49 Z2542 49),(R (R Z7134 u98 98) u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3525⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5340 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 (R u36 Z1819 36) 40),(R Z6514 u94 94),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨Z2793,Z7278,Z2793,Z2793⟩,Z3848⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4502,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1256,(R (R Z5659 u48 48) u112 112),Z1256,Z1256⟩,⟨Z2139,Z6763,Z2139,Z2139⟩,⟨Z3096,(R Z7642 u94 94),Z3096,Z3096⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4950 u76 76) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1387,Z5939,Z1387,Z1387⟩,⟨Z2344,Z7038,Z2344,Z2344⟩,⟨(R u127 Z3263 127),(R Z7794 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5197 u84 84) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1511,Z6262,Z1511,Z1511⟩,⟨(R u49 Z2607 49),Z7166,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3594⟩,⟨⟨Z935,(R (R Z5383 u86 86) u106 106),Z935,Z935⟩,⟨(R u40 (R u36 Z1837 36) 40),(R Z6552 u98 98),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u127 Z2849 127),(R Z7321 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4146,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z995 u24 24),Z5432,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1930,Z6626,Z1930,Z1930⟩,⟨(R u113 Z2946 113),(R Z7424 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4735 u76 76) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1293,(R (R Z5747 u48 48) u112 112),Z1293,Z1293⟩,⟨Z2217,Z6817,Z2217,Z2217⟩,⟨(R u127 Z3162 127),(R (R Z7688 u94 94) u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z484,(R Z5027 u76 76),Z484,Z484⟩,⟨Z1410,Z6026,Z1410,Z1410⟩,⟨(R (R Z2400 u106 106) u112 112),Z7074,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3397⟩,⟨⟨(R u15 Z741 15),(R Z5266 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6346,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2719 49),Z7215,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4266 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1081,Z5541,Z1081,Z1081⟩,⟨(R Z2025 u104 104),Z6695,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2992,Z7475,Z2992,Z2992⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),(R (R Z4879 u48 48) u112 112),(R (R u70 Z299 70) u86 86),(R (R u70 Z299 70) u86 86)⟩,⟨Z1316,(R (R Z5832 u48 48) u112 112),Z1316,Z1316⟩,⟨Z2246,(R Z6842 u98 98),Z2246,Z2246⟩,⟨Z3201,(R Z7728 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5081 u86 86) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1446 u76 76) u84 84),Z6151,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2528 113),Z7113,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3488⟩,⟨⟨(R u15 Z763 15),(R Z5311 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6462,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2773,(R Z7246 u94 94),Z2773,Z2773⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4402,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1216 88),(R Z5601 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2084,Z6746,Z2084,Z2084⟩,⟨(R u127 Z3045 127),(R Z7596 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z349,(R (R Z4926 u76 76) u84 84),Z349,Z349⟩,⟨Z1343,(R (R Z5864 u48 48) u112 112),Z1343,Z1343⟩,⟨Z2319,Z6873,Z2319,Z2319⟩,⟨(R u63 Z3247 63),(R Z7758 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z621 15),Z5147,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1497 u94 94),Z6210,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2546 49),Z7148,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3557⟩,⟨⟨Z875,(R Z5352 u86 86),Z875,Z875⟩,⟨(R u40 (R u36 Z1824 36) 40),(R (R Z6523 u94 94) u116 116),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R Z2802 u86 86),(R Z7284 u116 116),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4538 u48 48) u112 112),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1262,Z5679,Z1262,Z1262⟩,⟨Z2143,(R Z6768 u94 94),Z2143,Z2143⟩,⟨Z3109,(R Z7648 u98 98),Z3109,Z3109⟩⟩,⟨⟨(R u65 Z437 65),(R Z4968 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1393,Z5962,Z1393,Z1393⟩,⟨Z2353,(R Z7043 u98 98),Z2353,Z2353⟩,⟨(R u63 Z3271 63),Z7836,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z690,(R (R Z5206 u84 84) u86 86),Z690,Z690⟩,⟨Z1515,(R Z6282 u116 116),Z1515,Z1515⟩,⟨(R u113 Z2634 113),(R Z7170 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3613⟩,⟨⟨Z962,(R (R Z5398 u86 86) u106 106),Z962,Z962⟩,⟨Z1896,(R (R Z6558 u98 98) u116 116),Z1896,Z1896⟩,⟨Z2859,(R Z7349 u94 94),Z2859,Z2859⟩,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4182,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1038,Z5463,Z1038,Z1038⟩,⟨(R u40 Z1938 40),(R Z6663 u116 116),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u113 Z2955 113),(R Z7439 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u70 Z275 70),(R Z4749 u76 76),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1297,(R Z5797 u106 106),Z1297,Z1297⟩,⟨Z2229,(R Z6826 u116 116),Z2229,Z2229⟩,⟨(R u127 Z3166 127),(R (R Z7693 u94 94) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z5047 u48 48) u76 76) u112 112),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1414,Z6118,Z1414,Z1414⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7096 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3420⟩,⟨⟨(R u79 Z745 79),(R Z5283 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1630 u24 24),(R Z6411 u98 98),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2733 113),Z7226,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4290 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,(R (R Z5573 u48 48) u112 112),Z1129,Z1129⟩,⟨(R u40 (R u36 Z2031 36) 40),(R Z6706 u116 116),(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,⟨Z3004,(R Z7486 u116 116),Z3004,Z3004⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4898 u48 48) u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1323,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1323,Z1323⟩,⟨(R u36 Z2256 36),(R Z6846 u98 98),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3214,(R Z7736 u98 98),Z3214,Z3214⟩⟩,⟨⟨Z568,Z5104,Z568,Z568⟩,⟨Z1454,(R Z6159 u116 116),Z1454,Z1454⟩,⟨(R u113 Z2532 113),(R (R Z7118 u94 94) u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3495⟩,⟨⟨(R u79 Z787 79),(R Z5327 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1808,(R Z6482 u116 116),Z1808,Z1808⟩,⟨Z2777,(R Z7252 u98 98),Z2777,Z2777⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4422,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2109,Z6751,Z2109,Z2109⟩,⟨(R u127 Z3056 127),(R Z7631 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R (R Z4934 u76 76) u84 84),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1366,Z5883,Z1366,Z1366⟩,⟨Z2328,Z6877,Z2328,Z2328⟩,⟨(R u127 Z3252 127),(R Z7762 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z5177 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1503,Z6226,Z1503,Z1503⟩,⟨(R u49 Z2550 49),Z7158,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3572⟩,⟨⟨Z889,(R (R (R Z5359 u48 48) u86 86) u112 112),Z889,Z889⟩,⟨(R u40 (R u36 Z1829 36) 40),(R Z6534 u98 98),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u63 Z2815 63),Z7288,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3868⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4608 u48 48) u112 112),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1268,(R (R Z5694 u48 48) u112 112),Z1268,Z1268⟩,⟨Z2147,(R Z6776 u116 116),Z2147,Z2147⟩,⟨(R Z3118 u116 116),(R Z7657 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4978 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1397,(R Z5987 u94 94),Z1397,Z1397⟩,⟨Z2365,Z7049,Z2365,Z2365⟩,⟨(R u127 Z3294 127),(R Z7843 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z704,(R Z5224 u84 84),Z704,Z704⟩,⟨Z1519,Z6298,Z1519,Z1519⟩,⟨Z2652,(R Z7177 u94 94),Z2652,Z2652⟩,Z3618⟩,⟨⟨(R Z967 u84 84),(R (R Z5402 u86 86) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1905,(R Z6563 u98 98),Z1905,Z1905⟩,⟨(R Z2881 u24 24),(R Z7356 u98 98),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4206 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1048,Z5510,Z1048,Z1048⟩,⟨(R u70 Z1970 70),Z6674,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z2965,(R Z7445 u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u70 Z286 70),(R (R (R Z4780 u48 48) u84 84) u112 112),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1301,Z5802,Z1301,Z1301⟩,⟨Z2236,(R Z6831 u94 94),Z2236,Z2236⟩,⟨Z3188,(R (R Z7702 u94 94) u116 116),Z3188,Z3188⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5054 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1424,(R Z6130 u98 98),Z1424,Z1424⟩,⟨(R u49 Z2510 49),Z7101,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3446⟩,⟨⟨(R u79 Z750 79),(R (R Z5295 u84 84) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u88 Z1652 88),(R Z6438 u116 116),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2744 113),Z7234,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4306 u86 86),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1153 u24 24),(R (R Z5583 u48 48) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 (R u36 Z2037 36) 40),Z6733,(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨(R Z3014 u106 106),(R Z7583 u94 94),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z323,(R (R Z4905 u76 76) u86 86),Z323,Z323⟩,⟨Z1330,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1330,Z1330⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z6854,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨(R Z3225 u94 94),(R Z7743 u98 98),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z581,Z5118,Z581,Z581⟩,⟨Z1471,Z6174,Z1471,Z1471⟩,⟨(R u113 Z2536 113),(R Z7129 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3517⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5334 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1813 u100 100),(R (R Z6494 u94 94) u98 98),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2782,(R Z7256 u98 98),Z2782,Z2782⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4466,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5643 u48 48) u112 112),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z2134 u106 106),Z6759,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3063 127),(R Z7638 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R (R Z4941 u76 76) u86 86),(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1375,Z5907,Z1375,Z1375⟩,⟨Z2339,(R Z6881 u116 116),Z2339,Z2339⟩,⟨(R u127 Z3257 127),(R (R Z7766 u98 98) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5189 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1507,Z6246,Z1507,Z1507⟩,⟨(R u113 Z2576 113),Z7162,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3579⟩,⟨⟨(R Z915 u86 86),(R Z5367 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u36 Z1833 36),(R Z6539 u98 98),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u127 Z2840 127),(R Z7296 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R (R Z4660 u48 48) u106 106) u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1285,Z5723,Z1285,Z1285⟩,⟨Z2151,(R Z6782 u94 94),Z2151,Z2151⟩,⟨(R Z3123 u116 116),(R Z7679 u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z455,(R (R (R Z4987 u48 48) u76 76) u112 112),Z455,Z455⟩,⟨Z1402,Z5994,Z1402,Z1402⟩,⟨Z2373,(R Z7057 u94 94),Z2373,Z2373⟩,⟨Z3317,(R Z7847 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u70 Z712 70),(R Z5236 u84 84),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1525,(R Z6311 u98 98),Z1525,Z1525⟩,⟨(R u36 Z2664 36),Z7186,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3635⟩,⟨⟨Z974,(R (R (R Z5413 u48 48) u86 86) u112 112),Z974,Z974⟩,⟨Z1920,(R Z6590 u116 116),Z1920,Z1920⟩,⟨Z2912,(R Z7385 u116 116),Z2912,Z2912⟩,(R Z4066 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23002 ok23002)
