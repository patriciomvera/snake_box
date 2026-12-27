import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s13813 : Store4 := (node (node (node (node (node (lf 155655) (lf 3825639465) (lf 17114456239) (lf 954870335466537012)) (node (lf 9961593097067773902854) (lf 55531042054213) (lf 3416479) (lf 1144039662764933220)) (node (lf 121508719763613) (lf 16443482325) (lf 3473751) (lf 108861046964236)) (node (lf 125906229436579) (lf 69825364418591) (lf 1143997877564981272) (lf 1343524))) (node (node (lf 1597603) (lf 137451705688218) (lf 16712114389) (lf 1144016569262653498)) (node (lf 1237015) (lf 4899528713) (lf 3211535) (lf 9371954881531346681884)) (node (lf 105014166282395) (lf 14430052505) (lf 3506535) (lf 8191093036038052151308)) (node (lf 1333096278779019272) (lf 6510321697) (lf 963856091493089308) (lf 6936696432321592819738))) (node (node (lf 10134560903) (lf 106115557073053) (lf 1144052860663316666) (lf 1135012668542779456)) (node (lf 10330428900450345598984) (lf 1695883) (lf 3440943) (lf 107761266884616)) (node (lf 1318945) (lf 6241869851) (lf 83572548526104) (lf 103363622961166)) (node (lf 11611185293) (lf 15369789605) (lf 1008913529518686238) (lf 8191237162221244547104))) (node (node (lf 7379454317793767399556) (lf 17114325167) (lf 8523817057) (lf 1144030866671910996)) (node (lf 8043618172539877081226) (lf 13893165199) (lf 3342661) (lf 8191237149027105013768)) (node (lf 123705863938193) (lf 12839492374438441861148) (lf 125357412974692) (lf 8191237152325639897102)) (node (lf 12953395345) (lf 16711999657) (lf 1144021519011135528) (lf 122059079008326)))) (node (node (node (lf 1204357) (lf 3825541145) (lf 17047339182) (lf 1116991672963498036)) (node (lf 7600842271574581174410) (lf 7822338331541218279556) (lf 3383707) (lf 1135043458626453624)) (node (lf 8117414157133615939724) (lf 1540282755446358038) (lf 3277149) (lf 6936669403027247153164)) (node (lf 8412526040113757855906) (lf 140202699579551) (lf 878294296783290396) (lf 1540156))) (node (node (lf 4630585349) (lf 33539064504365) (lf 16980549813) (lf 954868683447631936)) (node (lf 5838659603) (lf 13490512009) (lf 3391763) (lf 76974940848136)) (node (lf 105014166282383) (lf 15101239449) (lf 3252619) (lf 122055186694156)) (node (lf 12416524453) (lf 15101321377) (lf 1116999920441557020) (lf 7305757414586021543962))) (node (node (lf 11208351879) (lf 139100905906333) (lf 16980598973) (lf 1008916277022687304)) (node (lf 10268893321) (lf 14832738501) (lf 3424567) (lf 84671522357256)) (node (lf 53328528777241) (lf 16846135515) (lf 92368641548328) (lf 122055320911886)) (node (lf 11745419407) (lf 15369543845) (lf 1144001176099864606) (lf 122056797306916))) (node (node (lf 1155211) (lf 11806208975238779568160) (lf 1024121) (lf 1135024766928781398)) (node (lf 51129505521691) (lf 794697) (lf 3342663) (lf 5903597691702104670220)) (node (lf 123708011454617) (lf 139103322218653) (lf 138551552508028) (lf 1261594)) (node (lf 105564660367504) (lf 136354878750888) (lf 1026927928967725100) (lf 8191246189211708604484)))) (node (node (node (lf 1204359) (lf 16711622837) (lf 8121131109) (lf 1144013270727770164)) (node (lf 10805715087) (lf 98530627489893313900199942) (lf 3326217) (lf 1144052856904466556)) (node (lf 52229017165851) (lf 14430134423) (lf 3318163) (lf 6051252709085342334988)) (node (lf 1368103) (lf 9371950412022486253726) (lf 810733704162213916) (lf 108864268189756))) (node (node (lf 9463472261) (lf 106115557187765) (lf 206716307144760) (lf 1008911878976176192)) (node (lf 10671546503) (lf 745551) (lf 3490073) (lf 7231763262812585050120)) (node (lf 122606218076303) (lf 16711950489) (lf 3449251) (lf 8191237151226128269324)) (node (lf 1384585) (lf 7181492323) (lf 1144021518205829148) (lf 8191246166121964421146))) (node (node (lf 1122313) (lf 4228341807) (lf 1139548161054572732) (lf 1135017070347386952)) (node (lf 12416393353) (lf 14832738445) (lf 3309885) (lf 90169080578056)) (node (lf 106113677910173) (lf 14967070875) (lf 105562781081664) (lf 8191075022739054264334)) (node (lf 1433743) (lf 196819494387750) (lf 864783496760524840) (lf 8191345250811324891172))) (node (node (lf 1206980094170578948) (lf 12953526433) (lf 1024065) (lf 1117015862219309152)) (node (lf 33537319477261) (lf 8043744303020015894674) (lf 3244369) (lf 7305550241306580729868)) (node (lf 15235063971) (lf 9298167940976811344028) (lf 774702708119928856) (lf 120956614574106)) (node (lf 103916265447589) (lf 16980418733) (lf 1135014320024813612) (lf 103916265447589)))) (node (node (node (lf 1335435) (lf 104466222637210) (lf 7852564565) (lf 1116994971498381370)) (node (lf 720655664502898824) (lf 8486466157489704943750) (lf 3260685) (lf 1008905282241953844)) (node (lf 52228882882575) (lf 15101255881) (lf 3457381) (lf 8117288045344570212364)) (node (lf 1384489) (lf 794719) (lf 864776899690758172) (lf 122058944790596))) (node (node (lf 1006706695) (lf 139100906021021) (lf 16980599003) (lf 1035933476740448320)) (node (lf 18143619768329) (lf 1794253) (lf 3277089) (lf 84671522357256)) (node (lf 7010483411371519295630) (lf 1117010369560772760) (lf 3219847) (lf 84671925010446)) (node (lf 1417381) (lf 64328208785445) (lf 954849991749959710) (lf 108862389141536))) (node (node (lf 6198790635083801870468) (lf 12953575583) (lf 17114587327) (lf 1008922877850550356)) (node (lf 102815008792731) (lf 647183) (lf 3547567) (lf 108860778528776)) (node (lf 123705863954577) (lf 53332555767837) (lf 116561319952468) (lf 108861181181966)) (node (lf 11745468561) (lf 1892519) (lf 1116985075893731368) (lf 108864805060676))) (node (node (lf 7527046280383705464964) (lf 1614019) (lf 794689) (lf 1144037459983581280)) (node (lf 88521223397517) (lf 1531287650685304900) (lf 3490133) (lf 90169349013516)) (node (lf 29140078370853) (lf 1826911) (lf 1008889888743620632) (lf 103364830920736)) (node (lf 1396149973103722518) (lf 16913105068) (lf 1116988374428614702) (lf 1396149973103722518))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3825639449) (lf 17047535822) (lf 1008905281906409524)) (node (lf 9961593105863866925062) (lf 11953868501719538221060) (lf 3449251) (lf 1135033563021803622)) (node (lf 846764701413228684) (lf 16443416773) (lf 3490135) (lf 120955675049996)) (node (lf 125906229469349) (lf 105785658228184424664186958) (lf 1144021517937393688) (lf 103365099356196))) (node (node (lf 7158066364012550996100) (lf 1548349) (lf 16712114357) (lf 1144021520219095098)) (node (lf 1677910035) (lf 4899512329) (lf 3244303) (lf 5239505895649074839560)) (node (lf 122606352326811) (lf 16711868569) (lf 3539303) (lf 107761535320076)) (node (lf 11342766245) (lf 794657) (lf 1008892087766876188) (lf 8117288053041151606810))) (node (node (lf 11208302727) (lf 139101174472877) (lf 2072701) (lf 1135014321366990912)) (node (lf 1261038684137005064) (lf 1794243) (lf 3391797) (lf 108860778528776)) (node (lf 18144022470681) (lf 6376087579) (lf 85771571781660) (lf 107761669537806)) (node (lf 12684992653) (lf 2007269) (lf 1116979578335592478) (lf 8191345248612301635616))) (node (node (lf 106507) (lf 17114325151) (lf 8523817025) (lf 1008923977362178134)) (node (lf 1286173) (lf 1827023) (lf 3162439) (lf 8117459179931387346952)) (node (lf 123708011454621) (lf 12839492372788973043740) (lf 136349106659448) (lf 8117459183229922230286)) (node (lf 105564794618024) (lf 15503794345) (lf 878300894926897196) (lf 7305793462074738245692)))) (node (node (node (lf 1335429) (lf 8120639529) (lf 811091) (lf 1116999922052169780)) (node (lf 7600842271574514024582) (lf 8412634141899923931268) (lf 3178761) (lf 1144050654123114616)) (node (lf 990895282853224588) (lf 1540278906820018198) (lf 3342685) (lf 7231817308207136849932)) (node (lf 8412490009117514285188) (lf 9371954918371161194702) (lf 774704907143184412) (lf 1605700))) (node (node (lf 2483134469) (lf 68723570860085) (lf 16443547861) (lf 954870336271843392)) (node (lf 5838725143) (lf 1646789) (lf 3375385) (lf 7231754255613330292744)) (node (lf 122606352326799) (lf 16711852185) (lf 3375481) (lf 7305757406889440149516)) (node (lf 11342749833) (lf 15101304993) (lf 1134992877333479452) (lf 8117414153830718210074))) (node (node (lf 13355835527) (lf 1564735) (lf 16980549853) (lf 1117002668079775816)) (node (lf 101715631349897) (lf 1679557) (lf 3473719) (lf 7231817306008113594376)) (node (lf 10625756967207516225564) (lf 14832853147) (lf 107213659177000) (lf 6051252710184853962766)) (node (lf 1433767) (lf 16443547813) (lf 1144021518340046878) (lf 8117450188125295378468))) (node (node (lf 1171595) (lf 12953575585) (lf 8389599329) (lf 1144031966183538774)) (node (lf 33537051025421) (lf 184724396556360) (lf 3195211) (lf 6051171644292049518604)) (node (lf 123708011454609) (lf 139103053717661) (lf 139647641542782) (lf 103364428267546)) (node (lf 1482805) (lf 126459139653800) (lf 1116987274916986924) (lf 8191345269503022563398)))) (node (node (node (lf 1335431) (lf 12953526425) (lf 8121131093) (lf 1144021519816441908)) (node (lf 9731940489) (lf 98531217785703672605851654) (lf 3178765) (lf 774704907478728732)) (node (lf 18144022421519) (lf 14967038151) (lf 3514795) (lf 87970325725196)) (node (lf 3154452519) (lf 1843297) (lf 878300893853155356) (lf 120958896275516))) (node (node (lf 11074084997) (lf 106115557187741) (lf 2040053) (lf 1008913531800387648)) (node (lf 14429708439) (lf 12175328519692063621130) (lf 3522841) (lf 7305550239107557474312)) (node (lf 122608365592731) (lf 16711753881) (lf 3473785) (lf 8117459182130410602508)) (node (lf 1417261) (lf 1035953273856082082) (lf 756691608145297438) (lf 90170691190816))) (node (node (lf 40134926082057) (lf 4228341791) (lf 2089087) (lf 1144024265844047944)) (node (lf 828750302635278472) (lf 1679501) (lf 3350935) (lf 7231862342004387381256)) (node (lf 106113677910169) (lf 14698569883) (lf 107215269789760) (lf 7231862345302922264590)) (node (lf 11745419407) (lf 196819494158374) (lf 878307491728326696) (lf 107764756545596))) (node (node (lf 1206988890263601156) (lf 869299194305118368) (lf 991329) (lf 1117015865977405536)) (node (lf 51129505521677) (lf 1744981) (lf 3342673) (lf 8117206980551277395980)) (node (lf 1351717) (lf 9298167940976811278492) (lf 810731505138958360) (lf 122056126218266)) (node (lf 1098981675520925860) (lf 16913301708) (lf 1144008872681259052) (lf 1098981675520925860)))) (node (node (node (lf 1597579) (lf 137451705696443) (lf 7852433461) (lf 1116999922454822970)) (node (lf 1234031379621265427) (lf 1646665) (lf 3293453) (lf 8265006121918684200988)) (node (lf 52231030431759) (lf 16711950551) (lf 3359079) (lf 8191075021639542636556)) (node (lf 22542605918217) (lf 6510338081) (lf 878307490923020316) (lf 120959567364166))) (node (node (lf 4764803079) (lf 106115557138605) (lf 16980598971) (lf 1035935129564659776)) (node (lf 1261025489527685128) (lf 1679499) (lf 3375401) (lf 87970057289736)) (node (lf 8191075032088930599054) (lf 1117015867118911640) (lf 3416479) (lf 87970459942926)) (node (lf 12684992653) (lf 1603345245797105700) (lf 963857191004717086) (lf 7231970441589584003104))) (node (node (lf 7379454313395251101828) (lf 17114341567) (lf 140204511576254) (lf 1117009268907638868)) (node (lf 8043492070650799079562) (lf 5302181903) (lf 3178821) (lf 120955406614536)) (node (lf 123708011454623) (lf 68725718556701) (lf 117660831580246) (lf 7231970431693979353102)) (node (lf 12953444521) (lf 16711999717) (lf 1134999474403246120) (lf 120959433146436))) (node (node (lf 7527046286980976582794) (lf 1630403) (lf 14167666970339759095872) (lf 1144037463741677664)) (node (lf 121506572230797) (lf 14832804051) (lf 3539285) (lf 1146892)) (node (lf 55528357437477) (lf 69825498701911) (lf 1116976279800709144) (lf 108862389141536)) (node (lf 1564857) (lf 138553767592108) (lf 1135002772938129454) (lf 1564857))))) (node (node (node (node (lf 1106053) (lf 8120639541) (lf 17047535790) (lf 1008913530995081268)) (node (lf 7600770206283894702214) (lf 11953940559313576148996) (lf 3482023) (lf 1144040762276560998)) (node (lf 990879889489084556) (lf 1098999269653364932) (lf 3539287) (lf 122055186694156)) (node (lf 125906229436549) (lf 140202833862871) (lf 711654512359882780) (lf 107763145932836))) (node (node (lf 872488965) (lf 35738222026805) (lf 16980549861) (lf 900825487919087680)) (node (lf 2080579607) (lf 13490512069) (lf 3260687) (lf 76974940848136)) (node (lf 88521357582479) (lf 15101239497) (lf 3285391) (lf 108861046964236)) (node (lf 92919941079177) (lf 15101321437) (lf 1035913685531148316) (lf 103364428267546))) (node (node (lf 13355786375) (lf 139101174472861) (lf 8389369917) (lf 1144019867797536832)) (node (lf 88520954929289) (lf 1794187) (lf 3359031) (lf 120955406614536)) (node (lf 53328528793629) (lf 14967087323) (lf 86871083409438) (lf 108861181181966)) (node (lf 1433647) (lf 1876165) (lf 1134993976845107230) (lf 107763145932836))) (node (node (lf 122891) (lf 1581121) (lf 1040481) (lf 1117010364661170262)) (node (lf 18143888236557) (lf 14966972559) (lf 3211591) (lf 8191246156226359771144)) (node (lf 106113677861009) (lf 12839492374438441811996) (lf 136352529252472) (lf 8191246159524894654478)) (node (lf 95669055717520) (lf 16711983305) (lf 878307491996762156) (lf 8117459208518689669180)))) (node (node (node (lf 1597573) (lf 8120639513) (lf 137455329886418) (lf 1135006071473012788)) (node (lf 9731956877) (lf 1630279) (lf 3211529) (lf 1144050657881211000)) (node (lf 1302559) (lf 1540282755446259734) (lf 3162463) (lf 7305604284502109274124)) (node (lf 8412526040113556504708) (lf 8265145767599913156766) (lf 878296495806578716) (lf 1622086))) (node (node (lf 4630618117) (lf 33539064438813) (lf 16443416757) (lf 963875882702389312)) (node (lf 10268893331) (lf 13490495625) (lf 3408153) (lf 78074452492296)) (node (lf 122608365609119) (lf 16711950537) (lf 3408249) (lf 8117414146134136815628)) (node (lf 1384613) (lf 123709958095008) (lf 1135014318951071772) (lf 7305793443383040573466))) (node (node (lf 13355901063) (lf 4362592315) (lf 16980549821) (lf 1117002671837872200)) (node (lf 10805780617) (lf 13758931085) (lf 3506487) (lf 7305604282303086018568)) (node (lf 10625756967207516209176) (lf 14967070931) (lf 94567664803884) (lf 7231844330904412749838)) (node (lf 12819226767) (lf 15369543845) (lf 878296496611885096) (lf 8191237164420267802660))) (node (node (lf 1269899) (lf 12953559225) (lf 8389599297) (lf 1026943869671735392)) (node (lf 51129237069837) (lf 5839167571) (lf 3178833) (lf 78074720927756)) (node (lf 8265006124671624773784) (lf 9298167940976811344076) (lf 139651064135806) (lf 107762474844186)) (node (lf 11363716799950966136868) (lf 136354878521512) (lf 1116999921515298860) (lf 11363716799950966136868)))) (node (node (node (lf 1597575) (lf 16711688377) (lf 8121131061) (lf 963872584167505978)) (node (lf 10805715085) (lf 8486466157489772093634) (lf 3195149) (lf 1026906486611935260)) (node (lf 52229017165839) (lf 14967038103) (lf 3375461) (lf 6936696424625011425292)) (node (lf 6912548903) (lf 6510338141) (lf 837755301926486044) (lf 108864805060676))) (node (node (lf 13221568645) (lf 139101174472891) (lf 2039993) (lf 1026926277485690944)) (node (lf 7895918115861830975622) (lf 1695949) (lf 3162395) (lf 8117206978352254140424)) (node (lf 122606218043535) (lf 1008923978503880856) (lf 3506553) (lf 8191246158425383026700)) (node (lf 33538124849165) (lf 1876069) (lf 810734803673841694) (lf 8117306070738196004896))) (node (node (lf 9740205143286557491204) (lf 4228243487) (lf 17114816735) (lf 1144024269602144328)) (node (lf 32437673631771) (lf 647239) (lf 3375425) (lf 8191093033839028895752)) (node (lf 123705863954585) (lf 16846119067) (lf 109960827592776) (lf 8117306060842591354894)) (node (lf 11745468585) (lf 1892579) (lf 1008898684836642856) (lf 120958896275516))) (node (node (lf 95118293082253) (lf 565315) (lf 991297) (lf 1135030260728823904)) (node (lf 51131384602653) (lf 51132995625029) (lf 3391829) (lf 84671790792716)) (node (lf 55528088969251) (lf 9298154428528259072156) (lf 864774700667502616) (lf 90170691190816)) (node (lf 134153036562613) (lf 16913301676) (lf 1144021519279570988) (lf 134153036562613)))) (node (node (node (lf 1335443) (lf 1126004373065261210) (lf 16980582645) (lf 1135009370007896122)) (node (lf 10403111059) (lf 4899528773) (lf 3326221) (lf 9150449837458353291292)) (node (lf 86441664369572614550798358) (lf 15101255833) (lf 3408231) (lf 90169349013516)) (node (lf 31338833158153) (lf 794717) (lf 900805696709787676) (lf 122059079008326))) (node (node (lf 4764852231) (lf 106115557138589) (lf 17114816731) (lf 1116998270033264704)) (node (lf 1261038684137005078) (lf 1695939) (lf 3408169) (lf 90169080578056)) (node (lf 8191210140627843104910) (lf 1794139) (lf 3383707) (lf 90169483231246)) (node (lf 1548461) (lf 1876195) (lf 963877533244899358) (lf 8117414157129253093408))) (node (node (lf 7379454317793297612932) (lf 12819325087) (lf 1040509) (lf 1135023667417153620)) (node (lf 8043618172539944263818) (lf 6375989263) (lf 3195205) (lf 7305793433487435923464)) (node (lf 123705863938201) (lf 12839492374438441861204) (lf 123154967126112) (lf 7305793436785970806798)) (node (lf 12953444497) (lf 15504023721) (lf 1135014319756378152) (lf 122058944790596))) (node (node (lf 7527046286980775231620) (lf 1728707) (lf 3162371) (lf 1117018065000661092)) (node (lf 103914654638221) (lf 14295916741) (lf 3359063) (lf 103363488743436)) (node (lf 55528894308389) (lf 53332690001951) (lf 1134990678310223896) (lf 120957017227296)) (node (lf 1564823) (lf 17114652879) (lf 864790093830291508) (lf 1564823))))) (node (node (node (node (lf 1138821) (lf 4362543145) (lf 15436726446) (lf 1026927929504596020)) (node (lf 7600842263877932630150) (lf 8412670172896167502018) (lf 3514795) (lf 1135043454868357240)) (node (lf 990895282853224602) (lf 1761367) (lf 3195229) (lf 5903651734897633214476)) (node (lf 6641602578041397330052) (lf 140202833862815) (lf 756690508633669660) (lf 108862657576996))) (node (node (lf 2483101701) (lf 35738222026797) (lf 16980549845) (lf 900827140743299136)) (node (lf 5838675991) (lf 1646791) (lf 3326223) (lf 6051162634893771505672)) (node (lf 122606352326807) (lf 16711950549) (lf 3482023) (lf 120955675049996)) (node (lf 1384615) (lf 123710025212065) (lf 1116978478823964700) (lf 107762474844186))) (node (node (lf 10134610055) (lf 139100905971869) (lf 16980599005) (lf 1144021520621748288)) (node (lf 10805780631) (lf 981897982156226698) (lf 3408183) (lf 122054918258696)) (node (lf 53328528793625) (lf 14832853203) (lf 107212988088350) (lf 120955809267726)) (node (lf 166030416928806) (lf 1876133) (lf 1135014319085289502) (lf 108862657576996))) (node (node (lf 221195) (lf 4362575905) (lf 1040449) (lf 1135024763170685014)) (node (lf 33537319477275) (lf 1695887) (lf 3227975) (lf 78074720927756)) (node (lf 123705863905425) (lf 139103322218709) (lf 138548129915004) (lf 87971265249306)) (node (lf 105564794585232) (lf 16711983273) (lf 1008900883859898412) (lf 8117459212916736180292)))) (node (node (node (lf 1138823) (lf 12953526453) (lf 2007157) (lf 1135014320561684532)) (node (lf 9731956873) (lf 56630687899719) (lf 3227913) (lf 1144052853146370172)) (node (lf 18144022454287) (lf 14967038163) (lf 3277151) (lf 8117261023746805940236)) (node (lf 8412526040113757855876) (lf 9371954918371161129118) (lf 783712106397941788) (lf 1802332))) (node (node (lf 4630814725) (lf 95509714830349899516968988) (lf 2039929) (lf 963877535526600768)) (node (lf 10671562903) (lf 1646729) (lf 3473689) (lf 6051171642093026263048)) (node (lf 122606218076311) (lf 15101141145) (lf 3424633) (lf 8117450174931155845132)) (node (lf 1515689) (lf 6913040483) (lf 1144000076588236828) (lf 8117459189826991996954))) (node (node (lf 13356032135) (lf 8523358271) (lf 16980353213) (lf 1135017066589290568)) (node (lf 12416458905) (lf 1810637) (lf 3522871) (lf 87970057289736)) (node (lf 88521357631633) (lf 16846151899) (lf 98965711314996) (lf 8117288046444081840142)) (node (lf 1564847) (lf 1892455) (lf 878300894658461736) (lf 8117459195324550135844))) (node (node (lf 1155085) (lf 12953559201) (lf 1024097) (lf 1026943873429831776)) (node (lf 51131384569883) (lf 5704933395) (lf 3211601) (lf 7231763265011608305676)) (node (lf 11208532131) (lf 8265136760400524181660) (lf 702645114081869848) (lf 108861986488346)) (node (lf 1387172460663054372) (lf 136354744303784) (lf 1135001673426501676) (lf 1387172460663054372)))) (node (node (node (lf 1204363) (lf 16711622809) (lf 8389566549) (lf 1008908580441292858)) (node (lf 10805715081) (lf 8486430125394151096454) (lf 3244301) (lf 1008900884195442732)) (node (lf 52228882915343) (lf 16711868629) (lf 3391845) (lf 7231844329804901122060)) (node (lf 6912598055) (lf 53332690051105) (lf 878304192388087836) (lf 120959433146436))) (node (node (lf 13221601413) (lf 139100906021045) (lf 17114833147) (lf 1026927930309902400)) (node (lf 1253401) (lf 1679555) (lf 3440927) (lf 8190993954647226564616)) (node (lf 122608365592719) (lf 1117015867253227672) (lf 3187075) (lf 8191345237617185357836)) (node (lf 12684992677) (lf 55531981545509) (lf 864777999202385950) (lf 107762877497376))) (node (node (lf 9740205152082650513412) (lf 12953575611) (lf 17114816703) (lf 1008922874092453972)) (node (lf 85232590831888008332066826) (lf 778319) (lf 3440961) (lf 107761266884616)) (node (lf 106113677910161) (lf 1810525) (lf 109964250185800) (lf 107761669537806)) (node (lf 12953444525) (lf 1892551) (lf 1026927928699289640) (lf 122058407919676))) (node (node (lf 7526974222789667537028) (lf 581699) (lf 8120967233) (lf 1135030264486920288)) (node (lf 51131384569869) (lf 1531287651155091538) (lf 3473749) (lf 87970325725196)) (node (lf 55528357404707) (lf 9298167940976408625308) (lf 878307490654584856) (lf 1310752)) (node (lf 466967) (lf 15302492332) (lf 864786795295408174) (lf 466967)))) (node (node (node (lf 1597587) (lf 137451571470490) (lf 16712114405) (lf 1135014320964337722)) (node (lf 14161240211) (lf 40136939708425) (lf 3162383) (lf 9150593952646429409308)) (node (lf 88521357615255) (lf 16711868617) (lf 3457383) (lf 8117306059743079727116)) (node (lf 1333096278779019300) (lf 6510321697) (lf 954848892238331932) (lf 122060555403356))) (node (node (lf 9597689991) (lf 139101174472885) (lf 17114816699) (lf 1116999922857476160)) (node (lf 1261038683667218440) (lf 1794255) (lf 3457321) (lf 1114120)) (node (lf 8191210140077751713934) (lf 6376104027) (lf 3309953) (lf 1163278)) (node (lf 1417357) (lf 15369789605) (lf 1008893187278503966) (lf 8117450185926272122912))) (node (node (lf 7379454317793767399558) (lf 17114325179) (lf 1040505) (lf 1144030862913814612)) (node (lf 8043618171440365453450) (lf 1695943) (lf 3227973) (lf 8117450172732132589576)) (node (lf 106113677893777) (lf 12839366271999406669852) (lf 123158389719136) (lf 8117450176030667472910)) (node (lf 12953428113) (lf 16711999689) (lf 1144006673658003496) (lf 120959567364166))) (node (node (lf 1171471) (lf 1859779) (lf 3195139) (lf 1135032463510175844)) (node (lf 121506840682637) (lf 14832804037) (lf 3408215) (lf 107761535320076)) (node (lf 55528894341157) (lf 69825498701855) (lf 1135014318682636312) (lf 122056528871456)) (node (lf 104465954029718) (lf 17114652847) (lf 878307492533633076) (lf 104465954029718))))))
set_option maxRecDepth 524288 in
private def p13813 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x19020fec5e708d617ba09ec259027104ee09d81fd0279135628f84d48167098c05945558ed603b43c945418852114226ac06d00d2135228fc06d00d2206440d44d590321dc2216c2c5057601b403481050206091c1b6421984ae086209fc42d047e0d9c22840b380da01ac059813e89871404257c5270a3d12b629d84ac895720342554485858a0aec080836e87cb12b4190c53b0985089621f845a82b3122426281f882a714f428d40c1817a07e43fe84aa815b03042ec8153015a05642a440ad86620c8c2ea847908de17442ed825b086e02b422d415982a610cc21a82bb00d601a4190809902b2175423c85d103ba077c11283db07ed056600b800f063605ac1d581590ba202d423888270bb620a40f1433381e61d9a0a9c06b00d2177c23284670baa174419883210a9205ac04c40c18182054c34584670c7a208c2b1415380d601a40a983e506661214233863106620cb42ba83210c4a026402983a902b21ae42db448580d601a433c8331065a0c842c086530132014c1d481590d7217221f2c47908ca1912199c55108ce15aa0a9c1530662208c2b584650ab9054e036806b00d20c840a9809902be055c0ef826b02d609bc10c833308ca168c2df85e7090a185a199c06d0b5e17242f984850c41054e03680690a8215ac232845d0aba159c196855500a6054c0b1836905f7091408441538a861aec1d4815b0d721512060c15305f60c84060825b00da0ccc1f2826f043218642b1815f02ae077c2d385c30bd6121606a822d0f490f960358069095d0cce1ef83e5057608940eb83f6844b0b04203415385f60c8411280c104b60ccc0a986490af2014c242806d04de086430b855d02be055c2d185bf01aa1b22242c06b00d202642ae4153890a10dc0a944858582121420382e903ba155218ac017001e0c5426a448584b6116c219843506420f541ff83d9090a005c007840d03fe0c3c26ac12701691216237806b00d209cc04c81e50486159a199c67105d2192a190c00f000e203a17dc2250182096c007800704260c8424280c900b6077416082fb080d0c8612d8333064219c4056846f08b610dc343448581821214112825b0ac60c8c056845b086e15742378566890b01ac03481650131054e23782e90c9d02b616282c100da01ac00d8019001e001c1c680ad02a604e2112c0c104b601ac0348225065e05a4109833107da1214257c0990ac5121606482fb87b207fa112c00f000e203c060806b00d20bec04c8225074a158c17d832d090a12bc034806b01321502257c06900d60264408806900d6026435d8542890b01b40348104844b01a403582fb0132096c036813d04490bee0b583a902b608962b1832d0a8215542a280530d71030616282c10036005c40981410cda0bec1d486d301820cb418c83250c7a15ec33282f108e2081c0538687086e116c125826104be101c1ea85f90c3210340c9842903f2182426282250912135413440c1902619b417d86d307520eac412843508660c9c18d848501821894238864f105620b2242c485002e003c02986250aaa11c40ac864f016a20a441381e2890b15d440e847103c620a42be40c1828220c423885750c5218b410480a705da030425584af0912121427e84bf0616068414781930c720ffc2fb4831905620c40f4482b802e003c0ac80b5104e078c41485c50d7301b403586ad0d8e045c35c482784c2072c0ff48258c7a0fbc2388687086e116c130881f87e2078a369c1670662158a336c00f000e0abc066805c85f720ac21b8827086610d440982c505820aec00d8017104a078c414840707aa0f7c1ed840d05f60bc41b78323049207d40dc866d08f2207a336c2bb000e006c14585790cae19b43018649050205f4369482f85f61032412c82b086e098422d81cb086a0b141608825071a0c540ff4825824e07fa40fc2e90c49204e4098261103e209c415843708b6209416282c100da01ac0078007055e0174064832302720e32412c06b00d20264412806900d602642a8481f902601ac034800f000e20bc21a843306620c6c196805d013207a440f855108e201a40358099074a20c64148566905f098403580690c7a11c4343843708b60ffc1d283ed07d20abc2128099105b20a40f448139026079a412c4790ab9204e0358069001e001c04c82af00ba078c412882708660cac4098829105720ac23c846f0c8120ae31884710ce920a621b81bd08a1209e31e84790ce1209619883ef0c7a11c41f8868690470b04410c1dd0811207e036806b002e003c130813d039602d40ff481d8aea11c4233857d0b0210dc130845a90371d9c07986f49033205c37b80e90e05205e07680e50ef91aee03680690d721aec07286a48713121c258413f871204fa40ac43f0819204e16282bb00da01a41b6836f0206092412281e29023014c2aa480f855e0172406c53d09f91b4e02986d2843f10ec10f480b84b6116a26fc52909bd1fce01b87f2852f09ec14b480980d200dc1668078815b02bc056838d058a008a403c06b010d201624c85098a4a1422401c34d081920061a882c680e7018c03947ff80ca020a271c53709c51ff629e84c48ff700f404147f584c610dc3fa47f98926127e29b849e818b03140ff44b58a6e12d23fbc2ed06111fd61c3845a8fe70b3414547f1875e0eea3f7c1af034e07fa3f6c3af07a1) (ReplayFast.packedGroup 6 0x1c4141813b893a134c270413989ce14a425141118a1a14dc27641098156016a082c0ed0ed9040e1de840c81a706f41fb40af87c2100a056c415040a07b2050c261080d006605684730031016e20987f708620e2427e4019815e028402d8019015a175406981fd0426096c1398223048608fc23585e681a702b402d851e815f016c05680af0b9102ce0cf81f90ffa12ea057c01902ca016c05684730ab9028602d822d0159016e00c80ad00da01a419780a102ba04141b4805b016609a202dc06900d6016c04c854f00d201ac04c806d0206088c2a4821904820c842a6405b801e001c028805b090a1054216826903ba09440c983368143006418e8329015a04ec2c3859f0b42082c20984310a56122427e80a106f20ea43fb813901561612050c0af00320ca409d859f063a168417680ad0826161c10584310a5a120427a82f90a56122427e8155063a1684194859f0142034a057c0ad0276161c10580190652167c20984310a56122427e831d0b42033c109813f0211028605080c7015e1fdc2c281110905034e197859d0546034a0aac0ad00320ca409d859f08260c742d082ed0b0e082c218852d090213d417b8357019a0eb2069c0d30d7205542c2413b803202b409d816902ce11d42a8413b80320c7419480ad00da01ac26a8357074a04ec11085b30b7216ec105841302c5088603680690906044438280e50ee50446036806b022a044439c416385da10c417b852d02b714ec27a413f8272161405587f706f20e042d78437101611d42cc413980da01ac09d80af070e04e42d7825908c61662084c5ab08da1662059c06d00d2058c11e8102803302b40598019021211a4347413d860202fa084c45f0159006605980ad0032117c2c0401980320424056820d082204f40a0816b02b6153c20a8545014a088405e413d821204f40288019049601b4035806904a60db41d28099027604fc2a2436d80320424125813d09aa094e028806b00d202642a1424b86d2058c129413d80320424056820d049611dc230806d00d602fc05080a506da04f42c2436d80da01ac007800709aa1aec1d2805d02760c641b644778282030a125c0ad041a12c4243853504960bee2098430849702cc05682fb049511861b48252882308fc107840f885207d217dc4b1090e14d4056820d021202cc00c842f084e0c9422f8431082a0fbc308823f041e0f1c0f9425380da01a417d424b88be197a110c4b1090e14d42184109816602b4084845f0c89042623a80ac8167006405680b3086e04241d583a506d2135c40584bf08ea16642ba813f8286120a084c0ad003202cc036806904960ea423a813f0ba2094c084822084a70914110c4d50b0d04fe05680190166092c1d4838706f20e1423a813f00da01a408284d50b3104fe21b841106da103c1108427027e11442da8223048a090c129441180da01a4208810909aa15ba208c223047e090c2b983210ae1103e21b806b00d2003c00380a50442109c192813f08a201741118245048602642a7825389aa0c842c5422184b60884105840f048a08fc2088461082a13541ff82530b49103e21b806d00d20424228840f086214ac24484fd09aa167c3fb85a088c301a40368105047e11dc208c4d50b21092e21b880b08b6092c1318261097e118420884750ae9118623a85d088230294106881f08ea17dc31a81930822118225fc4750b6d120e036806b0e761dfc205c1170ecd094e0ca84310a56122426284fd0a3607e41e8840b0612185412985ba871314f429540b3816602b4134c46908ea1902128c20b097d08662b3846d0aa102ce05680b304d2077419b40b384b608840568389041a11a410c85db016609440c981c783f2132424184c1038d135e036806b070e04ea110c06d087e08821c4c38901591216234860c88ef083420a84d50b1e16542c2819304a20294230c1f9098a12242958430885b11a42ed438988d215f21b6c0a7014a16ea19bc4690bf509a62348566803302b400c85c30a6502ce05380a50cce02cc2e240d586b203543b84019815a17240568019045b11a42398674843311a430e4019815a006410c8223047e08b419084730c0508b62bc80ac843311cc10c422787ee087e21284508433089c1c482190c2e087c2ea42278432185c2ea806d00d2042410fc5a3045a117c23486790cea0c8421b85410c0507f622f8678803302b42b580ad085e07f419b82bb058a0db41b7806d00d2006400381b3043e040c2168223048a061c2ec85a708ee17f42e885750c8a05e40598775028e16da10fc2bb058a0dbc10f84610712176210fc06d05760b141b68485043e050423985d50cae19e430b820b082602cc2df82530ac618c4113826909ae120c29784308ac70aec162836f0713057c2ae4301871214d20fec0ad060207f42b145d988c2118c31845c98a3e170e23980ac8b4f11ac2ea457988e617522b1c56b0af2158c10c84730b4d086603682188b4f06cc00c8007030e175430b86030af705e411487828af311cc28f456b88e614ce2f3851f03be157225fc1a1086212fc29385328ac7083c0fa41fd889e07f228fc4750c6111ae190860283fb088c16282bb06e6147c12081fd08d608f42b1446b8baa11ac2ed45638642180c235860c8643082c20a817903db10c40f683210a59147e28f867508da18c228fc46b08ee)) (q (ReplayFast.packedGroup 6 0x142a061c26d03c502ee05587f6809f030c0fb80ba809b013402745318002124a297c2a300720b642498497093e058c3ff808100ae147c05282550326082406040ff81fe0152296c2ed05ed0a5616f82948427084c139422f82f605f4117452b85460baa28cc2db0a3114a616c82ea85930b24143452783720fe2292c029077e147e151802900a912d6016807285bb0b643ff4001896a127c16e8000827700b409d415d805a0574141451d8072015a14bc04d052d146e19f82d705650dc624b836d09be13bc14182eb05e60e4c1b84377807a0a4a1b8c37105720dda144c02d08c506ee018828880f706ec03d4519807a0a42059c0250072097c040823d00aa095405281930165145e14e84fe8a2713b4175451180760a42287c02d00e10f96173880685130b4c14441ef83de0f9405f450d886e0e161c2880a887310e41634507853a0baa10ec2570439044608883828a0710dc22d4483868a0b8c16343bb88860fe20cfc39d0fa904fe0cf8483077502e601d802904ea123427284ef00aa0a4417580b907360524038813f092e056c26f8419050912f61ce82ea8907120c25e44a38946059427f44a3804a118e079807081ff118c17540cf81fe1352063c0cf018e07fa095c4a309150216172812b010913ce25184ec891f123c27944ff873e0baa231c06109e5026e001809b08c513f617c80e089f311f427842e182560b82008c01100b9137621d821c859b06640f242ad807a0b6c0404035855a00d2068c0df09ba036a022c04501a10aa615383008513024c03cc1bf00f100de01b82cd05fe0aac14440d185520c02064c0d1019207fa09bc2810c6d04d609a813703fd032e1cb80ca89ef12341b68494830306040114049808e01240ff43cd85960f32242c2ed075e0bdc1dd848509ed056e176830905ee056c27f41f3884610d40f944f580ce03821f0c27b07c1013e02781fe89d70b7408a808089cf0c3c17840e5807a0b6c08780e5082702043fc807080db01b420944dd84ba0be21e6c3cd0981136601c8054827704ec038430185be0c0226bc3d707d513561698095037e01ea01ac2cb006904ee09d828489a70a4c0e283cf080d1346221835c899f0d1c16344cd84f20b2c16344cb8332015a25cc2dd0971132600e818a82730a4c09c843086a709041c4823c824b0d4c206408781220b840e880870252049411287ef04e2079a263c3af032a0f4420c851d09060eea262c2cf07e60d0e2258447068e0d0c206436f859e0f0c1de834706e60dbc223882e898306e41fb44bf82aa058c258c4b1048112e608b8080806b0f1401a404183720102216c3c5055610b2259c095037e2022152c2a50515040e1e1810284d709ac142446d856a0fda1afc4af08d90bf6042804703fd09ae1da83f6818b0bf4181840c808300cc04b81ab03ca09ac0f481cb018a0102065c33f06bd031606580c484c3098403844b1805a0a7c0c7817b050912b61e383f68953109c22844a785960f141fb44a3893e020214ac3d70529104e1718800877f104c142417182e20efa24ec2f306bd12560128070847f0b7c11f405980720202020c04100b10efe1df83b387aa0eca170c09103a20b9c044425f80721ffa10dc2e10096022a033c43f04be086a000c11700ce0004040430187ae0a5a059c025016504fe031813e81af0b8c180406780ce035a141c27505050a1613a8284852709dc149408180ca0202148c277052101c60318070845b0b7c116449189b212ca235c53108d5123e26984a6856714e415940038a72000a244c5130a05121e28984f8890b149c28c409b8a76026a241c53b0a2d1206288853e88ff1444268447d8a52139a230c53708c111de29b850c856713ac15941f9899a07e2236c4cb03f111ae26481f888c7131c0fc409b8952026a001c47f0005118623e800288630b6c03287fa806b00d41454315818e0c5206ec06d01b9037e03680de81c301b4070429984f60a6214ac27b0529022e035808a81b701b406d42f184fa0bc203dc06900f501f6034807c851309e414443b384fe0eca143c279050d0a2e13c828a811301ac044408580d6021203cc06900f101de0348076810f0b9c043442d84f21fca20ac5250a1d104e0aa848c87c30b7c163434786920d1a041c2e703a2101a020c2710081017e04b82af00bd010e01e806504ee123425084e500aa015c04080830522029c12a819301650106020804284d709ac0e781e683a70f3c1f54043808607fa059c23d00aa0824059406189a6124202fc0cd0362017c0028060831f00ec11e4189831e002c0c4408780d601240e98086868f0d1c20643c983f2136426743a5874a1c5438480e90e590e961d280e501e61eaa1d2c7bd01da1e821c4c48d06db14e424a434384fa0b1a19bc43d08b5039e19b80f101ce03d43874337866e03dc0778706866f1c6407587a28027004c0c5432f84a213ba194c26308b50c7625684f4860311641c742f98876086a134c27f08190986269849c84a7149425c42518a72141a125c279059a00dc1e4828a84830094039423f87ae101a11ec02500ad08b61eb82a5052d04fe016813e802f005c00482d300f90896092812903fd08860ca87ec8433097c11241fd82aa13ba0f6c02d02d301cc1758165893a134c27941638a52123a06bc343022e035a0aec13b00e5055629c84dc827f) (q (ReplayFast.packedGroup 6 0x62207ec2a707ae0fb203dc0fd00f50dc61678482854b0b2c1e282a4863b0f1418e42cd805a04ec03980e306e1056e014815a82870b2c1e283f2825701bc16c8051004a0a8404c8143059a0bac0958494859b009416c8493092e127c0b182cc8a2b0a8c040450786da055403084b089ef0bcc11b44cf875a0cd2123c1bd035a0f1c130824703110f0e1e184ce86cb20141b2447f80520a7c039836d0171112e20881e282b700ec14e84ef09da13c40aa84e302c60a142a68057076a0f3c0cc83e8815302a40ad4389876a15aa18ec2ab07d5034e16583c501a508de16582ab0a7501e61698078846700fc36b422f8bc605f42f442258fa606d43e241ed873e0e5438d41a38aaa03ac07b8770811f00b40aa808e82cb059428b419f8312073411b418f8352068c0ff414584660382047c285076a0fd2040c73f028a02043bb808f0f1d0206040854f028a1cfc0c7802d00e60db427785670a520e8c022877a831f15bc06040b3837202ca0b6c3a302bb0b54283414580be0202060c789036a1e02040c0810182159c18e802d00e60db427785290d860e6428a40c1810205b435681450e82057439d80f1018105760168073092e137c14283b50e820574179819f018300b4039849709be0a141da82cf0aea06e439e83f30886063c0608744831f00b4039849709be0a140b1849b08fe0b540c781ed08f208ba0cfc2cf0e82038c0758739069615cc1ba801d013e112c22383b3081905b60168073092e137c14283b506da13bc0de8563028a14a418e839d0d890516016807306da13bc35687470a860e743a48345071102ce0d683c7044a0982040c73f010200b435f877702860512040c08102da1afc16c80b30a5213dc0cf80f70f1d13de0a0802d0a4905b635f826f05b206cc01684f701c605b414180b30a520d643c744f785b213dc24a81990926078c24f854481031afc0a081b3010114962978494810300e416c802d0aea0ed4142852509b6138424f8061010214722bac2cf07ed02ce01680b309dd096616783f5025209641b9438986261d121a2c2d50a560756277836d068905b601c84db09c2137c24f806109e205b20c9c1bd03e503061c481d5047d0206104803904be02040c980c088a310742284097836206f404b42b1873a1114158448785aa121a2b9c0db01be048417c83f283a70ed40e94567805a01cc24b84df050a0db4277849309c6127c0ae80bb0a510c76120802d00b214ba060c0a504aa030205ec2f7063a02f229fc44506c9096607182588a5b0ed417e44d98ace0ac20a2c3a30a5104ae0a28149025505b626c82d90a52020405b839302d90b3628e82cd04bd135e01c851d05b20b343ff4405822a0ab21bbc3cf080902ee1bb8519055a10c40cb87ed098602ea0f3c1ff098e079c12d8408898f072c0e781fe811f023c0b2c165051112fe07986c4828f029c0ad405980e60db42778493093e0b641a48059028e14a20f8c4e30925050e16c84ef09da13c41b6849f02c6125402c814309b106de0db81f0825700e4095435d867e0d7211bc23701bd02ce0aa84ed09e20a1424f816301650e2615384d6869309041c484d8824b0494070416d821a05b2194c27b07c21024241834906510e5e1cb853e846b095c11a82f8874f0a7c0c7434589de13c425f84c681af0e9c1a280d68a430ffc1f445058a0a124405e4487807600a42908056844314b424382208a9310d40ff45218a220a4c28f80a70a4110160e28404861f0c3c20644c780760b5401484ef09da13c40aa84e302c60bfc142850b098e015a290c7f70986088228ac3130d8d13260b8840c890f121c29041538fe21fb40a9851487430abc2a4433385461b62138c09d01c1052e1d082670295061640b83330ee106060c28180844b062420881e8839b002426441c9868203b41b0412985720fe2023c1b9078e011a044c77d01ee1de2023c09108da011c0e481cd044a09c40d781e8808f0244403808903ca011c0944571812202c22b7c1bd0ab9133e16784ce819703cc065456b859e0fca1e5c2b507f10bf62a8853883e306a40f842b186c20d94158828105d504961aa812483e307c40c44225844a0bf2058c1d105ce0f2c20481e5011202c413187ee83fb0a140fe85428acf110c1fa41ef840607ba28bc2d50a2d149615185248a9f06e42a744ad837212b21bbc2db06ed139e1a684e68ac7113c1fa455d859e0f9204bc09704de07a22a8c1fd0509153e16784ac81430284201451f8076147a2a6c2d50542142a2a4c0c900b915160e2825e8a870b5c1ca82ea86270c4c15382948a83012c154453985ae14e229fc33f06c109a613e826884970aac12542cd838a0b3229ec3cf0a1508f61e2823c8a770f14143453987360baa06ec10b01b9023e16c84fe807f00fc04783ca8a6f100416343a581ce0e9205dc37d017513de012803909ee015a12cc3b50275084612c827283eb08440fa44d385b6134a1f2c44f07f1008e2af855d00450cbe1978360825704ac02a43cb83a20f92009c005002504a609487ee8603012c18043c187960f0420640b985aa02e229ac2b907ed14ce1678483066e0b1a0e0c3c705a607041fb44d3807a127c27184d30ffd01ee169807a85ff00a41518282859300b4141423d85560bfc16440b3807202cc0bd823c8a1700ec1494261878e0fd20fbc36104c2) (ReplayFast.packedGroup 6 0x77c0f085f104560c82107c2b7041e0fe2084c04f04fe09f421f881504320e1c1c2842b06f2171c33481090cb9083e0ef8020830b013c3078159041e096c010850502d609cc11d818486430c842ee436786ce0dd4326802108ea0daa1bac3750caa013c2be865086eb0d9c010846706d70784313436786ce013c328436786ce193401082bd0afa195423388210c4d0d9e21783ef009e117c328865506b710942aa41678cb61934140867c804300840b3855306b611d42be856486b700842a984670ad90d16214840c849f10dc228424d849e09343114329867618cc239863e84d309a42c241db88ca117c339402183b60084232855e83b7059c0ed84270aaa15b2010c0210ab2059c185c27904fa0c161b383048463091415b827f00360af41a1810a83b700842ac405b884e1552011c45f08e619ea010c16704fe0084006827d002a007c118843700b6008c239840d083a159202dc16704621fd42a3850d0ab602ac12d850306f210dc0ed827f04fa103420e805b0ac908c627082f3057a15b4232855f08be1594196823103eb0f6c20141db8a960bcc15e81db080e0f741f181f485ef117c311415982b2013c32140bf809e02fc348429f86fa19aa02cc14100b102e614f80b884d30e4c2ba4265805a0a12027c443009d075614f81d4845f0a741a2414b85be0ca202cc07f00b103d607a814a82cf15a4027c469009e15940b382b703be0fe20fac23109c1013e0fa832702ce085402780bf09c20c3412b827304b609a420f832d0b0d05fe11785d70b9e05fc2e642318ac2155c1408558840715e432c41f5809e059c10a80bf0462096c0ebc30d04e5059e1b5815909c211bc319832706360cc4196862b0c5e15dc313828105da029c31b83e707b6159c2e9863b0616065428084af07a5013e0ac81d70b0205640eb820303ae05640fa83270c56105c18d862f0282138416182b70b360dd41ad81670c560bb413d85770f360bdc27d832d0922189c14f804e83af07d415b82bd030a075c20383db07e508c6237867a840f0a8c371420382c2154a0fac46902b218fc1018504817f02fc0fa420382d615920fac45f08ba1a2205fc453040e08c4193826503ea117430784e106360cb419886690ca215fc14082030cfe0f9c1ed85dd0d06014c14780be84cb117432e423188ba119433b41f58586108c1348441046207d2103c15908ba190a0acc15908a612220d0c65d050219fa0acc26506d611c4348827f04fa162c1f3841f07b6177440a86830ae6081c0ca861f06360cc412686690afe029c0ac84bb03420cb4219458b88e2138433f8573065a194414083270cb9161e32a8681050219822bcc2810cdd15d62bc85748b0b15e4319458188de18ca2bec41d0aa915ce238857282cf059c2a9457988f2119c33d433b88f20cea2bac4650c8d15ce23c86768843119c2d841a5858610840d24077856e003403b81df00f90e1e1c3821881e303c437f4305884e0c122b5c60b08be184a117c22f02f205ec30345678c860dac1ed846f0c7618cc147831b0c5d10ce21986508aab10dc1344043804a0a84120836d008513d627a84088a7f0e741d187be84af0b0c10a825704e51416282867308d219da282c46f08e61a22270c2790f1512a62fa845f0bd9115e22b846708ea1a32244c46708e21a4222bc64708be18fa219c0530afd0dae1b5864308d218fa1b5c47508e21a2219dc4750ce504de09b862a845708a411585f0861b0adc0de84e085f70e7429f41fd80520a8c0fe427186c213ba12ec457081108e604f83c0825b047c138410587321e7a078c1050f2d0226044812d01e203d4381420d86d612a2044c0890ded04b6106812d06761cb2106c0890e2904f6106813d05f5036606c825d047107e60fc848906190126024808a867703d437e4335805606d4039430f86760cd4219830e868f0b3c13483470a550f0e29582c5858a0afc1e144e187f21126224844d04d1135e16a82a109fd0eee270806109b6127c26b436184a20eec1b044dd86a2036a255c2e309a6136a243c2a30a86138c24343bf80520efc28e443d881210f4062434b8892103203ac16100ea042a0fac42303e902fe05382ed061612ac05f4239847213721a4c44f0aa907de22181f6834b09f413c82b706e60c120c2c2b707f103a60c280e90e4d05be019816e81d31bdc07486f482df06940b742db8d2a05ec34942b985a60fca0c5c2b505720e3a0b7c16f0315068e0d182db0df90c263f783ee85b7068c37a80ef0e0508760128348841710ec10e405b8416016a07fc2d500520a7c01d815d01fe13bc27684f102aa138c0b182830a22015c17a80a70412141418441398142140a07dc03d05b604e200bc2d101f60d2c0df801701a20fe229cc2d909b6137c24f84e309e214c6156851906fa0baa295c06b05ce0b1a247c2ad091e0572279c12b01da14c2275c539091e13aa096c0f30f25035e09680d684c306e4130404385b6010a05cc165017111fe16c803909e614aa09cc409080607141e7813887870ef41e142a58a7611fa116c22d000a0a9207fc2d5054203fa19bc40301420cda2b1c29f09a5134617984d08aab04a41b9454581da1252095c0ed00e1016601282a1025606cc02c453b85420b54251425784b6095c220452f85b2097a292c03f0101120e15185510a550fb60dc81ad078e)))) (q (q (ReplayFast.packedGroup 6 0xb141ea82b90272100a021c4e50a0e13a200ac051008600543dc82a10ade014c0448081009e08f401382d505421eec0da833502d2124c02d82c109a5013e150804e8113010c37b405381060f54011404f847a013a028c043002a1ee401d82a100a20f1425381b3037a050c04480af00a602b4058824106a6124c0cc807509a60ff412783e8816307b438c40af804e0b5415086e90e9e0e740b44051808600543dc82a100a206cc044804f00a602b4057839503da02043e040af8e3202043df40ad804e0b5415081690a52022c38c405385aa0a8417184d3092613b4029408985aa0a8404183cf0a9a139423e836d09e2014e12082eb073a1c62028c02705aa0a8402880530132013c1dd8089076a0a143df808b0a7e0baa044c02700760b54150853507ea11b426980fb091613b402b82eb03320e4c0f281e90396073c1ff852107d6093c281831f042a09141c681e7025e03a416d405380760b5415081d105ce020c20483cf07b2153427284e908fa0db40aa806109e2015c175819903c6014c1fa83b5050a14fa029c25b05ce074421b845b009209b404484950ded013e37480810e99010e02780370085013e021800d037e0b440348015004e1ee416a82a107f20fdc1b88425088e0ed41de8347009e0bac0568053004b0a8414283bf09b6066403a84d308020092056c3990ea1013e0df83f7076a0fe403482a109de02340aa8285009d02ae1be851081170194013803b05aa0a8413b84ef09da13c424f84e302c610c4156854d0a22015c0cb82550156067423583c9096e148c1e883b10566146c1a0811c808710b43dc801500d2009c16a82a1037e0b4c1fc83f7076a010c045804f097a0236006803b054213b427884d300ea058c15f82e30a6e10dc02b81990049022e01382d505420a1426f84f10979013e010874c808706fc16983f7076a1efc14280210e9e12ac29c87c2804b202c0f14015804a0f3402780250f721c4400a874b008601f60d984a6802b013c38880250f72020c25383cf03660052027c04f004901d601d849f09c60b741bb854c804b00943db4049826a0122012c02500ea014403b8099016501de0dc83ed04c206b40e8844a804b01d401287b900760a84388808101060f3c1ea854d003e008c27287b506da055424a8359050501d60e087b280bb150c1ca827080b700341b8805387321f02027c24b0f65009601280290e2d008e00682e700d60b3c1e184c48043023405840158a9a07c4120400d89c2003400a8158803f0b540ae84f90525006e16a815b05d50056107800d801a005402782bd00460f7c201400d801a013c208801a801b013c00a802105860af4006816106d20cb418c801f075a0e44029824508ad014e06c87890ad612a411482f70c35007e1b4824900e90036027800d003700541968456801b0b0c00f800d046a037a006c015089200840b5807703be15ac254820b0042077c15b800d00fa09fc00d82bd0f120d0c07382290b2d0056027802105860adc13f801b002a0af400f830d06b60d0c12783f703be06fc0ec806706521fd4070808b06520084157809902c2068c2d484750b35013e027805d00b60c9c029802102d60af40fa817e80bb016c13d836700ba014c01082bd015e07841348157015a0c5c17481f5040502be01082c3057a0e3c0ab826880bb016c0068015017e017415e80ae817f0334029404f80b615f40ac82c3003e014c010815f02ae036c0b5804f017e171c33b85ad05860adc1b9805b04fe09f40d281a10cba205406a861e80a70adc02981f307f1014e02d8021057a107402981dd0aaa1022029c1d700a6061402d405382ce076c09b805b06ce0f9c1ed84490afa09a4193843504d20c6c16182bd04d20da41d6839101b20de40848107025e04cc0ff819103d615dc317862b0bfe174c2f280a7083605e402981ee83d7093423386850c26160c33585e10402029c14781f883b7016c01081df03d60fc40ed41eb84920c9c106843704d1076e01081df00b610742aa817e826f013c0b3805b06ce085c19581db03420cc419181f307e207ac1018479026d07ce01081df02b1068602d8367083a107c0d041db80b60adc0ed841d083e0fea0edc1db00b6085c0b38367056e0cc419183f903d70b0c15e827b048a1554108838b046202b40dd81e1853a0a8c37241db80b6056420e83310aaa09a20ebc05b0afa05620c2c269064e05fe1b3813708ce161a0b3c05b02fe10740b3836705860adc13f827d00360af400f827b081a155422483430876037c03b8185053a1dbc3cd80ef0f210616210859a80ef007c161841d04fe09f4206843b01be006c15e82b706861124010807703c2077c25683a50b1a164c2c4857b0b2d05fe02d80bf02b2096c10a81d682cf016c13f827d084610340b38159061a095a0b3c05b02130adc22484ad03e5016e02d802108ae0af4410402383b6008c34640ad815a19ec14f85ca815b02b42e0837b0b7902b61bf83810cc5016e084805b07de00840f0815880b709e413e80ad060a016c084847502cd02b619d805b886e0614084836700b602b430382810c020c2c0bf418584fe09f41a2417f88e6181202dc10900b6059a056c43702120d9c02d813704b611cc1018385004205ac0f583390426088c12181e102fe02b2084c35b030a14140ac8021009e1a2410281090c3e) (q (ReplayFast.packedGroup 6 0x3401a82a100fa021201fc0c7061d00d600880350d7d0046006803f05aa004415080590fb6014604584bc8023003401e803f00560b5414687db002206cc11286d7012e0054079846301ca104c24987a7022a127c07387dc80231b5c01580730926127c21881c500a20a3400a80e5080a0db427782d509fe0a6c07982ad021a12642848253093612040d887a70fba0b8c204840708a611641ec807b01921f4c00881bd011e078a006c055001a00ec150802b05aa129c0d9807306a6124c0cc84e30a7a0c72006c05500c20aac1e282cb0516002c11b82e703a200341d9843c80db0b940d381af0091018601f805500c200ac01a83c5046e0b2c35a82f307e612fc231839f08860d92030c28d020e005202ac03f00560b5403680df054200ec29d875f01060f3c28584e509d211f41b6806109e201c402a814905d501ee1cf82fb088a099c07a847b029a029409e406f81e605041bc80cb072e0cfc179845d08e20e0c0a68307016d01b6146801500da06cc2b8875680db0a3400a805105aa0a8401580730926138c28583cf01061d5a01fc03f036608f416783e5044900fe01580730926127c037828d002a0b3c11e803f00b20394202807b0dc201b4365407b847a06c407c8798807f08f4015806f051a005416a803f00f60e8c0b4407b80a602fa01fc03f047a1d0a037c23d00f601bc028808503660b3c1d5822502020d2203dc23d00f5021601e802b00e608741a98493033a066c24f8431055a095405281c680f70a84028406f810a014c01582d5047a01ec01d806f0eb606d40b48353073206643b080f9803202ca042c2a100a601ee02f823d0d6100c614e803080f30014376406f859e0eac227810106de0fca02ec2cb078a050c2688286800b01bc1468005006e0a7415084b300a10016037828d006e001407c84d480a3017c36b4005800a0a340a0806f0382006a002c005051a033c00a40058f1e0424037828d000a01443d3400580de0a340028051896600da002c10900de0a3401b809500f2001426a80e300f606fc169834100ba1f74042875700a21f4a02dc05b0a850426037828d021200da08ec0870ea9044e255826a82131e3c083876905a606fc26a80e30282017407fc39d01fd01761a0805c8177128427280ba820f017c35f40cd8116150a017c2e3005d02fe14e82a10d6100de00d81c10df500be1a7804e803f00a417e401b802a006c01b80e107460334017829d06ae0b540ae801f01b2041c01f81b1017d041e02986a2819b0a741d1815d09da014c06640e1847a1c8a01bc0370035037e1198756806f005406f80e1020e00dc0dd86c0820f0a8401e84eb006e01a4059879881c3041c0708069016600f414e84eb03761b52083c10701c30e8c00f40df81c2008406f40e1802a038414e8109005e0b4403480b3037e00840dd83f70a5a1ada084c35707460362070c03701c2008c3a940e1820e06ec070410786ae03a61d1808c81c3008c357401f853a00f4275802f091e057400f811309de13b40aa849f09c60a0c14284310a320edc0cb87f709860f4206fc42d0e850366013803b05420b5400f815d09de13b427880e102aa138c0b182fd05fe144402b83b90441023601d82a105aa00a40ae801f09de13b40aa84e305fe0a1414884190909006e06c801b002a023406f40e785c60abc0d881bb055a10c408681c50812101c0f1845907b2039c064801180120042073c4dd011e042a06fc03503761c8a05fc2af017d023628b829d05aa06c401f81bb055e023401780bf81d200f4373408d83761c7200dc0d9011a005400d86a5054200ec26b84ed09e2138c0b1854d0df20f3c013808300ae066418e86ef09d6037a00dc01501b2145c046839f017e039c352802f09e2058c14e82d50076006c0838057065a0f7c0bd817d0106026434b81930d31041e2788163007600a426580e8811b023400a40e7853a145c0178550811b06fc21680e70d820b4c0df83f9004201a426b8785004e02343a140e785a60a7428b84ef02aa039c35e802f04d5039e28b84ef02aa0a74014826a81b3005407381bb007e1bcc01a803d0e5e0a7406c40e989de13b40aa84e3050a074c14940e781ce1c9a06cc0e90de60364276816c81d3020c1e783a3003d039e00a81bf05a60fdc1da802101ce008416981bf07f201a421683a30f961b7c3af80270542023429440d585c602b406a40e7853a039c01e84eb02da13bc276815509a60a14171802f0fa1039e14e86b50eaa00a417e80e102d900860df802081c300a414e82d509de13b4278815509c6058c17f82850a22147c1dc814681bf134c171873081b300f427584d305c61cda05bc0b7099d03561718803009d0336375803d09d6134c1718720817f1a9c38f8029053a145c277815505060a1420c84f102c613b4271829d0076153402b819502a502a60548460802b00543dc400d801a14aa059c00d06e102c60068180815f003429940ad801a10e2036c00d00d9013e00682c6802b013c00a409383c6073c1d04015802a1eda047c351028a1372018c44f011d0056018829d0a4a0052047c2d5011e06cc1c482cc811f023c277815d07260962044c53501a100c63898089002a00c403c40898126005202dc00109d90146222839d065e14a200ac0150d9d013e00a80350d9d008e00682d30a560b9c03483710046) (ReplayFast.packedGroup 6 0xac2a184ed093e003411f81c50a5e1cf2006c00d00570c4c3e4400d867e0e5416b804b05be0f5c180840305320a6c229830702220baa000c001000b0b7c11f83d705520a9c002400788a6129424f841509da0e0c2a1830705360a52002c1cf052e01343f7843501f9000600080030fbd000601d8037000200ac0018007000a00341518087002a0e7c23180f309320db409d850909de00cc0de82b10f21003617381d10812020c0358003010e0f6400a839f08c603cc24c8509001a1fa422c806d009200fc3f18035088a07243d6403f837a030a006c4cd02860cf40fb4005800e00ac1ca82d7010e005423180050945001e00186c2800b124c24c829b08ee094c284806e800300ec0018725000a000400686e30fd6001c28a87e6801b00ec0018725001a00e61998080801b00ec0018725000a000402880030086011c2a280ed06821264284800d0072001c3ae403985c6151424c85090926127c1a080ed053600ac16c80390826043c12f8015038a101c204845908aa0f641ea839d093a00fa006c7e9001a050a028c04300a21d74003876480a3011c2a2836d09de0e7429440478f5a001c3d840438dca001c36e40018006000402185150dc5010e01585150089000616b80030056000437187630f5e1f9c01c8117082603ac06987e48003000c01580430536011419f83950ede1514076849309320004284805d0eb9011636684f30d65010e1ca82d70a8605a427781b306da04ac25387ac800b001404080030665001600180050fb100fe1d4803e8083045c1ca847e807b0a8c13a8027007201941ca854308fe13bc2788119023605540b182ff050a147417a819d033605d404d4005894e06f4002403b808a000c3c6403780061c92019c3b509b1006627782510031002e1fa853509f900160a183c50556002c019811f02421fbc18480050639002e0a183c5059608dc155810b0516002400580d107660d54062403583a204c417183510812019c06e4033878a0b2c11b82ab0516002400583b3084e031421d8124806300bc08183f6804b11cc34e401b83861572008c1150815003622184f706c500161ec85488007000c1e680350022006c00687db054201fc040800480230034008878a801b003435f401b80361f6c00d8743000a0094001828d05420b542518030804b006c00686d680370a74002801b004a0204001828d006200cc0b6800302e613c40b1808d0292147a019c005000605cc02a850e8037009400d4031808e0052012c02500230e740084025804a00343564025800a0a340b28015008e000a00dc00d0db500461178004801b000c0dc81ab00660f1c1f6826102de004c2088092800b0a340028141006d0016006801100360014014829d000606e416784c10a4e044c1da8447004900160188003037200440068029053a006c00283c708da0fd42b180fb086e122c26d84ed0a3a0bfc0ae819905e60e740e681890e6e139c21484c88063000c0dc8011001a00a414e801b0a720a141da846d0ac613b41cc815c80230a340088014801b0014001828d002a00c400680358a9e000a018c2a10061003600d80350006001416a83cd03721cbc006873105c60e742698512801b001401e8003001a0e5419f854309da127c03a84d3055a12e415a82bf079611b4086870b06c210dc11c80e301b500d6146801500060014018c3cd00821aaa00dc00500060a3400a81b90ae21bb200cc39506b9003616a84a109ca13bc2984003800a000c006871c800700c4146800d003600d402180270032019401d82a1028209dc255805905fe0a1424584ed0772147c02b815d033a05d41ce8002803300641bc8141000a0b8407f86f2808700d4018828d001a006c0a0804300320144003c3c505960aac145800b000e08dc18183b301aa050a028c2a1000a0b54028872e8033035c05983150fde006202cc2e309a5010e01a828d001a006c00282e10dcd00d6146800d00360504018804300be00d4013803b05420b5429c828500c2127c271805908620ab4285815d023604640cb84f102c6015c3f6819d06bd018615080270a720a1417f841900ca00ec13b848b09da147c02b815d0a8606740ba80038176000c05182ef0179017e021803105420a34006801b0282001416a805f00c2014439b406180620a34006801b02820014030872f0286129c15082d5046e0c0c1cc882905d601d427640618542033202fc00d000a038202cc49f09c602ac1564043851a003400d808700f100d6002872880630a34006801b0023001402f86a8801b0034021803500aa004414480e88023010c006803500aa12d414e8081051a0054018807f023a00440ea854280230a34008801480ab0a7416a8493092e138c0b184df0a160e9c28f82c904ca065410483af083204fa021c00d053a00b403182d504ee01540b2805900760a9402180b901b20a441b6815507360b2413284b1077205dc054848a80b3003414e808100aa059429280530db50156006828d002a00d402a8335001a0a74040850f096a00c40d9809105c2016413781e903320e9c246816302aa13c4164815d06b2041202cc7d70faa0e5411740318062030202ac043053a0b5401d82910926125c1b6816309be13bc1d3851f059209940ce80a7090e0bb41dc80bc806b003414e85250d7d0036006878080230b843e4400d8022))) (q (ReplayFast.packedGroup 5 0x12b416780250026073413084430a6a05c412381b70036067c0ff831105e202d41798325024e008c00c80170fd1001e00084ad037206b41e38013039a0aec1f68435000e003200fc01f01ee0082012c7e70dc61454399401d8fb20ccc040801c800f00041e381ad037211b40078003000a078c0e5843503fe070400580c70026073429a826102e2091c00d819f06220bc405a82f3064e049c0038023002e1e52011c001095a0b3c0e080050006008c01287e701021cca012c00104c2110c00c80248047000425682cf000a000c01182070fcd008e00084ad059e000c00281c1004a008c078870105460112012c0010382001400187e900721cd2011c3950d42119c34d402181de1c3200fc72b0f5203b43f2401d8e6a1ccc378805b0e19006e1fa844d0695005e014802d0d49005600a84790049005634f84750d3500460a7815103d1002e0f481e303a20262004c1b907ea0024008800b002a0732008c1b903f6003c207818307e9002e0dc83f50a6a00440058411002a053c0f44009801206e41fa8535031200540e7812109e900560c782f9025900260dc8009003a027404f8187031a0f040d4818f098e0972008c08907e9003e0e7840904b6078a006c0b1081e0fd2000c03b001e000c36c8003001e0034000801b004601a405980cf002e10b400a83a30f3a1d14008847f0f29003e0008069001a02cc01a400d800600343c38001001e070c169806907c20084019400f801a000c00787c6801b000400681c3003e0086169806905c6013c1a68030803f00ec0018021003e1b0a010c001001a070c1698003004e007c01087eb05ae0e6425383f70fce0ed42414021803e000400681c305a6000c25383f7076a1f840fe87d8803f00dc000400d801e0034000801f05a601a4171804f005e06fc01540198032150a00fc003001e0084013800105a606fc1fb83b5007a1fac3b1842d0fce0a8c00f8285002a02541dd403d8002000c0078021085a1d643ec87e1008200f2010c021000100de034803585a60f84019c2df07ae0cda015c3f7043e04a2007c00100d20b7c16981bf07c204a40568226800f098c2814001800e0004006c00300761b62003c003000e1c94000c00107ae0b7c20180a1015e003c15440078002001c001800d047a1f62006c0530a29001e000856f000e145411f822d038a08941208493093e14bc3ab4007859e01ac0e8814b0435000601d80010da20004003871f001a000c3e78515045a1f2a006c001000e000c2a087ce800f001c00080030f8d001e000800d0a8200ac19f839505ae0b7c11f822d07ae07143a98403000e14ba015c22d06261f32006c0010546) (q (ReplayFast.packedGroup 2 0x4130841107d9000e00183cd0001000e01d8003000a00040e084ad059e00940dc81ad03c6002c1e380070a42003400483a90316048c008801f0029002600180050002070425682cf078e06e429a846d0012068c00e400d8006001400081c1035a0f1c00383ef053606e400581e30a4211b400781cb018e) (ReplayFast.packedGroup 0 0x80770006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13813 : (runProg 6 (evenMask 217) (s13813,get4 s13813 0) p13813).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  intro h8 h10 h21 h38 h52 h56 h74 h85 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6181 u10 10) u21 21) u74 74) u85 85)
  have u89 := (R (R (R (R Z6182 u10 10) u21 21) u74 74) u85 85)
  have u59 := (R (R (R (R Z6183 u10 10) u21 21) u74 74) u85 85)
  have u123 := (R (R (R (R Z6184 u10 10) u21 21) u74 74) u85 85)
  have u40 := (R (R (R (R (R Z7219 u10 10) u21 21) u74 74) u85 85) u104 104)
  have u64 := (R (R (R (R (R Z7226 u10 10) u21 21) u74 74) u85 85) u128 128)
  have u55 := (R u64 (R u56 (R u40 Z2867 40) 56) 64)
  have u54 := (R u64 (R u56 (R u40 Z2873 40) 56) 64)
  have u24 := (R u64 (R u56 (R u40 Z2879 40) 56) 64)
  have u88 := (R (R (R (R (R Z7215 u10 10) u21 21) u24 24) u74 74) u85 85)
  have u118 := (R (R (R (R (R Z7224 u10 10) u21 21) u54 54) u74 74) u85 85)
  have u119 := (R (R (R (R (R Z7225 u10 10) u21 21) u55 55) u74 74) u85 85)
  have u117 := (R u119 (R u118 (R u101 Z2729 101) 118) 119)
  have good : Claims4 f s13813 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u27 Z1396 27),(R u119 Z2852 119),Z4436⟩,⟨(R Z322 u8 8),Z1726,Z3331,Z4692⟩,⟨Z713,(R u108 Z2155 108),Z3721,(R (R Z6908 u10 10) u74 74)⟩,⟨Z918,Z2401,Z4118,(R (R (R (R Z7202 u10 10) u21 21) u74 74) u85 85)⟩⟩,⟨⟨(R u65 Z33 65),(R (R Z1499 u85 85) u89 89),(R u121 Z2975 121),Z4510⟩,⟨Z512,(R u40 Z1825 40),Z3384,Z5177⟩,⟨Z753,(R u108 Z2258 108),Z3791,Z6954⟩,⟨(R (R Z1014 u24 24) u52 52),(R u64 Z2451 64),Z4158,Z7296⟩⟩,⟨⟨(R u65 Z116 65),Z1540,(R Z3155 u117 117),Z4546⟩,⟨(R Z590 u44 44),(R u101 Z1897 101),Z3539,(R (R Z6754 u10 10) u74 74)⟩,⟨Z777,(R u37 Z2285 37),(R Z3974 u8 8),(R (R Z7042 u10 10) u74 74)⟩,⟨(R u118 Z1140 118),(R u118 Z2574 118),Z4228,Z7448⟩⟩,⟨⟨Z193,(R u91 Z1597 91),(R u64 Z3270 64),Z4620⟩,⟨Z670,(R u101 Z1997 101),Z3641,Z6843⟩,⟨Z818,(R Z2353 u38 38),(R Z4028 u8 8),Z7132⟩,⟨(R u88 Z1244 88),(R u116 Z2682 116),Z4312,(R (R Z7600 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u27 Z1402 27),(R (R u119 (R Z2856 u117 117) 119) u120 120),Z4458⟩,⟨Z350,Z1760,Z3341,Z4724⟩,⟨Z721,(R (R Z2193 u44 44) u59 59),Z3746,Z6921⟩,⟨Z931,Z2427,Z4128,(R (R (R (R Z7216 u10 10) u21 21) u74 74) u85 85)⟩⟩,⟨⟨(R u1 Z39 1),Z1505,(R u121 Z2979 121),Z4518⟩,⟨(R u27 Z528 27),(R u116 Z1854 116),Z3403,(R (R Z6718 u21 21) u85 85)⟩,⟨Z758,(R u108 Z2262 108),Z3854,(R (R Z6966 u21 21) u85 85)⟩,⟨(R u88 Z1026 88),(R u108 Z2468 108),Z4180,Z7344⟩⟩,⟨⟨(R u65 Z126 65),Z1546,(R u118 Z3193 118),Z4562⟩,⟨(R u108 Z600 108),(R u101 Z1936 101),Z3575,(R (R Z6766 u21 21) u85 85)⟩,⟨Z790,(R u101 Z2310 101),(R Z3986 u8 8),(R (R Z7048 u10 10) u74 74)⟩,⟨(R u88 Z1180 88),(R u116 Z2583 116),Z4250,(R (R Z7496 u21 21) u85 85)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z1627 u24 24),(R u64 (R u56 Z3275 56) 64),Z4644⟩,⟨Z675,(R u56 (R u40 Z2028 40) 56),Z3651,Z6886⟩,⟨Z822,Z2371,(R Z4044 u8 8),(R (R (R (R Z7175 u10 10) u21 21) u74 74) u85 85)⟩,⟨(R (R u88 Z1253 88) u120 120),(R (R u116 Z2695 116) u120 120),Z4348,Z7736⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u91 Z1424 91),(R u57 Z2948 57),Z4466⟩,⟨(R u88 Z387 88),Z1787,Z3359,Z4732⟩,⟨Z728,(R u108 Z2200 108),Z3756,Z6932⟩,⟨Z936,Z2434,Z4138,(R (R Z7239 u10 10) u74 74)⟩⟩,⟨⟨(R u65 Z62 65),Z1527,(R (R (R Z3076 u44 44) u52 52) u59 59),Z4526⟩,⟨(R u91 Z555 91),(R u37 Z1879 37),Z3437,Z6738⟩,⟨Z765,(R u108 Z2268 108),Z3861,Z6996⟩,⟨(R u116 (R u88 Z1034 88) 116),(R u57 Z2499 57),Z4188,Z7365⟩⟩,⟨⟨Z141,(R u27 Z1564 27),(R Z3207 u128 128),Z4584⟩,⟨(R u108 Z611 108),(R u101 Z1940 101),Z3603,(R (R Z6793 u21 21) u85 85)⟩,⟨Z806,(R u101 Z2317 101),(R Z4006 u8 8),Z7077⟩,⟨(R u119 (R u88 Z1184 88) 119),(R (R (R Z2616 u52 52) u55 55) u59 59),Z4270,Z7552⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R u88 Z1649 88),(R u64 (R u56 Z3279 56) 64),Z4662⟩,⟨Z685,Z2112,Z3691,Z6892⟩,⟨(R u65 Z866 65),Z2378,Z4062,(R (R Z7182 u10 10) u74 74)⟩,⟨Z1344,(R u118 Z2797 118),Z4364,Z1344⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1494 u85 85) u89 89),(R u57 Z2954 57),Z4502⟩,⟨(R Z401 u104 104),Z1817,Z3376,(R Z4831 u8 8)⟩,⟨Z742,(R u108 Z2254 108),Z3780,Z6940⟩,⟨Z989,(R u64 (R u40 Z2443 40) 64),Z4146,(R (R Z7252 u10 10) u74 74)⟩⟩,⟨⟨(R u1 Z89 1),Z1536,(R u121 Z3137 121),Z4534⟩,⟨Z570,(R u101 Z1891 101),Z3472,(R (R Z6748 u10 10) u74 74)⟩,⟨Z771,(R u108 Z2273 108),Z3868,(R (R Z7037 u10 10) u74 74)⟩,⟨(R u118 (R u88 Z1134 88) 118),Z2561,Z4218,(R (R Z7414 u21 21) u85 85)⟩⟩,⟨⟨Z188,(R u91 Z1585 91),(R u119 Z3257 119),Z4596⟩,⟨Z647,(R u40 (R u37 Z1962 37) 40),Z3620,(R (R Z6809 u21 21) u85 85)⟩,⟨Z812,Z2342,(R Z4016 u8 8),(R (R Z7098 u21 21) u85 85)⟩,⟨(R u88 Z1230 88),(R u119 (R u116 Z2627 116) 119),Z4302,(R (R Z7588 u21 21) u85 85)⟩⟩,⟨⟨Z296,(R u101 (R u65 Z1692 65) 101),(R u64 (R u56 Z3284 56) 64),Z4670⟩,⟨Z699,(R (R Z2141 u10 10) u44 44),Z3713,(R (R Z6903 u10 10) u74 74)⟩,⟨Z894,Z2382,Z4094,(R (R Z7191 u10 10) u74 74)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u118 (R Z2803 u117 117) 118) u120 120),Z4410,(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u27 Z1397 27),(R (R u119 (R Z2853 u117 117) 119) u120 120),Z4442⟩,⟨(R Z323 u8 8),(R Z1734 u38 38),Z3333,Z4704⟩,⟨(R Z718 u74 74),(R u108 Z2157 108),Z3722,(R (R Z6911 u10 10) u74 74)⟩,⟨Z924,Z2403,Z4120,(R (R Z7204 u10 10) u74 74)⟩⟩,⟨⟨(R u65 Z34 65),Z1500,(R u121 Z2976 121),Z4512⟩,⟨(R u27 Z515 27),(R u40 Z1831 40),Z3385,Z6713⟩,⟨Z754,(R u108 Z2259 108),Z3792,(R (R Z6961 u21 21) u85 85)⟩,⟨(R u88 Z1016 88),(R u64 (R u40 Z2455 40) 64),Z4162,Z7301⟩⟩,⟨⟨(R u65 Z117 65),Z1541,Z3158,Z4548⟩,⟨(R (R Z591 u10 10) u44 44),(R u101 Z1898 101),Z3564,(R (R Z6755 u10 10) u74 74)⟩,⟨Z778,(R u37 Z2291 37),(R Z3978 u8 8),(R (R Z7043 u10 10) u74 74)⟩,⟨(R u118 Z1141 118),(R u118 (R u116 Z2578 116) 118),Z4242,Z7474⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R u91 Z1598 91),(R u64 Z3271 64),Z4624⟩,⟨Z671,(R u119 (R u101 Z1998 101) 119),Z3642,Z6850⟩,⟨Z819,(R Z2354 u38 38),(R Z4038 u8 8),Z7139⟩,⟨(R (R u88 Z1249 88) u120 120),(R u116 Z2683 116),Z4320,Z7688⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u27 Z1403 27),(R u57 Z2926 57),Z4460⟩,⟨Z352,Z1761,Z3351,Z4726⟩,⟨(R Z723 u74 74),(R (R Z2194 u44 44) u59 59),Z3749,Z6922⟩,⟨Z932,Z2429,Z4130,(R (R (R (R Z7217 u10 10) u21 21) u74 74) u85 85)⟩⟩,⟨⟨(R u1 Z41 1),Z1507,(R u121 Z2980 121),Z4520⟩,⟨(R u27 Z531 27),(R u116 (R u108 Z1858 108) 116),Z3432,Z6721⟩,⟨Z759,(R u108 Z2265 108),Z3858,Z6983⟩,⟨(R u88 Z1027 88),(R u108 Z2474 108),Z4182,Z7347⟩⟩,⟨⟨(R u65 Z127 65),Z1553,(R u118 Z3201 118),Z4578⟩,⟨Z608,(R u118 (R u101 Z1937 101) 118),Z3577,Z6769⟩,⟨(R Z801 u8 8),(R u101 Z2311 101),(R Z3988 u8 8),Z7068⟩,⟨(R u119 (R u88 Z1181 88) 119),(R u118 Z2585 118),Z4252,Z7525⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R u88 Z1640 88),(R u64 Z3276 64),Z4648⟩,⟨Z679,(R u40 (R (R Z2033 u8 8) u38 38) 40),Z3663,Z6887⟩,⟨Z823,Z2374,(R Z4046 u8 8),(R (R Z7177 u10 10) u74 74)⟩,⟨Z1307,(R (R u116 Z2696 116) u120 120),Z4358,Z7782⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u91 Z1426 91),(R u57 Z2949 57),Z4468⟩,⟨(R u88 Z391 88),Z1788,Z3372,(R Z4753 u8 8)⟩,⟨Z729,(R u108 Z2201 108),Z3763,(R (R Z6933 u21 21) u85 85)⟩,⟨(R u27 Z941 27),Z2435,Z4140,(R (R Z7242 u10 10) u74 74)⟩⟩,⟨⟨(R u65 Z64 65),Z1529,(R u116 (R u108 Z3092 108) 116),Z4528⟩,⟨(R u91 Z557 91),(R (R u37 Z1888 37) u38 38),Z3439,Z6739⟩,⟨Z766,(R u108 Z2269 108),Z3862,Z7003⟩,⟨Z1095,(R Z2537 u117 117),Z4190,(R (R Z7398 u21 21) u85 85)⟩⟩,⟨⟨Z161,(R u27 Z1565 27),Z3211,Z4586⟩,⟨(R Z612 u74 74),(R u118 (R u101 Z1941 101) 118),Z3613,Z6796⟩,⟨Z809,(R u101 Z2320 101),(R Z4008 u8 8),Z7085⟩,⟨(R u119 Z1193 119),(R (R (R Z2619 u52 52) u55 55) u59 59),Z4272,(R (R Z7578 u21 21) u85 85)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z1655 u128 128),(R u64 (R u56 Z3281 56) 64),Z4664⟩,⟨Z686,Z2117,Z3696,Z6895⟩,⟨Z883,Z2379,Z4070,(R (R Z7183 u10 10) u74 74)⟩,⟨(R Z1355 u89 89),(R (R u118 (R Z2800 u117 117) 118) u120 120),Z4366,(R Z1355 u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1495 u85 85) u89 89),(R u57 Z2956 57),Z4504⟩,⟨(R (R Z429 u10 10) u25 25),Z1818,Z3378,Z5141⟩,⟨Z744,(R u108 Z2255 108),Z3784,Z6941⟩,⟨Z992,(R u40 Z2444 40),Z4148,(R (R Z7259 u10 10) u74 74)⟩⟩,⟨⟨(R u1 Z92 1),Z1537,(R u121 Z3138 121),Z4536⟩,⟨(R (R Z587 u10 10) u44 44),(R u101 Z1893 101),Z3508,(R (R Z6749 u10 10) u74 74)⟩,⟨Z772,(R u108 Z2275 108),Z3875,(R (R Z7038 u10 10) u74 74)⟩,⟨(R u88 Z1135 88),(R (R Z2563 u52 52) u54 54),Z4222,Z7434⟩⟩,⟨⟨Z190,(R u91 Z1586 91),(R (R Z3260 u123 123) u128 128),Z4612⟩,⟨Z666,(R u37 Z1971 37),Z3632,(R (R Z6812 u21 21) u85 85)⟩,⟨Z813,Z2348,(R Z4020 u8 8),Z7118⟩,⟨(R u88 Z1232 88),(R u116 Z2675 116),Z4306,(R (R Z7591 u21 21) u85 85)⟩⟩,⟨⟨Z297,(R u101 (R u65 Z1698 65) 101),(R u64 Z3287 64),Z4672⟩,⟨Z706,(R u108 Z2144 108),Z3715,(R (R (R (R Z6904 u10 10) u21 21) u74 74) u85 85)⟩,⟨Z896,Z2388,Z4110,(R (R Z7193 u10 10) u74 74)⟩,⟨(R u91 Z1379 91),(R u118 (R Z2804 u117 117) 118),Z4414,(R u91 Z1379 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u27 Z1398 27),(R (R u119 (R Z2854 u117 117) 119) u120 120),Z4444⟩,⟨Z348,(R Z1735 u38 38),Z3335,Z4708⟩,⟨(R Z719 u74 74),(R Z2168 u74 74),Z3724,(R (R Z6912 u10 10) u74 74)⟩,⟨Z929,Z2414,Z4122,(R (R Z7205 u10 10) u74 74)⟩⟩,⟨⟨(R u1 Z36 1),Z1501,(R u121 Z2977 121),Z4514⟩,⟨(R u27 Z518 27),(R u116 Z1847 116),Z3386,(R (R Z6714 u10 10) u74 74)⟩,⟨Z755,(R u108 Z2260 108),Z3823,(R (R Z6962 u21 21) u85 85)⟩,⟨Z1018,(R u108 Z2462 108),Z4170,(R (R Z7321 u21 21) u85 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1542,(R u64 Z3174 64),Z4550⟩,⟨Z596,(R u101 Z1902 101),Z3572,(R (R Z6758 u10 10) u74 74)⟩,⟨Z781,(R u101 Z2304 101),(R Z3982 u8 8),(R (R Z7044 u10 10) u74 74)⟩,⟨Z1148,(R u118 (R u116 Z2579 116) 118),Z4246,(R (R Z7491 u21 21) u85 85)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z1606,(R u64 (R u56 Z3272 56) 64),Z4638⟩,⟨Z673,(R u101 Z1999 101),Z3644,Z6851⟩,⟨Z820,(R Z2355 u38 38),(R Z4040 u8 8),Z7140⟩,⟨(R (R u88 Z1250 88) u120 120),(R u116 Z2687 116),Z4328,Z7699⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u27 Z1404 27),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4462⟩,⟨(R u88 Z382 88),Z1765,Z3352,Z4728⟩,⟨Z724,(R (R Z2195 u44 44) u59 59),Z3750,Z6923⟩,⟨Z934,Z2430,Z4132,(R (R (R (R Z7218 u10 10) u21 21) u74 74) u85 85)⟩⟩,⟨⟨(R u1 Z42 1),Z1508,(R u121 Z2982 121),Z4522⟩,⟨(R u91 Z541 91),(R u116 Z1860 116),Z3433,(R (R Z6731 u10 10) u74 74)⟩,⟨Z760,(R u108 Z2266 108),Z3859,Z6986⟩,⟨(R u116 (R u88 Z1028 88) 116),(R (R Z2485 u104 104) u128 128),Z4184,Z7353⟩⟩,⟨⟨(R u65 Z129 65),(R u27 Z1554 27),(R u118 Z3202 118),Z4580⟩,⟨(R u108 Z609 108),(R u101 Z1938 101),Z3578,Z6770⟩,⟨(R Z803 u8 8),(R u101 Z2313 101),(R Z3990 u8 8),Z7072⟩,⟨(R u88 Z1182 88),(R u118 Z2586 118),Z4256,Z7526⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R u88 Z1643 88),(R u64 Z3277 64),Z4650⟩,⟨Z680,(R u57 Z2067 57),Z3689,(R (R Z6888 u21 21) u85 85)⟩,⟨Z826,Z2376,(R Z4048 u8 8),(R (R Z7178 u10 10) u74 74)⟩,⟨(R Z1329 u25 25),(R (R u116 Z2698 116) u120 120),Z4360,(R Z1329 u25 25)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u91 Z1427 91),(R u57 Z2950 57),Z4482⟩,⟨(R u88 Z393 88),Z1812,Z3373,(R Z4762 u8 8)⟩,⟨Z733,(R u108 Z2203 108),Z3775,Z6935⟩,⟨(R u27 Z945 27),(R u40 Z2437 40),Z4142,(R (R Z7248 u10 10) u74 74)⟩⟩,⟨⟨(R u65 Z65 65),Z1530,(R u116 (R u108 Z3098 108) 116),Z4530⟩,⟨Z560,(R u101 Z1889 101),Z3441,Z6742⟩,⟨Z768,(R u108 Z2271 108),Z3863,Z7004⟩,⟨Z1112,Z2541,Z4202,Z7405⟩⟩,⟨⟨(R Z163 u8 8),(R u27 Z1570 27),(R u119 Z3251 119),Z4588⟩,⟨Z621,(R u40 (R u37 Z1959 37) 40),Z3614,Z6801⟩,⟨Z810,(R u101 Z2322 101),(R Z4010 u8 8),Z7089⟩,⟨(R u88 Z1228 88),(R u119 (R u116 Z2621 116) 119),Z4286,(R (R Z7582 u21 21) u85 85)⟩⟩,⟨⟨Z287,(R u37 (R u1 Z1666 1) 37),(R u64 (R u56 Z3282 56) 64),Z4666⟩,⟨Z687,Z2122,Z3708,(R (R Z6901 u10 10) u74 74)⟩,⟨Z887,Z2380,Z4078,(R (R Z7188 u10 10) u74 74)⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R u118 (R Z2801 u117 117) 118) u120 120),Z4368,(R (R Z1356 u74 74) u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1496 u89 89),(R u121 Z2973 121),Z4506⟩,⟨(R u65 Z443 65),(R u40 Z1819 40),Z3380,Z5145⟩,⟨Z747,(R u108 Z2256 108),Z3786,(R (R Z6946 u21 21) u85 85)⟩,⟨Z1003,(R u64 (R u40 Z2449 40) 64),Z4150,(R (R Z7260 u10 10) u74 74)⟩⟩,⟨⟨(R u1 Z101 1),Z1538,(R u121 Z3143 121),Z4542⟩,⟨(R (R Z588 u10 10) u44 44),(R u101 Z1894 101),Z3509,(R (R Z6750 u10 10) u74 74)⟩,⟨Z774,Z2276,Z3881,(R (R Z7039 u10 10) u74 74)⟩,⟨(R u118 (R u88 Z1136 88) 118),(R u118 (R u116 Z2568 116) 118),Z4224,Z7438⟩⟩,⟨⟨Z191,(R u91 Z1591 91),(R u64 (R u56 Z3266 56) 64),Z4616⟩,⟨Z668,(R u37 Z1973 37),Z3633,Z6839⟩,⟨Z816,(R Z2350 u38 38),(R Z4022 u8 8),Z7128⟩,⟨(R u88 Z1235 88),(R u116 Z2677 116),Z4308,(R (R Z7592 u21 21) u85 85)⟩⟩,⟨⟨Z298,(R u101 (R u65 Z1703 65) 101),Z3317,Z4684⟩,⟨Z711,(R u108 Z2145 108),Z3716,(R (R Z6906 u10 10) u74 74)⟩,⟨Z898,Z2389,Z4114,(R (R Z7196 u10 10) u74 74)⟩,⟨(R u91 Z1388 91),(R u119 Z2849 119),Z4426,(R u91 Z1388 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u27 Z1399 27),(R (R u119 (R Z2855 u117 117) 119) u120 120),Z4448⟩,⟨Z349,Z1759,Z3337,Z4722⟩,⟨(R Z720 u74 74),Z2170,Z3743,Z6917⟩,⟨Z930,Z2418,Z4126,(R (R Z7206 u10 10) u74 74)⟩⟩,⟨⟨(R u1 Z38 1),Z1502,(R u121 Z2978 121),Z4516⟩,⟨(R u27 Z522 27),(R u116 (R u108 Z1852 108) 116),Z3390,Z6717⟩,⟨Z757,(R u108 Z2261 108),Z3830,(R (R Z6965 u21 21) u85 85)⟩,⟨(R u116 (R u88 Z1022 88) 116),Z2465,Z4178,(R (R Z7322 u21 21) u85 85)⟩⟩,⟨⟨(R u65 Z125 65),Z1545,(R u118 Z3192 118),Z4552⟩,⟨(R u108 Z598 108),(R (R u101 Z1904 101) u117 117),Z3574,(R (R Z6759 u10 10) u74 74)⟩,⟨Z784,(R u101 Z2307 101),(R Z3984 u8 8),(R (R Z7047 u10 10) u74 74)⟩,⟨(R (R (R Z1170 u21 21) u24 24) u55 55),(R u118 (R u116 Z2580 116) 118),Z4248,(R (R Z7492 u21 21) u85 85)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R u64 Z1622 64),(R u64 (R u56 Z3273 56) 64),Z4642⟩,⟨Z674,(R u119 (R u101 Z2000 101) 119),Z3645,(R (R Z6884 u10 10) u74 74)⟩,⟨Z821,Z2367,(R Z4042 u8 8),(R (R Z7173 u10 10) u74 74)⟩,⟨(R (R u88 Z1252 88) u120 120),(R u116 Z2688 116),Z4342,Z7735⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u91 Z1421 91),Z2946,Z4464⟩,⟨(R u88 Z385 88),Z1773,Z3353,Z4730⟩,⟨Z726,(R u108 Z2197 108),Z3754,Z6926⟩,⟨Z935,Z2432,Z4134,(R (R (R (R Z7221 u10 10) u21 21) u74 74) u85 85)⟩⟩,⟨⟨(R u1 Z45 1),Z1526,Z3052,Z4524⟩,⟨(R u91 Z544 91),(R u116 (R u108 Z1864 108) 116),Z3436,Z6734⟩,⟨Z763,(R u108 Z2267 108),Z3860,Z6995⟩,⟨(R u116 (R u88 Z1033 88) 116),(R u57 Z2490 57),Z4186,Z7364⟩⟩,⟨⟨(R u65 Z130 65),(R u27 Z1560 27),(R u118 Z3204 118),Z4582⟩,⟨(R u108 Z610 108),(R u118 (R u101 Z1939 101) 118),Z3579,(R (R Z6780 u21 21) u85 85)⟩,⟨Z805,(R u101 Z2316 101),(R Z3998 u8 8),Z7076⟩,⟨(R u119 (R u88 Z1183 88) 119),Z2594,Z4264,Z7533⟩⟩,⟨⟨Z247,(R u88 Z1646 88),(R u64 (R u56 Z3278 56) 64),Z4652⟩,⟨Z681,(R u57 Z2074 57),Z3690,Z6891⟩,⟨(R u65 Z859 65),Z2377,Z4050,(R (R Z7179 u10 10) u74 74)⟩,⟨(R (R Z1331 u10 10) u25 25),(R (R u116 Z2699 116) u120 120),Z4362,(R (R Z1331 u10 10) u25 25)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u91 Z1430 91),(R u57 Z2952 57),Z4486⟩,⟨(R u88 Z396 88),Z1814,Z3375,(R Z4806 u8 8)⟩,⟨Z739,(R u108 Z2252 108),Z3776,Z6936⟩,⟨(R u27 Z954 27),Z2439,Z4144,(R (R Z7251 u10 10) u74 74)⟩⟩,⟨⟨(R u65 Z68 65),Z1533,(R u121 Z3132 121),Z4532⟩,⟨Z565,(R u101 Z1890 101),Z3463,Z6743⟩,⟨Z770,(R u108 Z2272 108),Z3866,Z7022⟩,⟨(R u88 Z1132 88),Z2551,Z4210,(R (R Z7413 u21 21) u85 85)⟩⟩,⟨⟨(R Z164 u8 8),(R u91 Z1580 91),(R u119 Z3252 119),Z4594⟩,⟨Z640,(R u40 (R u37 Z1960 37) 40),Z3616,(R (R Z6808 u21 21) u85 85)⟩,⟨Z811,Z2329,(R Z4012 u8 8),(R (R Z7097 u21 21) u85 85)⟩,⟨(R u88 Z1229 88),(R u119 (R u116 Z2626 116) 119),Z4292,(R (R Z7583 u21 21) u85 85)⟩⟩,⟨⟨Z295,(R u37 (R u1 Z1672 1) 37),(R u64 Z3283 64),Z4668⟩,⟨Z691,(R (R Z2140 u10 10) u44 44),Z3712,(R (R Z6902 u10 10) u74 74)⟩,⟨Z890,Z2381,Z4080,(R (R (R (R Z7189 u10 10) u21 21) u74 74) u85 85)⟩,⟨(R u27 Z1365 27),(R (R u118 (R Z2802 u117 117) 118) u120 120),Z4378,(R u27 Z1365 27)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1498 u85 85) u89 89),(R u121 Z2974 121),Z4508⟩,⟨(R u65 Z450 65),Z1822,Z3382,Z5175⟩,⟨Z751,(R u108 Z2257 108),Z3789,Z6953⟩,⟨(R (R Z1011 u24 24) u52 52),(R u40 Z2450 40),Z4154,(R (R Z7278 u10 10) u74 74)⟩⟩,⟨⟨(R u65 Z115 65),Z1539,(R u121 Z3144 121),Z4544⟩,⟨(R (R Z589 u10 10) u44 44),(R u101 Z1895 101),Z3512,(R (R (R (R Z6751 u10 10) u21 21) u74 74) u85 85)⟩,⟨Z776,(R u37 Z2278 37),Z3891,(R (R (R (R Z7040 u10 10) u21 21) u74 74) u85 85)⟩,⟨(R u118 (R u88 Z1137 88) 118),(R u116 Z2571 116),Z4226,Z7447⟩⟩,⟨⟨Z192,(R u91 Z1592 91),(R u64 (R u56 Z3269 56) 64),Z4618⟩,⟨Z669,(R u119 (R u101 Z1996 101) 119),Z3635,Z6842⟩,⟨Z817,(R Z2351 u38 38),(R Z4024 u8 8),Z7131⟩,⟨(R u88 Z1241 88),(R u116 Z2681 116),Z4310,(R (R Z7599 u21 21) u85 85)⟩⟩,⟨⟨Z300,(R u101 (R u65 Z1704 65) 101),Z3319,Z4688⟩,⟨Z712,(R u108 Z2154 108),Z3718,(R (R Z6907 u10 10) u74 74)⟩,⟨Z901,Z2392,Z4116,(R (R Z7197 u10 10) u74 74)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u119 Z2850 119),Z4428,(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13813 ok13813)
