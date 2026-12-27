import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s38850 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 8707863076682223829000) (lf 57349)) (node (lf 6641602578041397330052) (lf 1116985075893731368) (lf 8707655926492527198244) (lf 6641602578041397330052)) (node (lf 95509714830349899516968988) (lf 756690505747988508) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 107598678076773038304280612) (lf 9372062977818008420398) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1171595) (lf 3473719) (lf 118758262374436) (lf 1171595)) (node (lf 8633859947400709554314) (lf 1035926879670681652) (lf 120954869743684) (lf 8633859947400709554314)) (node (lf 869299194305118384) (lf 8486529180390187106332) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9224444023324234498218) (lf 9298194946625347829824) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 14429642899) (lf 3244399) (lf 129757271130206) (lf 14429642899)) (node (lf 12953460911) (lf 1035944471856726100) (lf 12953460911) (lf 12953460911)) (node (lf 119311307530389) (lf 783718700582027304) (lf 119311307530389) (lf 119311307530389)) (node (lf 1859795) (lf 2023456) (lf 1859795) (lf 1859795))) (node (node (lf 1302559) (lf 878296495806578716) (lf 8560136011600552755226) (lf 1302559)) (node (lf 1515577) (lf 756688306724732952) (lf 1515577) (lf 1515577)) (node (lf 14832853147) (lf 837764095133827116) (lf 14832853147) (lf 14832853147)) (node (lf 2072701) (lf 1112516666074136668) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1204363) (lf 3277077) (lf 9530507278) (lf 1204363)) (node (lf 15503581351) (lf 954870334929666092) (lf 8560289139485441769508) (lf 15503581351)) (node (lf 139101174472861) (lf 6862972507520915324956) (lf 139101174472861) (lf 139101174472861)) (node (lf 61029942616135) (lf 1116991671688233012) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1204243) (lf 3195205) (lf 130853293113386) (lf 1204243)) (node (lf 103915728511147) (lf 1026927929907249210) (lf 1044956068419797084) (lf 103915728511147)) (node (lf 1468229558448218118) (lf 7084324430306089467934) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1957999) (lf 1035953265466703944) (lf 1957999) (lf 1957999))) (node (node (lf 119307280507029) (lf 3187075) (lf 6493992582353198022670) (lf 119307280507029)) (node (lf 417827) (lf 1144031962425442390) (lf 417827) (lf 417827)) (node (lf 122610110882003) (lf 864783493874843688) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712114405) (lf 16577658968) (lf 16712114405) (lf 16712114405))) (node (node (lf 999886538786652302) (lf 1035935127148740636) (lf 90164517175328) (lf 999886538786652302)) (node (lf 12953526425) (lf 9150368770466037219352) (lf 12953526425) (lf 12953526425)) (node (lf 138553297944788) (lf 1116987273641525292) (lf 138553297944788) (lf 138553297944788)) (node (lf 139104664527069) (lf 118756383326216) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11074183301) (lf 3277089) (lf 10335027226) (lf 11074183301)) (node (lf 92919941079177) (lf 878307492130979886) (lf 7969840213335401267248) (lf 92919941079177)) (node (lf 8523341883) (lf 837755299040804892) (lf 8523341883) (lf 8523341883)) (node (lf 57731273498697) (lf 8486466146488078221370) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 83418980840616371656237074) (lf 3408215) (lf 122058407919676) (lf 83418980840616371656237074)) (node (lf 61026184060943) (lf 107215269396544) (lf 61026184060943) (lf 61026184060943)) (node (lf 57730333745161) (lf 9150422816960100646942) (lf 57730333745161) (lf 57730333745161)) (node (lf 1144045712696983726) (lf 9150611997831264501844) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 102815008792731) (lf 756688309610414104) (lf 846758097832902676) (lf 102815008792731)) (node (lf 134702591025317) (lf 1135032459752079460) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426882133) (lf 1026913080728879144) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023655) (lf 1062947927880466446) (lf 2023655) (lf 2023655))) (node (node (lf 10625756950164884652056) (lf 954849991749959710) (lf 1062952873400696864) (lf 10625756950164884652056)) (node (lf 105015911211163) (lf 954846689523990552) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202699579551) (lf 9298185928430976794668) (lf 140202699579551) (lf 140202699579551)) (node (lf 115457101795695841518534718) (lf 7305577260705321746440) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13356032135) (lf 3359023) (lf 11811553312) (lf 13356032135)) (node (lf 8560118009301034107016) (lf 1135014320159031342) (lf 990895278289092668) (lf 8560118009301034107016)) (node (lf 35738356260913) (lf 1035913683047874588) (lf 35738356260913) (lf 35738356260913)) (node (lf 15638257833) (lf 1144019866924679232) (lf 15638257833) (lf 15638257833))) (node (node (lf 117110136283269) (lf 3539297) (lf 127556637229126) (lf 117110136283269)) (node (lf 8781505959233624260750) (lf 125353654517832) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916691) (lf 9298275992726942973982) (lf 14295916691) (lf 14295916691)) (node (lf 1007699) (lf 9372081021903331885156) (lf 1007699) (lf 1007699))) (node (node (lf 51131384569883) (lf 963877532842246168) (lf 1062930883168206868) (lf 51131384569883)) (node (lf 93696104730989123072213014) (lf 5829873772398985314328) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 66526963769369) (lf 783720897994670124) (lf 66526963769369) (lf 66526963769369)) (node (lf 9187586568371679461560) (lf 93467078713386) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 55528357437477) (lf 878300894658461736) (lf 118755846455328) (lf 55528357437477)) (node (lf 33539064438813) (lf 9372080980121890029592) (lf 33539064438813) (lf 33539064438813)) (node (lf 12987084341976450662432) (lf 1026916379263565870) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 70926889590849) (lf 8117360100739585015816) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 286727) (lf 3260681) (lf 90169483231246) (lf 286727)) (node (lf 8412526040113556504708) (lf 1144006673658003496) (lf 891802890871013412) (lf 8412526040113556504708)) (node (lf 139101174472891) (lf 9297915703657241051164) (lf 139101174472891) (lf 139101174472891)) (node (lf 130307497681061) (lf 8486340042399976734772) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 148436083138566) (lf 3391803) (lf 129753378816036) (lf 148436083138566)) (node (lf 1417261) (lf 1135006071473012788) (lf 1071984262045827140) (lf 1417261)) (node (lf 106115490054320) (lf 9150620974244193681436) (lf 106115490054320) (lf 106115490054320)) (node (lf 7315693613) (lf 963886874261880904) (lf 7315693613) (lf 7315693613))) (node (node (lf 1253401) (lf 3482023) (lf 130857453863016) (lf 1253401)) (node (lf 11879686313) (lf 1135023663659057236) (lf 11879686313) (lf 11879686313)) (node (lf 134704738771093) (lf 9371729708147047514152) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007157) (lf 12013928496) (lf 2007157) (lf 2007157))) (node (node (lf 52229017165839) (lf 878300893853155356) (lf 1044919782925172762) (lf 52229017165839)) (node (lf 8120639541) (lf 7084324427007554584600) (lf 8120639541) (lf 8120639541)) (node (lf 14698569883) (lf 9371783753541599313964) (lf 14698569883) (lf 14698569883)) (node (lf 70926889492573) (lf 1112519965682810988) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1597587) (lf 3473689) (lf 93468420816916) (lf 1597587)) (node (lf 26940786663433) (lf 1026927928967725100) (lf 7969786166841337839658) (lf 26940786663433)) (node (lf 139100905906333) (lf 8412499009715336232988) (lf 139100905906333) (lf 139100905906333)) (node (lf 128108608643271) (lf 9372062981116543303732) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14161191059) (lf 3162439) (lf 108863462883376) (lf 14161191059)) (node (lf 103915728511141) (lf 1116999922454822970) (lf 103915728511141) (lf 103915728511141)) (node (lf 126457193447558) (lf 774706003769131038) (lf 126457193447558) (lf 126457193447558)) (node (lf 201219084509230) (lf 1144040757645852744) (lf 201219084509230) (lf 201219084509230))) (node (node (lf 119309428007061) (lf 3416479) (lf 7969786151448175050766) (lf 119309428007061)) (node (lf 1466531) (lf 126453166162016) (lf 1466531) (lf 1466531)) (node (lf 122610110881943) (lf 9298023796645367906344) (lf 122610110881943) (lf 122610110881943)) (node (lf 16980549845) (lf 15839158380) (lf 16980549845) (lf 16980549845))) (node (node (lf 8191210140077751713934) (lf 1135014318951071772) (lf 1062939679260966944) (lf 8191210140077751713934)) (node (lf 16711622809) (lf 837753098406936600) (lf 16711622809) (lf 16711622809)) (node (lf 138553297895580) (lf 8412670155297269645356) (lf 138553297895580) (lf 138553297895580)) (node (lf 1139548161054703836) (lf 129751499767816) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1543577607) (lf 3227941) (lf 103364428267546) (lf 1543577607)) (node (lf 128104984289445) (lf 954870335063883822) (lf 1044931877553078320) (lf 128104984289445)) (node (lf 12953575611) (lf 864776895194464284) (lf 12953575611) (lf 12953575611)) (node (lf 57731273269289) (lf 1116994970223116346) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 117108257235091) (lf 3539287) (lf 12617515068) (lf 117108257235091)) (node (lf 105015240155307) (lf 1035935129564659776) (lf 105015240155307) (lf 105015240155307)) (node (lf 1925315) (lf 864777996316704798) (lf 1925315) (lf 1925315)) (node (lf 1958121) (lf 1117010363385905238) (lf 1958121) (lf 1958121))) (node (node (lf 120409073901723) (lf 783709907374686232) (lf 1071938082556870676) (lf 120409073901723)) (node (lf 134702322458773) (lf 1117019160754192486) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348761) (lf 1144006672785342504) (lf 53332287348761) (lf 53332287348761)) (node (lf 70926621024345) (lf 1044916485397217300) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10625756967207516209176) (lf 107212987695134) (lf 127550328700960) (lf 10625756967207516209176)) (node (lf 9224227824150620029098) (lf 1143997876692123672) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139652943757470) (lf 9372062976718496792620) (lf 139652943757470) (lf 139652943757470)) (node (lf 1148555360443678942) (lf 8781316786604770230280) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 9740061028098481635332) (lf 3244337) (lf 14496235552) (lf 9740061028098481635332)) (node (lf 1342097980676988962) (lf 878304193998700596) (lf 8707863105269526151228) (lf 1342097980676988962)) (node (lf 70922862567457) (lf 954848889352650780) (lf 70922862567457) (lf 70922862567457)) (node (lf 136904835899561) (lf 9371900858127027437632) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7822230218758660702340) (lf 3359079) (lf 120960775323736) (lf 7822230218758660702340)) (node (lf 35737416622121) (lf 136348770959432) (lf 35737416622121) (lf 35737416622121)) (node (lf 8043744303020015894674) (lf 7084324435803647606824) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023669) (lf 666607519627640840) (lf 2023669) (lf 2023669))) (node (node (lf 51131384569877) (lf 1026927927625547800) (lf 8560280123490093989908) (lf 51131384569877)) (node (lf 1515671) (lf 7084252369413516525592) (lf 1515671) (lf 1515671)) (node (lf 136903762043093) (lf 9297942734051098345516) (lf 136903762043093) (lf 136903762043093)) (node (lf 8389615675) (lf 1062947930162167856) (lf 8389615675) (lf 8389615675))) (node (node (lf 88255274414891845003001860) (lf 878307491728326696) (lf 1062971565098647584) (lf 88255274414891845003001860)) (node (lf 35738221977629) (lf 6862900449926877265948) (lf 35738221977629) (lf 35738221977629)) (node (lf 15772459235) (lf 1144009971320029230) (lf 15772459235) (lf 15772459235)) (node (lf 14167680482238421270592) (lf 8707709954294892953608) (lf 14167680482238421270592) (lf 14167680482238421270592))))) (node (node (node (node (lf 1138821) (lf 3211535) (lf 9530015758) (lf 1138821)) (node (lf 6912548903) (lf 810742500255236140) (lf 1062939679261229092) (lf 6912548903)) (node (lf 103916399599773) (lf 6862963500321660567580) (lf 103916399599773) (lf 103916399599773)) (node (lf 134706081079461) (lf 7822284277342989189172) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 10671480967) (lf 3326269) (lf 103365502009386) (lf 10671480967)) (node (lf 33538124898341) (lf 864793392365174842) (lf 1044943973791891526) (lf 33538124898341)) (node (lf 5704851525) (lf 9372080982320913285148) (lf 5704851525) (lf 5704851525)) (node (lf 15906726061) (lf 1144030862041055304) (lf 15906726061) (lf 15906726061))) (node (node (lf 48930482233353) (lf 3252619) (lf 15972958318) (lf 48930482233353)) (node (lf 1450157) (lf 117657073090646) (lf 1450157) (lf 1450157)) (node (lf 9003002018649834406036) (lf 7896044225443127574568) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121131061) (lf 1466436) (lf 8121131061) (lf 8121131061))) (node (node (lf 86441664369572614550798358) (lf 878307490923020316) (lf 8560262112390119358490) (lf 86441664369572614550798358)) (node (lf 3825541145) (lf 774702705234247704) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057749) (lf 864785692898099244) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658419772) (lf 84671522357256) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1409359877) (lf 3244315) (lf 108861583835156) (lf 1409359877)) (node (lf 57727112224777) (lf 1116999921515298860) (lf 999892582073401386) (lf 57727112224777)) (node (lf 9298023808194401632412) (lf 6862999529118679597084) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 131407143297191) (lf 8412580091001303466042) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7748434236364146507923) (lf 3293511) (lf 127555160834096) (lf 7748434236364146507923)) (node (lf 1062946280693907620) (lf 1144021520219095098) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 57729259987013) (lf 9371720695450234617886) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943791) (lf 963886874932985940) (lf 16040943791) (lf 16040943791))) (node (node (lf 972878684850667668) (lf 3383707) (lf 1062927584633323534) (lf 972878684850667668)) (node (lf 33538661720085) (lf 138547794247776) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571270) (lf 1026913080728682536) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443416757) (lf 1466496) (lf 16443416757) (lf 16443416757))) (node (node (lf 35736342749209) (lf 774706006654812190) (lf 93467078639648) (lf 35736342749209)) (node (lf 94905178124558541550665770) (lf 8412553050711841521688) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825498701855) (lf 963864884700430380) (lf 69825498701855) (lf 69825498701855)) (node (lf 9335178535360133824700) (lf 6272532570977943535624) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 9597689991) (lf 3457321) (lf 120956614574106) (lf 9597689991)) (node (lf 101716705222793) (lf 107214061436974) (lf 8560181059691454447664) (lf 101716705222793)) (node (lf 12819325103) (lf 8412580074508629049372) (lf 12819325103) (lf 12819325103)) (node (lf 66527500509225) (lf 9372062984415078187066) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 86321931657349) (lf 3211615) (lf 14898937924) (lf 86321931657349)) (node (lf 131403384971407) (lf 1135014321366990912) (lf 131403384971407) (lf 131403384971407)) (node (lf 128657491771530) (lf 963857187447832606) (lf 128657491771530) (lf 128657491771530)) (node (lf 1941681) (lf 1135032458745249888) (lf 1941681) (lf 1941681))) (node (node (lf 8043618171440365453450) (lf 878304192119652376) (lf 8117306064141126238228) (lf 8043618171440365453450)) (node (lf 9002839869819446395028) (lf 1144040758518464614) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287332425) (lf 9371972902526925963304) (lf 53332287332425) (lf 53332287332425)) (node (lf 113643491687329514818043960) (lf 135805256138784) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 15235063971) (lf 1134993976845107230) (lf 972886377069330464) (lf 15235063971)) (node (lf 1548349) (lf 963853889584152600) (lf 1548349) (lf 1548349)) (node (lf 70925010329689) (lf 837765194645454894) (lf 70925010329689) (lf 70925010329689)) (node (lf 9408965512754617893054) (lf 738665110243147784) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9740205152083657170950) (lf 3375413) (lf 15838576672) (lf 9740205152083657170950)) (node (lf 129204361732267) (lf 107214463893556) (lf 999907975236206660) (lf 129204361732267)) (node (lf 96716463925156082222497824) (lf 963856088607408156) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15906726115) (lf 9371909865326282195008) (lf 15906726115) (lf 15906726115))) (node (node (lf 2080579607) (lf 3539303) (lf 130856380121176) (lf 2080579607)) (node (lf 1369129474381430828) (lf 139647305891912) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 48933972254741) (lf 8412490009113151242280) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007219) (lf 1062947927477813256) (lf 2007219) (lf 2007219))) (node (node (lf 121506572230805) (lf 1134990678310223896) (lf 999883785980084250) (lf 121506572230805)) (node (lf 1466519) (lf 6862900447727854010392) (lf 1466519) (lf 1466519)) (node (lf 136354006221012) (lf 7822230229749414133804) (lf 136354006221012) (lf 136354006221012)) (node (lf 16980599003) (lf 118759269007428) (lf 16980599003) (lf 16980599003))) (node (node (lf 125906229436579) (lf 954870334661230632) (lf 129750962896928) (lf 125906229436579)) (node (lf 68723839311901) (lf 9371657643955939688476) (lf 68723839311901) (lf 68723839311901)) (node (lf 15772442787) (lf 1116988373153349678) (lf 15772442787) (lf 15772442787)) (node (lf 3227907) (lf 1062924286098440200) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138823) (lf 3326223) (lf 122055320911886) (lf 1138823)) (node (lf 11342766215) (lf 864785695783780396) (lf 8191345250811324891172) (lf 11342766215)) (node (lf 106115557138589) (lf 774704904257503260) (lf 106115557138589) (lf 106115557138589)) (node (lf 1099005867797004452) (lf 9298023803242437673012) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1171593) (lf 3440961) (lf 120957688315946) (lf 1171593)) (node (lf 59926672416805) (lf 954870335869190202) (lf 1044953869396541528) (lf 59926672416805)) (node (lf 1630279) (lf 756691603649003550) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 126450683084872) (lf 15906676909) (lf 15906676909))) (node (node (lf 84628054252196339615170568) (lf 3449251) (lf 78069889237006) (lf 84628054252196339615170568)) (node (lf 1581233) (lf 1117010364661170262) (lf 1581233) (lf 1581233)) (node (lf 1761367) (lf 9297996775047603634216) (lf 1761367) (lf 1761367)) (node (lf 7852564565) (lf 16577511494) (lf 7852564565) (lf 7852564565))) (node (node (lf 122608365592731) (lf 107212853477404) (lf 8560289133987883630618) (lf 122608365592731)) (node (lf 12416622761) (lf 9371720692151699734552) (lf 12416622761) (lf 12416622761)) (node (lf 139103053766869) (lf 9371810775139363586092) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852675792886373586534460) (lf 96766150443016) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 4630683653) (lf 3359007) (lf 127553281785876) (lf 4630683653)) (node (lf 89464347790445215167578120) (lf 1144021519279570988) (lf 8191345254109859774506) (lf 89464347790445215167578120)) (node (lf 4362592303) (lf 9297969746852769595420) (lf 4362592303) (lf 4362592303)) (node (lf 9076870068535266164902) (lf 9371810782835944980538) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46732801155093) (lf 3391829) (lf 12617023548) (lf 46732801155093)) (node (lf 1433647) (lf 954870336271843392) (lf 1433647) (lf 1433647)) (node (lf 57729259986953) (lf 7084360459103108497438) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203773485287) (lf 1035944469373648980) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1269787) (lf 3309953) (lf 8117261028144852451348) (lf 1269787)) (node (lf 93091568007182266614972436) (lf 1035953267949748324) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076798001593970114710) (lf 1144006672785145896) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974951) (lf 806241099852414990) (lf 974951) (lf 974951))) (node (node (lf 53328528777241) (lf 837756401438113822) (lf 96765613572128) (lf 53328528777241)) (node (lf 138001528627387) (lf 864774696171208728) (lf 138001528627387) (lf 138001528627387)) (node (lf 12913288357932668993566) (lf 1116987273641721900) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 70927023726687) (lf 5682263782215928414216) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 10134610055) (lf 3195179) (lf 130852219371546) (lf 10134610055)) (node (lf 8560118009301034123428) (lf 1035935128356700206) (lf 8191345257408394657840) (lf 8560118009301034123428)) (node (lf 17114325167) (lf 9371810766343270563868) (lf 17114325167) (lf 17114325167)) (node (lf 15638257893) (lf 1026926274868215872) (lf 15638257893) (lf 15638257893))) (node (node (lf 117108257235077) (lf 3375457) (lf 1048644) (lf 117108257235077)) (node (lf 8781505959783715651750) (lf 116561319460936) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 9298113863140357341214) (lf 1728595) (lf 1728595)) (node (lf 958563) (lf 1144052852273938528) (lf 958563) (lf 958563))) (node (node (lf 33537319477275) (lf 107212584845336) (lf 8117414150532183326740) (lf 33537319477275)) (node (lf 417831) (lf 1144050654123114616) (lf 417831) (lf 417831)) (node (lf 48933972287513) (lf 9298275998224501112872) (lf 48933972287513) (lf 48933972287513)) (node (lf 136904835801273) (lf 1062947929356861476) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8338730055520019054755) (lf 878296496611885096) (lf 999917870841004064) (lf 8338730055520019054755)) (node (lf 68723839311931) (lf 1134990677303361560) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555800609) (lf 864786790799114286) (lf 53332555800609) (lf 53332555800609)) (node (lf 70927023808609) (lf 6494019600652427411464) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 10268778629) (lf 3506485) (lf 96768029491236) (lf 10268778629)) (node (lf 129204361715875) (lf 98965375418420) (lf 1062968266563715140) (lf 129204361715875)) (node (lf 96718788228421268019740704) (lf 1035913683048071196) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16846282987) (lf 1135012667535917120) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671562903) (lf 3195245) (lf 129757136912476) (lf 10671562903)) (node (lf 11879702701) (lf 116557561462868) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726248130400632852) (lf 9371720700947792756776) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023603) (lf 12013649934) (lf 2023603) (lf 2023603))) (node (node (lf 120956816408724) (lf 711654512359882780) (lf 8117360110635189665818) (lf 120956816408724)) (node (lf 1368215) (lf 6346436649659320827928) (lf 1368215) (lf 1368215)) (node (lf 136354006204568) (lf 9371756731943835041836) (lf 136354006204568) (lf 136354006204568)) (node (lf 17114816699) (lf 1044943977214443590) (lf 17114816699) (lf 17114816699))) (node (node (lf 99517145063557) (lf 1026913083346157608) (lf 8117333094534983532580) (lf 99517145063557)) (node (lf 68723570745373) (lf 7084306414808068325404) (lf 68723570745373) (lf 68723570745373)) (node (lf 59930430971941) (lf 9150611976940543574062) (lf 59930430971941) (lf 59930430971941)) (node (lf 3449251) (lf 8707836055084459556872) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155653) (lf 3178761) (lf 81373390077966) (lf 155653)) (node (lf 8412526040113757855906) (lf 1116999921246863400) (lf 8781442902787499622436) (lf 8412526040113757855906)) (node (lf 106115557187765) (lf 8412471988117571960860) (lf 106115557187765) (lf 106115557187765)) (node (lf 107598678058756990325784612) (lf 7084387492795500675124) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1269899) (lf 3506487) (lf 120957285662756) (lf 1269899)) (node (lf 8633913991695816810634) (lf 1035935128759353396) (lf 1062971565098647620) (lf 8633913991695816810634)) (node (lf 106115624304824) (lf 9150611967044938924060) (lf 106115624304824) (lf 106115624304824)) (node (lf 1941613) (lf 9298276011418640646208) (lf 1941613) (lf 1941613))) (node (node (lf 10671546503) (lf 3285391) (lf 130856782774366) (lf 10671546503)) (node (lf 12953460911) (lf 1035944475614822484) (lf 12953460911) (lf 12953460911)) (node (lf 121510330785941) (lf 8486285992607378423848) (lf 121510330785941) (lf 121510330785941)) (node (lf 1859763) (lf 12013830180) (lf 1859763) (lf 1859763))) (node (node (lf 18144022454295) (lf 783712106397941788) (lf 891797393312874522) (lf 18144022454295)) (node (lf 4362543157) (lf 8412471985918548705304) (lf 4362543157) (lf 4362543157)) (node (lf 14967070931) (lf 8412553061706957799468) (lf 14967070931) (lf 14967070931)) (node (lf 70926889607277) (lf 1112518865902731368) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 1335435) (lf 3375385) (lf 84672327663636) (lf 1335435)) (node (lf 15503515783) (lf 94567328907308) (lf 1044925282094219300) (lf 15503515783)) (node (lf 103915996946589) (lf 7822203199355556839452) (lf 103915996946589) (lf 103915996946589)) (node (lf 108203214782563847118798886) (lf 1135006070466150452) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1812111379) (lf 3260741) (lf 11409555498) (lf 1812111379)) (node (lf 103915460059301) (lf 1035930178205564986) (lf 8707908159957497610334) (lf 103915460059301)) (node (lf 127008023044231) (lf 774706002158518302) (lf 127008023044231) (lf 127008023044231)) (node (lf 69826438291503) (lf 1117018059967332424) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 119307280507017) (lf 3219847) (lf 8781388847497343172622) (lf 119307280507017)) (node (lf 417811) (lf 1144031966183538774) (lf 417811) (lf 417811)) (node (lf 119311441748167) (lf 8412580081105698816040) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712114389) (lf 16577691740) (lf 16712114389) (lf 16712114389))) (node (node (lf 999903581552459926) (lf 1116978478823964700) (lf 990882084149297184) (lf 999903581552459926)) (node (lf 16711688377) (lf 6862999526919656341528) (lf 16711688377) (lf 16711688377)) (node (lf 121510666338460) (lf 1135001672419442732) (lf 121510666338460) (lf 121510666338460)) (node (lf 139104664527037) (lf 120955406614536) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 90169886703749) (lf 3293473) (lf 90170288537626) (lf 90169886703749)) (node (lf 128104447402149) (lf 95666840338478) (lf 8707709976285125509168) (lf 128104447402149)) (node (lf 4228243487) (lf 8486340029205837201436) (lf 4228243487) (lf 4228243487)) (node (lf 57731273498665) (lf 9150548933142830039098) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 83418980840616371656237060) (lf 3424599) (lf 127555966140476) (lf 83418980840616371656237060)) (node (lf 25841409253391) (lf 1026926277485690944) (lf 25841409253391) (lf 25841409253391)) (node (lf 12101532535098123534344) (lf 9297996769550045495326) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16040960233) (lf 9298185950421209350228) (lf 16040960233) (lf 16040960233))) (node (node (lf 120407194837147) (lf 878294296514854936) (lf 81368424120340) (lf 120407194837147)) (node (lf 103915996881045) (lf 1135032463510175844) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106603545) (lf 1035920280117837864) (lf 48934106603545) (lf 48934106603545)) (node (lf 2023639) (lf 1071955127135223822) (lf 2023639) (lf 2023639))) (node (node (lf 87046201075363972919820312) (lf 963857191004717086) (lf 108856349327392) (lf 87046201075363972919820312)) (node (lf 138001528610987) (lf 963853888912949272) (lf 138001528610987) (lf 138001528610987)) (node (lf 139652943790294) (lf 9371972904725949218860) (lf 139652943790294) (lf 139652943790294)) (node (lf 140204578824415) (lf 8117233999950018412552) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1122313) (lf 3440943) (lf 12616957984) (lf 1122313)) (node (lf 1400875) (lf 1144009972192886830) (lf 1044938474622844988) (lf 1400875)) (node (lf 35738356162593) (lf 1116978477548503068) (lf 35738356162593) (lf 35738356162593)) (node (lf 136904835915945) (lf 954868680561950784) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 6641530511650192507012) (lf 3391845) (lf 129755660517446) (lf 6641530511650192507012)) (node (lf 1450033) (lf 125357412614216) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 9372062969021915398174) (lf 14698602707) (lf 14698602707)) (node (lf 1007667) (lf 9372081032898448162936) (lf 1007667) (lf 1007667))) (node (node (lf 33537319477269) (lf 83572212629528) (lf 8117540251321749930004) (lf 33537319477269)) (node (lf 1515699) (lf 6198808653873847435288) (lf 1515699) (lf 1515699)) (node (lf 66526426767385) (lf 783720899605282860) (lf 66526426767385) (lf 66526426767385)) (node (lf 1121531562716496056) (lf 98418102403120) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 55528894308389) (lf 837761898996252712) (lf 999920069864292384) (lf 55528894308389)) (node (lf 68723570860077) (lf 6198817663272125448220) (lf 68723570860077) (lf 68723570860077)) (node (lf 1859683) (lf 1035923578652524590) (lf 1859683) (lf 1859683)) (node (lf 70926889394241) (lf 8707655911099364409352) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 286739) (lf 3293449) (lf 93468018163726) (lf 286739)) (node (lf 8412526040113757855876) (lf 1144021519011135528) (lf 990882084149559332) (lf 8412526040113757855876)) (node (lf 103916399665325) (lf 9371702679952213475356) (lf 103916399665325) (lf 103916399665325)) (node (lf 134706081112293) (lf 9150422829054728552500) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 148437156880390) (lf 3440955) (lf 130852890460196) (lf 148437156880390)) (node (lf 26941055131685) (lf 1135014320561684532) (lf 127551939608644) (lf 26941055131685)) (node (lf 1630403) (lf 9298194926834138529820) (lf 1630403) (lf 1630403)) (node (lf 1639378441399468076) (lf 116554675683400) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 18143619751945) (lf 3391859) (lf 15570305128) (lf 18143619751945)) (node (lf 11879686313) (lf 1135023667417153620) (lf 11879686313) (lf 11879686313)) (node (lf 134705007206549) (lf 6862999535715749363752) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389599349) (lf 16577331248) (lf 8389599349) (lf 8389599349))) (node (node (lf 17044242358287) (lf 837755301926486044) (lf 1062934181703090202) (lf 17044242358287)) (node (lf 4362543145) (lf 774702703623634968) (lf 4362543145) (lf 4362543145)) (node (lf 16846119067) (lf 864785691287486508) (lf 16846119067) (lf 16846119067)) (node (lf 70926889492541) (lf 130853897240686) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1597603) (lf 3490073) (lf 96766955749396) (lf 1597603)) (node (lf 57727112241161) (lf 1035922481624170540) (lf 8117360119431282688042) (lf 57727112241161)) (node (lf 7084401006900703232156) (lf 9150368772665060474908) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 131407277777095) (lf 9372080995515052818484) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10403111059) (lf 3211591) (lf 118759067680816) (lf 10403111059)) (node (lf 130304812916909) (lf 1135009370007896122) (lf 130304812916909) (lf 130304812916909)) (node (lf 1035945575395639430) (lf 8412490003615593103390) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1648386740300070958) (lf 1135043453861691464) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 119309428007049) (lf 3441021) (lf 8191147080333092323342) (lf 119309428007049)) (node (lf 1466515) (lf 126456924258400) (lf 1466515) (lf 1466515)) (node (lf 119311441649815) (lf 9371810772940340330536) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549813) (lf 16577822828) (lf 16980549813) (lf 16980549813))) (node (node (lf 18144022470681) (lf 1144000076588236828) (lf 792726996127137824) (lf 18144022470681)) (node (lf 1531963) (lf 7822257240352062128152) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 9150539918246993887276) (lf 1826911) (lf 1826911)) (node (lf 1139548161054703804) (lf 130851011411976) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 2617319431) (lf 3375401) (lf 10335322138) (lf 2617319431)) (node (lf 101716168319113) (lf 963865987097739310) (lf 1062946276330995760) (lf 101716168319113)) (node (lf 12953575599) (lf 7822284264148849655836) (lf 12953575599) (lf 12953575599)) (node (lf 66527500738633) (lf 9150611983537613340730) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 99516339626131) (lf 3178841) (lf 13288128580) (lf 99516339626131)) (node (lf 96218744414351) (lf 1116998270033264704) (lf 96218744414351) (lf 96218744414351)) (node (lf 1925339) (lf 8412580075608140677150) (lf 1925339) (lf 1925339)) (node (lf 16040927409) (lf 1135024762163822678) (lf 16040927409) (lf 16040927409))) (node (node (lf 6862900449933387776138) (lf 878297595049787416) (lf 6936714443421567451156) (lf 6862900449933387776138)) (node (lf 6936804533563976614036) (lf 1117019164512288870) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526426882121) (lf 8486529186987256873000) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445950943320) (lf 98416625713178) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 2885984291) (lf 1026907585788018718) (lf 129749620391968) (lf 2885984291)) (node (lf 9224227824150620029082) (lf 7896161310237346398232) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1144036915530088606) (lf 9372080991117006307372) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 1148555360443678910) (lf 8559982879317617229832) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 9740205143286557491204) (lf 3260721) (lf 14764703776) (lf 9740205143286557491204)) (node (lf 1342104577880981547) (lf 864790093830291508) (lf 8707908141265799938108) (lf 1342104577880981547)) (node (lf 35737953509409) (lf 8412670146501176623132) (lf 35737953509409) (lf 35737953509409)) (node (lf 16712016041) (lf 963875879816708160) (lf 16712016041) (lf 16712016041))) (node (node (lf 7822230220957683957892) (lf 3408231) (lf 122060286967896) (lf 7822230220957683957892)) (node (lf 35737416605737) (lf 136352529055816) (lf 35737416605737) (lf 35737416605737)) (node (lf 1744981) (lf 774711499716657192) (lf 1744981) (lf 1744981)) (node (lf 2056437) (lf 891787497708085256) (lf 2056437) (lf 2056437))) (node (node (lf 85837127663781805736280084) (lf 1035911486507892760) (lf 8707854076080038838292) (lf 85837127663781805736280084)) (node (lf 2023609) (lf 702645109585575960) (lf 2023609) (lf 2023609)) (node (lf 119311441764505) (lf 9371729710346070769708) (lf 119311441764505) (lf 119311441764505)) (node (lf 8523833403) (lf 1071955129416925232) (lf 8523833403) (lf 8523833403))) (node (node (lf 88255274414894044227608580) (lf 92368305455144) (lf 1062977062656868384) (lf 88255274414894044227608580)) (node (lf 68723839311925) (lf 7084261378811794538524) (lf 68723839311925) (lf 68723839311925)) (node (lf 15369789603) (lf 954858784957300782) (lf 15369789603) (lf 15369789603)) (node (lf 14167680482238152835136) (lf 891787497708224520) (lf 14167680482238152835136) (lf 14167680482238152835136))))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 108861181181966) (lf 1204357)) (node (lf 6912598055) (lf 878300894926897196) (lf 1071946878650187812) (lf 6912598055)) (node (lf 139100906021037) (lf 7084324429206577840156) (lf 139100906021037) (lf 139100906021037)) (node (lf 1099008067021611234) (lf 864790090944610356) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 11745353871) (lf 3350935) (lf 11409063978) (lf 11745353871)) (node (lf 59926403964965) (lf 878307492936286266) (lf 8191345279398627213400) (lf 59926403964965)) (node (lf 6778593349) (lf 6346436652957855711262) (lf 6778593349) (lf 6778593349)) (node (lf 139104127639781) (lf 117654187327560) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 84626873552489231146975240) (lf 3375481) (lf 6493947546356924235790) (lf 84626873552489231146975240)) (node (lf 12953460905) (lf 117660831187030) (lf 12953460905) (lf 12953460905)) (node (lf 1098997070630109332) (lf 837761896110571560) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8389566565) (lf 974916) (lf 8389566565) (lf 8389566565))) (node (node (lf 87421577519247) (lf 954848892238331932) (lf 8191345245313766752282) (lf 87421577519247)) (node (lf 8120639529) (lf 8412490000317058220056) (lf 8120639529) (lf 8120639529)) (node (lf 53332555767837) (lf 8412580083304722071596) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658288700) (lf 9127067656) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2483101701) (lf 3326235) (lf 118757188632596) (lf 2483101701)) (node (lf 31339370061833) (lf 1135001673426501676) (lf 1044928579018194986) (lf 31339370061833)) (node (lf 9298010295745849426076) (lf 7084360458003596869660) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9076870068535266394310) (lf 8486367067296275890234) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1220629) (lf 3342663) (lf 129754184122416) (lf 1220629)) (node (lf 1062952877965025450) (lf 105562444988480) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 40136939708425) (lf 6862972508620426952734) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114718439) (lf 9150548947436481200212) (lf 17114718439) (lf 17114718439))) (node (node (lf 7969822186296669536392) (lf 3408255) (lf 1071934784022282254) (lf 7969822186296669536392)) (node (lf 93089501971846011145191444) (lf 138551552344160) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798002144061571222) (lf 1035920280117641256) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9298276040562678857908) (lf 2023552) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 53328528793625) (lf 783713205909569566) (lf 96761587040288) (lf 53328528793625)) (node (lf 94905178124558541550665754) (lf 8486340027006813945880) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364418591) (lf 9371909854331165917228) (lf 69825364418591) (lf 69825364418591)) (node (lf 1139544861982818492) (lf 6493893499862860808200) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 10134560903) (lf 3506473) (lf 122056126218266) (lf 10134560903)) (node (lf 128104984289417) (lf 1026916381881040942) (lf 8117540266714912718896) (lf 128104984289417)) (node (lf 12819325087) (lf 8486367050803601473564) (lf 12819325087) (lf 12819325087)) (node (lf 13282128667113555558440) (lf 954868679756546112) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 99516339658901) (lf 3277151) (lf 15570108484) (lf 99516339658901)) (node (lf 131403384938639) (lf 1144019867797536832) (lf 131403384938639) (lf 131403384938639)) (node (lf 761925) (lf 86867861635102) (lf 761925) (lf 761925)) (node (lf 1908913) (lf 1135033558256894048) (lf 1908913) (lf 1908913))) (node (node (lf 8043618172539877081226) (lf 864774700667502616) (lf 8560027921910960783380) (lf 8043618172539877081226)) (node (lf 9002857884217955877012) (lf 1144040762276560998) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769429) (lf 9150620980841263448104) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445145505848) (lf 130853897093152) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11476983971) (lf 1144001176099864606) (lf 999907975236206624) (lf 11476983971)) (node (lf 35738222026805) (lf 9150548914451132366872) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690018337) (lf 8412553062806469427246) (lf 53332690018337) (lf 53332690018337)) (node (lf 70927023841401) (lf 7969732104954111623176) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 9740205152083657170948) (lf 3391797) (lf 15972810784) (lf 9740205152083657170948)) (node (lf 129204227498147) (lf 954862086377865268) (lf 1044943972181000260) (lf 129204227498147)) (node (lf 96718788228421268288241712) (lf 9298122869240100470812) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16846266603) (lf 1026926274868412480) (lf 16846266603) (lf 16846266603))) (node (node (lf 5838675991) (lf 3178857) (lf 14496563288) (lf 5838675991)) (node (lf 1369129474381430824) (lf 139651063988296) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 51132995510293) (lf 8486276985408123666472) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056439) (lf 1071955126732570632) (lf 2056439) (lf 2056439))) (node (node (lf 121508719730843) (lf 1135014318682636312) (lf 1062934181702795290) (lf 121508719730843)) (node (lf 1564839) (lf 7084261376612771282968) (lf 1564839) (lf 1564839)) (node (lf 119311374647448) (lf 810742497369554988) (lf 119311374647448) (lf 119311374647448)) (node (lf 16980598971) (lf 135804182265924) (lf 16980598971) (lf 16980598971))) (node (node (lf 99517413531813) (lf 963862688562855976) (lf 6494019616045590200356) (lf 99517413531813)) (node (lf 33538661785629) (lf 6346436651858344083484) (lf 33538661785629) (lf 33538661785629)) (node (lf 8634112179769926238370) (lf 1135002771931267118) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3293443) (lf 8191246156226359771144) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3178773) (lf 127552879132686) (lf 1204359)) (node (lf 15503532199) (lf 878307491996762156) (lf 8560280132286187012132) (lf 15503532199)) (node (lf 139101174472885) (lf 9150359765465805717532) (lf 139101174472885) (lf 139101174472885)) (node (lf 1099008066820260004) (lf 9371810779537410097204) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1450127) (lf 3522881) (lf 122057199960106) (lf 1450127)) (node (lf 59927477755949) (lf 963872584167505978) (lf 8560289170271767347292) (lf 59927477755949)) (node (lf 56630687899719) (lf 6420241643651337650206) (lf 56630687899719) (lf 56630687899719)) (node (lf 16980484269) (lf 136347495694408) (lf 16980484269) (lf 16980484269))) (node (node (lf 84628054252200188107210760) (lf 3473785) (lf 990869989521358862) (lf 84628054252200188107210760)) (node (lf 1466419) (lf 1117010368419266646) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 9371783751342576058408) (lf 52232775721031) (lf 52232775721031)) (node (lf 7852564533) (lf 14496235571) (lf 7852564533) (lf 7852564533))) (node (node (lf 122606218043535) (lf 1026906486276390940) (lf 8707863086577828479002) (lf 122606218043535)) (node (lf 12416622745) (lf 6862972505321892069400) (lf 12416622745) (lf 12416622745)) (node (lf 121510733455517) (lf 963864884029227052) (lf 121510733455517) (lf 121510733455517)) (node (lf 139105067180253) (lf 103363220307976) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4630814725) (lf 3178785) (lf 129752305074196) (lf 4630814725)) (node (lf 89464347826474012186542088) (lf 810743599766863918) (lf 990885385100558378) (lf 89464347826474012186542088)) (node (lf 4362592287) (lf 9371756723147742019612) (lf 4362592287) (lf 4362592287)) (node (lf 9076870067985174806694) (lf 1144016568389795898) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 46732801187861) (lf 3473749) (lf 108864268189756) (lf 46732801187861)) (node (lf 26941189349391) (lf 963875882702389312) (lf 26941189349391) (lf 26941189349391)) (node (lf 57730333745221) (lf 7084387480700872769566) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407411994799) (lf 1117009263874277460) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 32437673631771) (lf 702645114081869848) (lf 8191048004439824875540) (lf 32437673631771)) (node (lf 103916265447589) (lf 1035953271707844708) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 954855486422417448) (lf 1777753) (lf 1777753)) (node (lf 974935) (lf 98415820701710) (lf 974935) (lf 974935))) (node (node (lf 53330676293661) (lf 864777999202385950) (lf 103358656905248) (lf 53330676293661)) (node (lf 103916399583387) (lf 864774697781821464) (lf 103916399583387) (lf 103916399583387)) (node (lf 140202699612375) (lf 1135001672419639340) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023595583) (lf 6051198663690790535176) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 11208351879) (lf 3244331) (lf 10335813658) (lf 11208351879)) (node (lf 8560081976655523119240) (lf 1116988374428614702) (lf 8560280138883256778800) (lf 8560081976655523119240)) (node (lf 17114325151) (lf 954848888547246108) (lf 17114325151) (lf 17114325151)) (node (lf 136904835916005) (lf 1035933474257174592) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 117110136316053) (lf 3440993) (lf 118760544075846) (lf 117110136316053)) (node (lf 8781442908838841073806) (lf 117657073008712) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5839167571) (lf 1116979577060327454) (lf 5839167571) (lf 5839167571)) (node (lf 958547) (lf 9150621013826612281444) (lf 958547) (lf 958547))) (node (node (lf 51129505521691) (lf 954846693215076376) (lf 972858889278619668) (lf 51129505521691)) (node (lf 516119) (lf 1144050657881211000) (lf 516119) (lf 516119)) (node (lf 66526426865689) (lf 9372062974519473537064) (lf 66526426865689) (lf 66526426865689)) (node (lf 1121531563521933528) (lf 806241101731463210) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1351717) (lf 783718703467708456) (lf 1044953867785797664) (lf 1351717)) (node (lf 33539064504365) (lf 1143997876692320280) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010313249) (lf 864786792409727022) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023808577) (lf 7305676339897124077576) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 11342520453) (lf 3522869) (lf 103365099356196) (lf 11342520453)) (node (lf 129205167055019) (lf 107214464090164) (lf 999920069864292420) (lf 129205167055019)) (node (lf 96718788228420168508112928) (lf 1116978477548699676) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 16040943787) (lf 1144019866924875840) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268893319) (lf 3342701) (lf 130856648556636) (lf 10268893319)) (node (lf 11879702701) (lf 116561319559252) (lf 11879702701) (lf 11879702701)) (node (lf 102762974708232082422267924) (lf 6862972514117985091624) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056419) (lf 16577052686) (lf 2056419) (lf 2056419))) (node (node (lf 120958896808090) (lf 756690508633669660) (lf 8191147086930162090010) (lf 120958896808090)) (node (lf 2023591) (lf 6862945483724127797272) (lf 2023591) (lf 2023591)) (node (lf 14967087323) (lf 7084387488397454164012) (lf 14967087323) (lf 14967087323)) (node (lf 16846250171) (lf 1112516664597741638) (lf 16846250171) (lf 16846250171))) (node (node (lf 125906229469349) (lf 1026927928699289640) (lf 8781415881189735350308) (lf 125906229469349)) (node (lf 95507501207548606221221916) (lf 756690504137375772) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 57731139018789) (lf 9298185929530488422446) (lf 57731139018789) (lf 57731139018789)) (node (lf 3482023) (lf 8560280116893024223240) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286725) (lf 3211529) (lf 84671925010446) (lf 286725)) (node (lf 8412490009117514285188) (lf 1134999474403246120) (lf 846766894463025188) (lf 8412490009117514285188)) (node (lf 106115557187757) (lf 8486258964412544385052) (lf 106115557187757) (lf 106115557187757)) (node (lf 130307766132963) (lf 7896044232040197341236) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 1400971) (lf 3522871) (lf 122056797306916) (lf 1400971)) (node (lf 8633913990596238000266) (lf 1116991672963498036) (lf 122054381387844) (lf 8633913990596238000266)) (node (lf 106115624304816) (lf 9298185919634883772444) (lf 106115624304816) (lf 106115624304816)) (node (lf 8389501029) (lf 9372062987713613070400) (lf 8389501029) (lf 8389501029))) (node (node (lf 14429708439) (lf 3309935) (lf 14899216478) (lf 14429708439)) (node (lf 1450159) (lf 1117009265149542484) (lf 1450159) (lf 1450159)) (node (lf 134705007239381) (lf 9150368779262130241576) (lf 134705007239381) (lf 134705007239381)) (node (lf 1728691) (lf 12013879338) (lf 1728691) (lf 1728691))) (node (node (lf 18144022454287) (lf 878297595318222876) (lf 990876586591420442) (lf 18144022454287)) (node (lf 3825639465) (lf 6641602569237720039448) (lf 3825639465) (lf 3825639465)) (node (lf 16846151899) (lf 9150422824656682041388) (lf 16846151899) (lf 16846151899)) (node (lf 70926889607261) (lf 1071984266676387944) (lf 70926889607261) (lf 70926889607261)))) (node (node (node (lf 1597579) (lf 3408153) (lf 9932374036) (lf 1597579)) (node (lf 8486285992611741450374) (lf 107213927219244) (lf 8781713118765142343716) (lf 8486285992611741450374)) (node (lf 139100905971885) (lf 7895990175650529263644) (lf 139100905971885) (lf 139100905971885)) (node (lf 108203214755541699262988326) (lf 1144013269855109172) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10134659219) (lf 3293509) (lf 103365904662576) (lf 10134659219)) (node (lf 130303739125925) (lf 1035935129162006586) (lf 8781713150650979549278) (lf 130303739125925)) (node (lf 126458200121538) (lf 7822194193255813709854) (lf 126458200121538) (lf 126458200121538)) (node (lf 201219084509286) (lf 1144039658134208584) (lf 201219084509286) (lf 201219084509286))) (node (node (lf 101715094446217) (lf 3375485) (lf 765690006542303246) (lf 101715094446217)) (node (lf 1482931) (lf 125353654517856) (lf 1482931) (lf 1482931)) (node (lf 119311441748119) (lf 8486367057400671240232) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712114357) (lf 15570722920) (lf 16712114357) (lf 16712114357))) (node (node (lf 999903581552459918) (lf 1116999920441557020) (lf 999889283538255904) (lf 999903581552459918)) (node (lf 12416524441) (lf 810731502253277208) (lf 12416524441) (lf 12416524441)) (node (lf 138553297944732) (lf 1144008871808401452) (lf 138553297944732) (lf 138553297944732)) (node (lf 139104664395965) (lf 122054918258696) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1105927) (lf 3326241) (lf 93468823470106) (lf 1105927)) (node (lf 97318121824393) (lf 107214061240366) (lf 891809487940780080) (lf 97318121824393)) (node (lf 8523341871) (lf 9150422815860589019164) (lf 8523341871) (lf 8523341871)) (node (lf 66527500755017) (lf 1026922976333529146) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 86321931657363) (lf 3473751) (lf 129754989428796) (lf 86321931657363)) (node (lf 61026049810447) (lf 1026927930309902400) (lf 61026049810447) (lf 61026049810447)) (node (lf 12101532535098123517960) (lf 864777994706092062) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1958125) (lf 9298276022413756923988) (lf 1958125) (lf 1958125))) (node (node (lf 102814874558611) (lf 774702708119928856) (lf 999880487445200916) (lf 102814874558611)) (node (lf 134702859460773) (lf 1144039659006836836) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332287348809) (lf 1116985074618466344) (lf 53332287348809) (lf 53332287348809)) (node (lf 2039929) (lf 738671710735466516) (lf 2039929) (lf 2039929))) (node (node (lf 10625756967207516225564) (lf 963877533244899358) (lf 118753161936928) (lf 10625756967207516225564)) (node (lf 138001260044443) (lf 83569326751768) (lf 138001260044443) (lf 138001260044443)) (node (lf 122610177982622) (lf 9298194935630231552044) (lf 122610177982622) (lf 122610177982622)) (node (lf 140204578824383) (lf 8191020976244990836744) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 22541666164743) (lf 3178801) (lf 557088) (lf 22541666164743)) (node (lf 32438747504683) (lf 1144021519413788718) (lf 1062952873400762428) (lf 32438747504683)) (node (lf 35738221944865) (lf 1134992876326420508) (lf 35738221944865) (lf 35738221944865)) (node (lf 16712016101) (lf 9150539929242110165056) (lf 16712016101) (lf 16712016101))) (node (node (lf 7822122132367603810436) (lf 3457381) (lf 130855172161606) (lf 7822122132367603810436)) (node (lf 26941189365801) (lf 126453166161992) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134419) (lf 6641602578033813061672) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 12013600776) (lf 811091) (lf 811091))) (node (node (lf 51129505521685) (lf 107212585041944) (lf 8781623037976501747732) (lf 51129505521685)) (node (lf 1564857) (lf 6346382606463792283672) (lf 1564857) (lf 1564857)) (node (lf 103971162662587912732344344) (lf 8486285994806401679404) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056315) (lf 891811144321777712) (lf 2056315) (lf 2056315))) (node (node (lf 55528894341157) (lf 878304193193394216) (lf 1044956066809085984) (lf 55528894341157)) (node (lf 68723570860061) (lf 6346391615862070296604) (lf 68723570860061) (lf 68723570860061)) (node (lf 6913040483) (lf 1116988373153153070) (lf 6913040483) (lf 6913040483)) (node (lf 70926620958785) (lf 8781442887394336833544) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 1161947396767268868) (lf 3326217) (lf 96766553096206) (lf 1161947396767268868)) (node (lf 1368103) (lf 783720902490964012) (lf 999889283538518052) (lf 1368103)) (node (lf 103916399665309) (lf 6420241642551826022428) (lf 103916399665309) (lf 103916399665309)) (node (lf 130307766132901) (lf 9297996781644673400884) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 148437157003279) (lf 3178813) (lf 11006902308) (lf 148437157003279)) (node (lf 33538393350187) (lf 1144013270727770164) (lf 8560280150977884684358) (lf 33538393350187)) (node (lf 1728707) (lf 9298275991627431346204) (lf 1728707) (lf 1728707)) (node (lf 15906726117) (lf 1117009263874179144) (lf 15906726117) (lf 15906726117))) (node (node (lf 48930482233365) (lf 3424627) (lf 130857722298476) (lf 48930482233365)) (node (lf 12953460909) (lf 1144030862913814612) (lf 12953460909) (lf 12953460909)) (node (lf 1098999269854716114) (lf 7084360464600666636328) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 8121131109) (lf 12617932860) (lf 8121131109) (lf 8121131109))) (node (node (lf 52228882915351) (lf 878304192388087836) (lf 8560181047596826542106) (lf 52228882915351)) (node (lf 4362543129) (lf 7822194189957278826520) (lf 4362543129) (lf 4362543129)) (node (lf 9224371956933029675162) (lf 7822284272944942678060) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889361469) (lf 78074452492296) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 7158066364012550996100) (lf 3162395) (lf 103364025614356) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 1035935128222482476) (lf 8707655929791062081578) (lf 26940786647049)) (node (lf 9298023808194401697964) (lf 9297942725255005323292) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 128108608413863) (lf 864793387868880954) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14161207443) (lf 3227975) (lf 120958090969136) (lf 14161207443)) (node (lf 130304812884133) (lf 1135014320964337722) (lf 130304812884133) (lf 130304812884133)) (node (lf 1035945575395639430) (lf 9150359766565317345310) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943847) (lf 1144050653250650184) (lf 16040943847) (lf 16040943847))) (node (node (lf 828746454143238280) (lf 3539325) (lf 999877188910612494) (lf 828746454143238280)) (node (lf 1482805) (lf 136348770959456) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 954855485617012776) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443547861) (lf 15973376110) (lf 16443547861) (lf 16443547861))) (node (node (lf 35736342749213) (lf 1144021518205829148) (lf 990885382684229664) (lf 35736342749213)) (node (lf 33539064422427) (lf 7896044216647034552344) (lf 33539064422427) (lf 33539064422427)) (node (lf 69825498701911) (lf 9298113870836938735660) (lf 69825498701911) (lf 69825498701911)) (node (lf 1139548161054572732) (lf 9127854088) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4764803079) (lf 3408169) (lf 108861986488346) (lf 4764803079)) (node (lf 128105521160357) (lf 963877534318641198) (lf 1071953475719954480) (lf 128105521160357)) (node (lf 12953575583) (lf 7896071240443822080028) (lf 12953575583) (lf 12953575583)) (node (lf 66527500738601) (lf 9150620990736868098106) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 117108525670547) (lf 3277145) (lf 14496235588) (lf 117108525670547)) (node (lf 105015105904783) (lf 1116999922857476160) (lf 105015105904783) (lf 105015105904783)) (node (lf 1794187) (lf 9150449838557864919070) (lf 1794187) (lf 1794187)) (node (lf 1958065) (lf 9150621006130030886998) (lf 1958065) (lf 1958065))) (node (node (lf 8043492070650799079562) (lf 810731505138958360) (lf 738671707312914452) (lf 8043492070650799079562)) (node (lf 9002857885867424759972) (lf 1135033559263707238) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106505241) (lf 9150611973642008690728) (lf 48934106505241) (lf 48934106505241)) (node (lf 113643749955258445950943288) (lf 1112511164086730778) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 11208532131) (lf 1035914785042776094) (lf 130849266237472) (lf 11208532131)) (node (lf 9224218816401005428890) (lf 954846690329395224) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 70925010329693) (lf 6862999539014284247086) (lf 70925010329693) (lf 70925010329693)) (node (lf 1148555360443547838) (lf 990866690986475528) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 9740205152082650513412) (lf 3309873) (lf 14898937888) (lf 9740205152082650513412)) (node (lf 96218878664867) (lf 878307492533633076) (lf 972886377069330500) (lf 96218878664867)) (node (lf 70922862534689) (lf 9150539909450900865052) (lf 70922862534689) (lf 70922862534689)) (node (lf 1117020816129425576) (lf 9150548936441364922432) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7822230220957885309060) (lf 3424615) (lf 127557845188696) (lf 7822230220957885309060)) (node (lf 11215908654132681343016) (lf 138547794247752) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 51133264076869) (lf 7822194198753371848744) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007267) (lf 1112511162878771208) (lf 2007267) (lf 2007267))) (node (node (lf 10478164998020239958036) (lf 1116976279800709144) (lf 765696601867157530) (lf 10478164998020239958036)) (node (lf 1564851) (lf 702645111196188696) (lf 1564851) (lf 1564851)) (node (lf 136903762043033) (lf 6862999537914772619308) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114833147) (lf 1112511166368432188) (lf 17114833147) (lf 17114833147))) (node (node (lf 95119098552483) (lf 107213658587176) (lf 127551939608608) (lf 95119098552483)) (node (lf 35738221912093) (lf 7895918118056491204636) (lf 35738221912093) (lf 35738221912093)) (node (lf 15772475619) (lf 9298113871936450363438) (lf 15772475619) (lf 15772475619)) (node (lf 14167680481138641207360) (lf 990866690986770440) (lf 14167680481138641207360) (lf 14167680481138641207360))))) (node (node (node (node (lf 1335429) (lf 3260687) (lf 118756785979406) (lf 1335429)) (node (lf 11342766243) (lf 837764098019508268) (lf 90168543969316) (lf 11342766243)) (node (lf 139100906021021) (lf 774704902646890524) (lf 139100906021021) (lf 139100906021021)) (node (lf 9003074085041039229092) (lf 8412580087702768582708) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 783713206178758790) (lf 3375425) (lf 108863060230186) (lf 783713206178758790)) (node (lf 59927477723179) (lf 102263910105146) (lf 8560280160873489334360) (lf 59927477723179)) (node (lf 55531042054213) (lf 6862945487022662680606) (lf 55531042054213) (lf 55531042054213)) (node (lf 139104127639725) (lf 1117010363385823304) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 84628054144109948558278664) (lf 3408249) (lf 693632412504244238) (lf 84628054144109948558278664)) (node (lf 12953460905) (lf 1026938372113596502) (lf 12953460905) (lf 12953460905)) (node (lf 1098999269653364884) (lf 8412553059507934543912) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389566549) (lf 2023492) (lf 8389566549) (lf 8389566549))) (node (node (lf 105014032031887) (lf 963877533110681628) (lf 8560280126788628873242) (lf 105014032031887)) (node (lf 8120639513) (lf 9150359763266782461976) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057693) (lf 9150449846254446313516) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672121417788) (lf 90169080578056) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4630585349) (lf 3391773) (lf 120956211920916) (lf 4630585349)) (node (lf 57727649128457) (lf 1135014320024813612) (lf 1071950177185071146) (lf 57727649128457)) (node (lf 1564735) (lf 810733701276532764) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266394278) (lf 9150449853951027707962) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 29139004497941) (lf 3490121) (lf 130853695766576) (lf 29139004497941)) (node (lf 1062952877763674276) (lf 107215269199936) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 57730333745223) (lf 783713203023888414) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911023) (lf 9298122900026426048596) (lf 16040911023) (lf 16040911023))) (node (node (lf 972878684850667656) (lf 3441023) (lf 8560262105793049591822) (lf 972878684850667656)) (node (lf 93091568025198314593337380) (lf 139647305891936) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076770979996205891734) (lf 1116985074618269736) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 991351) (lf 806234502782550030) (lf 991351) (lf 991351))) (node (node (lf 53330676293663) (lf 878297595452440606) (lf 990888681219162144) (lf 53330676293663)) (node (lf 105016045559979) (lf 9150422813661565763608) (lf 105016045559979) (lf 105016045559979)) (node (lf 1576312652513853470) (lf 1026915279752134700) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 2089087) (lf 7305550239107557474312) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208302727) (lf 3522857) (lf 127553684439066) (lf 11208302727)) (node (lf 128105521160329) (lf 1026927929101942830) (lf 8191327243009885143088) (lf 128105521160329)) (node (lf 17114325179) (lf 9150449837458353291292) (lf 17114325179) (lf 17114325179)) (node (lf 13282196222757367775272) (lf 963875879145504832) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 117108525703317) (lf 3318163) (lf 15838576708) (lf 117108525703317)) (node (lf 131404458745999) (lf 1144021520621748288) (lf 131404458745999) (lf 131404458745999)) (node (lf 892997) (lf 1026907583170543646) (lf 892997) (lf 892997)) (node (lf 130857723297968) (lf 1135043453861691488) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 1286173) (lf 878307490654584856) (lf 8560054943508725055508) (lf 1286173)) (node (lf 516153) (lf 1135043454868357240) (lf 516153) (lf 516153)) (node (lf 53332287332377) (lf 9298194933431208296488) (lf 53332287332377) (lf 53332287332377)) (node (lf 136905641238745) (lf 98417297096740) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15235080355) (lf 1144021518340046878) (lf 1044943972181000224) (lf 15235080355)) (node (lf 35738222026797) (lf 1026904284635856920) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010329633) (lf 8486340039101441851438) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023841377) (lf 8117306057544056471560) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 10268778631) (lf 3424565) (lf 1048608) (lf 10268778631)) (node (lf 129205167038635) (lf 954870335466537012) (lf 1062958370958917700) (lf 129205167038635)) (node (lf 96718788228421268288241696) (lf 9371909845535072895004) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726059) (lf 1035933474257371200) (lf 15906726059) (lf 15906726059))) (node (node (lf 5838725143) (lf 3228009) (lf 122060555403356) (lf 5838725143)) (node (lf 1369129474381414440) (lf 963886877818667092) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 102762974726248130400632900) (lf 9150359772062875484200) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023651) (lf 1112519958971924488) (lf 2023651) (lf 2023651))) (node (node (lf 121508719730837) (lf 1143997877564981272) (lf 738675005847797786) (lf 121508719730837)) (node (lf 1564823) (lf 711652308840333336) (lf 1564823) (lf 1564823)) (node (lf 1117012018962530456) (lf 9150395803058917769260) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 17114816747) (lf 127555362160708) (lf 17114816747) (lf 17114816747))) (node (node (lf 95119098552453) (lf 92368305651752) (lf 6936741473815424745508) (lf 95119098552453)) (node (lf 68723570810925) (lf 6420223628153316507676) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876069) (lf 1144009971320225838) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 8560181037701221892104) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3195157) (lf 129751902421006) (lf 1335431)) (node (lf 15503515811) (lf 107213927022636) (lf 8707854084876131860516) (lf 15503515811)) (node (lf 106115557073053) (lf 9297933718055750565916) (lf 106115557073053) (lf 106115557073053)) (node (lf 1099008067021611172) (lf 98962489540660) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 1450121) (lf 3547567) (lf 127554758180906) (lf 1450121)) (node (lf 59927477723173) (lf 102263910301754) (lf 999920072146010204) (lf 59927477723173)) (node (lf 1468229559387750471) (lf 6641602572536254922782) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 139104127590573) (lf 138546787385416) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84628054252200188107194376) (lf 3506553) (lf 78073915768846) (lf 84628054252200188107194376)) (node (lf 434227) (lf 1135024763170685014) (lf 434227) (lf 434227)) (node (lf 103367511432038939215151126) (lf 864783492264230952) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852433461) (lf 14496981080) (lf 7852433461) (lf 7852433461))) (node (node (lf 122608365592719) (lf 1026927927893983260) (lf 8781650062872800903194) (lf 122608365592719)) (node (lf 16711622837) (lf 783709902878392344) (lf 16711622837) (lf 16711622837)) (node (lf 139103053766813) (lf 94564443029548) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067180221) (lf 9127362568) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 10000343173) (lf 3211553) (lf 130851816718356) (lf 10000343173)) (node (lf 89464347826477860678582280) (lf 837765197531136046) (lf 8707863095373921501226) (lf 89464347826477860678582280)) (node (lf 4228341807) (lf 7084387479601361141788) (lf 4228341807) (lf 4228341807)) (node (lf 1908841) (lf 9298113878533520130106) (lf 1908841) (lf 1908841))) (node (node (lf 83417800140907063963435012) (lf 3490133) (lf 118759872987196) (lf 83417800140907063963435012)) (node (lf 61026184060971) (lf 963877535526600768) (lf 61026184060971) (lf 61026184060971)) (node (lf 48933166948361) (lf 837756398552432670) (lf 48933166948361) (lf 48933166948361)) (node (lf 140203773485231) (lf 1135023662652194900) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1270031589472165906) (lf 878287699444989976) (lf 8559982885914686996500) (lf 1270031589472165906)) (node (lf 103916265447573) (lf 1117018061242564708) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287348821) (lf 9298113868637915480104) (lf 53332287348821) (lf 53332287348821)) (node (lf 2040055) (lf 891811142040076302) (lf 2040055) (lf 2040055))) (node (node (lf 53330676293657) (lf 878307491057238046) (lf 999902477677985824) (lf 53330676293657)) (node (lf 138001394393259) (lf 9298023787849274884120) (lf 138001394393259) (lf 138001394393259)) (node (lf 122610245099679) (lf 1144008871808598060) (lf 122610245099679) (lf 122610245099679)) (node (lf 115457138711704186634747966) (lf 6493920521460625080328) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13355835527) (lf 3309867) (lf 11006148640) (lf 13355835527)) (node (lf 8560118005452542083208) (lf 1116999921649516590) (lf 8707863098672456384560) (lf 8560118005452542083208)) (node (lf 9371810785588751483038) (lf 85768350007324) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 128108608659625) (lf 1116998268757803072) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 117108525670533) (lf 3490145) (lf 120959567364166) (lf 117108525670533)) (node (lf 8781505959783715651726) (lf 9328918600) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430150867) (lf 1134993975838244894) (lf 14430150867) (lf 14430150867)) (node (lf 958515) (lf 9298276031209849946212) (lf 958515) (lf 958515))) (node (node (lf 33537051025429) (lf 954870333587488792) (lf 990873288056537108) (lf 33537051025429)) (node (lf 319511) (lf 1144052853146370172) (lf 319511) (lf 319511)) (node (lf 66526963769417) (lf 9372080988917983051816) (lf 66526963769417) (lf 66526963769417)) (node (lf 1121531563521933496) (lf 1112511165160472618) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 24741763391523) (lf 878297596123529256) (lf 1062968266563715104) (lf 24741763391523)) (node (lf 33539064504349) (lf 9298275989428408090648) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010280481) (lf 954858784151896110) (lf 70925010280481) (lf 70925010280481)) (node (lf 70927023611969) (lf 792708305771692040) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 11342651529) (lf 3359031) (lf 11006410788) (lf 11342651529)) (node (lf 129205167022243) (lf 1026919680415924276) (lf 1044956066809086020) (lf 129205167022243)) (node (lf 106115691421873) (lf 1134992876326617116) (lf 106115691421873) (lf 106115691421873)) (node (lf 15772442795) (lf 9298185939426093072448) (lf 15772442795) (lf 15772442795))) (node (node (lf 14429659287) (lf 3162479) (lf 14764998748) (lf 14429659287)) (node (lf 106114751783081) (lf 1026937272601968724) (lf 106114751783081) (lf 106114751783081)) (node (lf 102762974726248130400518164) (lf 7084333443002902364200) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056403) (lf 12013748250) (lf 2056403) (lf 2056403))) (node (node (lf 990895282651873428) (lf 878294296783290396) (lf 846761396904886298) (lf 990895282651873428)) (node (lf 2023575) (lf 7084306412609045069848) (lf 2023575) (lf 2023575)) (node (lf 14832853203) (lf 837764093523214380) (lf 14832853203) (lf 14832853203)) (node (lf 16846119099) (lf 1062958375723958342) (lf 16846119099) (lf 16846119099))) (node (node (lf 125906229502117) (lf 1035920282600914984) (lf 792723698934480932) (lf 125906229502117)) (node (lf 95509714830349899919687724) (lf 7822176177757792567324) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 59930162274341) (lf 9150620984139798331438) (lf 59930162274341) (lf 59930162274341)) (node (lf 3514795) (lf 8707854069482969071624) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155655) (lf 3227913) (lf 9529720846) (lf 155655)) (node (lf 8412526037914533249156) (lf 1135014319756378152) (lf 7305757420083579682852) (lf 8412526037914533249156)) (node (lf 106115557187741) (lf 9150341751067296202780) (lf 106115557187741) (lf 106115557187741)) (node (lf 128108474425509) (lf 837768493180338228) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1171471) (lf 3359035) (lf 127554355527716) (lf 1171471)) (node (lf 8633913991695749628042) (lf 1116999922052169780) (lf 1062977062656868420) (lf 8633913991695749628042)) (node (lf 106115624272048) (lf 9371972895929856196636) (lf 106115624272048) (lf 106115624272048)) (node (lf 68726792429613) (lf 9372081002112122585152) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14429642887) (lf 3342703) (lf 129757942218856) (lf 14429642887)) (node (lf 106114751766697) (lf 1117009268907638868) (lf 106114751766697) (lf 106114751766697)) (node (lf 121510599237781) (lf 9297942731852075089960) (lf 121510599237781) (lf 121510599237781)) (node (lf 9224480056518695862450) (lf 16577282090) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52229017165851) (lf 810733704162213916) (lf 999883785980379162) (lf 52229017165851)) (node (lf 3825639449) (lf 6862963498122637312024) (lf 3825639449) (lf 3825639449)) (node (lf 14967070875) (lf 9297996777246626889772) (lf 14967070875) (lf 14967070875)) (node (lf 70926889558109) (lf 1071986465699643500) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 1335443) (lf 3424537) (lf 90169885884436) (lf 1335443)) (node (lf 1384489) (lf 1026915282369413164) (lf 792726997469364266) (lf 1384489)) (node (lf 139100905971869) (lf 783712103512260636) (lf 139100905971869) (lf 139100905971869)) (node (lf 131407277777123) (lf 9298276004821570879540) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 10403094675) (lf 3342661) (lf 11811717168) (lf 10403094675)) (node (lf 130304812884139) (lf 1116994971498381370) (lf 130304812884139) (lf 130304812884139)) (node (lf 117661100425350) (lf 7895981169550786134046) (lf 117661100425350) (lf 117661100425350)) (node (lf 201218077802542) (lf 1117019159478976584) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 119307280490633) (lf 3391869) (lf 792711604306575374) (lf 119307280490633)) (node (lf 1532083) (lf 125357412614240) (lf 1532083) (lf 1532083)) (node (lf 122610110881991) (lf 9150449844055423057960) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549861) (lf 16577790056) (lf 16980549861) (lf 16980549861))) (node (node (lf 999903581552427150) (lf 1134992877333479452) (lf 1044925280483049504) (lf 999903581552427150)) (node (lf 16711622825) (lf 9150395792063801491480) (lf 16711622825) (lf 16711622825)) (node (lf 1135028616763703452) (lf 954857685445673004) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139104127525053) (lf 127552476479496) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1006706695) (lf 3195173) (lf 96767358402586) (lf 1006706695)) (node (lf 101716705222821) (lf 954858787842981934) (lf 990888681219326000) (lf 101716705222821)) (node (lf 8523341855) (lf 9297996768450533867548) (lf 8523341855) (lf 8523341855)) (node (lf 66527500754985) (lf 1035930175722487866) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 99516071190675) (lf 3490135) (lf 130854501072956) (lf 99516071190675)) (node (lf 91277957943850287122169894) (lf 1035933476740448320) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1794243) (lf 7822284265248361283614) (lf 1794243) (lf 1794243)) (node (lf 16040960177) (lf 9372081013107238862932) (lf 16040960177) (lf 16040960177))) (node (node (lf 120409073885339) (lf 878296495538143256) (lf 1062930883167911956) (lf 120409073885339)) (node (lf 134702859460757) (lf 1144039662764933220) (lf 134702859460757) (lf 134702859460757)) (node (lf 66526963769431) (lf 1134999473396383784) (lf 66526963769431) (lf 66526963769431)) (node (lf 70926621122649) (lf 792714906264010772) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 10625756967207516225560) (lf 86870747512862) (lf 122052099473440) (lf 10625756967207516225560)) (node (lf 7010609527555859234970) (lf 1116976278525247512) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139652943790238) (lf 9298276000423524368428) (lf 139652943790238) (lf 139652943790238)) (node (lf 140203773386943) (lf 8559955857719852957704) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 40134926082057) (lf 3211569) (lf 13288128544) (lf 40134926082057)) (node (lf 10994520702001000833058) (lf 837768496066019380) (lf 103362683502652) (lf 10994520702001000833058)) (node (lf 70922862567473) (lf 1144000075715379228) (lf 70922862567473) (lf 70922862567473)) (node (lf 15638241449) (lf 9298113881832055013440) (lf 15638241449) (lf 15638241449))) (node (node (lf 7822230220957885309074) (lf 3539301) (lf 13288603718) (lf 7822230220957885309074)) (node (lf 35737416622125) (lf 126456924258376) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569875) (lf 6862963506918730334248) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 16577003528) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51131384602653) (lf 1026904287253135384) (lf 8191345242015231868948) (lf 51131384602653)) (node (lf 1515687) (lf 6862891440528599253016) (lf 1515687) (lf 1515687)) (node (lf 103972048137830297449857048) (lf 9150368781461153497132) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8523849851) (lf 1044933531652653104) (lf 8523849851) (lf 8523849851))) (node (node (lf 88255274378863047984037892) (lf 864783496760524840) (lf 1071977664975962144) (lf 88255274378863047984037892)) (node (lf 35738221977645) (lf 6420178592157042720796) (lf 35738221977645) (lf 35738221977645)) (node (lf 15504023779) (lf 1135002771931070510) (lf 15504023779) (lf 15504023779)) (node (lf 14167680482238421467200) (lf 8117414143935113560072) (lf 14167680482238421467200) (lf 14167680482238421467200))))) (node (node (node (node (lf 1106053) (lf 3162383) (lf 103363622961166) (lf 1106053)) (node (lf 3154452519) (lf 878297596391964716) (lf 1044925280483311652) (lf 3154452519)) (node (lf 139100906021045) (lf 6641602571436743295004) (lf 139100906021045) (lf 139100906021045)) (node (lf 134705812644005) (lf 864790089333997620) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1215997190170861574) (lf 3195197) (lf 96768432144426) (lf 1215997190170861574)) (node (lf 59926672416811) (lf 1144021519816441908) (lf 8707908146763358076998) (lf 59926672416811)) (node (lf 1859779) (lf 9372062967922403770396) (lf 1859779) (lf 1859779)) (node (lf 16980484331) (lf 1135023662652096584) (lf 16980484331) (lf 16980484331))) (node (node (lf 48929945329673) (lf 3506547) (lf 15838740588) (lf 48929945329673)) (node (lf 12953460909) (lf 1144030866671910996) (lf 12953460909) (lf 12953460909)) (node (lf 990910679573217428) (lf 810740296735686696) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8121131093) (lf 557107) (lf 8121131093) (lf 8121131093))) (node (node (lf 52228882915343) (lf 864776899690758172) (lf 8707755000186771390490) (lf 52228882915343)) (node (lf 8120705081) (lf 7895981166252251250712) (lf 8120705081) (lf 8120705081)) (node (lf 1810525) (lf 7896071249239915102252) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 81372987424776) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1089541) (lf 3195163) (lf 9932668948) (lf 1089541)) (node (lf 57727649128485) (lf 1116987274916986924) (lf 8560136020396645777450) (lf 57727649128485)) (node (lf 9298023808194401697948) (lf 9371729701549977747484) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 131407143526599) (lf 864793389479493690) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161240211) (lf 3260743) (lf 122057602613296) (lf 14161240211)) (node (lf 846773498580123812) (lf 1144016569262653498) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 48933166964805) (lf 9297933719155262193694) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114718443) (lf 1144052852273938504) (lf 17114718443) (lf 17114718443))) (node (node (lf 972861642219094152) (lf 3359103) (lf 1044913185855406094) (lf 972861642219094152)) (node (lf 33538930286613) (lf 136352529055840) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976533143) (lf 92365419773992) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443547829) (lf 16577839214) (lf 16443547829) (lf 16443547829))) (node (node (lf 53328528793629) (lf 756691608145297438) (lf 999892582073188384) (lf 53328528793629)) (node (lf 34638576050203) (lf 837753100017549336) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690001951) (lf 9371900847131911159852) (lf 53332690001951) (lf 53332690001951)) (node (lf 1139548160517701820) (lf 5460875831733246869512) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4764852231) (lf 3424553) (lf 118757591285786) (lf 4764852231)) (node (lf 128104447385737) (lf 95666840535086) (lf 7969885249331675054128) (lf 128104447385737)) (node (lf 17114341567) (lf 864776896805077020) (lf 17114341567) (lf 17114341567)) (node (lf 57731139051561) (lf 9298276008120105762874) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 117110136283283) (lf 3162463) (lf 14764703812) (lf 117110136283283)) (node (lf 131404458746027) (lf 1135012668542779456) (lf 131404458746027) (lf 131404458746027)) (node (lf 1925259) (lf 9298023791147809767454) (lf 1925259) (lf 1925259)) (node (lf 1941737) (lf 1117018059967332448) (lf 1941737) (lf 1941737))) (node (node (lf 8043618172539944263818) (lf 837753102903230488) (lf 7969732111551181389844) (lf 8043618172539944263818)) (node (lf 9002857885867424759956) (lf 1135033563021803622) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426882073) (lf 9298185926231953539112) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955258445950812216) (lf 135802302988320) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 11476967587) (lf 1116979578335592478) (lf 8590491680) (lf 11476967587)) (node (lf 9224227823600260169882) (lf 9150539907251877609496) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690051105) (lf 7084387489496965791790) (lf 53332690051105) (lf 53332690051105)) (node (lf 1148553160883421374) (lf 1062924286098145288) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 79791760605869319544422404) (lf 3326257) (lf 15570108448) (lf 79791760605869319544422404)) (node (lf 102816082665643) (lf 98965375221812) (lf 990900775847247940) (lf 102816082665643)) (node (lf 70922862469153) (lf 9298113862040845713436) (lf 70922862469153) (lf 70922862469153)) (node (lf 16040960235) (lf 9298122889031309770816) (lf 16040960235) (lf 16040960235))) (node (node (lf 1237015) (lf 3457383) (lf 129756868477016) (lf 1237015)) (node (lf 1369121227842879528) (lf 138551552344136) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 51133264076821) (lf 774711501327269928) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007251) (lf 1112516660436992008) (lf 2007251) (lf 2007251))) (node (node (lf 103914386186389) (lf 1116999920173121560) (lf 846761396367786010) (lf 103914386186389)) (node (lf 1466535) (lf 6346391613663047041048) (lf 1466535) (lf 1466535)) (node (lf 136903762026649) (lf 7084360466799689891884) (lf 136903762026649) (lf 136903762026649)) (node (lf 16980599019) (lf 108863664209988) (lf 16980599019) (lf 16980599019))) (node (node (lf 99517145063587) (lf 954855489308098600) (lf 1071986461069115424) (lf 99517145063587)) (node (lf 68723839311917) (lf 711654509474201628) (lf 68723839311917) (lf 68723839311917)) (node (lf 15504007331) (lf 1026916379263762478) (lf 15504007331) (lf 15504007331)) (node (lf 3195139) (lf 1044909887320522760) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597573) (lf 3293455) (lf 120955809267726) (lf 1597573)) (node (lf 11745435815) (lf 878304193461829676) (lf 7969885242734605287460) (lf 11745435815)) (node (lf 106115557138605) (lf 7822194192156302082076) (lf 106115557138605) (lf 106115557138605)) (node (lf 1062977070778040484) (lf 9150449850652492824628) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 11879440521) (lf 3408193) (lf 118758665027626) (lf 11879440521)) (node (lf 33538393350181) (lf 954865384912748602) (lf 990910673867997272) (lf 33538393350181)) (node (lf 11953940565910847266820) (lf 7084306415907579953182) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16980484325) (lf 1144031961552699464) (lf 16980484325) (lf 16980484325))) (node (node (lf 84628054252200188107210772) (lf 3424633) (lf 8707556835206096961550) (lf 84628054252200188107210772)) (node (lf 1450153) (lf 1035945571368353878) (lf 1450153) (lf 1450153)) (node (lf 1098999269854716052) (lf 8486340035802906968104) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 8389566517) (lf 13289021510) (lf 8389566517) (lf 8389566517))) (node (node (lf 122606218076303) (lf 85771235885084) (lf 990876589007536154) (lf 122606218076303)) (node (lf 12953526453) (lf 9297933715856727310360) (lf 12953526453) (lf 12953526453)) (node (lf 68725718556701) (lf 9298023798844391161900) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852565098911132447113276) (lf 93467615510536) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2483200005) (lf 3490077) (lf 122055723565076) (lf 2483200005)) (node (lf 89464347826477860678582308) (lf 1144008872681259052) (lf 8560181056392919564330) (lf 89464347826477860678582308)) (node (lf 4362592315) (lf 9150395794262824747036) (lf 4362592315) (lf 4362592315)) (node (lf 9076843046387410583718) (lf 9298023806540972556346) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 46731190542357) (lf 3375445) (lf 11812208688) (lf 46731190542357)) (node (lf 1062952877965025444) (lf 954868683447631936) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 48933166964745) (lf 6862999530218191224862) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114718383) (lf 1026937269984690260) (lf 17114718383) (lf 17114718383))) (node (node (lf 972878684850651272) (lf 3277185) (lf 693635708623208468) (lf 972878684850651272)) (node (lf 93091568025198314593337364) (lf 139651063988320) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061472918) (lf 1134999473396187176) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1040503) (lf 806237801317482510) (lf 1040503) (lf 1040503))) (node (node (lf 35736342732825) (lf 810734803673841694) (lf 1062946276330831904) (lf 35736342732825)) (node (lf 105016045559963) (lf 9297996766251510611992) (lf 105016045559963) (lf 105016045559963)) (node (lf 1576329145255452702) (lf 1035922479141093420) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 70927023824991) (lf 8559928836122088685576) (lf 70927023824991) (lf 70927023824991)))) (node (node (node (lf 13355786375) (lf 3162411) (lf 129752707727386) (lf 13355786375)) (node (lf 6789194545579406164104) (lf 1035923581135798318) (lf 8781623053369664536624) (lf 6789194545579406164104)) (node (lf 12819226783) (lf 9298023790048298139676) (lf 12819226783) (lf 12819226783)) (node (lf 13282196222757233557544) (lf 105559559307328) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 99516071190661) (lf 3342687) (lf 15972810820) (lf 99516071190661)) (node (lf 7010555477762724118670) (lf 116557561364552) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 893021) (lf 1144001175227007006) (lf 893021) (lf 893021)) (node (lf 1007733) (lf 1144050653250650208) (lf 1007733) (lf 1007733))) (node (node (lf 18143888236565) (lf 83572212432920) (lf 8117360107336654782484) (lf 18143888236565)) (node (lf 466967) (lf 1135043458626453624) (lf 466967) (lf 466967)) (node (lf 66526426865737) (lf 9371981909726180720680) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905641107641) (lf 135800692441124) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15235113123) (lf 774711504212951080) (lf 990910671452045344) (lf 15235113123)) (node (lf 35738222026781) (lf 1116976278525444120) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010313305) (lf 9150422825756193669166) (lf 70925010313305) (lf 70925010313305)) (node (lf 70927023841345) (lf 8560027915313891016712) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 92919001325703) (lf 3473717) (lf 93469494558756) (lf 92919001325703)) (node (lf 102816082649251) (lf 963869285632622644) (lf 1044953867785797700) (lf 102816082649251)) (node (lf 96718788228421268288176160) (lf 1026906483659112476) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040943843) (lf 1116998268757999680) (lf 16040943843) (lf 16040943843))) (node (node (lf 10268893331) (lf 3309929) (lf 127558113624156) (lf 10268893331)) (node (lf 106114751783085) (lf 963886881576763476) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762089264516544363790356) (lf 9297933724652820332584) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023635) (lf 135798813884424) (lf 2023635) (lf 2023635))) (node (node (lf 103364630364308) (lf 1144021517937393688) (lf 7969786158045244817434) (lf 103364630364308)) (node (lf 2023615) (lf 711652310450946072) (lf 2023615) (lf 2023615)) (node (lf 136354006220952) (lf 9297969755648862617644) (lf 136354006220952) (lf 136354006220952)) (node (lf 17114816731) (lf 135805256138820) (lf 17114816731) (lf 17114816731))) (node (node (lf 125905692598437) (lf 107213658783784) (lf 765702101170208804) (lf 125905692598437)) (node (lf 68723570810909) (lf 6862945485923151052828) (lf 68723570810909) (lf 68723570810909)) (node (lf 59930430971973) (lf 8486529190285791756334) (lf 59930430971973) (lf 59930430971973)) (node (lf 3416479) (lf 8707754990291166740488) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597575) (lf 3227925) (lf 130851414065166) (lf 1597575)) (node (lf 11745419399) (lf 954857688331354156) (lf 8781641061171104284708) (lf 11745419399)) (node (lf 139101174472877) (lf 9371720694350722990108) (lf 139101174472877) (lf 139101174472877)) (node (lf 1892455) (lf 1144013269854912564) (lf 1892455) (lf 1892455))) (node (node (lf 11812323464) (lf 3178821) (lf 129753781469226) (lf 11812323464)) (node (lf 97318390292645) (lf 107214866743354) (lf 8707908158857985982556) (lf 97318390292645)) (node (lf 1468220762355195910) (lf 6862963501421172195358) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1135037413930598572) (lf 139646433230920) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 84122774184073) (lf 3539321) (lf 6272631653468280750094) (lf 84122774184073)) (node (lf 483379) (lf 1135024766928781398) (lf 483379) (lf 483379)) (node (lf 103367511432038939215052822) (lf 7822284270745919422504) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980582645) (lf 14496489560) (lf 16980582645) (lf 16980582645))) (node (node (lf 855771350710796430) (lf 1035913685531148316) (lf 8707908122574102265882) (lf 855771350710796430)) (node (lf 12953526441) (lf 783709904489005080) (lf 12953526441) (lf 12953526441)) (node (lf 139103053717661) (lf 1026915279751938092) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067049149) (lf 108860778528776) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 11074084997) (lf 3244321) (lf 9933160468) (lf 11074084997)) (node (lf 97318121824421) (lf 864786795295408174) (lf 846773491532791856) (lf 97318121824421)) (node (lf 4228341791) (lf 7822257242551085383708) (lf 4228341791) (lf 4228341791)) (node (lf 66527500755045) (lf 963872581281824826) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 83418980732527781374738436) (lf 3359063) (lf 120958896275516) (lf 83418980732527781374738436)) (node (lf 61026184060967) (lf 105562445185088) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729259970569) (lf 8486340030305348829214) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773452463) (lf 1144030862041153620) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1270046982769180699) (lf 711652313336627224) (lf 738671705165398036) (lf 1270046982769180699)) (node (lf 101716973625493) (lf 1117018065000661092) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106603593) (lf 9371900844932887904296) (lf 48934106603593) (lf 48934106603593)) (node (lf 2089207) (lf 1044933529370951694) (lf 2089207) (lf 2089207))) (node (node (lf 10625612834976808796184) (lf 86870747316254) (lf 1044938474622779424) (lf 10625612834976808796184)) (node (lf 138001394393243) (lf 9371810764144247308312) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699612319) (lf 9150611975841031946284) (lf 140202699612319) (lf 140202699612319)) (node (lf 115457138711704186634616894) (lf 666607516205088776) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13355901063) (lf 3326251) (lf 11408850976) (lf 13355901063)) (node (lf 8560118009301034123400) (lf 1135002772938129454) (lf 8707908134668730171440) (lf 8560118009301034123400)) (node (lf 1581121) (lf 1026906483658915868) (lf 1581121) (lf 1581121)) (node (lf 16712016103) (lf 1135012667535720512) (lf 16712016103) (lf 16712016103))) (node (node (lf 117110136348821) (lf 3514795) (lf 122059079008326) (lf 117110136348821)) (node (lf 8781505959783715618958) (lf 13087014984) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698586323) (lf 1144001175227203614) (lf 14698586323) (lf 14698586323)) (node (lf 1007715) (lf 9372063007504822370404) (lf 1007715) (lf 1007715))) (node (node (lf 51129237069845) (lf 963853892469833752) (lf 1044916484390289428) (lf 51129237069845)) (node (lf 974871) (lf 1144052856904466556) (lf 974871) (lf 974871)) (node (lf 53332287234073) (lf 7084333445201925619756) (lf 53332287234073) (lf 53332287234073)) (node (lf 1121531563521802424) (lf 1071955129014272042) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 29140078370853) (lf 810740301231980584) (lf 1071975465952673824) (lf 29140078370853)) (node (lf 68723570860085) (lf 9372062965723380514840) (lf 68723570860085) (lf 68723570860085)) (node (lf 106390194929471084095537184) (lf 95663954657326) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 70926889590881) (lf 7305703361494888349704) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 756688309476966532) (lf 3408183) (lf 108862657576996) (lf 756688309476966532)) (node (lf 6862972516324592599178) (lf 1026927929504596020) (lf 1062970465587003460) (lf 6862972516324592599178)) (node (lf 869299194305118384) (lf 1144000075715575836) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16846250155) (lf 9371972915721065496640) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671546515) (lf 3211631) (lf 127558247841886) (lf 10671546515)) (node (lf 11879702697) (lf 1026937276360065108) (lf 11879702697) (lf 11879702697)) (node (lf 121510599237843) (lf 783718698971414568) (lf 121510599237843) (lf 121510599237843)) (node (lf 2056371) (lf 1466400) (lf 2056371) (lf 2056371))) (node (node (lf 120958896808084) (lf 774704907143184412) (lf 8191201130125690634266) (lf 120958896808084)) (node (lf 9076653869361316282518) (lf 756688305114120216) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846135515) (lf 7822257251347178405932) (lf 16846135515) (lf 16846135515)) (node (lf 9372081034554964132026) (lf 135804182593624) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 125906229436549) (lf 1035935127954047016) (lf 8117360116132747804708) (lf 125906229436549)) (node (lf 95509714830349899919622172) (lf 7895963154052764991516) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 107598678076773038304280644) (lf 9298276001523035996206) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3547567) (lf 8560289124092278980616) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p38850 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c944fc8a0513de277c3ea831d1412113c3e687cb079e16ac35b86b313c627f411287690e7217941bf80ef0a5227cc26d92d925894d1e11086b50c714d16413891911314cc638f875ca48b113c3b6922d9f8a1f32904c391047a046c414c851121220a2901d2a90ffe23c28fdc76d0e0d479e5888b2909362b727e2c4cd010602040128023003200442e292fd033d3ee639783509f5f020c0408faf1f8a063c7dc42dd92c62be45928a7915ba12540f182dca29702d48a551238ada1712890c19f0b89447e112837ea23740940ad903484731b4c11c4ffd8ffa20aa7f6c5c103513f9659684cd15964c143f1873f1fc93f7e56582e30e862cb498287e30fba2d543b687270f923f7c2e08471036a273a7f2cb550eda1f243e5845b0b893f8e193873f0ef21c1a7efc3d1010a020c99087ab0eda2abc18883d5146d3f761b68706944f289c0f081df14f9289e51381e314213f6e56181e114313f66192834c86a30c941a84fbd810a020488d91ad058a479a11cd331010208e47d9c063013d2ce6040809e916b126c24a924490a7258c4b887e312a513169258789248d08e636486cf0c7a021401180111fb63f7c3ac86650eaa3f8c15982b103b6081c20b842508460d0c11c84c393ce28143f189f48473133400c80110a763fb41078fb300fe15b42b785a51f7a0ba411c88530ffa22d42618aed0fc62b72261c4c3098a3f6424d8b39092a2c027eccb15092a2bd27dec01926122acc5638ac3159e2afc55d8ab70b22126c24a926e9f6700649848fb51f660ba45598ac709362aec2b4856d1f793ece04280811f663f641628fe49f7b13342d38fbd156e0ba47cc4fbd9f7a0ba45598ac3131e254c24a80b71f7d3ef67f08fdd09e63ef27f6ca3f14be1f8c5274fe3802200649848023040a3f8c52189db14ae294c50681e11f2a01fc2b6856f1496291c24d849524113f8e0088023040a02147f189d72582447c14c828b213d3f8e0088023040a13347f182e905ca28645138a23223e078c5088325069a106c1a88419146616949a1897f0b2a3fb42fe8ffca23f02140409121223e0b048fd512185760af48914fe38022008c102808501024b04513922d1fc6448416292029fc74b040f18a11064a0d449a18fdd0bfa3f8a9a1c01900224d06093807ea45b48b48f985fd244d4b06042933e9fbf3f6c367863d010a28045a48ae90cda296c1078fdf145e0b94960933fa0f2423c99ac29321654b065008a5b145e0b9410780850106008c00881db040208e4192884b1002218444392c1266a099455383c726424afc224933d96aa2d643eb8acaa66b021484752c1945e296c96089a3084e103420c8b55154e2b2c3b492c6a5830f441928a2f14b6055499a8b5525822b2c2018aa7267710f499cc265266f1da41d8c31f07614b065aa808308be10e43eb843116b21de4960533594b602142078aa704ca423a7efc0850a760acc15883d103b607f4542831d070a08ec42688530fee1ff443988b5066a0ccc26187170e3a126c5aa8b05163210a42b589a3016a25b27edc6cf0cbe196452d8fdf1fb62cb27efcb3d1402008c0088205145e078417290789fb70214011801105660ac41038417084a2b2c3f18b549f6b02140408fb51fb60aec7ef53318d924cc27f5c49b1fd54cce0f08236a6630214040830505b54cbe49888be9fa31db43e542dd80ce3f4216dc2db06e60b72996c675265702140e7828082670e940995329972a154c5c6413381fa04ca993c8a31043240c410532589ba144a991c58102990d2e192834a8f671ecc37587aea6430c9c3b983cca63f1d0c07e84dd0a654c0e39e872126054c7619383c68f631ca43d8531b9a4e347c2a98d20a63310e423c836125ff4b5444a46178e7a4bfa244c741043a17bc31a41378c2e1bb430e412f826e0da4097448589120d9424253179a5634843ec8d26a62b1cb43095313874a097a988c527094d23de45286530feb1fd447b530f86e61202986c73b0a3d4c2e1d18762a613122c25453078e7a0e9c3b1530596b22cb43ee8aca9c7310e421e84451c71145e3a186af09a2138c2dd87770a660dd43e6450f8a1e1bbc28b4261843618e212dc25b06ce0982981c3a70ec14bf607c80f70b8a13340164bcfa5fa2f3c5e9853d17ad4c061d48762a5ff0ea43b052fd97962f442a08bcc9797151c2a98bcaa5f708842f38634a5f31c843ad4a2b9456191c4eb52e189724b8297bc92110ad4bd60c292f3809e0222978c7270e0d21763fa885ca5df19bc26852ed8b061c1a975d2cb04d121664918858a5d3013c973c2c101154b2e9658858a5cb161c26852e3807608b425992e1809a01b296fc2bd04d14b7638f875ea5b70e8424352d98dce2304494890a9153248445452d786c221c496ac93110f94b4e027808aa5a3248440752cf924220b2966c82f2597248c408484992222122964c35706b611d246ec8df11b94b1e21b831f04ca0f541d852c589b61472961c0c501a200b2960c73f08aa0f3c3e582630d420b1a95fc4550ef20f2a95ec3a501fa15ac29a813300ae12a295dc43b036a11e295cc3a102691afe39f86bf256f088431d52b5843618d2959c5310a7203f42bc52b186120ada957c383063a07941f38334a55b03f42994ecd8e721cec76652ab87060f4c23952a98bca188a953c1ed03ea00b23a5c7350e95) (ReplayFast.packedGroup 6 0x22fc962495f81e60c7439d80850106136c38e80b90232208c41288010fee22fc43988b9258a0cdc27c83d107a6173498e8a9c8c3b147c41241a987520e8c1b3836506c60cb416e873b0a321cf42618239004a008c00c80110a7601fc253861d01e6257c03389b703522b1c4fe820713c62b0a0d4c06700320094253836906ce0d942668083010227342e181a9139627f459487dd16a127f62f3863693970cb40118011040e272c3278b450fba2c924e5c08301023edc7e58fff1fae063c0f189ca93c7078c57a49cd86ce0d941b18385063a021404189c1165206f43f1811b169a208c3b68801079e1f2c43e8aa30d6e10dc52b820f06c127063598638936f192424d8ff492bf0e1418e808501062acc56e87e30fba06f45768af10eda0f3c3e58a950d661adc21b83d315ca290c10882e906c24bfc238461d8a32006401284a7010a020c4a9885312c6255c3ee89750eda0f3c3e5894f0d661adc4b589490c92126c1749251246e099418889448a3f24a4439435f8ef21f321adc80110fa0d8216ec2390e7a0b743ae851f06ba0d6c1ce83a907460e041b284c30032004403f835f0ad229dc55d895f16222b6c4fe87e30fba06f403383d3163a2c843b687cb0d6e1acc5258b1705d21924238823d11322464427435f8e7a1d741ce83a906d20d94041808100420044074857306be29e457c896315ba02e407880671f8e3efc30e89c686bf1cf43ae83a90ae60e741d1836906ca020c0408ae106be29ac4a687dd01e22a347f689b686bf0044010873d0eba0e741d480e907460da41b2808301020d7c55b8953156602e4078806713c626ea30ec9cd03510d7e00880210e7a1d741ce83a901d20d7c1ae835b06d20d9404180810fba2a6c078861d13823fb45864a9b8fba0ea41c0836506c61cf404280831536255c4ba86490eda0f3c3e587cd129e1a8435b85210b822524383893f07a60ba42f181b508e2188c44a8b15926223a230ec083010203c405c861d15e2274c03389e383523f1c7df89cd8a4e278a30ec76d0f961f342e089bf0c3a1acc4e64ae18042004407484cd0106020442985a101e2209c4ad80b915c22b3c4e887dd035217045ae4ae18fc6164458a8ab292b72c243f18ab6904f2a243f18a6a85bb130c11c84cd00320044390871f0e461c9416e8a7314ee29f4544856d00fe29bc53c85a1129a019c32785911ff50b76011872500221c8410387230e3e130c11c84cd00420064413856d00fe168407482dd15c2256c57e8ad703c6019c57ac64f1fad2b8657a81e312ce2d0457080b90b222c560338fc295eb2bd44b3897112ae1644327921a95eb02e48a88fbb0b2228060338aec93f325d43ea897093df008c00c87cb0f9a1adc3598529223d209e011872500221c8410387230e3e1bac39e84c30472133457a8b15163a078c58885a10fc61f542c88abb1642486c22786430f961acc58b451f8e7a130c29d836507020e8c1d489ef0a3e15a456d8abb12be27f45888067086e0f4c3f187dd037a2c74590811b0eda209c3e587f90d6e22644fc8a4a8a3f130c4f783a907460e041b283630e7a0214041853b0a3e256c55b8ad715f2019c3f187dd037a2c24586811b0eda209c1e787cb0ff22a5c35b8899086e0f4c52389f985d211c24f7c39d07520e8c1c0836506c61cf404280830a7625345358a6f14f2019c3f187dd037a2a24546811b0eda208c1e787cb1002299c35b86b310fa0c7c21b8a3b1502083c34ec73906c1147e0108011073a0ea407484c30472008c00c851f0e722a6c05c8f4900fe3ba411882351e8a3d1c18882008a3f08e426189ef0d3a2a6c05c802100220e741d480e90eae0e8c011801900fe147c55980671f8e193c56185e713e7186430986990401147e0088019075201fc11c84c313de1a7454d80b90e3a00841ce80e907020da41b383650e7a020c04080250a76147c37d86370c6a4c440d489f30d6627e24f9cadd13e6271a4fcc7e30fba3ebc3b98b5c93df1a740108011073a0ea4074836906ca020c04089ef035227e228fc36506c6021404183cf0472130c34e8a9b01721c741c08367010214ec5008faf153a147c1078a4f0d6a0b827d7c31d0fba06f4557811707a620ac19b87fd10f128061b2873d14012a6e1d483a306ca1cf44a9896b12c6214c3ee89750eda280635987ca93fb0d941b1808501062a6c1e787790ee62c843eb8b1c93f30064008896b139a02e403f8ae513e7019c7d749ef804200441ce83a901d2006434e896b162e02e4293807f15ca019c7e38fbf13c712c47e0469d804200441ce83a901d20e8c1b28363010a020c108869d0a3e278c4a788530ee60f3a4f1c0b907520d941b1808501060064008807f0c3a2b7454a87dd079e1de4578469d87520e8c00c801112a602e403f8ab30c3b019c3248fc68a3f1c7418e83a90eae0e8c1c0843707a60d8443e880110e20cdc19a80b903b6077c0f1894512ce214c34e861c898708e404280830a76280439e89f513f2279c26187dd0e3e28243ae876d06c60d941c083a9073a1f343e583cf1282277c2d586b70d66278c0de831d13b627f421b87390426147c4f985690b8227bc4d780b901e2045c4f5c36125aa208a28fc7390a7603cc1b088830ffa231c28f849b13d527e64fa873d010a020c01180190a760e8c3ae86eb0de21c24390871f0e46)) (q (ReplayFast.packedGroup 6 0x20c04080250042006400889a301c615ac0908b2d1632129c5728b0d162e170c5ac9321034216b455389cf07ba06bc8de4ae58ad62c645658fe5260a1adc359876d14b62d241748ae4962f2c645968a85099a020c04080230022107c517820103be2c342e18b59034216b44e781af23492c3639f924496032a14010801116aa1c5c57e80e30ad604a459687d50fc62d64565873f089e120c7e284870f9a0c3c3bc843295fb02cc1c2831d0106020429d817b01aa0f444b6833700ce21cc3fb8825023203bc07980f11632273c0cf887f089a4c12413c1a905ba2a14582871d09860e1418e823901060084008853b15d227345808b5515fa19245a487410bce27cc37586f1104e05e40bd80b301d24d0c09483d1066e21e43fe88bd161a04dc58b8b2d0faa1f8c5ac8acb089e27ba58bc74115d2009400c8b19094e136c9a3863309f6296c36384b1097e3ed2586c023002208043088b0c904f2c1454280210022268c07580bb0b2e209a586c08302f60aa420e86d515961acc3eb8b5893e7008c00889f295fb00445748a85160a1c7418e808300422bf405980eb02f60f4419b88790ffa22f4248853b239213f42ed8b2c960308e426181a905ba2c145748af513992bf60418179134602ec88d913c95eb1c9c34b861315db1bec3d449cd950a008c0088b3d040e078c4e64ae58e522ba43d4849b0c921b1c928487f88b621fa570c31105612b6e39587ac95471ffc44d42dd83520b745744a9b82ae4142413c083104d256e88d9022904f446c89c42dd83520b7458284c304721334413896d0736256c9a18b2d13c6268c2d1859321ee193c59e872f14de2d543f187d515962d6454bc3191497113c243495b835208e426182dd104e25b4582808112b6292c069809f13462a54596859306320c143668acb14b606ec7de4a95899a168a525c39b00222c1419284cd0046278c4d18a4b0e560d441a78425040a29bc2d190f70b262cb2525c9a3160a13345aa85a70b2e43dc25f90ce93c71334041817902ee109c2d0495b87362c14192895b167a1cbc4f1834f149610642138a7d959629de5aa8a738fc62cb2525cb0512b62cf45258fa714df19245a4869714af179c3094a4b93462c142668b550b4e165c7d149e3960a256c59e872f099a034c4d18fa70c922d242f386190c2607f41a18697145e2d542d383f90b2e3f9a413c1090af11a7622483c685bb1cc419281a9098614ec59682dd16321d0c2b584dd15d225b4033869d15964c143f181bd16aa1db4383882708b2116c52d89cf041e0ba407892090c92193c5a485e71679209e033874310fe1f2c4e786b30d6e03c45a48a5b0422192417492088d3b130c0d482dd163215ac4b6839115d2019c3a18b2d064a08e429d8397095a2d543ea8b59089e27bc3bc8aa710fe273c07881b30236208c400887d0d3a1f3c35986b71692296c39c88268d3b1de4553887f139e10fc18f86fb0e86149c29487c30c660dfc5a4820d0d3921fe0418081020a3fb2256c3970e620c94011801110fd0b760d48b2d064a133404280830a320b741bb86f30e7e0f3c2e18b59260a2a9c3ea85ad16aa3d747a6841b075a3db216ec1a9165a1cc419284c30472008c00882dd072e12b45ac87d516aa21fe20d834d069e141c3d986970d360812256c73b010a020422784ad12da03cc4f187cb0ef22a9c4138a5b06060b6a413c31f07220e5c107843d06c221fc3fb8889104e120a4f1c96d089e2cb426680850d6e296c4f1841b082e10642018b55145e268c2d28aa704ca06e42ca91ac93c70e5c4dbc3190901209e21e83d10836105c5aa9339145d12b622783970a321cc41928085004a006406d8fc5069e2ba425387cf082e100c35986b7145e2a9c5a48a5b04ca126c324923685bb14645968731064a0214012801915964c147f287e30d661adc5aa8b49095a296c3b682dd104e25b406d834f15d21094207849b0c9228bc5538265246d209e28c81090aed0b7628c84cd010602041b28369149506a62618239004a0064008873d05ba14640d488bf104e15bc39184a714de253403f875d14f2019c1b383a3136e29ac54087dd0c721acc5464827847222fc0d482dd0a321cf426184cd0106020453c89e30e421d741b28369074629ac41387dd151a1db4525d1210f99278e28c89e2918b2314477c90911dd278e45f8a7d14f229cc39e84cd0ae629bc1d4864f092a1d7438f8a890b42164493e49cb8e7a1c844fe83670eb9256e32784951fdd22fe39e8725073a1d720d4c023065a004411c873d03521d7439082070e461c7c38486f10dd6130c1c2831d05ba1cec042808312b6272c45f8b0915fa1f540f18b0d089e0f3c3e58a970d421acc1ef8b01066a0844321920310f522fe11c84c305ba1cf40d4875d0e121c8438f872300460cb400882071396256c26685a10dd60e1428c80210a76278c5a087d5168a113c3e68fc501d2259c45f8a2713f30c3c24349e3899a168428c873d0a76078c4e689e315da1f54578844f2459278e0f18385065a008400880e9117e25c44fc8591089e1f2c90d864312d71acc4b548bf863a1cec07980b90672454443885cd100222fa4adc95b13972be459281e3139a2b724adc9cb0fc6256c5a081e315da27363278495241d187630e8116939713342d08ab7157e2b0c56781e30b22482c24a8ab2917f) (q (ReplayFast.packedGroup 6 0x191c359899e858f1a841c987350d661adc5408a3b0c8e08441728265087a0b1c430886310021fe448988ed0ea21b64311496b83be27cc3239027016a25aa4a0c011004208e47db84210836038c4a0897b13be02d44ad49678512008c00889ab16ba0f843d98697040a2d140f0907a86a71c9c3d6423983521d142668021002208e42d185a10aea259c0ba80e90e560d4c7da8fb7863212127dac289004600447a48fb50fca279c4a98ad30eda21fc3d589bb0d2e06cc1028fdb20b93ed67a48289004600444fa8963157e2cd43b6887f0f56271c34b81b1040a2c940f0905c86a713342d0872b1f6a3d244f18a2306a62cd27dac485072e120c2278faf061a288a7d7c7d9061e28da4b3c1a9047213342d085a30106259c427817693c7021401180110fca0ebc50c872b0e4e1e8410382b4909f1084214884e92cf06a43a282390aea13342d085a30106008c008828902ee278c1e884210f4e08047a489670fca29ac55b89e712a62b4c0ef80b910fe44fc7b6c1b31375259e14480230022080429d89669ebb3ff448e4f4d87b627ca11cc1a90a7613fc283850504713d263ec87db157d259e4b389f49e8f1adc16d4f45810a020c34ec3270d393ba63b687aa969308f43a88b4190a2242448d4b17810a1b2c51b4b05864a0e5c1a743af962e0eba365c69b05650b7634c8206847313340428083047205dc2d2932105ba1b2c5a08b17090a2d247748b05061e25fa774c30f12892d261878a109683020c0bb8a7912c6265c54e80b507ba40b2365c083010a4c840bb8081064a0d3c1b28369072e067c58b8963132e2a7455f89c7036e0f5c3654b178fb21f945698a1906a71db434d87aa85bb020c04284cd02ee169499080810046004414482dd064a0d4c1a7820506ca0da41cb819f162e1f643f28ad30eda2c6634b87aa962f020c4b18997153a2afc4e383ed036e1b2e09d916e85bb0a240418085099a05dc2d293210046004410082dd13ea29e44b1899703be2c048a542dd8512008c00882010106021499081770fb21f9436582dd162e29ac4a98b05131d0b763b6879b151a2c0416e4b17890a1b443d54b0187e60f6c4c546cb810605dc4a0897b13be06e41f980b5228108e611c859f0f3e1e9c365894113ea25ec3f281b913ce106c58089de8d971b2c4a68b1714f2258c5118997016a107c55f81b7228613548a34b1787261f643f28a9b083e25fc4a28a11160b06e4580c0b520492a6e1e88083010229ac50c8ad312a6263c18e8711082602d40dc8a91066e44dc439813b0fee26ec412845b033e03bc08b494d88361094427ca190fca288a365c39307a2133c012802305122534192841b081e2a6c4b18a9d157e265c3ed81b7086e0bac59a84710e7e226438387f9109e2c041a892c106ca1f2c35986cb026e17ca580c393004600440ed82050bce2ca43238211046d2a6e1928289004600443ec87e515a6254c548898f0e7e06e43838a9b06a2081430385e7158e191c8374a9b8e7e0214041808106ca0da43e5819f0d6e26ec51f899b827609948b6494d85120f4401180110402259c3f282dd14d610244a6496794f227cc31e864d026e2c924a6c0850fb20b744a68a67130e2a340dc873f089e1f2c35b8a3b04ca417a16ec1df13e618f432681371336259c0dc80b5227d08e61e884cd0b4a130c20e82dd1512106411c4a8993ea1f7c502423994fa08e44f94a7d94f21f7c54449f387261cd418e871103be24ae3a88335104f147c48a44c3875e2cc43f08abe875f1f7c3f28ace85bb288c3ef8a32847318f4323864d04721f7c59289f3165108e65a089f3169906a60418023002208e426181a905ba2a1418e8385104e163c54d83af165a29f4283859f02ee2d541e887170fc62b2c20e8407145e080455381df0ed20cd443a87f912561e5c3418687026e2cf253ecb2d12da2a142668083004600840088b0501d2168405c8177084210a45658a2f040206f40ef913e875f209c54d84cd01060ebc53e817715d3141c2d04a7d904e0ebc0d482dd150a2d542618239099a008c0088a7d145e08040ef8b2d0b421f543f185050ad62d645658ae9089e2c047e291a70baa488253eca9b083a06a453e83af898606a416e8a85104e2a6c1c2831d010602042cf8b2d160a1c741d783d1084210542148acb260a2a9c517843703be0bac19a88730fee225c23881b5139e03e4537c45b033d0ebe0d482dd150a02140419321154e0ebc1e983db159628bc4e6c30f09090ebe0d48083010a4c845538a9b09860b74542882702ee049c059859f160a1c742c78385063a08e4040853b066e21cc43c87f70ffa225c45e84f909b62c6457489cd0e4e29bc9179181013e0ebc36886cd06323f7a54dc82705ba2a6c01080110a0e03aa54dc1a91346020c0408a9b165a06e40d781bb12da273c56580f9034b11340cf41a183420dd40d24a9b83520b7411c8a8513462a6c8124b018c92193c5a48b3d13e7179c4f94a9b804a006405d80b5160a25b42b584a715d2419c83784b120c9209e0d48083104e05e44d1895b165a2a6c57ed06b15cb057c8204a9b8106176c54d495b8106256a413c82703520b7454284c30472020c01180110a122ba49a18b0115ca05ec06a8afd085225b438d8a2f0402019c59e81df14de3f5a572c4c303520b744138ae916022a1411c84cd010a) (ReplayFast.packedGroup 6 0x1fee55b8a6b099a0084008898f0b4603ac1ee85930176456236cc4cd064a1cac1cd834f0f5a034c2f1c0db0b4512b64ef81a904723ef43b6873f069a1f944f3847102fa13340128023003200442568a6b064a1cac1cd8427129a10942f185a309fe141c2b5870706a22aec2538ab3040a181c2f38ac709364382256c3d107261cd4042853b063a1c444f987511432245434d87f710e60cd40ed8ae0847311c40d4834d0fb2277c3c0817d099a0214041853b0db2282411c8b49095a106c0699321090a168c55789671f5d08e63ec8a0904722a341e8841f146d11c60d4834d0fca1f644ef817d0c7a11c436c8a090c8e19345a88b450bce1c9c34b86128db30e8422786d90842120a36cc3a1099a1cfc586844f0eda15ac43f87cb090e27bc2d186c70f5108e60428083264208e2238cfbd13ce1db454442398fb20214011801107421214241844f089628245468aaf1f5e298c11c83db03be099410091f4869b277c0d48023002214ec4fa86d9069a214431e86470c9a2ca459285e70e4e1a5c30a8201083e08e21a6c1a902fa277c4fa86d90ff60e84266802300220c943958b49095a106c0698485069a168c2388b17040921464fa8a7910a23d1411c8a9d1e9a288a428c3d1083e27cc51147fb874214ec227848315ba0f4420f841b0ca2288c4f98a788db306a44fa839313be05f439a80850a763ef455f873f0eda28ec5408a1f0db21d4448d87fb10a208dc0ed88e914f22d345118fbf8d362b82474c1db099a0c94395839b1f7e0d3406980db129a168c0f087a90d2e2c9236cc3930e6a1b64384870d0e1e1c445928af914f21a5c2b583250736036c7df87a903b613fc11b87071096179c4008b2923ce23a43124a1f85d20bac5278a1f14452a0639f863d0c8e19345948a8116493efe395835094770214040820d0422083c5948a3b149d3ef67a48fbc88e30a247d7847093bf05f40d484c31f7e277a57ec9970fbe269a4adcafd12b527be39f84cd0dd61bc43e689ef0b8925d63f08a5e90f711544ba47ff8ffe21ea7e2c31d066d3f0e39f876d0f913f060408319013d22e649488b89f7f0e8454b4afd81062bf40418fbe946f27cc51b4fbf82ae05948284b49864a106c1cb872b069d2c763a0865913f92c5e34b87b294fb24c44894a3b8d6611641704a2b87261cd45a44a279212214250fc08501020bec7a34a11810a02041808a01890e0d9c16b4975810a020c4b5c3270ef20f3a3d7d05f2132056c82242c780fe027a11cc085061e0acc042802300220c3c34c8207055d05f60d480850046004411c82c702fa27d44b18a23072611c451d87af0986113c4b5830f149e083c4ba82b3055e120434c8397040d25d6598870b09861cd41e88417083a101453e8997153a0c7405a843d25ae0cda3d7ca2308e2258c4fa8023004200443b6869b0f5e1ea44a6884f0e4e29e44cb80e3040e2c9405a81e3204d11c64ef8b3514023d220bec2c7047206a43ef87d908e228440be8faf12ea28dc20f8b16942328144eb8a01883e0c6e34d87b282fb11c422781a90fbe0b1c11c8735010a020c29d839302fa28cc4b8896b14be083c5088a010636287c411880110fa0d8421e8aab064e10141e34a1f8106046c08c81b9016605e44d3431b810a020c18d831d063e29f45558417078d284607980f1163a21fc4e8417d88e2113c39f876d0f960b1c11c81a90e8a008c01080110d6605f42ba8729095a1eb43d4884f083e1a5c36180e312fe251451582011422289c05a915282fb11c4227873f0eda1f2c35982c7047206a443f8a1f02fa1ca436287a8943f113c39f8325072e27ba0bec0830046008400880e91f7e1ecc0be869b0d2e1b0c50f897f145608045088a270176454a7dfc083109e102420f8a1f12fe28544d88a110176164c09d913888e306a43f287d9058e08e401080110a76130c50c89e715a61a6c1c9876d0f5e10a44a680e315350b1e0d482c71e9211c47decad30fca2cd2238c1a9058e130c11c853b0eda178c4fa8963157e11c431e864d15ea2c92238c2eb07261cd45a68a790e561eb43d483d1081e109c34b8a9d132e2c9421b81b70e1a11c43a88fbb91323ed648c8916969b0f9c4f945e38352130c3b68289010a020c29d87e513ce178c5358a8913e60f441ed932115212a2639f863d0c8e19345638ac315031acc2f3863506e61f2a2f1c3930eda1cfc39a84cd0a760c9439587a90d061a5c7ed8ac30c9a1c343a889150fee238c30085e30bca1c1c56386b30f961f24431c45b0a421712163c1a90a760b1c4ef8a810fbe3ed44ef896b14be113c39f8a8907263edc1e88a7d10c60c7438881df13e6269c19a8647080e21c45a68aab10021acc132843d110e1f2c3b283b0950306a41638a890a763edc1e88fbb14fa2a044f94fbb93be3ed61cb8a969503194456e4a3b81e603c4588887f138d277e4ba8b350fa62cc24bac7df0fb22d724b5c08501020c0c7a349418632121a431c15515123edc1e8828900460084008820101c629f4219886312d6112439f87790f950b1e29d81a91f6e0f44144802300420044210841b08120804071894110c61cfc227876d058e1f2c4c5896b14cd218e008802101c621844ba87d912c6218c53c497592ea2a34431c0b503be409a430c9970fb226aa163c0110042038c39f844f0eda1f2c16389f312d6)))) (q (q (ReplayFast.packedGroup 6 0x25b248bc081010a0b8422f887b0a76027c03e84c30aee21fc48b8a6712c62a060da893e94cf06c40de89c692e32cc40de8970922f29ac0428081223a46c48dc89170576297a48bc38f0e6a0214385874f122e246444c847507a20f641f583ef14ce28540f982ae94d710dc21c8a3c94c7199c57a4a578cc2218a4cdc0850106103c99047f990ea0ec43fc888a92571cfc33086b304c1218e10d8636909f038c28a48398e521452400c37502591fde4138fc48c3b1cf41d39330895b02d430e8fc4875f1cf4334875c84731cf49984191847205f40118011095a06441cf8315083e106c1d787f70da90ebe11c81910836107c0be8315073e12b40118011075e1fde34b820910c609621d7c17d03220c5425682390836107c1cf84cf004600442438373089e112c12c86c104121c9c52b4191925612b40be87fb0472133c0428081004a008c00c834d0e7e1db4170887b12ce06441b2836d06e60dd422d899b14c60ebc3e3884f08561fdc34d830b05621ca43d4825f03ee4c2441c85f31001213e1d7817d047224ac04080850ff60d34170887b12ce064422d899b06ea10a454643af8a7605f411c892b095a020404287fb069a0b8443d896703220dcc22d899b14c60c7c1e88a6b0856213c1d78697062e1b52535c69b06161b52531c73f099a1acc4e08fc31413149c2e2499b884e253450480850106266c55f8a3f137609940d7813b22d9266e04280830fca271c52781ad133506465428023004a1334267817d047212b43fd834d0eda1cfc3e586b30f9a298c2e28521150214a42d5887b12ce24ac7a48085010214ec54682890d3610a415887f703ee15ac04f806314d61f945928963138e2ca40d8863f032129ae008802101c62afc535838915352a063b6873f064a1cac54087070d2e17ca546c17d0ff60d34359887b12ce0c7c3b6892b04720f4429d842b109e0ebc39386970f52167c0ba857915130e9403e812c950b0c5c0be4a818eda1cfc192872b0e0e17cc0fd8136875f2a043f28ac314d60ebc5634a8194f22c9459483af8e22079431f83ae94c705f43fd834d0106020443f8a629413265c3f2898e925705f43fd8083010224ac1a6887b12ce28244e7887f08b6298e0cf8a3781f215da504c17d0ff62cb44958acb036a0204042834d05c2296c3b6873f095a08e42678083004a008c5048a2f0d361094214830b05621b543fb89a303ee1acc394813b0be61ea47a58a1f89fe1c1a504c08505ce099418b91aa93df1c9c34b87a8925705f43fd8239073e0c54204841f08422a9c51789a310562d6459684cd010a121c226844b0b8e273c52d85b1035e09948d74861889a121a415c315073e292a256c17d0ff608e40108011095a1ca43d2872b0af2218421080eb1256256c415492b862a0e9452548618d9205f43fd84ad0e520d343748579074a1cac11c87a50dd6199c041802300221f2c1b987f7085205e410481270ffb0c5c12b43af875e1b0e39a8389125512b601284cf004605f433386610be61fec361836b073e12b41a646c382fa1fec36183770e7e0d3418a84868d8705f433387fb0472008c00886c30ffa0d3418a841f084208244158861130f095c431c373090d218621083150cce004401280190cc24c2426780230be61fec2668021090e0db41ba844d0b8e200441c895b0a0203aa41cc4cd10c520ae43089a290031c1c29c879f0aee15c409385148ffb0094267802302fa199c33085f3095b1b242564191887e1cd41ca80f10236208c41588010ffa20e448e81910ea204ec3888986895b1db43e584ad1fb91b0e01284cf004605f433386610be61fec11c84cd064a106c213834d0eda1c1c25686c30f52218e27f85a2895b1db42668fc310c61f2a170c4590d6e085c170423982fa08e425686d98cd622fa256c17d04720c941cc872b069e12b43b686d90f5a278e283857892cf2a9c54887e5153908e60be82390ff71cf41d3871f0ff508e60418085264205f40118011095a1db4238823905fe0c2c4b3820913de28243f28a9d14f22c9451189e3149d28260088023041202145488a6b147e2b0c50c826503ca0f6c8fa49ef8022008c1048085154e2a1452d8acb167a28bc4f1c26507a607948fa49678e4e2c62428c66704111b2e04286ca8fef1334010801110a108e60be84ad08e208e4266802100221fdc428c5a301d6256c4cb898f0fca268a3fbc2391672020c010801102ee049c07444ad82fa12b41a6cfbd260908e604182390b3e05ea11cc72901060214990817d0046004411c87f70eda1eac4288aa7150a268c1ee86970d362cf41a68a2e90a31cfc42847f782fa1fdc98288e98e7a21461d387fa8fef05f41cf87f70e7a1fee335875c8fef0e7c2668083165a2a9c54289a316b20f7418a8481089a273c2e385b1027645fa11cc72902fa08e4256c315090911c61cf844f0626120211cc239075f29e43f28a6a84733ef43b687ab01060214990802300220ebc54e8abf07a61a5c34d8209164a08e451143af81060214990802300221f941d7828916021a5c561834d841208e60f2907a82fb0214041853b03521cd40be89df069a1f9423882391f7a279c3b68393095a4c8454886d914d61c443a889150fee21cc428898f0ff60f7439489f3075d214638887e5010602149908a91063e279c1c9817702f602cc4f181df0671) (ReplayFast.packedGroup 6 0x18d24e8c24b00fd273e0e782b693770a8c0e7820493730cac194802c90db2354436425584aa049403f49b18cea13424b8c2112551257e1d28134929b132c2e2493f8d5e1342498c1010a650d7e39f845506bd1f3639f87cc925f104c3b987aa92570c94069839b069d23e60418085078f0c9c1e34887a67a221c56787d315a5221e3ed87e116b90b0e161931890ff0224035880f901e248440144c3956e130c53b43c788a60f1a0d4c1a9136521f603688739222201a3b1cafd134511b639e876285c3069483041a9936209944dc41a5834a06a4041808105c2068456589c7216e06442ea85dd24a90cde26685c71602170a170c081013e13340088019161a21cc2e341a583520cdc43e846d05c2277c0d242e1866e06a422f82e1099a2ce44e88b01168a170a43ec2e1010a020416d8a5f066e027c0d48011003211b45a881a510e7292c1d0839f00fd0cde17080830102068419b446d85c22d6459841a985c206a42368acf16622d743ee90b690a729f44974747924623e2236c1a908da2c6485b834d032212a639e92dc88db42dc0d484cd0b8e2b2c4e389bb0fba274a19bcacb13a106a617080250022006404090b70352299c43f809f094e01fc4958b55066e25c43fd8a850fca258c58891e7140a493a19bc019004a129c55f8abb15662b1c2ee849b249d06a685b87b505c20cdc2ee81a9159e24fc0c88b39137506a685b85dd0bb617540418081036a06ec23487e5013e01f40d4925524a6490459e846d026205d4537897888db0ea458c89ce866f42dc48b887b0e7e0b84012801901022cc455f8a9d149e06443b68a6b08da11a418f809f00fa018c4fa8add1476131459687350ca208f4425893110fa221c1b080ef0e8e28ac19b854b0aae04c45888af906c60d9439484dd0e0e3f4429a862f09511d1e36b87110e8e4b1c53c894d24810cde0598651047a2134494887314560cdc2ab8a7901b62be2262c3a925b90b86266878110a6257c5008abf14221cfc56e90b705c22b0c3f085a115f22cb498086650d9e13145924a1192be280455f8b350fae42da500ca0110a5257e429895f14030e845a6495f90a642dc3f187d5127e17743c084cd13762adc5659123167124fe041808101f22c340cf845b15a5214e4af8a11127e21fc533844f10a642dc24387df0bba0e8c59c89ce92bf284449f887f14ce113c43d8023002202144b18a9d138e06ac4cb84851402121c20e8419073e08045118a3d14f227d44a9c1df23e524fe49f895312be2c3455f495f810a0204508893f08b6020c0cf837905ae254c43d8a9d1622258c429878107b206dc1c6809f132e018c5029229248228f421190b714f22b0c4af8af8940b153456e4953927e28144a987e3216d254e5868952940b24fc50888530f0206f45028b4516a22d662ee90b696a302140408b50968b2c6439f90b7161a2adc3648762940b0214040845b0106067c1bc82d71632292c51f493f90a6133404285c514ce2b2c4e3893f138606e42a48979140a48a2508cb4514212d469149129058a495a580c08301021134540c105033d284642984cd0106020453381a11632170c0828743004a006485b834d14221d8c37785350cbe12a2429c781099a020c008802101022d4453381a11632214c2e18743216e28441a687230e4a16840748b0102f2265c3ea89aa94cf2a0455f8a6712c52a065ac8a8112a52d660de8f6c90a72d4400880190102027c03f8b5510fe1e0485b82e110a63db455f4b558aee15cc39188e893bf292c85b839f13bd069626680830102171c0d285c296a3004400c8081013e01fc1cf8b4d94962d120d2c52903492d1626690b7161a171c56589c70faa274a59ec0250046004400c80fd25f92ce60418081225206148bb4a01810a02042258a009603020c580904687670c7c09d83b296530c7c1d944c5892a131258cc08301022c5e1b48365033d2c360418081135d2c060ad90ac95eb24c44974acb81060204565917b030a44aa565c0830102061c0c491129587117c261808116622cb404f87d70e7a1c8c59a82e10ebe0ea45484ab789862b2a557c73d074e1d72548c01100321c8c3af83a700fd2a360c7813c94a70dd42434a3d949e09945114a11869a1d7c3ae866b02f9228649188a0940b121420e8407136226e413289b3089628424d7c44d090e0da40cf495b809e128404488e1915a2444409489b8112001c09e42e185c205f485b82e102fa14ec04180110032020444d88e105d2027c03f89f5024606d453789ae91c3245c04180110032020404f807f149e048c0da8a6f1365226e48b895b10f629ac5468a3d13b60c7c1ec8769071611d444a889b1262227444388e10766245c0418081140a2a444d981a10b56294a548c18f14a717845274a05810244724adca0505d2297a48bc08501023d1a170c73f099a020c00880210102245c33583a7117e1d7439182e1013e01f42d0857301d221fc4ad817914ce24ea170c081010a0b8448b866b0e7e0e9c3ae87230e422a445294875923221d2529ca8d239e291c521849514a52a4648b866b0e7e0e9c3ae8723117e13340418011004202042d0809f00fa03a44ad8179134e1f8c4cb4a7381723f1248bc91716aa29cc5484a9b9262221a548ca85010202141708a5b151b0214040911d23620aec8dc4a858102027c03e8b2d037a)) (q (ReplayFast.packedGroup 6 0x4d66088804700d54d5e085806aa6ab085c16c535385020a1410b935188a20b7a9a7c2bb01154d3640f8830a6971a5c33653498e4a4d1e1ce875e893b146c24e5343831e023299ec1ef00594ce6071873101c91276310849ca66b19cc3388706a663146c24f524f8396493a996cfcb0e0e19cc26853238c96301a990c2d1050d4c7e05484e8a617009c10251afa35e0d3a076c519093d039e076801301cd4c162bf858122354c0e34984d0a603162438352ff85a247ca8a3c7a10f363f2c8a38706a5fb063c04452fb874e096297cc00909414bae22a87790fa14b762f38634a5b30aec96947ef91de1fba96ac4dd0a654b160e78284a583114488d52bf8b6a4af646988aea56f1ca43d652b59152200a959c77d0795040e1bf80ff81fe040c01652af814604f2956c81101114aae975808ea553072c13452678e02186a930c5270949495e40188a9093d49567fe811aa4a7011c973462783a2189a928c7c706fd493e1628268a48b222444b52418c42128291bc4a1223b1a9c5e5c90511612d36053814c95bb011c04446278c0e189c2f94abf80ba02524e7c67b140a273c1414a91849e01fa4e0c2c10d5118ae315930884a300240474245848a09441bf49b1810a015c24591b892e31bcc88e49398e7a2a4249bc4dd257924a63a192b28d871c443614927810a2b72491c0851361095601e825492431ce44b8491985164cd2488c73f1381243e2b08bca921b1ce495446258e721892311c7390c45147639d851c92131cec962474f8e6a1d3a3a9c7350ea51d3639a874c8ea31cd43a847bf8e6e1efa3e0c7370f811ef639b87bc86670c741994335863a0cd219cc31d0671237e21b92aa913b0c9c55f4893810a2d3242ac89d10a9220648c88809123224c448485f9126217a419c893106520664498818801b248c00648479246211a463c8df118d22f646f88bc906f237c41b48e592122392485c9291215240e494892691c724a447148899252222241ac9291069235646a893891fb240c49b48cd920623323f8c9110fe123d648888f4915b244445648cf924223f2441c921119d1b9e48786e691032434373436191060d823f7c88106c100363f7800c8fe71fcc00647f18fe200327e8c08301020682262c73d0989218e3a0886294af1d0452b493189ca24c24e5c73f1fa10ebe1d383ae8cb7196c4e549fd8e8227f2917c083264548b639e9300a4531cf497c52218e7a4c2a90dc74125f509863a08260829f020c0a7414b8106052a0a8c08302a1054e0418152850b0214142427f810a09fa252c48b0949025604080948f931cfc3e443cf864e0f3a1e6c32707991f4639f87d08f971cfc3e543c9864e0f22141c08505050a1e042828685030214140414d81060532274c48d09d11d8639e87608ebb1cf43ae475b8e7a1d6a3e7c73f0f9d02c619580b08ebf1cf43af434f864a0d3a31bc7410c6d483e3a092b68c771d0431d46338e8218ca904c71b255d480e3a092b48c6b1d0431a46398e8218e2255c48b0955129e24584a68be7123c2f941d986520762563c743255914c63a185308a731d0c29c45338e8614ca29bc7430a6d277e0428ac68df31be44ef51f58ad64c7a8f9c2a52659479e33493029d9b1cd476648d39206234a8dec29f26553f2e2bf8fcaa37300fc0e7802c920b235448251b18f721aa28d7c04104090156029805506fd28160428a04a35700c4087806aa30342e42fb90c2901b224c406517f8e4e1eaa8bdc1110bb207228a1c04d2285082e126837e8407082c00a8202a2ef0e5c1d080e2a2df064c1bf4fcb8afa1c1a442c361113a2212417c923105d21067e58840a2db009c0744ac78cfa2b1a8a9c20b16a20aca540ca810b854126831904902b642fa8a5c23500e1451e24684d0a287044425b806aa28349843c492669403020c500513d864e4afa89ccac115aa1f6456651378af6168a895c7770f9944a66ac8d470fb23572891c2cd06fd444e2269113034d44867b6812c87970c9c22983caa23f0444035416182c205640b3905082c341ac0b09040a23b1bec33c86370d81446e19383caa2270da423f4ff58b86115c54045358e8614d27f6c707161a123c268482d905a02fc490881a9fcf11941784fe58cfe1c1a476c91911d921be449886e9faf003c7eb4fdf8a0e168a485c90b0dcd3f7605380ea9fb700741024fd7803a080256ec2d10cf62b72596c54f1899070e4168b2d03853f2e48188089f8f1f0c3834fbd846a04440384faf803e134240ec0bf100a201e491881c80e72444403807180e600040384f6d86ea11fa7a6c2f51e97201c48888689e93170c3a181050a69207e488881e9e8f00e486548db9f6a236a461c91911852d762f685e90cd92d460e78206969b123c33e84d0968b19fc33e8706967b06fc59cc82d165b248441d4b258af61692422c89310892c3633c86770e0d2bf623281c495bb0a1c00e809495a70acc60940bd821600c405180bc959f3ba42e34acb80521342563c1d7050d2b0e3e385c6957f1dcc1e44abb89a22ade2478706956719ec2684a85839e0802447c923111d29f61d0847e94f30cfc0744a77845a41fa535c9031081215e42b892110c9297e2bd85c6947b0b4433d932a94771ca43d54a118106029c9914a058cf60a1a500c0a70b0e05322e5c7430e7e172a4fac7430e7e170a4efc36f0e06) (q (ReplayFast.packedGroup 6 0x4ec0d79172986f1cac38f94ad18a230dc3f28fb718653146a5987290e4e1c7ca588c510fca11a423383e7236e0c4460d4c518e3e1c9c62886eb0e12314c62a89cd283e306c1ed8c4498a70e243ec833918a6147c48a9420a96717742e891e898a718fc7db8c5918a61acc7e154b198a2078c0f294b7296612543f294b11895314664187e51f6e3142a5bc1e303ca52cc3f294b59892273460a54b39836301c4e6830918aa529623494a4a963273460b54af89b613e2a56c7290e4e31dc634849518b952ae226949ea95308dca53d3fd0671529623391b6a947122c26854a180ba129a625cc4918961254628549f8742120aa4ec0fd0a69526e1ba836502695266026933095972b2c0a8537d801e4df2138c27109a120061d088010905385624a8e14a92f114c1e454958a325112a49c7a1221d52460c78adca91f1e9c3d28612a91b05d4073548b88b61f3aa44c3731281521e9848534a90b0364064802ca90714ec299890ea8ff0fb41f983e11c05303ea3f9481181e0f4c6095481a8fe0f5c1ee8d6ea8ff30446b683e91af551f68528d87852a423a6bbd47d1b2e35dc1e98d86a8fb51f46bd83df1add51f61ec83eb1ad951ee26a903aa8f316bc9c1546181b65182a3bc4bd096e49ca07dc0fb01ee00b2a3ac4d51e2146e626384cd237151ce2fe85f921a507ae117833103d551c6023804f1f3d51be26a9010a8db1354868546b820200b2a34c32903ae3f2aa33c1cf007e081aa32c62f0955518e1188d30a8c31cc41a85457a8ae4292a2fd45b218a506e14b90889d2b421c2fe910697a7115c2298a0492671d9ca0d8793120624ca5e1cbd117862f4c5e28547178d2f4e2a785491d352f0e5e88e931786158474a4bd1a8be51845e8855d17a551862b1855f1d91517e2a2854b0a9a2f5a46ccaf511b14c66174820f26315176027808ea8b70a6414d907aa78f1c449e34925953624927c1cf7709aa3e0aa2cc04700d9515e14e9078a8ab010407152cd85e227449694bcfa6862a369668a8c921f2f3c48794550a92150c75d54559d661554764490f8ab6243c2a78eb0a8a7015403f5451a1c6513e26a90caa89b15e4299531189164f24988805d013d512e0c085c4a79b01749884251851e0aec178886710ca2164968825127992ace0428ab2a75b0b049d643c587820f143e54ea38ee63a8aa24c7b90b6d511e28d9445809e127aa21c6750509333e2338ccea8830cf4071543f804e0a12a1ec04d093d50ee053943987760542a1bc07f0ada129aa1ac2110c8608eaa19c201040a199445f54318f9e1f241b286eb0ebd50be386874aa65f1ad4412c2210c6914760798387022e208c412932f0a3e147436d8fc4a85b161c0a7542b89ba15ac29a47718ede1dc42685429875215b409a47bd8126069a222c4450f79509e31f890ca84b003c00e8208a847015c31554218e221d42594c76b1651507e224911aa83b1c542cb8792a8371d9c3de54198e2a0e341f58a72a3db47ac8f6878923c9505e22c86b71395505621d8474a82724fc3e554118dd21bdc289540f884e24aaa06c5530e9d502e078855b1d4f02e408b4ea382820f2a750cea11a6a34cc31f8d309d433a8c32686471d413a8e75386431d4550263f0838f0e9e3eec23a54078eda1f32a02c57b09a1500e31094018ca61fd445853ff929a170c22d87caa7fb289c43b53b7a76e2d329fdc45311394fe62bd85c4a7ef132c2d153f580624d5a9f9c58102a14fc63808680801b072c00652ad81464ab29f7c1cb03cd27469688864824b04944e853ed831202329f5c2bb25a24bdc973800927994fa6316837ea7cf006c03f53e58b0e069a9f1c67b25c94f862808706a71f4e3c2684a01832e28029e9c72f27a54c8633d9320a7bf1dcc88d5391896e4e429eec5e70e0d4f6e2c2867f09a14f66442891ea7af0de40d353d590324d9a9e9c1fd1fb14f462da8519094d4f3e160808ca79b0a3c13453cb857609a29e4c05727794f1e1c4874ca78b0b1496953c3814600e49b2881b259e04f29dfd3bf017d4f062d285a30e521dbc38353bf800e01aa9dec48b26214e160519384a7771de422a87caa77316040d393b788a605429dac8830b694ece46688aea76321040e052ab858a4aaa9b9c1890b9e4dca9d7c04d006212e492092b526ad4eb60c2808d0d4e4eae4828816a6d700c4023935710064b449b553a9830a2b729d3d37101194ab60278185001a4ab2095c1050a6d048e095812306fd2aee3cd933515754e963938614a74713a438353a187360d3a9cfc49515894e762819334a737073c1528204a2470b2c8915399833606741bf539789ca14d29cac2e919dd4e4e0b880a702a14e468a1804d0a36495a9c7c1510ef60f229c6c57b0b414e2e0f8802ca71321c419a538786ca068a9c2c187027929e60948a78a2df016402d837e832b06548b746e7917a1b9a45dc8e511754e0e26d851d09f222e4460538182a64dfe22a877907912ce60c2813d167207029bec01d040d4dee1ad884b04794de6094812106fd4b2e965808ca6ef12f488f53758312174c9b9d36703824dc65358814a6df200c9689366a6cb13c49b25341807a4d029b6c06106fd4dae0c28088a6d3028c05f5367831202229b2c10d017d4d8e01e8507024e03929b0c52109d14d7e0e7829f04094d7633792e581064b929adc1d70be5) (ReplayFast.packedGroup 6 0x22a4968804f288a022428c944a9c2b073c1dd82849c23132c34785a6894301342504e0f88de17740e44d938eea504a629c1cf04fd2f5632c921a8db71c04376851489fb15ec49144f789fa1b6c27b4909870e3a9a1abc0f5121104762c8871509f9045608e835702292f4e1c4874e878b009c0558bd3034d0a4602f936c831b314ca4987a10f4a314438f87a50e4e1ca43d0872b29260a445ea8c53031a12146c980b3078a04bc03c807d1972362a1e2c71f0f4a1c9c39487a10e56524c1488bd518a638740c684851b261bac0c8848501662ad472b8e5d1c1e394c2b88d8b0fb202ec07e8e6118962a242ce8cb9127e504c159817700260f1422d81529b2743bc86282890166364c54482031c65364e07e8570831b1c7c3d287270e521e84395949305222f546298e1d016631440c6828921de15e42b880fd1b26490c2428a89040648041988e151c21364e3d287a1218a1ca438f87a50e4e1e843958bd518a6524c1488c51031a43bc2bc857101fa0a24059829721122a241014c51a166119c862418d8f42314c85987a117aa063487743ff832e054a0c6c2910f021c7c3d287270e521e84395949318a638740598485031a39946c98c4b0b3a05dc7f485790212219c435888f14d6431483883ff0baa06fc1d59101030231440a990e3002612cc65c807d1f513fa617882f51fd2089c394949303221e9439387a10e560a446298e1d016612140c68e651b26312c15b82b3197216740bb94670026005c559809f09a247bc13a85d502a6065c9524d939b1a12546c9418d8f4a1ca43d0949318a638740aa85a30af616040c64fe9844e1e9439387290f421caca49829118a6387415c82c1057a3fa40aa85a30b0243140ae9056831b1ca439384851cca06348e085d524d13fa686284851cca312c80e8485016641c42ea909f1c6605dc8808b51032e003c04a4e1d8f424352629cbd505221e84394871f18a638747f4803124f2026c8e59131008e4dac9ab918b1006160496888a915ba4d9c0c092830b8a314428c849f24e93fa604e8ff09c3b1e8470e8e7f813a3ea270ecbd50f4243bc38f87290f420a446298e1d20e2524c39387a50dd639fc2b84fcf81f2171273fc19102c611a403180b30af2200407e8ab51cae3974625812d0fb216741b294131cc138763d087a52189314e5ea829129261cac3d087290e4e1e9438f8e1d18a602747f484bf0da649aa629c2910e3e1e9439387290f421caca498bd51c3a39fc7e7846918a53f3e38f87a50e4e1ca43d0872b29260a445ea8e1d1cfe02cc04e8e3118a63fe425885790ae23fdc40085271cca17548004e7f897e38c2732ce73092a398a718c6d3220d387693c85790ae203f404e8ff124ca02cc8e58801025a11a41b283a50da64a1c18886cd0406272c9088231262d2f56a4987a10e521e9438f8bd51c3a49948e58fb708d2333270ecbd50f421e949328e3117aa0a44a49872b0f421ca4393871f1cfe30dc18683130406399470e8331242139fe23491ca9ccb17748e54e3197aa524c3d087290f4a1c7c9328e31090a492c2338ccd999a155c2a88e769c6742cc84482b708ce0cc414b8d6e9c631e9439487a117aa524c38f9265090a492c2338c379cba394c2a98e5697ab0a44a4987a10e521e9461b90c509e212145ea4ccd9cc615747324c53813a3f3a61bc7a50e521e84a498291063243142788bd5a0e211a42ee8e62970315ec2e14291a9261e84394871f052240ec86a90710bba1754877910118a20fcc8718fa9096600d402685790ae2042428c925700d50fce093857887c324a42b84309809a12cc035404b80960d6a148c7a10f4a431438f87a50e4e1ca43d0872b29260f8461b87090b1e2e041f98291090a384c73b8e631ce60e1c2ad83090672076c71982b71b210c263848879117a314c27e42918e3e1e9439387290f421caca4983e1186e0fcc3848b8105c60a444e6830905f2384c73b8e631ce634846ed83870ab62f52148c71f0f4a1c9c39487a10e56524c1f08c3707e61c245c086eb199a40ec0b88e1b21120a4484f8e311c660c04a0f827e9c67384c0f28e729c63009c00a80e89c3701048b68208999b0b8c6c88d731b72369c6da830106260e1c2ad8d6319de2f56107864d03c62d0611b8b410ea12e065ea8bd7174a2e045dd94a507ce0c445c84b81871212144e6830106260b8c5c88b9f1702077c107864d295130de61b8171207530de61b90d49977073c1044cb985662d4415b4c37821243140aa83f320e2072441d92d1186e027404d90571f524ea480e4c518a4e15c261bc48519710fce234907087c3524c3d087290f4a168c2bd858121aa431439587290e4e1bac61b818d07e6314470989cd283e35cc1f08e0698a311a423383ed236e0c446b943f38dd60fa41ee83f318a232e67318e7318a7125472b4c51939a507c6c0418d8e561c7c375818d18a2314c70b81bb08ce0fb48db83111ae9314e4e6941f1aea0f847054c5187d20f741f98c51139a507c6c24c519c6a4acc1af8ccd1d0a06bc2d891e8831b1cac39487270fca1f64628831d07ba0fcc1c48c53090a06343f7ce691cfe1254730418d8e6a501c1af8fc3086a116422d8e311b9e32ec35086b3035e38cc8f491730426509c0c687ee98a70c64629835f062235ea629c3111b3131467db8e1b280e0d7c22d8e031972))))) (q (q (q (ReplayFast.packedGroup 6 0x114c9c7550591261c1aa81c4d1156f123455b536f808e4dbc9bb550189e22f029c2c157270953fe33d8282a9fb042c9b4c15726d153ee391875aa9f301a400481e6a9ef19d414052b382924aca941c1890b9e4a0aa7ac4dd0a61538e25c9240913b104c13784511139209e4ba8827278d537e053814aa9bb14a42e254db81fa15ac09854098d7a134297bc7690f252a06266808301023f442298a80a0931c6c7e24af98e262be20b0c16120910d5e2d78356a4cb02ec2c994ae9e3f1cc406d93a09e371c343268bd387261d32598c3f51613079419a4af98d0e1da41f18790945f141c1a74a1581e6045a3fcc7690ff20cd24d5ca9b10e108f6033823c934f083c11b499b8e2e3f124bcc66b260d25d6388833492cf1cac7ec4945874612a249dc749220d23e61499070911b1584443c71117a51b2e38f875a8d8f428c887829321190ff63b387be87f711441e74023804600449a49307040d0b0e26a90cc8353056c932418b81060214040832d212e405482786c7031605540d483ad05860aec135888d07f6119483442c3810a425c041904f03520eb485590f326920b0c4b3887b1336221a161c085212e020c82781a9075a1b1c57c830d142909ae97b826a835341a40d486c7031642f421189450832538c50c418b8d8e020c8278081202a021484b8f1b1e3e06a41fe897f12761b2c4d3818b217a105c4c794f507fa1b1c4bf8f1f1e36021484b8081202a020c82781a912761b2c4d3818b217a105c4c7840b131610dca0493491345062e041808507a20eb4584898b12f621ec57c931d11f20e444d5898f08a225e43eb8983030a062c16146cb87fa1b1c041904f010a425c4cd8b3113160eb485e43fd8d8e020c8278081202a021484b832d12ea1e044cd86cb08be106c85e83ad07fa285444692d125ee0c34a6d90aa8d9725d44cd86c70106413c0429097145e0f441d686cb142928be36390bd084a288c50c8a2f21e54b2e3a7924f8f26267e481891492eb020c82784cd0b4a43a40ad9068922f4b2c92746c7a1e6021484b891721de0a3c85583190d8e4d2426146c7810a425c48b90ef051e42ac363899b084e53744c58265060a260a48bc6c7010a425c36890ab0516420419d83450ebe021484b8081202a1b4485582bb0d8e53dc8198083209e25d45a484270f4e43cc874815f131e268c4c187db122e26aa4bac085212e1b44855828b2102020480a82bb0d8e53dc14484cf0d3e28cc306860921da53744cf841912ea43ca4cfc9a3130625ec9978647133d5376a7b90330106413c0ab90688d8f53dc0429097217a0a3414a90ab21de021484b8083209e42f41d6903302ba020480a86c721e20b14a6e94dea9ef021484b94f9215653dc36890eea9ef0a5414994f6a9f30a2c14694f7a1020d0c85e54098e1650224bac887122e28fc4ba8a5aa9eb06f44cb54f38ed61efa365c3110d954d1e398932494670e6439781fb06a11d863928760945f1f8c3f28a33145e1cac9a354f1889a120aa77c30d29db105c24254eb90da0bc2a74c311056553961ce834e8ec30e743b054e3837a288a7a2c39d0e4a3f62598c427084a25fa584c08503e60c2c15742c385760b0a582c73101be2c1257cc4031e892a565848b310b2e2be20d4c083209e41a4a7180f90352034c06d80830102067c22b8a9529c9539e5848996a9cb02140409097202a43a40ad898305760b1485586cd21e1538ea7081a901a6036c83484cd0b46020480a90e9030a056c4bc54e18106413aa6fc98b1306114498e54dd810605da0d4c39b010602140409033212e405482794dd026204bc834837506f203e40ab818512f2103421181a9013a0b5aa6ec083209e021484b903307360d3c85e86eb075a05741e681771315536e15d934f011a002409d82669613536c2c985951611536e4c98591134d270e2d685b113855366245848d293944861d09120a9af0b049d354d58a0e15caa69c22105bd2386974804f11c24902941d2830b69534640c88d6a99f086c12c54cd883a1212a65c08d2993274417854c7852e3f9aa62c1cb25bd50e62c09438a9871e9438354c18ad24c92a5ec58102e652f2a1dc37f22460ed413f43b787760edc16c404b82de50ea024c049009552fe2d285a309a21e943cf8503156d52f61dd814ea977494c16094b993a20bbaa5bc4c90d8152ce24f92b527e952c6085846503914f3624593cca23b188415e911ca95b233c35354a98302529628c85b4a9270de412b52af82ae4abaa25c39b0695049601f8124a84f076401653a7a74e022aa0fc04f24814f56264802ca7a31c9449553a98fba39727edc00f1fb54e9e40b936d920a1aa29b5c01d09124c229abc4b90c42128445889050d49447688e84a0a57f18cc31c86fb13be224c1b9858722354a96353885f90be241a943c05726114a0e46b8819011149e613f802702a149ae0c2813ea4d3013425c92e1256a4902932c185274e071292bc16715f9490e1a18200a3df0a8c99551e980ba18aa8e0c16f140146de15686751c29462e30886090e0d45ce1c48338a2db0c7c21f8884a2630844312c5e50c49400620f87b29ff3017431793089fef0eec1414acb8106162c1df8aca9fe30a949624fe9840a080c0e883450e0d3a9ea23804f27aa22ca732c4b7009a146c95f849e9c67220c96885cf26ce062402293d09c3b) (ReplayFast.packedGroup 6 0x583a419d3852ace20cc46b449d896a1272952d2a52551591e83e82932125591650981e31451590e37e87aaac8303f429b563fa05e00dc83e563d85264fbab1dc6210d4d58e626a9088a53f17ec94f563789aa4432b1ad63521c212ec86d5635896212bc8764f079e0e3c141bf563389a63c8a2dbc82f11a216dab18c4d321f558be26990829f13430c0ac906e9f0f3e1c7c4837ea6c705d49b1562d81f2068ab15c7a72bcd530e3cf94c2ac53078c36156278dda1a02b12c0572681588e02393f4ac434f940a8561f884603a2b0ec057094d586e1bc8367026158663dc8e9ea92f525c9175501821e540293cc3bb24f1585e0c094bc8a4b1494274561580ae01fc5578578ac27156c2aa8db8aa0f020c053939302e21604a83561183a60a1aa83d5071421583e3d3869ea893063ca244e118f4e3842b06d3490ebe1c841034b4d82de2d32a1cc17328714fee508939327f655aa9c1c0f32705573e19295ceabe701041a195f32486009c0e8931501d5582e3c584690801582607c812ca52312fc9485607864e0ca41434b4187262d02948c4b32521488e2fe85f724454a8695084bb252d581645f8206ac071bf43d456018f3e1e947e5870709fe148c274801b094d57fe314935a89570a4429784aaabfb156c3a855fb8f161a2a43fc04710fd57e6013801501d557de9d591b0abeb0a7c1424e1d8af63872af9c2a92901185e391856f0c2d57c69808152abdf204c4569446abdb183c3958202abd7183c3038706abd3168450fc505143d579e2c081730b4951561a19454aad705c4ab54fe5850e277c7f255878ba6561aaa7c5872a9d57960ba85a8abc705c45004a79808229e2af0c23524d1577e0ca8abeabbb11bc0e455db891e074401655d98baa11bc0e355d785a20252aeac2210c71574e2c08152aba31c9c30d47bf8f7e23642ef49e3824e278aae7c39706fd57369bf85c6ab9714241a480e8ab93239430055c7839e0a1aae2c21704b1570e2258480ab831cf42bb55bf8e7a15d2adec1872b794e2696f8857124101260249388967b061c59e9384ab7b05640df55bb89ba14d2adcc4f126d156de535886aab5b113c3e745018a0256b2abac5072ae956d62908706ab671dec1e655b1830e16daad7d35b0e0d550e0ac83ad2a8556b60549360ab5745b446455a983a217caad3c465124109ae15e826a8fd311bc3dc87e88dcf136c37394aeab4b081c01380ea92430af414682f091df23bc48d490b921623ac49055a38e7e1d04ad0c2d10cf61b02acfc423040d2a4601f8a90ab3b061c9e1559b86ea0de416c55998e02184a8d3c5fd0bee469aacbc3eb104d56561b382d8ab270c941948206869707cc1cc8423069556463109560ab1f0c9419486f10e06184c103558d86e6068a125c24b04820dfaac5c50b0e0d56260b78150ab0f146cab3558585d60b9c680558381f20dfa7f3c29b1fcd55fe0e7957eab0300b40529122aaff0a8c921557d830e55caabdc1750b4528f61518a3c84ab09549f49308aaf3041496a426b851a09aaabbc027040132ee1518cbaaaeb0d0ca46557382b22bf2ab8c2d5157d55be498802c91f70af43544891912223eaa7cc87329f155b623785d5038955a60e795688417090c105556b8b02169aab4c3bb054609fa416c10b270a055c051882caacf061c2da426b88ca0eb4178826b10c9373e23283ad1b9d5156053816f28a955962c0814eaa6b161ca9a5563a7821342ab0c2bd0d4d557e226847eaabb11bc17a555baaae168caacc7a51f95555e2d285a90a0a3f2a9c9c5812725555623481c4aaa70204028803f13714e2e0ff938aa617004c985555182fe54d40bd554f832e0254aa6c01b02a5552e3a0874300ba12aa708ce110d3d55262b484dd0a19551e3a084aaaa8b01349205543830e04faaa0c32b064e0542a9fc1cf258154f6053816f008254ee1a180eaa603162c98052c1850a4b04140543f8cea50fa65dc041068632eaa9cc4cb0d3d159e3a48566aa6f005c015820086770cec1015535814e054aa99c72f1fb154c637586fb0c3154be3a1810506fd54b61cb94f0aa4303e409854818686080a0f5c03703d54c661c593189673056c59c52658e3a499248bc2c5122d0f161e281a0a8ff51fca40543780ae50daa05c38728154d9601c9364a6ef00d49bb53c382ae4f0a49bc743126d209e1c4882696631c4c598526b82b649aa54ac1551529008e9148022a8ef1304a3b540d8e1e50323dec4570f791b0e18e86c2aa3317c4a904a81854e546243dc87b15010d5e29e835692eb0e244ba54f3888253ca898c643226145ce38891729c2b0a8c70a542187125082a14c0fd28512ca62208b28a6c3160c9b049218c862482a95c19d08b20252582c41916093fc633a8ff0a6b719f49ad546187365182a07c72b281d50ae07e942a8c4f19dc31349318e8624c21d7c721075d46be8d78202aa531604a51524189624902a93c0f9034d549623782f0aa47112c16f55218ef609f4340543f877650fc0a5551f8b9a5122a20c129288154763978612a7b702149ed465d8bce197490152438082490a508c1711421546e15083b5059209faa8cc675076a0a0aa8bc007107a201c05f55158ba6146c2da55138c1a0812a88c12300fd543e08681c0aa1b3ed4445485b8c420b146f148499092216aa85c0c7005954260239366aa0f)) (q (ReplayFast.packedGroup 6 0x19143248d4c9a97352c3288eda9b3f36fc67886511b3d5bf66448643180d3b3e76f8edd0faa3b3ab10d62102955bee2cb859515f55be67d496f789aa3e7275cc4d521f131d626990d297e3165c2ca8eb897db2fb45f88c710b6631fa5f8c5b10b5e31d25f6cbef17da16b45f856f5ac924352b79c4d522015bc686a829b21715bbe60c8c1d0b22305ab76d3090a7154ce9c59532aa17035ca85524584324912492c9250761524e1d28a8900fa524a222c76b15362bd41d882bd08893fee21c8ffaa59f4b3c41d950eadd71adc16c56e98cf21342a8bc18926ea545ca8756e7895e3a9ab72c51929a95b4e26a90c4a5df06249e74a2f83e628ba50ac54f1429491610a802c9ff70b9c963924508e53f861ee80b5209138463ba87c894df05d47084a09842e0b7a293c08125dd017e2bd8527277a28245c0805f14dd3f567f091ff2da63f527f0cfe124b608b47fd4fe1845e08c47f056e38bfa17e493e5117a336062488b56e1858a5ae2b6fd0d52dbe17e49319233075a4622b6fd20522ea0eb48fb51cba3964722b6ec5eb03b1469e8d391cb23d54a4e2ed85dd0baa4a4a8ccc189030a46628e5d6dd235217ec8e556dd8bee17e48d044a3926200b425181070a6d5b6e10e85ef03b1540e32791f183c6421a8e7d1f109aa473a3cdc79b0d1e1e84a81549ba93658b2b58c7751d65511e2579446ab2f14149c6553f821a4da2999c6752a7d380e16a80949b67138426f81509b6317142e485851d652cd639685150e024c52590c64d03c6565a588c20f05ca4cca517c39912cd274e33082608f33085cb5847958f2a1b5c3cc447ba6920e745174477864a0e641bf435588f60d5423b43e387ea0f8c70149c393862cd458885b3138d270e4e18b210b5e274a653cca71b6232a42d98dbc994f36cc65385ad196136ce2d785b11b655b661ea83ef07ce3832b6bd0c528b64292b6ac22d2da708d484356d1a4c65abe2fe9086ad131f6cb57565b87be596ab42c38d2d09572e02095caaa53020ca94482d806220b2a1fc2a7287d499629e9264a98b0a2ca62568187465a229dbc0a7276d57d638e9680876311041d84341849a0d02aa4c1cf2be94e5e39195488f7b03e43de410182024e5aa5fc175297d4e3e041938ea77f00c49df4fe9ab263fa29e0c4cb27815b3e3ba84d0ad9b1fd44054073902608d40395499896e5262a64d4c925d15b2e25a88e0ad9306149e1425580ae0952b63c199078254d2b62c18517dd182e302860aad870a640f356c188de4322b5fc4bf22952f5635a8bd4a74b1a5c9d2522f820a054a055c05f0156129c082922ead7b122c3b886cf0f555aee26a90e2a58b0a8c96256b9a83e2f2cb1d559fab3e0812764c5510a7e155c7644eb38d6e3ac622c87ca9d1b51cc83e49c18f722702744ceb11d1a3a242ae8eb29d1b15142a38e8c9d771c9c576861a9d633ac4745854b1d755adeb5b90cf09de40bab5bc4f109da40d2b5ac2db08a20a12b59c45705bd5ac622b952ead5f1f4c3ec8e78ad5b0dc43828532ab870bf41cf95c2ad47432c02790109d2b5a8c74a56aba1aa429cb54c29920f95a9eb5196a5a1aa17e483e56a38bee17ec84454b9a972022aae2c2ff2b89543e2e9950ea6e705949b956a18bda4c22b4fc18910fd46ae25b804d29324ad48d5569d80c24ed2b4dc5072d3316040b885a2ab131aec11093b4a663162cac452bda6624af4a8a569788d2072230ac5e90c295a5616082f0ad275544a1656918b0e020ca51568f832e171ab46c46f04a15a2e2bd87a702ea1692ac0c21d0bde18da41bc081039e56020b5cfc502d620dc43c56898cca1d72b43c21d0059565e3f09596ad0b06c4a0a5683866a4ff411d5681870e02e419c547f8cbe1d6c23686ed06ce18d2485c7390bca242a61ec7050de21432607cc0f28fe30f461883d5186530f61f383db187959fe0208343041159f633885f2acf712c44705679a0de43dc0b2903887631dac1d855dd8bb65772b3bc4e5020202c2b3ac7230ebd59ce22784490efd59c602e9308acdf187cab04faf81023ebc04a566d858a3d6a337c66f280959ae1458f06ac0f19d4b0352dfa5be0af442bc85705dd3d7e194832726413cde7af82bd05823cda7afcf4305763d7ab34c2a728870ca41939442accf119450d56658ac61b0ab31c36f06da0ca4193827f050a19ec16f5661acc206cc0d58c4eacc32eec0d78b68acbf06cc5c449d193a23f9aaa0c3270656574a9f2c36d06e20c9c195814b27ca5502b2ecc5707be30f2b2cc1732cb1596e38b92f6acb31604aa0565780ea00b2a13c05d09160204a509309126218b4a135655a5662afa305c60b265955be02e848b010252849b5956ea7634ec40385589814e0efcac453f18dfa4fc2b29c1050a6507062e781c0a76b17b431a4883910620ea0e0c1c1276a20eab28c165219d49e6150927886830d043078202ac9f135483245018102140255dc02b2a321342280c57b13ea15ec2838501271a1e8455d564d832e0252b25c52127fd55162c381970b89538e02694e28b6f061c2db93848d17058c198829d0f161a2a9b0d38d26c2530aa00c4b30bf6188411894012a8922460198890ac17029cac44891846249a2345d60b11221a2ab24c4d7219d559e26990e8a4f316040b99278a5f3135c90542698d4e23fc4808859115a4be413452a9a66a) (q (ReplayFast.packedGroup 6 0x267c3a5828f216e49642ea91b4933f39146a08def05ca099491548b58736121c227844d0b9222d46428ed1133e3b0a45ac39b090e113c22685c9089618f432f8a2b118631bc6328c7319162ffc45a4a2b8b9228ac71e8eb519b23af476385ad035e04ec8b84a2b933e351c74e8df31d963b4c17288b4933f164c3a5828f22ae46d40ab91788e9748ec8d685d52471111631e839b026214ec0968063151201dc18a8fb7082e1064201841b07a219b4b10831914961114611874b1d6e2ff434381e1124a1c3492596ee924b3b542c98ec48e9730a461f874b1d9e37e47608e4b1dbe1c54132892525ed1d2e3858a2b1a823454770874b133e4bda515c70b07261d4448a8903145637bc6e98ee1181930fe7618edd1a9e37ec3878a2a98531a1c6148eab1ab237fc76282e5092a491a614c70d185244a46838d191aba1d2c132891315360ec2614c70d03c20e4c92587511bda379c24a86e4984730a4611868718fa32346488c090fb207846314c299806320c6428c290e1628ae10782e51455111629d84170832100c20d83d1252e292c33696210c7a121c22690ad20d640d422281570f0650b48284783987e1e0c6d08dab1b7232b424a927a8f071c343c1874b0ea20e4c89487d319f11e0e48a89030e1a1e0c6d68d7f1b5e1f4c60647838e1a1e0c6d18495219d1e0e48a890312262a6c63687d30f06121c6c4844d076632ba636cc0d283a1d9c6c44c3f9b8236a46c18dbf19e2370c38a85970ed20e4c3e98793133e1d42612c07d0626261a57ccd831b7e36d47708cab0276465a45ccc6918de30fc636855d184a192c57c899f285d1b9648d891511ca22e430186e509e90916392873d1f6e105c1cd832508fa09149a495cf024e01e4b99d70d06a14a7694b8c19183a307c3ea929c97ff0b945ff56a59d2a5a94b8451a98bb646a2b77cdf30b2637b29ead0f909aa433a3dfceb70f7d4cf69ea81d3043e09fa94bd6ef252e4cf46dd52978b2e16546d34bfdae664a5c2ca859117f95cce69e8d470b263022b98c7df0faa3722223c7d3088d5ca687c82992105582e1479076a7ab074c2678284a52f4a5c600533d8b2636b2991d08726461112267c4cf27a948f626684c7005932be65887d3195d346e18f86a31215025e2268097033d23e647c905c9a13346c1328d0897ff302c5fb8c0918062fd45f18bff04ca1a1c2d9923c812f025c24353238532441a7c1c09d090d320688384d521a501de7db841908360e6c2d480db025a3edc20c841b0b52518420b803f00ee0906120970c80ef3edc20c841b0b52518401f80db062a105c1cd94db026213fc2b78c81099a131c2c0857f016201dc7ed8fe92bb6129c3a094f30cda3e0a640cfb70832106c2d24077807e01dc99e43159f6e105c20c841b2a721694640839b1f6e106c2018419082e4c8ca9c960b02a2053c22695cf0dd20d4418a930a99035ca47db8c8100fa106436788bf18be5c8ab94cfb70836105c9918c810d9e22fcb90807d2e515cbe269904aae5b41acb95c4d320c95c9e7f882d899031b3cb9593231f6e0e6c09683430632095c20d8417080654e4b0580db14de106445f972708962a04362869f276a43dc837905502b6320249ac93518015c9e45f9726ae574c8c7db839b025a0d0c18c82570836105c31e88bf0c7a5ca6362869f276a352ab93c39b025a036c09a95cf2e4b1d0c2b8532386320dcc991572398ea43dab90d0f720aa056c837571f9f3242c41189078ae3b133c34f4c8199025bbc84390b105164272b8dd6791d6e17ec813816520b95bf6264869eadaf54e42e34315862a4c8e1cd84868f7f3214635859118ed111e3b385b1088e1efa1d9c43f07650ff62d8844707f930361f292f691b7236c2ef4be78e1e3032461cbe7184210fc4614c8199025bf46414c81985e300c31f8c04985f191c3268c80984b31a43ef8c6c98471c3438c8c6c926b302c2d88be29187308c5f38c21185e30b46148c270e3216c43ea83fd181a24d461588c306ae30942b693489aa701f409a4c0d8aa61f646a94bd3a14a4314b6b8c532121111660e8c17183e30446068c1b17e61c543e9844512262f4a429cc1d183e306c1fe88530e9532b665685b11b91492e1728b40980f1f7c3ea8c8e97f72fec6034c5f98be492c3279322a497320c3288c0298c75c6c6318c6d190632346158c1b092a1a1c172924aae371d2c1c9891b122a289c481823b041e30a46108c2d15f23032b8cd0c521660a3484f571789ae5c5626990d4a9e718f431b8d4a9aa71d2c42994f298bf354c62f57138506571c15b5091851e424276dcedb21893ade75b85930b2a3b0a75bceb70b2e3b4294bcd3b0b2e351a4d1c5530fbe4a5a4c9c44d0345062e4d189930315265e3ec8c909327264c2a98996ae2316042d0570f83a609fab86c1cd04095c2e26385a29683083c5a057099d2a434a7c4cf8920a94506b84914121895c263c6878b24fd5c1e62d8c650b223172b82c44d19115c0e0b08c618b922fb48604bfb97f619143288c0497f72fec3238c60ae031cfc22795ce9dc31f643ef8ee0ac43112c3a082212b9d3226b10819e980f318c603864919115bfe069817eaba705fcae981769db7415c0ac9070852b42e414a90929d431f4c6a44d5397f619346314d4b9a963a826a6c5f7219d352e6a586410c9e192c6a94d4b9a96) (ReplayFast.packedGroup 6 0x22e47a04983844e1b3c7848925044e13544bd497f8fa61f546f8497b9e7618147b749259e8218147be48eb8cc21be245cc4d51e75214e01f95928ec7179447588e30c051b1e44b83548c0b013c2c5c2c12971133e2378ce8888f2814158443f807e563a149c6c5031751d479440d78c8a2cfa063cf6909aa3d8a04bc5c108b604143e686fd0a7101de22180f106b501561cd8fb70836100c20c841700ee1cbc45c8055087e4ae409680d701b6031c1a18319013e5c942678987090e0c0c226844f157e537c29d8763012e04dc31e818b252e2ff499f829305ca162c363418b9456111c0c58c192e623072223cfa321ba433c2598d9d194636946d08da3035e111a04bc5e70c0a025c5158fd519e633ac5f98cf50c8a5c8204bd29717fa025cb90910b21620b942c547638c361b3c30c44e18b7644aa267c72f082e100c99e95cf08963032222d50d0ea110fe02a8fb70832106c1cd85a901b604b2170d0a7051e424a0c5cc19183630746088be5183e1c2c21f85b110a5025e5fe844517f619443248bf11249015604e80750736025c7db8055068604c445c80770e5e1064201841b064a121c1bb844d05c2062c2d48571099e1d2a0c5c4e1031602c2170c1ff03e2052c91e85a50e95025e1cd8fb700aa0d0c04b807703fe07c403e872f082e106420d830300ea1d8c91e899f271625ec4c1897f06320b94170499f891a169428a476388060d0c397841909c202c40c589408b17309c61687df1855062e22695650a29025e1cd8fb700aa0d0c09888b900ee1cbc20b84190806106c192830300ea314c2b887431f061134227818b012e59dc267c4e5285a053c2c593dd2dd9025e0ff81f10e5e0c9404b418b8b52539c4c5898312fe1d8c132923a812f4e2c267923d11f1015603b872f133e18647db840300ee0e6c18184191f72049c06380d728c201f437a8701091e179c2f58af9012e015422780751f6e106420d85a9117200b40c58a95066e5bb44e190f480ab0c94ae7805504492ffe1818a4b0d821b5230ac68d0c29267e1cd830300ee1cbc7db899f0bd60c64243837317fd267e1cd80771f72031c06b81270632121c2268a4b133e172419b94d92cad267e192839b1f6e100c20c80771f72031c06b841b082e22e4a308127060609fc18c848706ee113452586590b521cbc60b8075247a133c3bf8ab7005a2a549848a2b21ea59044cf4c17a8c20c940c58075247a133c01688f98efe2ada3d7d63521a50a4e3d788f902b6410c1499056981b2a044ef861a97ff5b74540861a95f32b94a6f430388960c0c2434ae5889a2502515d083215a0a2c84c499f8b56329c461c44f0f9922e603b872f2d0122d626b927a8f074194b28902e8e971d2c828903502ae41aa18ac77725d9057e82590cf02be40ba03bc31900ed090601f8240848b4b4440d4077848a036ca308077062a3edc20b839b1512536c09680792e1a26ec3c19701215a426487c8f23051e573c22685c9194e43d23c1cfb7082e091406d8a8928c20e6c09680792e1a26ec98594db062a1064201878301325c123c1d7010832100c0a588b52e02172420b841908361d2c5f6906d213644041478783220922d62e49061205605945f690ae8f7f056cb6247838f12176c6dd4445888a5c1a122c7831f6e106420d87bf073609147db8343184a1e0c20b8419083622d445c907c916b0c547db8245068622d43c188c30bfa105c20c841b252e1a1c84685db1d3a125475e48c3862a3edc1228343073630943c184170832106c84488b9a52e07845fe48b5a0e241942fe905c8f0701dc18a90f909aa01dc867474b8e962b94812474b82ca056c811447da67e0a64b054445888a165c2c98e9c888b3a3c2ca8e8a848b3edc20c8417062a01dc222824520e243e486a903b09e6059460b4245888a0e6c096807902622a2403b83151f6e105c20c8403083611f439282450ada22d41a8844d089e112c4dd88bf0c7a1d2c83890f902ca40ea3a5c5c911862fb45ff925c88fb111403b83151f6e1064201841b20e243e486a903b09e6059463588b918b511161cd81310a7604b403c8a8900ee0c547db84170832100c20d84450e961e0c226844f089611f445f899f261626ec0a58063145659e46114a2b98be1ebc14790ad214e17dc3df499f917e105c20c8403083628ac62f86d529fe267a515d087053242c23c1c74b088a0e6c0968079151201dc18a8fb7082e1064201841b116a1e0c6a583190e825884ae7970d043a09fc51587bf17fa1a1c327864d1d5528ae515922b052647fa515c299051e47e24cfd6ab267e5c6cb944783882e106479390f72072434cb3c95cf09e65c34b848c6a8e9711141cd812d00f204c45448077062a3edc20b84190e964f2445f87831a96367cac082052d4d1d2e222839b026214ec0968a8900ee0c547db84170832100c20d83d10e9522d639e87252e66573a3c1d0f72072434cb3c84f3182d1d2e1cd8109117e0274243844d089e112c3a5814b26161e0cb538d9e8f0742c4b3c93228e974a5c243844f089a1d2c62f8d4d15f11d2e22f929b232a45a48f28783167911161cd812d00f204c45448077062a3edc20b84190806106c2228725048a15b41a88487261626ec226844f02961724a1b874b252e329c94e919323c6055c8b3474b8736121c227844d0b92112c45a86870f7e)))) (q (q (ReplayFast.packedGroup 6 0x107c20e840507a20c642278ed907ee32f460f8c31188e2d9c5fb87110fbe15840788647216e1d34413891d045a495260fcc1f16f62e8c5db86470e221f7c2ca924f0e99307e0788c1f1c1a30763ef8595183932f63ba8777139a101454f84d087ef0fdc64a4c1f8ac202d460f8cbd0fbe191c68c4f038422084c5fa4bfd89a2122c01480170a6a038c4cf85789347281c4fb8bfd134627c277cc66d0da93bce35994a30c7532f6a108f5d022d0fde65b8cc1197a2fa45b88cc30c8e0fdc76f4ef181ea2eb2770cab70c1e359a76fc7110ac202d43fb94209dbb4f64a104ed9872e105c2404ed38e8208841bf4ed1a5ea09149b44ecf962e557a765c16502ce40b2762d3db2a093b0e21c820f07164dea760c5790ae61d54ada4eb78a06142c7f64eb5a4fe5b8c9054e8f88ce0a349c44e4b83ee4caa722c28b212538f601d93ee9bfb17dcb574dfb85760b0491a4d87ac7241f248cd09f09aa424a23ec47d213e24648444bd397a60a6c6c34d9f89aa59226c4cd9f1b1137e62e385389bef1d0cae0405fa79a017a6f8c21717e137be15692a89bdb0d0cafc8d609ba7555caad84ff298537067e595629b7f1d0c3a084a48c170a9c33a89230c16583a6ddced71db21f8473d4db586d20d940d34dad81763f120b5c0bb0b2605aa6cfcd9f1b2e1f4c6ca4d9f8fb61f5c6e34d899b9636643f08dc89b07587c072460b8afa13343054d67872e0e7c1034d659a9a0ab4b7e4d61855a59fa6a6c79d0f462ada699c1d3059653da615c28b185534561168033185128ee3b88a3a9a131754a244d058b7a594a681c661240533ce069944a99b311340d34caf841e0ba411b422b8e6a08ac1ad8895122611e411a8752845708a411584791f761d4a656c1710b0228449db81a69957015c03f4c91842e095a647c41d0905322e0b993f2990b19fc1de92c4990702a402081750686140c0754c73905e04fa637c58309a131b690d94f698d731ac62a8c590fb2313a635cc6b191e1f7463d4c6b8fb61f9463f4c63873e0c0a62fc23529751aae16087b90d5530fe0308631261130b63108c2b857a4a92134c2bd04d1203e407808a90af215ca624c29808e516440792e6984b03ec0984837808220da611c31d08764b5c5f24c1f8ac202d408b8f5d110d30761ca85610e164b2a60dc1ad282930661d1875c982f113c8954c0d86860104ad2410388ae040a5f8c4572b052f9638b83eb06692f2e1ce8725235e3d1259cc723075215bc3af4af98e4615a43af46e18b0a170a27cc6d70dc213e22a6c54d01e6046a54ac4192a5928ae1d2949300fa2a240ed8379104e18f412f411380ce044a502c72529c9270e0a083c6930f524c54481ed03ea03ea4c1c725073a0d423a8c70d0ac61d42083c10728d525ee06984190e4a4e82183c3072999249638c95f50c06239443b48eb8aaa03c40d9890891731c8ca60485b8e36078ca53823a8f2710549ef421984324a9a381c7151f8a21e43ff88bd125a13e437087928b6f0394074834302f5128625984a087ff028c59c436f864e0cac2c383fe85271ee42db418b8d9e421a063c18b0d9e3c9431e8293018e0a241b7836d06c60ca41b8832710b622e44758f071e06598c14287030992554c12f48eb9e520a4c063828f1e1122e647588b9018e0a24a218f0491d70a4c78448b98c7a1b1437c8f2d1e2222e494380991e2e3be4310804f24822f2cab048b98c7a216c3628f2d057a3c0c79883630de21d741b686ff0f960a4c063828928860dbc16c8327064a097c7728203046a1a5c6848d050fa6341a42dc0c70512216ca218293018e0dbc1b6836306e259ac784485b9e520a4c06382991e111c0e38186f1064a184c10146058c8647c2063c0c705271b440c540c785261bfc378836f06da0d8c0638f0903161b3c3e5875d0c0a3e2c7c280991de6097c7a98487046a214a302c29303161b3c37c8f090c0a031a429c46f262d1816792836f06c60264772825f2ce208d478b8621097234ca21fc7b90baa337a063c43f018e10fc149836f06da0b7c37883630d9e581c37c885b1ecd10fe1b7836d05260b7c378836306e223ac492863d10a625eca3a843f13063e1a21fd47505261814475892511724a1c429897b06de0db416f8f170c7a1bc41b186211a063594117843f0d321d746fb864d1bf910fe31e843f1eb125ee1608f2c90a723ac45c9287124a18141b7836d05260b7c79e88531e6e581c4c3485385263d0c3108d031aca08bc79a88530d32261a45cc8eb124a18f41b7836d05260b7c37883631172270c4bd8f40938722e447589250c7a0dbc1b6829305be1bc41b18371138608d4023858b1f0e25eeb03885b8eba216c4bd49c3917223ac492863d06de0db414982df0de20d8c7798ef10582260e3ae897a9173249414988b91dca08d4023858b1e5923ae14988eb0df1249679288eb8d9e062a42dcf371ed659b479c4605852623ac1b1836f1306097c9438259044e0db416f86f1064e24947f88aaf0c0a216c79b897b92f6270c6b08de50d3218fc6f049c38c8219146b386991bf125ee6f18d651bfa1a643258df690b70dbc1b682df1ed63ce47b18f651eb612c442d49258526089c4c1836306de097c4759287018e3cb44bd84d5124918167b38f851e7e18147bc498385263cb436780c7052623ac367898326120114113858b130f) (q (ReplayFast.packedGroup 6 0x10dc08d8c671bd238ec031822d0df634e46d2825b2412199c75243e98fca0e3c5798af107a20f9c1f483eb07a636946338eaf1c7622743b98ea31bd2335c1488915123e147c55192bb05c60ba469c869b056e076c8b980b3130e2f24afa8e910b3e1ec2148c88d281a221c5e48e910a76151c06a859f0e520a424c2c7e309523aba4bed40d1e363a4475281fd28c123be1f788ef1d5d254605980df022e156c748494f816628ca49ec7731c7523be1ea83ed1c76319c3c9c14108a61e4a46dc425145d1bee20886fa8e9b4cec71d451185c60b941748da529da3982077c0ef01f21d341ad42918a22137474b40c987122bcc5788887281a14ec2b085471d222f2474b94db28561d0c07e84dd01b20324148837f2d0e521a413c43908e50e4e70f81e31d5a19341c988db104d0e4e5908eaf03c619341c983d307ce38ec6d2889d1bd232bc42a891f1e36236e3f28e9e918b08341078bf11bd1230e6578e3b113a37a23dfc0f91aa51d961898d388e9b110c66b46fb84de270a371c2e5134d1b7e39096808a3b0844324823a888f1c8c60c443da2de0252163c0670a9d04761c3899a80f75b3ca094077827606bc8204011889e0c64243839f00ee4b6c008807b182e230cad687750d6e24fc7d7801f002e0b1a03dc319089e4b6c243839f00220e8c1b48077139a107c20e84051db201ec3bb8eb30f961b1408e800f088e025404f411d8632113c76c89cd083a107c96d8077090e0da41cf83a3002201ec2dd87770f961acc364857717863acc2bd8405285a047404c807f0036038c3a58bfb232244d494c929523b6176c3df411d813e025400d80e30e962fec94a84d324ed01ee03d84c91b2501ee2e284d1003e123400b8bfd00fe1bac04f8eb31f5d004600c801100fe3f0203bc9cd083a10142278319090e0da458c807b00ee322466c80290b7e24fa03bc07b0d6e1acc2278319090e2c641d1839f07020da403b92db139a107c20e84051db204743e685bf0b82553c766843d0a390fde81783f720c910f635b86b3063e24fc2d28029002e038c3a589a112fa265449e898513323c0c4c486470a9203cc21e8edc8a3b113c18c8ed9139a107496d848706d201ec08e87cd0b8216fc2d58b1907460f4449f8a8712de26945978b1b016a1472223c015007e111a2a7c71b03c65a0a1fbc1572095047635787c30dbd01ee2278319090e2c641d1839f06ce4b6c4e6841f083a101476c95ad0f9601ec2d585bf0b821bac37d87750052005c779815101c616944cf8575121e0474543896f134a2d5c58d8b07016a1c5cb7d9382823b0f444d1811d0d321d2c4c4899d185e58a208ec6d51df218f430d874b03b61b0c4c44077823a01dc2278319090e2c641cf838125b6273420f841d080a0f4476c854f07ed1b7e56581a28a9f0c642278077090e2c641b386fb0eee1dd4779811d073e0e0496d89cd083a10141e88ed900f6279454f8aa512a229a436f898c87ef1f343e585bf0b820fdc4a8893e87ef16ac2a78c311c0e38142b081b901e60fda2a7c6b30e221b8c3a680b503723f146898e471c7e147c323854f122a5082371c6b30dc61d364c6893e8dc71c4405a8fc510f23ff450a8e3f1a22390436fc6471dbd0476227831900ee121c1d192db139a107420283d11db2382c5da8c45016a04743e685ab0b823924721851d8372152428e411d939a113c18c8077090e0e8c2028aa900f71dd43bb844f0632121c58c84d080ef273420f841d080a0f4418c844f1db201dc03d86231c162aa46608c451c9e2a9c18e8387016a266c438811d1d661f2c6eb86b31c9a084e39c82128c470c64256c3a3149504763bb96ce80f701dc18c844f25b627342028bb500f62ecc359865f0f961bac60c407b939a101418c844f25b601dc5da83a3175e3b645d18b71083a2d9c20f8bb7175212b41e8807b0b5616bc4618bad0dd62be447485a901ce2eac08e8b7a895b14ec2a8875f0e462eaa03dc9cd080a0c6422792db1db22dc403b8bb5083a107c1d18ba907a21cfc03d8af91de212b203dcba9176e2d9c5d78595129e25445d180c70b52039c5d580bb22c6459c2b9942d0a5259dc1bf811d16f619ac922821900f6096a08ec0bb0b2a1c5c1c286491b5a45a443c8665117a2ec424a811c895b0e8c3918af92d0223a45d68bb116f6126c89888c526190fde1ca84ad1c1a381c38587df0b2a236c3a74077889e0c6496d87650f961acc75989cd083e107420283d11db2121c1c0839f0c461cd403b8d0b196e30c47068dcd1c12381c078870b041e110c3238aab0fbe1b8c9ec874c80ef1cd418e83f7188e310c5f48c4117ee308478186470fbe01dc48993c687ef1c4418e8735016a3f1443883f71a2e325467d8213842601da1fbc711016a3f14438831d0e6a0fdc65f8dd5041e01da1fbc711016a3f14438831d0e6a1d141fb82110c8e01dc76f8dd08c471acc3508ba316ce2edc5cd8bb316f6083c3238baf15561f7c36f93c711de188a3b2c9cd080a0c642278ed90eca0e241ca8ba28ecb1dd43bb87650df6273420f841d080a0f4418c844f1db2262c2438367073e3bcc54e8aab16ce310c5f481b31a312aae5558b71176606bc60f4aab8372330a54ec9cd07a2101420e841f0eca32f44c5ca9d129e2aac60e898a9987158460e8cc31c1a03c4256c711095934663b28745139a) (ReplayFast.packedGroup 6 0xc1c0fc41238eae1c8475287251c3e1c8c748871f1d5e1c2409181fb1cc21134a55848707a207f41c2876483fb2cc46d68da5191e319a0fdc7231d22048c07c871f1d5e1c9470f87211d4a0e0c1f58be52092078c0598a891a71048e07c856d1d2e136c38f8eaf0eaa3a7c2c887570a761c8475287251c3e1c24378873d10e221e428f87ff153622f444b892d24ca52bc27a8c67016604b403181ff024608340fd8de902663b4c6f88e611d5234e41c183eb0c86153a0fdc1ff0eae1c9470f871f1d5e07ec0fe83831cc107fe3aa87251c3e1c7c757844d08a6398471d811b2cb507f607c87570eaa1c8475287251c3e1c7c75786f10e7a07ec73083eb0236209c3ca922305d2092c69c41fba956323c1e881f9880e1d346d241f18a761c9470f87211d4a3abc38a83a3179202e41c38fc510f21ffc7fe88bd125a07c466b844d1d3e164427c87970d0e27e46d241f18e4a387c0f7c8eb1d3d05b607880f5179215b474b4133917e112c1d18c190dda1c840998d3905fa121a099cea50896387c11381e30266421c101814385ee121a099c643265e3aa208dc3a904723a7c3f18eae82070e943df40c98dde5662032cead1cc20e3c0648e1f0266246c51380650736040c6d2811b07a24f4c75281431d5e0fc41ec8c671c76034c495834b19e61bac69c81db0c9a32bc6f4845104de0f220a1c39b07a24f4c752838f281e236c4b38c671a72076c1eb864d1185046e0818da50192387c032839b1d5a04cc48a88351cc23a7c08d872b281e10946338f1f069e06ec74880b30b2605b208dc1031b4a3ab40648e1f026624544818e611d3e1f94757870b2192102c2118e3b18ce165497b410380ca3ab40648e1f0266247c5518915120620d44898a9b1cc23a7c3f2838f0206046c757870b2192050c633840d1c7610dc3b4933708e60a3c3c84143837616541aa879505d61a1c69c816d129e3a9208dc10307360c94a078c670376306c23a835519ae10e421b82eb1bd238ec69c8df1081e3d3a081c3ef07da3abca078c6680cb3ab40648e1f0266247c5518e611d3e1f941c781031a72050c0328da505d623bc95d8cd680cb050c0818d391d3e39845e481bd1d5a15840648e1f0266247c551891d1ffa246c51387e5071e07c423085111bd201940788cd7023638ec1ec8eaf0d3607ba08dc89d0df63abc1f88c6680cb37a4144838f0236045c018822b00ca0c8418f83230fe638ec42e826f04ce3d820f8c479216e10e417c8de883df0f441c782e308c214446f4889d1c760c7c15b81db03fa3a9432681ef0456046a0f7c35d01e208ec66b80630126027a0a1c1031a723a7c7308bc9037a3ab40648e1f0266247c55187e5071e11d41aa843705d638ec6d2840b2191040e74f8e61179206f475685610192387c099891f154624747fe83250fca0e3c5798af10732050c0f981ef03f236940f884752d0a10e466b8de9042e1e6408185771efd07c61c783d107de0fb44778eaf18ce335c39580f112a20d3a0a1c0c91c3e0e6474f8e61179206f475685610266247c551891d1ffa1f941c7814307a23f64398857923c1050e23a8355259210e4171811b1bd2018c64841339cc23a7c3f2838f15e62bc4a068e9102662f242b081bd0e9e1d4c385870d0c7a3abc75281431a7228cc1cc81fb0166033c0708967248a0f4412e825900c60b8c08a934506a9050e1c7874f0e1a3a943858eaf0ea618f436e86d70e620c9439a86471d521d045ea85e71bd24e9421c82e9263207f423c80f31b4a225474b8a9b09ba4b1c49e8706826739841c78e9f0fca50347488af315e20e6ca308f1f01b604cc69c8f1b12fa3a946d281f103fe050c29d8c2482873c6c75283d1071e1d3c3a986d70e16191c7578ea9081e2f5471d8ffb1bd104ce730838f0fca503474880db14663a94386874f0a76151c0998e9681933ab47308e9f0fca0e3c0a180c9281a3a42064cead1d3e39843f28143110e151c74b87430a761ec45e483e90e220e3c26e91f5019209c469c8133016603547e28c670a3e06ec363413380fa04ca138cead278e18f4388832d071e2bcc57883930c8e3a94754872d0bce031c5ea87071bd21614413889910ea0cd40ed861509a103267568e611d3e1ec45e487e50286221c2a38e9701fa4f1c1f48711071e09c428f87ff112e24b406481bb0bb2319c06a829115123abc69c92f721920bac71d84111b4909c6171863d15e60cd47e281db045e02cc69c83a5299e24da064c2e31cc21ec45e483e90fca0e3ca0a847519ae10d421c84371bd238ec193809301920d9c1d282d71a7209bc1758da482873ab47308e9f0f622f241f487110fca0e3c48a891f0a3e2a8c19a8fc50166050c63381bb18360d5423a8cd7086a10e421b8de91c7603e41718af31512024c3de8d39033e077c6d2826f05b61ac49724143923e2a8c75687b117920fa43f2838f0286209c95d847311be37a466b84351c7603e444641439d5a0e3c38883e9122a147c7e280b3066a076c48f8aa30f622f2419687e515e62bc41718987036a335c51580f91a720ba41c981df1bd23a946d2845701261a640cf82b1028609c24c3d41508ea335c21a8439086e03e46f48e3b111b0504049819e8f630fa438887e5071e158444681bd122a247448f851f1ffa2a8c19a8fc506aa505423a92c903b602d41718cd70872))) (q (ReplayFast.packedGroup 6 0x3c941ac84eb06950d668379385105e23444168fa70d8a0264884910b1a12406a044c6970c1a434c044832e86af02647d340898c1a3c9c30486111e4a3f2c17e85f50b4216940bb808301120d7480d835906ae43821aec17701065514091819709ba3f8c99680292ba50d6624c8f271e4a3f2c2d281770106168427590d3207200e40278359264a144c3d785c5091a125c0c084fd26ba227c84e910925a20b14a2e43599e4e3c947e585a120de430c27f932d0da242c423286c5221612148848ad115820b04196c7d5274d022617e860d1e4e18243088f251f9616940bb80830b42430c81c906f02c643fc19684ff266a1b4404485d52215022686190b108ca528c870903902c6022480d809909a23e9c560810b22422592044c04f031202249b88afc865b13ac30682fd2072434c30890ed264a04342e9832d2c6a12f4b0e8fa6865b183487690d305fa40e401c85f5092e228c4538821119a20342b2851b21c258749df8fa685fb1a5c3068f270c223c9417e86091f96168428193350da216940ba832d20de430c858846521da442c91484850bba130c56084d086af1a34a5143558b42037c2d2432d8c1a434c34b8f271e4a182430884d3065a43da1a5cfcb0b410ce63068c74865f134c87b432d9f962ba2191c5332d2214d2190c4d3219908ee11d90b88627134c86b430789a6432a17ec60d2e450be6027924085ef4364148c4d321f905a6b198f14828705a40a1816702c640d2138c5af0b623a5a133c585231509769268dfb2265094e39e85708477134c85f422b8e92177474d421381d2360c7a2420d85a210f20ffc07d12bd07f62f288ed11020d6448641fb8eda07e638f87aa83e306aca054169828640940b4906a83df4ca42aa85611b5505b682f828f20c1050e8318ecb217d048e2c3968e8237137c2864113870e1c6c0f1864f0672216c43c835d1ffa044a081c70f2bf903d61d1811b01ea37a4225814281eb046c0778c1901ea2f241d181031a720e44b40865f061e3a947548485090e53342028417089a319c71d8e1f19ae0c7c7f0821310e1046e07788e90746046c7db8da501de306431e80f5179234e41c896810606197c7528de91d52078458881230bca213475788e30e261a1c300411d8e2e077c08e833482470e44210841b18ce387c05a81df066604769fe86e28237046c1e880f517920e8ca788e9f0366335a08dc3d101ea2f241d1811d0a7625147578e9f0aaa3a440918da5061a11fc22684491c76046c1ef8b051c3d048e1fa83f91c3e2c14633411d87a203d45e483a301de306424294f1090618f41718cd7089603c46f4811d1c3e28147a280b303b6092469c8391041e045c4148236823b0e8c1e88483089238ec1ed89cd1b49046e71d8cd718ce0f941ee813b1d5e387c82094df169103d674f80f51c3e25ec633805501f2335c0d780fd1d2e16bc2e4906c81eb046c0818d39070a03d40778e9f07461d7c59c84830a7615b474883d11d2e1c747e28879117a4994a578c670b221084757411b820634e41c280ef1d3e0e8c225844d089237a466b8e3b041e1d7c59c856d02da3a4474b83570e7656aa081c0ef11d103d659c80b301de3a7c74880bb18ce03d44a284210ada3064a55949f1002121474b8cd708961124129873b02da0d5c6f48e3b1a722324107838522d903d605983a31d5e03d41c28d390626294c54440f581ea3a94077968081eb3a440778c19020618f438e80b303c6046c03180f50422048a08dc71d074650a40968e9701f23a7c4008cd707a20d5c19a87ff119103d60f1968307a20fd41ef8da51c7611241868a7c81df1c2439287211c3e3a9418e811b023a0ea407a8e6103de34e41c281e3245a18f432f8ea90e7208441818de903e202cc098812f01de018c425943483e3078c1c2831d0672216c438806301de04d20f7c11b12f103d608e811b0e423a943928e1f0e3e3abc1c183eb01ea41245f280b303c634e40f7812e81eb046c08e922d01ea040e3358d3881eb21c458a810319ae046c08e922d0e3e3abc3928e1f07061c8475286ef03c6197c75487392262084424c8c23293a03d474b41ef80fa0472081c11b023a48b431e87251c3e0e0c1d487211d4a1bc439e80f92a4204d4059806303de040c69c41ef918a216a08ecbc9023a39840fc81f106d21c9470f87231d221c7c757941910f223747fe811b0dde07bc74b85330b563a7c2aa85910fc6177a0f8c11d1cc22f240f881f9837a3a7a0f8c7231d22046c74f8555130a47820f7c54301e62422099c7e31d3d04763928e1f17921c8c74880b902361c7c75783a3244204cc08e887711ca07c40f78cd7089a27e20f7ce1f1d222f2405c811d10f23ff40f741f18c7a1c8475287251c3e1c7c75787091b4a1a1c0f286010bca048e32f8ea882371c9470f87231d221c7c75787570236048c73081f102670f441ef8e3b0892120a091c7251c3e046c5e483870e463a4405c853b0e3e3abc1f58e9f0b221f8c381411b8eaa1c9470f87231d221c7c757856d1d3e3a5c0918cd706ae232455181331cc20e0c21d83eb023606d423a41338e463a443928e1f0246335c38f8eaf0eaa3a7c2c8853b0ada3a5c384816d28f202ec63383571182222428f88c70b5e172439d831d0e423a940998de9088607e459883611b4a083c1838d3883f30e141978d392182) (q (ReplayFast.packedGroup 6 0x353493184670d361a5c01289d9143628b436b95c308e24a2450786a3147100962b08f751eee3534931848f099200948a386d1249200ac00b8297051a421c91982091fe21dcc56d46fb899200ac37d44df89be1b143a985610da249247ba8f7705561324263848d239211bc3cb8485090e0dcc22482590efe462c6b2479785561e4656a8ad10faa2b023a9c56125121b4492482ab0ea64724415846f14820af41609233225e47cc04c825a8ea73acc22c95c5042e1de4b93474d8fc627da37dc2a70501137e35885610da24924155801f239211bc4f48485090e292c181844d150252dc4ee809509bd1ac6247848b10c61ac450386330c3e0aac35987530faa27da358c61f0ac21b449248f751eee0aac6a6879124c6119c3a745618da2123c245863d0ac21ac437d869b0d2e1e5c3a6864d0c962b9c43189ec8f2f123c015801709162d2c59f8a310c66218c35a8a03040a29740f082e523f91e5635986328f23123c24587410c6e35343b2c367261d1d4e247848b16a6218c505474f891e122c564886313d11d3634b80c70556123c2458b3b0e8218cc31b86b31a9a0d9c1b98b4709021f6c56247038c9e194459f46fb891618f424785610d621c0c37d8b4b0ca22b9a381c6b10ac218f4155870316962d3c3ef8b2a8e07123c24587030c651c3e247848b1676218c4fd4703891e122c43186b31406281c3e98a0a8d6318f4247848b0d621bee36286328d6318f445f873d018e1584015801715061bec34d86970c3a1c7c6a68205145a27fc60c81df0d622b2237dc56105562d3c37d8b530faa2caa37dc561169e132437d8ac90dbe004434f46fb85561f8c59546e38e7e1b863b68ab68dbb2b3431f8ac48daf570c23894b68d8f2d0c3208aee89f313246a682a70d3d035e27c80d715c513e632084f88d630f9c902461581724532300c601140e280c3ef89f68c03191c3248aea8ac31b142b045e7a172429c14b907c88ff11fc50e45df891e12342f38aad15a20f9c3ed8a8b0bbe2d7a2f3c48f091a0fd41f787d314da2a4c56a85df8e5e3f8a2b0c48b2196188486b4511891e00ac00b94330e42186227cc63f15d513d60158017117e0ebc10044dfa51248cc162912e89870d8c378875c88f311e45a7447f94621914516447996961f845644475893649ca239cab515d61f8457744618992131c1d19673090510ee53d87dd151d0fb60338972855743641eb910f0d9e0f5c88782ab0da242da155c2ab1f5a00d488583d7221e0fb4af086c522210f5e26a90d885ef0a6c86442ab8916439c04e82f721460264810804f21b20aac85b934f0576204c45683d722220b6c9208a0f22160a3c367910e87af0f5c86c42f79e663cc417b90f30132408483a82ab0992131c247802b091a0a0414282b907560274969843b10220ef41dd882f20b649ac87e8443a98657a221dd0b720ea4364864846108760a6c258844288c342dc15590c9090a599a17bc2f70132408217bc09d21b20bdc257829120b63ccc79890750992131c0128185278640fca5f843a85ef436425782f71e663cc4247848d013a10eca6195e6887742dc83a90c9090a119455a43f989a64362155d0d905220aac87983f908761044247848d1e663cc4a61848b21ce436426484c70b42287c3bf87b508c212c4259910b1f5a0c4404c86c9216e4084888804f29ad118626484c707f2123c2468f331e62530c21d8411055643cc2d08a1f0efe13ac86c8175207e00e40b9905b083a122c873907508c23eb404c902115be2ad40de8ed088c300e4085882d26d2441440d87c31152444426a94e30887443c367910a85570fe421d817320b605d481f80a302aa122c873907521b24f0c9b284d5030a2084887902110120aac1568099216e42349718fac88770fe4247848d1e663cc4a618439898e1692205c6b5241d0fe61fc8311216d0fe61f690c905120b8c24290d920ea119455a84b309623eb488580990d92408488882c129910fb624590e687d71cac10343e9a73e2ae21eac3d514360f6c53643d587aa0f4c50943e587ca285c1fa8aac87cb0f6c1ef8a3487bb08d461443d789aa1b1488743b989aa443a1c9cafb160e0d86246848b0ac2151c4ae949d15ed0d76393861286b302042c296e886af448c21e405380ae014c29a434b86d2294a19cd3b30ac90cbeb2e83d307d6311a17ecd9d1b36151c6d040898dde590a02fc60d21a60cbc04486090c1a523c79386111e4a3f2c19c90ff0bea0bf402f9039069641541ab95e921d90d5e05190d30b4a05548379385269a4d921a5d62b01110ce630680890696415419c962b21ed0d2e306906f0c1a3c9c79285f50c22182417e808900be462c2c18ab721a60d2c0c081852036020498184d321ee4e3426e93f8869718347938f250bea184430482fd0112017c8c5903921a6134c87b948f271a13fc9e190ec80bf434c197835d0f3a19cc81c8f271e4a3f2c3bf805f21fe0d2cb15905480bf1ed43e19109190a427486990390f3a0d6483786fd00721b449c6962b2162144c82a82bd06c2125c354805f120e438440c92f509660d5c80d4361a6da22921aecc85213a1e7437e90391e4e434c792877d07721de41df905509a643dc837834b21fe4e3428985a5080e297c36286d110f64cb437091092162442c29482bd08de067c0498a4086b313ac9c6434b9e4e) (ReplayFast.packedGroup 6 0x19ac4748a5712f21c8c5a781f30ada2bbc3638475163d07ce5a185e516162a2c4b986c7124904560ed88bf08464d240f98a0527a214ec50380b312e60e2c59981bd0cbe2bbc1f68b4f022a20a428e42058056005c20684f504121b6410244f58cca13d2206c669146a1bec012848f081a1a243a9c7210c351036264802b1e8a103414285de8d1319a45a18a35004a2a2c0f28689242119a637d80250f661c7c21384290ea619a45938427085200ac00b871f0cd2082486a86890ff627640ef92f88cd3123c309861b0cd254da3a9c4c90e3e00943d4877300561ecc21482850eda0aac00b87dd147243543fd94332c8d1bee18680250556264437d8753134a26643f187dd135226b43b2c71f0eda1ea23a9c30d13221d4c15546fb861a264415586fb134a1d4e3f289988df70c344c88439004a0aac247848d0e7a26643ee89ad0daf031ca6181fa8c67131c391899e87d700ac00b872707d5177eb2390d489f30924a9b447f944a27dc5288a7b023a2cca186c6fb0556131c00b80290632121423f830307420e5c18694cd080a107c0a880e307ee26a44d287d3002226b2186c47f06060e5c1d0836b004a0c3437d8319090a031c15586d7146213e42478017091a00a43a9447f804a0c3437d8319090a031c2478017091a007c01485df012a113424392db06d60e5c31986d7146211fc51a87538842530c4c080e30f0511fe23f82aa8c670dac06384c9098e00ac00b8405083e0044143877f1dc20ac22efc025061a1bec18c84850556177c264802b05021b5c31946fb87460c0c186865f0992131c015848d003e122c18c834b1496121ca5b844d08920254143825d0b8e37e452289b514ca29645288a4d0b62126c93846d7a1aa132401580172d560b84962840310a20802319ca0f0d9209722efc41f0ac3004420544f9946a11fe3ef8a24877b123c2458794861b0c347db4295852a4352186c0250992123c015848b061a1074210840708320a1418c83bd10c60e7c5ff43bd804a0ef4a9b90d5082e11fc4ec868713f511fe0ef91fd23ee0a3c50e8a292a06284a20bca0715de2d0ca818a8a861b0c6418643bd891e00ac00b81370c260d14100430d861a105c86980250556435436a832d05c20ef45124417917e0e8c11c84330892121a1deca1d091e122c518847f0fb2194443186b314150cb615584c900560a0414283030d6e10241d1840a861b0aac20f832d0052131c2028151083e0c3420b82ab002e0fdc07180eb16724b6c227840a865b26644d480110faa26b20c5c2e121a9009636286cf0da20ef440d82ab0ac24a24012912f0582122c939804f1eea3ddc0c584851a9a29841968a50804b0094113848b0d9e123c319801f00560ef4112881b055615849448f751eee062c3688095090a0d2c2268d4d0df60dfc91983a3057a298452e87df14a10ef60c586d108960ef416c8367090d0ef60c586d1077a177c24243bd877a062c368848504de062c2b086cf10360094113801708062a14b6a80991fdd0ef60c5844b0ac21b3c7ba8f770da20aac16d82df0eca35342ef84f9077a1b7c759840a8bbf132401582a70509102e20585df166e1f4c59945df8fb21f7c5af440b96ae2d6c3ea8b2e85bb1d4c568418b8d9e062c16e82ad0dae00942b09087081629b40f186991589102e36b85611eea062c7bb8d4d15a20aac45f879885bb062c36b8025044e158415580c70d9e3ddc6a696fd15a214443cc418b83161b4436b8a1b004a089c16e85e70056005ca8942dd8dae009440d818b1436089c2b082ab099200ac00b9263052e0a348439233286608141428acd0d2e0eac2ef418b8dae1a6c56882ab0f32062c36788be83c3123c245840a83171b5c5368025044e00ac00b82dd0dae00942b08699158a078c0c541dfac8a077c0f08a7e90371b4440d46d78da21b5c40dc5610d9e49221f6c3ed15dd200640687f396be1f7459946d78d9e1b5a3dec45512d51b5e15587f30dae1d363a684788daf1b5c155856108ce498c01282eb05d21fcc45f88010fc61ef41d48a510eba1bac75947bd804a089c2b08017003e01fc56f896500ce3fba36bc5610556119c931802505d61fcc36b87bd117e2004406c7e30fae2cda400ca3515161a6415691f116851fce2b086d105561b3c7bb8f752492353423392628daf1f6c36b8a388a1b1ca428647c395aa1f645604751872a1d423dfc49b15791ef65ad87d716ad1ec650187e513ed1b5e3f087db0d362d7a358c45b139517fe3cc8ad084bb09742ff8dfb058a489a2ffd125057a449a26fca310fca2892239c473247e11bc8dd447388ce11a48d9447190c20252012c6cf0ac21b449248f751eee0aac26f84711a9a1a6c34b9263004a119c50d447189be11ccb7e8471075e1442238c2ab08e21ec45038ad1074e11e65ab87e5166511ce26f847107021ac42b0868305561a6436b83a707320e9423c87bd16ae2d0c54589730e2217942ff88e3122a1d4423947bd88e2137c36b83a705561ec63a68799959a1d4e3ef8ac08e9b1f843f18b2e8daf0aac4f4874d140d137e23882ab07460e7c50184df140e1f4c505801108e20e7c1d18a030556137c50387d314160e5c4f085610da2492401580172dfa276410083f5210e54c4931828b1d661bec91944df8d361a5c01289d888e31ac42b086d124923dd47bb82ab09be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ea43b683450f850c2e08a830d004a123415a8a6d07121c4418587b307a20fac48a851f1b5a20e455c43eb8712508429d850f1572040c2a0895529b22af2185c2ab061a045406387c30eda1cfc0aa84c7156e1ca42d142b58556123c24682b50e52144c28a83450e7e1db40638a1e856b0ad417dc78302290ad608a81552e15092608a830d0556084c56642378e561dcc20787aa84270554263801700520d14597873f0eda031c55b87290e56168c0758b07150e164c102c0bb22b90456155848f091a0454109820505f608dc3a683450e7e1db406394c3156e0fac1248472846f009415582fb056a123c3098727046d0ad615a82050056005c104820704261bec15584f708520c2c23944f785f6084c23cc74d05550ad617d82b483e7123c0f942fb8056081423c801728660bec10982ab062211ca23cc115098e1fec28e42fb85f61bec1028025091e00ac00b959f0e42137c30942fb88f20bea102c1150df6081427b8f4502ea260a27bc205056b084c37d802505561d3415584270e563ba41a242378e9a084a102c025056a08dc27c820509ee2d5a102c23709f20aac102821289f30aac10982370df604541a2873f0b3e0ad4012848f091a031ca6184f90fca2a1c2ac81e303ca1ec49588a308ab3481423491a089f3031c15583450e7e1db455b8709282e29ec57d8b2f14a213e44fb81e30c9a0ba45a0853b0ab615044b294d9162513e601290d50556123c2458a57165618fc27c86cd0d925b44233924889f3505c52880250992131c015801f0052272c7e186b108aa54ac0a98a9f050e5b7c369825c868b0d1459b87db165d0d163f287dd16b508de1098025055608dc38f834508f207ec47489f70fba282a23cc73d022a123c2468475818e530a1a2c2370e3e1bec08a82b50bea084c01282ab068a1bfc7aa87ab0852077a1a2c71f0e7a123c24694c3156e07ec3b9843b03c648141e98a9f0fba2ac211bc2b50bea084c155834515160e0c38d8aef05f6281c20b81e30c9e197c5a782110bca180c47387ff10aa0cd4233823685f70bec08a4345868a0ad217dc4c70a390ad61098115004a0aac15a848f05f65744206cb270fca2cfa17dc48f091a1cf42068b270fba1b5c5a342b584260aac15a8b430fc62c9a15ac115004a131c24782fb0c3508163f082048427045401284c7091e084c15a861b0e4e0bee39685a0856b084c08a858f0df60c3401282ab091e12342458ac5018e0d14568859f15822ae438c82b513d2295c3fd8ac9159a1b743ec855315aa1cfca61847914da508437281e52562286a15ac30d158a0d14568802521aa031c10981150df6123c24682b5085213e4a6181df1ead0ad618686fb022a0d14568859f15721c6456082130b1e11e453681e3056a2b342a9864d08e90ad6109830d068a2b44560847914da078c9028025099200ac38f87ab0ee62a4c1ea82b5050e0bec15b4479861a0094155872b1e8a1eac566876d0fb22b521a2c02509ed084e37d802b0426005c1a2959f07a20c345628115004a131c86a84f914da082438d842908f22b3428ec8e90e46168227cc42708462b443438a1a868b0c341098ac5004a0d1456884f78d0a435223ccac503b6123c0158017091629b4103897514ae21dc56488e50c7e17943014345842604542c786fb061a167c5608ab9061a2b140ed802b002e0d1423c8acd0c3a581223cc719061a009415587d90aa62b543b683bd0f562b24395863f14da11d63729420868b0c34562871903b60094155863d068a2b343ec855315aa1b943b694210f561cac53643458c7a2b1438c81db0056005c3fd865f040e2b2455a8a050bca15440598603117613da109c115061a0094155848f04260d1439387ab1582184c3b68ad50fb219945664345861a2b4401282ab068a19943cc4345898e123c23a4213822a1bec18680250556131c247821308520d1423ad3150b410d1623c8ad084271bec08a8173061a0094155848f143611d45688213068a184c23cc4df0f31084e56882ab099200ac00b842d04020ebc56687d315aa1de422a82131c960f3a23ac4c9091e523c213841509f24b140c541158df60c34012802b002e045423a8ad10f66109c214851d08f2080228ec4c9061a11d456880250f6610540158429050a177c50d44f58f320aaa23ac2ab004a11d226fc02b002e1994335959e822b0aac012811508eb43543c490ce871f122c93a878924dd0bfe0338fea822b1bec012802b002e045417f87b3084e10a41c7847508f3298c1044475899200943d984290056105414282ab0bbe137a1c7c4c905fe1bec01287b3085200ac20a8285084e0f4408a82ab002e080475d85df1462284c4ec8a29071e1f6c38881df0c9a28e419a941710ee283c5138cae85ff04541024213899200ac22c86b71d660bfc3bc828526a9081623c82aa822b1bec3348205022a084c2118f4484270454545851d11d200942068b43002e00a43918b0b08ea25cc27a8213017245842fc915f0eaa456c2ac8aee88eb1c8c585848f091618543aa856d10c62bbc58f8b4f0c8211d230ac3a7091a122c236949d0cc62c7c5778b4f0a7e126c936451d951600942068b43140e078c90582ab1666176c8d044f592e6005c0148b0b04261852206c48f0ea50456012848f022a07ce39086650c2504560ed802b002e0454103848f0916) (ReplayFast.packedGroup 6 0xf445258385023a0c3c4a342c782be0e8c01286eb0e4609242278a4b0d9a1f2a15ac387022e0e8c181815f018e1cf408a8c1911d22adc31e865f08c20f4416382b5168e2954525811d061e28a2163ca9714150ad61c380670a9e083c1088a58822f04540788025091e123456a811714da0ad40af823705fe2b145648955070e0c3424a864115721c8c7f188e9152627a41ef8211058d0c360788ab48617063c82042b581e213d208bc0f109ea03c4185802502be045c15a8ac4861703c455a80f11322131c00b801f05fe1b644aa89e900fe019c56085a50b2a06e47e642ff82be2b140128b39056b0ad455c411380ce044a17dc48d0e4614520fbc6670d3207dc09b42dd88920e5c2018480847b28c4543802b002e280c10082e512a508161cb84490806120a08ac2ab022a1ed4205411582be08145a1811507461ed401284c7002e007c2458aef092a08f4585865f0cd62ce457c8b33169e281c03f83ed163e170c2d6849b1fe508160af82ab0faa2c9c15587d5022a0e8c3da8737098e005c00f848b040a2b7c57d8b390e462be44b28c1911d22c4c2e1865f13ee01fc0798b2b00ce0e4424d821122623bac7f988f10f762212102c2ab0faa081401241158f6a045415542b5892a2ad2078c2ab08be03c43da811481e30aac078874c83e719641de40f182be03c459980f116be08dc5a78b43004a123c24682b50cd6281c577849516162ce439189731fc606f40f98aac856b03c4577823d917e2d0c012802b002e1254585872311d2081c20b42378cbe0ef20f9c2110e7210dc18f8b3912e60e3403381f315164d242b48b1f01e627ac2a641f38c8608441e9854e822f1c8c11e88be81e30aac247848b0fc6045c23c80f11332200435f8eb302be2cac3758779164e23a454f89f703e60f641c582110c862b7c11b8b3912ca019c2a78a7b047b0e7406f834f09be0d42078c479047a03c2124caf3168e1254587423d85561f8c012848b1002294404b8b1304920aac40089f703e60e2c10782e90c7a197c3328b2b164e2b7c11b849b167218944b288f110aa08f2078c47905561f8c4008a5113920ad44fb80f103e70b74593815f82be07ca078c2e905562004247848d0c7a197c5958adf0e7208dc59c872312ca3f8c0788067153e0c7c76142dd8bea27dc0158017117e0ef41038a7b0c0a2caa15ac2ab0fc60094124c3af0cd62abc593872315f6081624a8ade83e70ebc332851082bf1a640f9413b94521254510411785561f8c09d815f0e9a045c59c823715bd045e05981550556123c00b848d0052038c99c80e5269214ec2b4880112ca2d545898fe30cbe0e340db89f70e7603cc54f8b2b0422045c18f843713d5057e0aa80170052057c23c88bf05b9057e0aa82ab002e00a407588bf0e9904ee23c813b040a18f40af8155087218cc1f882ab0cbe19ac33290350f121e1c2cb8a75160627c457f8383133617940f195c910ed08de0128afb0cca084e24a8b26840b04ec261815f02aa10e431983f105561f8c22f96fb22b245a4217873d004a0aac247848d10023f8c3908b270bee17ec8b58d6522a1057e0aa84390e7a1324192815e82770554264813b064a11e439e843902bf1c945028ab715961d2a09dc15505561f8c3a6863314f602ec57d402585560c3409d8025022b20043c84025840a084c39e811502aa131c247848d00521c7c01280c7156e530c3b98151205e42e40ae904a804b084c38f8205022a055401284c90f661ea4565815e840b0814109811502aa005c01482fa840b04540aa830d004a0aac26484c7005600a4102823702a209243d98425050a057c20783430bbe286c3ee8a24849308141098725064a1cf408a8155098e123c24694c308f6168a102c13b0556081440682ab02761fcc102c13b061a1e5a09dc213022a055418680250556131c247848d0052122c15a824915a2081439288bf1fc605445498ac10b4a16541c791850276197c4de8ab51592025c3df4205842604540aa80170052081417dc0eb05bb2ce40714205861a0ad41248a6d15a2084c08a8155004a0aac247848d087245042178fe30e462ae42cb8204856b084c38f84f68493084c08a8155098e005c0148249056a2ce42d380eb05f50ad608a81550492005c01480e308720bea124c213022a055401282ab098e123c00b848d003e00a42458725117e4d247f181510b4a1b6432f82b500fe057c0729397049225cc58f8aef140e0bfc5a742b5822a055426385a504260094155848b167215b41248b1f16162bbc5998b4f0936164c93742498fc60e3c5898adf09362caa109c2ab04921d341248115056a084c15542b584920b741f582b485bb11e4124c30d05562b3416e830d159a147412480c70dc61c9c3958ac50616193431f874e87d7147408a81550556005c01484f907d60c2c07587490e52141c7b886e28a3b0aac1868345868a44e2124c30d0a3a0aac12485fe8a3b0aac3a682498c7a0aac124830b064a1cac3718345064a1cac371830d0f860aaa27cc30d05560c9439586e30f860c9439586e30689103e192872b0dc61324015842506860a142ef8a38861704540aa830d0556005c014848b061603ac071872928560fac283840f068a13de39f876d018e2ada207cabd1582151c3ec8f711ee61b8456a43eb822a055400b802901d61ca418680250556)) (q (ReplayFast.packedGroup 6 0xb740a8815d0ff6057c12482dd0f66131c0158a0517960c6c7ef42498056005c1038cb903be0f5483d415182a209221f3c4d320d50926369823882a3026c16e81fb02ba005c014836906ca0e741d487b30492167c071815119120c4445c83d518c1092616e81fb0f665c2c0af824885bb02e4015801709161cf40ae83610d9e031c34d86970ff60d3c45f8d4d2866077c1ea92070962421a0aec3270ee60f9a0a8c4c7091a00a424581511912171c29c82dd21820fa4820815d22890fa60b1815922750f9e39e871f156d0f9620f89cc87ab0f5454983e714d10e1e00b84291971084e109838707d10c6e05c831b02be0f9218dc4290b3e0c6a1f2c0b90e3e031c3718249822a0aac1b0824904261f741f483bd88423eda1cac017091a00a42b7884e870f1f7412443459fa612cc90b4117a07640a4147902a81af2c5ca9040b981ae02e408a8727091e1a5c309866709ea031c15586d3068a07cc1c3836b06ee120420f811683e71ecc8008117883654da06bc0b9098e1234014848b022e035c04e809903e60aac08a87290956145409383450aee12141a5840908425c146fc425789aa441a0f9c0b9018e035c04e82ab070e0d141b58377090d035e0f980b90056005c06382ab022a0d1418c80d7070e1d041b5837706f619b42408257083e106c104438781720aac1a28115091e12341c240d781720aac1a2811503e60d8406b848b070e3dec2598eee83e70d8406b8117017207cc25983951f4d07ce1b080d7022e02e41ca848b03e50e56246801f0da60aac08a83450e52137c28a84210906027c1818470870f123c24680c706320e16a61848481af123c245863d0e06035c205870f10c6192c50142dd85ba2cdc1fe89d485bb0b744e485ad13890b762d885b3162507ce269928c822f0d84249836109222bfa05cc361018e1034227831925b6045c05c81f30a922d3c4b98b570c8a158c16e8a8b072e292a16ec319089e4b6c08b80c70a9225cc00884c9091e00ac24687112842245428f82dd0ef23f8c759872d05022c2c9bf83d1070d0b760088117146a0f9441589f3140d02e620681170632113c96d801106c2132405c869f146a25cc5ab8b43072a0e1424a870d122a2c2c28f82dd15162c241e8848485bb004408b8a350632113c26484c700560e5c16e8b050e621204142847d0686267a05cc40d0632113c96d8011018e0d84264802b282e1b8c23d82810e121cac2a18479077a15342a784950aae14f428e8a2928420e5405c83db0fed153e53a8aff144225740f283db2cc9153654c849515411036063840d0a9203c2206c40d06c2031c5628495157211ec078440d818e0d8420682aa877b18f432883bc881b1d34371847b0e4e103424a8afb0fca2c1a2a4c7270dc50ef61de840a88ff031c23f4361818e0d842a4854d08ff11fc078454d86c22ad456f8aeb0fca0aaa2a4cab515be2bcc3ee82aa86c3152418c854d089e4b6c4ac802b002e00a406380110dc6287439487270e3e1cac56c80e906c22b8c104857914e202e40f2914e8a9b0c642a48adf091e123457980c705561f64575873d0ff61b7c38f87070ee6153420d84848a9b13240158017040e121420f8d4d143a0a1423e4549822e2bba2a1cb0715d6125459f453d92b212544b4451d8e4e1cac53f4511884a0c6a1f3c3e7142d13e63a195be89ef2b143ee8b4689eb123c34b861a89bf1b3c3d944c3957a16b456a44ab891a1432241c017005245da23fc71f0dc511ee39486e288f31dcc224840907911186862941b21650e4e1b4837904bd0d861c983610ab6155459743618a7625941b0896e882f11844b0841712b9118623084170a922bea230cb130aaa2bda21cc535020a171a21bc4d523b9105e2a1853d12c9103e16d84511fe1102e06b870f15ce192c5a54403842e5aca078c0f1022e2b4208ac117022a2d7a1fec5af16450fc685c878f219d0bfe2be82fe87df132c9ff42c786e20b1a1c9c53b07250d862a98360861300d418443ed8e3a36b21f5c48d18dd0e1e1c38a7287c70a6c84843158e7e0c521efc4b922390e461c38fe0871f0fbc1f1438b8af655ea11ec10d04790e16325875087071f541fe4103872a040a1a7c71f18310cb62718d04861f113c4e541178f02045a186c36729110bfe37e964a858f0da425542b5897a540211ec0392b7108160ab8b3c83d70a5c0f5411d967224e208bc11706320ad415582050816045c264802b090a047419693bb0509047615a811705560814205882b14960e5c24283d107020d9c22796eb047a1acc1638a03146229745438b4b0c02047211ec2ab040a102c08b844f14960d9cb75848507a20e5c1c082b51056123c24593bb0c7608f4163c7df13ee11fc3238b2a856b045c15582050ac109960a8874a847b2aa45188a5d04ca08f20efc1df13f627840f289d8846f0e1408e421384262bea102c117022a081431180f4840b045c1d18237152e057c063873d022e045401284c9098e09245478723040a23e211bc11707460c0c0af8115004a0ad42758495049229542278a4b105608dc241830f13f62cec1e88a29070a192408e42b5822e0e8c181815f022a009415a8b3904922bfc524844f149620ac11b8483061e27c458183d114420e14321811c856b045c1d18303018e1cf408a82c7183223a455b82b50c7a11844bb894b1286) (q (ReplayFast.packedGroup 6 0x7be0f7881a90eb47cc431c40f1411053e980814e8e6f1cdc98e80830719217e3e787c906ca1bac3ae485daa96577a326d6590c9905762bd815c906b0a2c61644e7864e139a411c01310691d46914882287eb1cfc3a8420d9ebe083211bc3f5046d131e33d84c68c37182430d473b8a0e579227cc4f91d811b9e39d86e690b71a0c5e945b7808216da3cdc0c70f351ce6aea92be83fb1ce40fe420dab460832262d6690989215e8d391ca90ab1bbc29a4851ab520c523e1c0650f862132427c7d91cb9213674d8e570fb60192425c4671b2a1f646cc456fab0a15bc6904839abb64e8a41bc6ed0eb9139e3be84e70e0d20d62728826905708d485448299d3e3a743e98e9a904f041c29c43558b420d549a342eb904e0bac4eb82e713b50bae17582e91419209e50c89e705ca28fa411c8bf260e080a40dcb912c26369a406c80d225a471c0c29186901b0c2c88c81872229200666f8cdd0fa6336a3ffc0570ee230fca8847fb8a5e3f3a133c58304cd1b8e1cf86e28fef44a43ea87df1ab51fce45f8aaf04051f3622995708f871f649d447bf802655da3ddc46d0e651ec62b6922c87a736046b983d31b211e86b3b802c8f332da45968c5487b3316462b87d318a90cbe1978c3118720f6461947979be625fc6fa4795a2523a846a2479188b607ca3bfd0b70efe43223c3cc07132e32323bfc28d21451de66dd96891daa1f5c73b47718e86551a3a7c0a70e9d1d4e0e782a504111d4639491fa8e9f4c040a6438f8e9e35dc1c78e1907b638da3a7c45f2db235da3a6c28b1c791cde3be83c88e3734846a387d71a911c4641e883b105e4b4444d470f830a4aba386d6db0e0700f434446ff85761bee0c494ca8dcb432c26990dc823304647d346e3855a0cea370c58109191b762ea95548db31bf46d980af292d0c2e0c4830a8b6b53442da46d788de176c0e246c7896a3a9a2d7c5af269d1afe1568484823304641178f948d13020c053802c8d0f134c85c46858b0656ba33cd36920ad19be118920089e75adc87490cd09e640ca334c4d321f1169e2908fc685530aa4af9420f841e18ea0e8c1d10b4d199e0c081851422415a328c50b27391936641953d2662562a323c57d23151916156960e8c87191c3f5463f857247cc8494241854a47cc7f8824126a118ce15c82c523e642622cac6730b29186e33895a88c2b138c298460b8cea0a9c7fb46058b0211c2301c45b1c0518062bf838c81ff03fc0d345ff81460d6a2fbc44d2a5d178605380e88bbf4ad4a1e45af902e0aeca754145828a00b22d3c6770be5165e33b8dd2801b00dc006435b809e0d6a2cac5850719164e8a092808adf0b946ed4569855a52022b0c5850cf20e322acc059090515560b3846522f5153e1be8377033e172a2a6c6ef0a0a0f822a4c10b2065151633a82a72c1d150e41793848a7b121428e8e568a4f19c4240451d899242dc23490a48a2f0af4a62885f236114563d095968a23132c98f44fd8b8e54bc2e144f7a5d20b044e844f580264f9a268c0332721132623296c0898f0b441404361809e0d821acc4170b19005e00b8358898b005c30544c3802e4c0a256c0171d8912ae00b8dc080f7005c03d44a3802e28ea10cc017043103fe00b80fe820f005c0834493802e491207dc01701f5124600b950a891f005ca99448d802e149a245c0170945121e00b866e8907005c41b4481802e4cb223fc017281111ee00b948488f3005c27e4471802e2aca21dc01727c5107600b89b8882f005c3b8440d802e5012205c017271d0ff600b93da87d3005c97243d5802e248a1e6c017127d0e5600b8516871b005c2684387802e4b0a016c01700590e161da82cd05050d86162923684d30a34134435b951a4bf21a2c77d07990c6e227940685f74e6421e42dd806a4192155c7df1a6d0a8615e822d0516215a129c675050d09262128966844733146658495198d030eb3081b5036206b45b640c18182030c73b85451cd9030e2ae854b1cd5030672e8e570a8e3952001c0c300060302109c0172a0d08469fd87a72ad5083e00b821d044600b20f9c01722565b3c3e641e1834610f20efd0b302bf1354853415d802e0214268889313ea4f020a8c2a3054204ee0318119adaa5c7a08ac5bf22550096040808505b5005e00b802481e71a8c94440f18a3603ca015c74304a5005e00b802b01e1044e46c85e081e7013c94140b9883a05fa015c02b063212b405c402b802e0452014c3691ed9005e00b80b8803f13548774017891e123439e8017018e0c641c2801702be1fec18c834f128a0d840ae871f05ba132401584df200207cc210841b050a0e5423e813a802f11fc0ef853b055600a40ae873d05ba1324247802b002e123400f80c70ff6057ca61836102a22ce42b482fb00fe02cc0798b3715aa2d1c4bb8a0b037a044c21d8511117e0d0c1428a390da611f2079c4c70b861cdc1098a9f15822c4c4b289f7063e1104033838d01e60464411835b041e084452881e11655084e24584f70fba27a44aa8abd0986193c0338fff1fe6197c24d8ac883bf0aac014871f0e7a123c246875f06c6530c255815f02a3084c1b040298e3e09243ad8665091a122c124871f0ebe0da429a83a72692131416e87b302a200ac00b801f040e00a42cf8387082e0d8403f81df068900a600b848d0052038c289970a8493) (ReplayFast.packedGroup 6 0x438c4c5897f2201091614c8543048a437a2a1c29905824b3423783d6880741fc4c4897f21090916160818925de532c40a846f11a6545487340378d4200dc80a900d2012406ca37901d048a5874943901126d6187c25d803b11ee13c48018c2b007a25d48054245a03608bc80a9013096a20d480590110bf6223423c9018806f1a8401b90ed21564204117893f212e021412290ef0cea100c86d961d250e11e4a51936b21d616044ba92ef209e00f440885432065100e16092e9102e21b4179846f21e509161178299113600042c540378d4226942018037007a09142b2908721c25874943805726d61c0c4ba9055122e42722b2c6a1134a100c01b8245007a1594b0e928700ae4dac30f870312ea26d449f93ad2089159635089a5080600dc12282c1128a0f5423c858121be413440d90e6848b00f40638f0b034a42a4b0e928726d6122c2bd840d0ca21e6c9c64037806e421c81c90d3216243841609287048a187c82a858107aa30ac84e40378d4200dc1608565045e24fc32b961d250e146430f89a9097617ec32994ad11e526a6849847907aa43442c088a38ba6267232bd031219625a432b4565a0fa41fc81384bb250e0434122904301061604a5193b52b12586c5ce4037a05641e485390a9021a00dc27884bb0bf6587424b8519114623345ac8564880726943509451250e015c9b5861f1352320438181370d42077c16089b5045e26e425d8e9509aa34c46f08667080633524dcd3ad209526d69d69042935332040ef8d87135212ec01d88f709aa26b6278903a935358fc86a889b845e0b0414c889a934b268425789a9134e421c85892e912fe204487f88590af626924d4c2572d961fd24d1c8591345269e75396cb2dc242bc23c908e934b0f544d1d4c52139268685396cb21a5267e4199054933b40bc86888332095266e46290fe848b061411e8245011901ce929811100e5264625e8d1485bb264416e4999a26e128c5924997a26e2c9439493251149265625991c49323593c3679070931b0b04162908e9317435425790e2931341f4257907e930f434425790de914b22942e24985a19a1b3c00f498389aa40ba4c0c7771d3d25feaf792e892fb0b0402792e912f74e9c40987b5115a52542e1497989aa415a4bbd46d220125ce2d28fc31d3d25be23990d885bb0b7483544a7a1ee43a42608fa285bb41bc83482dd0976419216ed06f200e129c7c9896f20c208d416e8c2892df1b444af491b9126246a253d00720d241bc350809d20c20b04470906700ae4a1c253936b20ca25cc01e84d520e225d416d907528fe25ba4bac08508f2122a4b9d0650c3e401c83082c10d424094278803911ee417426a90711192377445c907512df1d246f2496b92d612ec25f8fa092d743342608f9c92d358d48654967897e43324b2c3ad1f21206e2e8881a91bb23748084961803e4332037cf9d20fa40bc86c90d52c7e011c087806e9137162c17780091136219a4afc95920c9229635885c280df1d2403747f589aa42ca32bc4f11e8e41fc2fd822f092e22943fa86570e92439a47bc5fb045e23dc24b495da19a5b2c808449da83e127480c495989aa41c2037c2310bf201bcb668656912b552c78c456f8ade22524aac46f0b5d1df6482877c92a7068465a495186060d9ca91494fac62435a326c0830c99226e423889a929715ec4fa8dd2928f42ec0b1903091bf516ca2b42a982ea0aa214ec29d11bd251683f90a921c2425449fc22f127d24f60ce82cd157d2076018881d00e1225649e8d628ec747bc44a46258ec618924a1c587071924fe0e5828b25bd24f69ca8d90927724ec088810f229124ee8b2810b23bd24e6a9c85a0910b02144424937a17e0a5c84149178516245a2a2c2a70a8a131469992dc925b3fc48f983d508a24c123a9c6592ce111de1528ff123e64e6c3a98d3308a211da495c4d51f51120e02091f30ea60cfc24146dd82c61b72492c15502b628048264341839e321415183412875245e0c289169247061488b491faafe0fda48ec7292649246e9af951d1509244e1bc958c921b04448124909926248bc2994903a97a425a47cc6ed15d9053649885330b1205323bec2c523611cde3bd877c87930f243bd873691e3075c140434186821c1a3bec77d07190956b0e852f250e015c12a87032d8e5b6a477c5872d2523b6b70908e91d7440c84294c52135239e4d883c12ced23962cd944c91c713742d048df8bfa57ea46ec4d520391d663ac866c91b700b438081d891b30aec16090a082370f8cb8c40e5a672046c072481b90364d0a468c93b21dd232620794d2918f37f474647a1894e4dac3d048c5896a5ae243ac8752735230e0b1950e918300d49b747ff82e61604460424b84961ffa1e2c3c52979193605395db0c9903fe07f8a10878b0f14a1c48c194224edca93945481ff1604041804102e24edc07f48a782b2229a45ec24f195522ee0ac85d3114f1c44ab9487b82b621ea413c579104e15da44fc157179d209e26e8826913b10840a5489b845e17e4b614899a94252a455f4119adaa046244bc10b0409221e498888701d5225689e95c6911b500c24e48898222174c2b24887a3ea038a411c0271045221613a826f2caa0e32440c50b0a0612aa43dc1872b6231cc46847c98606112caca47779c221f243bb838c90ef524440dd4d12891)))) (q (q (ReplayFast.packedGroup 6 0x105c3d442a9896a5b8214ac4d321a1091e29d97170049091626b90d482bb44dc281815c847f0604508830a847b22fca7d80e6820f0b04a654073846a00de051881c805f00d425f83dc800700ec0868163066213c424b93270005009601786cf004a43dc80b8037005e18cc87482dd0d42041c85696cb21ba08f425380731f4508f694390cf119212ec44690fc820f18cc87490cf013a3e8c023880f26ed00de012901721d20b748418037215a4f5408390f503124bbc2e98813102a22b446990cf1322511c7d190dd294a5872083d017215a041c098c6cf21ed041e1609083045e5b2c49f90dd213219d4b489051030a4f3c40b886d05e6022e23790fc806f009484190e9202e0b74017803721ea433c460809d1f4500de87490cf007602747d18047022212f49bb887f1006061496890510116020c2c382c5071a19d484c402fa7aa009616e8037004a027c368802f11b903fe2ee8566805f0094017809e80df1ed40c08a5e805f2584369802f004a1a8409881110a8603fc0378657006a434482585d310ee436207fc047020e4b44a84897680df020c2c080ff15764e4a017c6d3004a00bc06386a1026204442a1823d00de08fc01a887f09aa199a11fc111008e424c16293a701161ed44098a5f10e6060488f8071000a089c95582a9052908f601281310a86011c350810725a22b74045818105720b1452f8919053e4eec6294131804a5be2037c0410af627d414f81cf07fa01bc4498247047e480c098951b05925b1c6298141879644f452f4131858e0dfa017c025013e1b4c017410790065be49bb93f5205d00be0128961013e00bc0128245047a041ca388919058a04c2017c29f004a091411e81070282132c18b875100de08ac0178fad060b439c9c891048283073c3509549237a0ae4aea83050312174c6698e990342188470a80ff0282251c62e43059336437a170c76123ce2a1211ec025048a1a842bd8311060a08f448c82c51bbe13942ee90e6847b0ff4629932b27760fbc52f810508a6067c29a95bb24f20224b884131918a1c0a083c81b21c1009611e86cf11ba08f4367809d020e4a1c30f8025215643bc87982c10d4e4eb4483904f10de20647f39525279e42f414781811205009611e8107250e18a401f88bd2c3a093c04e86a1093a0b040128931158e26c437e857d05b61a041c680831fa21be2012c2c101fa18a430f8dbf0d4214b432c865f0262009444d8a5b0aba293a098c0c70af60b04350840d0d4e241c40c93cf0302297c03d877506ca1a04383813106922d42083c961047a093c04e803f093a0b042a8898b020e261c9778817120a46c4a2784af21b1041e4c582c10d420b848738107212a4fac14788652a49041e2bd8085039e0ff41c683ef020e14d4add86ef271a44dc3d5842708522a12170c57b0582013c25792d309ee4e9c86c881521721ed423785dd14d6170c52f92cd020206041709439123e07122a8c55128a225fc4bb455185821a842bd84e50b16439a272c04f12f64b4a24ec09d03bd08f604e803f0d42154480a8efb201a406c3f59011097608f4b0e928700ae1224464897520160af452184e4847b406c80a84bb202608f480c849d116222bc48288d32b22561c8059005010a19d4134c581071908f631084bb08f2402cac8826911fe403c40387a72c562c948028175047a400a3f5d01b201a3bec80a86a10fd6587494380572022139425d8085004a290c15e900a8fd74074806901b202613544ae4551813a00fc35085511e4242ac86687eb21da436cb1a88e08fd7587494380570c3e13949d694e08c2f0b04974855fa75658ea2a8c09d007e1a842af86172c3a4a1c24488c90aa2122c04181a51fa20b0437cc9b30acb06242b245519b7e015c943961d0d4214b437c85510349185e2af809d0f5e185c47690a921c2437c87392ef0ba611bc3a487b9102e23543f548ed91da5b2c48d48ed934e42c230bc55f0f5e0274350847905b6185c85490e70582223230bc61705825b2c885888d8bba377a30bc8ed2161157e04e803f0d422234b0e928700ae36fc27281a5004a154644d82c1149e15442af855d148e252430b8a5a89cb1224016848b09ca1be244dc6a1034a00941608a428df315ec24486f9071a4ed42f6836706e6086c9e09453070e586a446c09d0f5e22342bd889b122d2236a28888d2162246e4bf90fe922f42c44be90e091375144446d6cb0fea268240dcea721fd1ebe4b484b50f5d1c0e84a90df21ce0b140c4808fa3624eac047406f853e246a01bc2dd006e027c368806e8caf5a7c43f8565830a414a037c8dd0da62584b7c806f0a8712f44b590d280df361c019811126b221fc4028181030a22842a184d521a6412c508806e8a8743543338e95135a125a122c2451f3e13048704245896e12d47d3403785ba027401b86cf11ba00dc3678244880730ac84d4245806e077c2018245210243bc2a190da88070b04b0e92871b7e187c31484030aca443c32b910125de4eac35546579856427c0428f290582103429693c10d4e4eb4483905710de05cca6390c48acb0a64353890710de1354a9290d888070b04844908d0d4e26d4483886f10323f9ca9293cf20f6585c23e424583be0b0435082450af6100c2b2898b221e162e23785dd1cae25446ef45658a86513a201d07f131225f2122c403048a) (q (ReplayFast.packedGroup 6 0x14c15b945f0a765874a1196ad033e367a052c0a51f52096407282ea81e303c487140e584b20b5c0ef8053218a1814364811f01ca440216bc25900a6077c171811b05660b5c175d0f921c603c488042d783be014c862846500720b8c0438451034212144918ca084b3014c86281df05c614ecb0e94232d5a24c44d8811b056609260cf90f90bb244040c48e331076495a072c185117502960ef811d09ae51d407280a500a6077c171853b2c3a508c49889b102360acc84c819f80a600e40ef8087033d03961248d9e80eb010423880e500ea46e2124c039010e0aa419586c9010e06842b28346833f0aa404381a105c613242428ca11b16203425d9198814b014c0ef82e304c60acc147832b099212146c8407f9d923a22029d717029a014c87c803903be0b8c29d808702ea0b2403f80a4823f466c8c786c7233d029629d90d520ae438cb7392f52202205c3648b2511aa1e04887846f0bba23443f640539b3e00e40ef82e30a76021c0ba82c900fe014c364832b0af60e2c592854f0a061e7c29987c7014a1714a1595bb06e20d2c5338eb6814b1e7c2388175007a0b8c58b8861033e0dc41bc80a5023e3adc16b80e30686092412c82ea865717742e9910480a714ec0ef82e3007201fc04382c902ea0cac2bd838b164a153c281879f0a661f1c25785c500a650acadd834b018512be23882c902ea00f40cf84af014a047c23e834301c5014e281857b007a17144e38053083a3ada257c79f02ea00f458b819f06e2029408f8eb701c6288c1a18248868f14ec1a3432b8d9214ec01c81df05c601fc04382c903420cac0c283478f5e334a195c039010e0b2429d81df05c601fc0d0832b0b16334a195c32b231212d48c1432b897612bc8c6407f82ea00f4943961d00ae508c3a086310c5e0cac2b388872d5a0cf41a382591f96178c03f458b8312414a2b3cb250a5a11d2195c1750686221c06383be85931604b2c82a913ea0b22191c32b064a30f407540d796ee33240db8bee8073035c01c902e81af0c8c06b8d9e884715ec35e8ff514bd0ffe89b891d1649035e0a680d7064700e486a40d787fe043404383230d92035c21145338af63d2452f40d78d9214ec94382450d6610341f48a5f01ae2c5c4b1846d0aba25b2191c10d07fe0c8c36484238a761eba191cdbf0a76587449896ad0a324a1c31794230072077c171808706460fdc0d0880d0ace11c44d8857d1f9604dcb548ac70a662dbc5b08369056e10a4211859b0f75159e45192852d1a48c21ffc10d0072077c29d808707fe159c865857b08e20b8c0c5804f2126255486c4567a50e091420683e90d66255c06b8a5e87ff043401c853b010e0ffc8658ea721a10ffeb0e92870646068440689bf16ea2b1c356857d29450c8e94380830b021ab4a514255851e16ba01cc2dd007205360ef811d85c6123a01cd47b0d9200e412b84f10a7612ecb64814d250e5874297852d048a0c8c359840d20b6297c56b811d16020d320a6c4bb09e2043426a90e31c3a443c46580fe8073077c1718087013e021c0a681a10d9200e481b85d3031240e425d8cd2807300e4278856704aa0ffc0ab85190a3658748264567ad92414a1ffc5d3106625e20a6c1df0b0211c40a6863d28465bccb73909521c60ffc147846f0dfd05362b3814d206e5b9c818414d8ace020c2c0838d08e2077c171853b010e4a1c0a686bb02e6046c15984c9090a357c6c582bb097645522b3d6f309e200e429d808704aa05540a68c810d8e5aea0a6d61d015624c49dc814c83bf077c36685618002435c00096368817135486b43bf82ea320ca618b24855316040b880a714224e4c23893b70816069c1df837d055115462ee90d88593020c16444ef9906530a244c10d02223e3a1ffd0e72846442a16ec4d31d710b262b082a98b02020c75b9698848b1ab49434047808e4dda067c53b127604347e440018a76021c00082dd00025caa054c2a70cea4a1c367848929ee5ad4a694001800214ec04382c88003021c29d8025048a02a406786a10a76021c2c785d90a1e159c16082a9021a13bc00083ff21a2412c0418587071a19d416d8dea855302a4817400189de05940869373000209560869516815314ec0438025048a159c2a880cf0d42021c12a804101521b3c7ce82a9250e015c9b5861f0d1226e212ac567048a176416080cf0d4214ec2c5803d04aa41f486989a1127e432c84992872c3a021433a848909165a4437c42558b16159c12285d90582021c12a907d2d46432c9738811102a216446994c52126021433a85b521a20e3486c85870ccd16d60c4951484ab0b04b0e8dbf0a323c442da90d104aa1be686c8667a096195e23781a88b6b06242da92ee8c1b021433a94a28b1715447ce42458a76091404380248acf033c85340a98cea0a9405481cf26a6490c24e455180c6033c247c087013d11463ff821285c3583c3288a6e819f1b4406742478b0e5734a9a40cf810e091a054c0410a7602141528ff123e6073c43a845110c6183417082df2afe08041bc8367043e124424780a9019e520a2a1c2a504051276042867507fa250c24e44e5807623da180c3010f91129e2ea87e8847b48b411e449d854a4cca08dc2e302350086010882287bb04e43a54331883a20e20b5c71d02d50c46144885a8553434c86582a921250b262698024858f) (ReplayFast.packedGroup 6 0x8c788818e80eb021c03a8d9e85bb367c134c5070715063e154964882371b1436680871f661b3408d8023031e1b2426a8fa920e2415c85991072792049c0c290e325e612c44098815115a29ac88794450a32535413490f8831f008c043807505b9046e08d86c5031d0b3e3c48e78831f063c16e42238baa11bc664418f810e008c03a86c9059e027c04381a10a0e00f409383f3117e5234074848509ea18741d7822320e24184820906d20ea418c0c7878b199d088e2b2851d04450b3e04e892a8593018c108426982b61b5a011c6c50046046e3668063091d043625f84b3251d008e0118f9d1256008e08690d50046043404e90650236367a12ac4850f66315a08dc08721b2432cb5190a7205e11bc12a9093010a19ec302840d07ee412c2ff90d0821b008c16e809d28f6256408d80850cf6181420682690aca42a482690df02ae04348734269810e06842b292f3102220bc95790530d92416c82a85d50962334a08dc4d500023cac79490ef2166438c84f82bb25b2443c408846f105e4b3408d824b0e1e415a125c0a502e6165a01cc57b0b8a169c52f4023804600e47ce8023125600e600080872846587428c824b2c7e434c866902f21aa41f42fc93c921a2419404e90a7045e00e484990d90d16175426b90b9133a0f14867424bac3a1464943800109aa40ec87793c9220241c426990f9221e1ab42ea95291066415a011c6cd00463e74366892b00475c5c000802304d2135486690a7219e4344832824b03125a3486c42698002008c943808721de42cc87c910120e2092c0c486ad0d6a443c15d95290baa254a125d61d0a56015c3b89287007e031c356824b2a5209a4822905f2052426c84790a3030a055c086c7112ad9008e9439423279243a42bd90f30d661ab4a518023021909a633d82cf11ce571a12ed35b0629092628d9499096e0ce2122d0f70bf6420a11ec31d121505c6ad98345071904963779602823f1bbc93340398532072cb1e88492795001e1978c6080030004003803920e5043619b834c814b020c13440398d8a00e203ac2c9023d00e64af8007810e001c0678038800f08f40868075013a08f401c8479000e15ec052968b000204942e3913d010e0b6c82c90b52142431c0c288d9075a32ca092c23d010e00e423c80a52d1600040038ecf078e021c16d9059216a428486388d91b9d01d61228039010e033c052823d00ea14ec266803d024a4dac0b8407580ea0916367803880eb092401c8007047a000403a8087034214ec36891110bba271c1c687770cea1a3c66f82db048a337465a94fb24421f5c111825c849300e4003823d010e068429d86972452091600080752222177440089c70eed084604380ce814b001c11e8001014a40f2029c053207904760618b61023a2faa0d3c359071905c6b0e848b250d033e368809e817f0dc41b681a72a81001e11e810d0072001c05f8479049102fe003808702e24f9401c8cad06fa011e2c0808307aa0e343288210800f000411e80070072033c12284792c5609142c080011f56435c81e90c7008e00c425e84f102c62014403887f017e0604050938114bd09160008fab21ae2304881410d8002253a003c23d0002435c000823d2c6209141e88581007208f4041853b07aa084c003810d0da2000485a88d921ca428416bc465051a4b32086c9f50d9e0f541c683d1013a587494393b50f361a44242837306aa0f241c740078002440c000809d207a0624043810d02c6230c9ba883d1076001c40392d126ca09740464249ac56084a122c23d00720004b1590c6847b1b1401c4145810654640a24039807215820efc40b2219067e6278c2705d230020a6c57b132d0496000910321ae5b9c872411d821206f406b40f182e616044cb40a580024164b6490d680eb06140c4919c80a7055c82c403983be021c1718fb3014a014c01c81df010e03c40ef82e3010e027c02981df05c6121408e80a500a600e40ef82e30a76132403a945f056e05346ca819f1e8a00f405386c9245a53ec07440758a7600f4122817b02c2096403a81cf0492006c11e866b024a583212cc2e302362b4a124cc55131e14ec03a81cf0036040462687990a96150423d8c5a848b0b8c29d843b02360acc0a68d950d921d420a6cd8b0a96155c2b18d8f1b1a50ac5c4411d814a014c01c81df05c615ec08f847102360acc24284c90af611c40438a191b2210342ee84231abe0aec85140f185c603c408e945f056e0b8c04f82e3250e015c2648485029a067e0bd81611825053621d870c823b03c40a68fa9218a119402082e30a764a1cb0e805728461d04318852f024a11b43d98485221e04740bd8161064649441ec414d81e20b8c04f82e30a764a1c02b9423024a11b43d984c9090a0534864829b033e0acc21d817b02c252d462a855d189d067e86487b31b2e362c3c792a10b2505362ee811d02f60584627411d85c610ec1f4811b05661ae46c440f185c615ec238811b0566132404f8245081a121450c40e58982452a052c0a500c60532052c0a503be04740ef82e300a60adca2f80e5049244040298039010e03c487c811f0342067a124c05301ca43140ef82e3056e517c29d961d28465ab412440e59b3e03940ef82e300a60adca2f8039010e047c0d0819f130e1594651419f8ba60624654411f8c0a084a072c1df05c6))) (q (ReplayFast.packedGroup 6 0x80416080230012021c04f931101524a1c30f840318564bbcafb90a284030b0400481a904024374974881710da43f423782f3045e04c2100c2c1062a58ac0c88565011a2044409882f115a1b3c10095f720b64e1481f4201a1be434417c90fe832300240ed86cf08f22514974818513462042004c009087102b617f83ea810b02b42924009801206448598e31001206448598e7f0012008c886800121de06a487c81912166080487190d505f222cc40c84b11e523cac10891010af65b8484f8085039e0a7c1fe8893071a287c9fb938d25a60ae413f879304474eec52f42118012008c886800121de06a487c81912166080487190d505f222cc40c950920e1080686a910d0da602748838019062e3ea48879071220205f425f85d50f7226020c8c009221e0b8c0438191013d071640b8905138106460048023221a0b0400090ef20e2064487193c9220257dc9f6419180120004877907108de0b8c01181a921f21b54127817d007e44341608f291e56126402792e9259a205c40a8289120a29acafb91010af60e3417f86a9052a1ed42948df9030206440aa81c5037e1f543ec8109152200747ed82012866183c3038a951d062d1419b4191964a4f044cc84170c0e3fa2004c1a90002021c004802f804a0d62004c1a90046002487d8633219e1b4436790ad21fa43dc0178fa320d6064487a93c92cf643720c8c46f0f724fb42ea881710da241446a82f30c861aaa004c6d10012429c10882230046021c36790b7043e42c484782c92152017e00c81908013084436882230046021c00480c70d9e087c0c2805f22150616470834507b1017e02782c10046021c02f906f1e4e0904237909d259a0a349d390c30f72191487f808385fe0caa004c2230582084401f86d10046021c36780091e66439c83a8019250e015cb0e936b220a232422b8083031206844d987a080131b3c36882230046021c177847900320b6c84a90e120ce11bc2288817279e4b9c0c28009209a3a3cb1590ba88a3419c23c90950582021c43689052b4e0bcc47d956121761ed4324962b14be26bc6ec42ef84221b441118023010e064483390df25de087c40b877d21290646367803f250e015cb0e8dbf26d6115c04181910f42114432e817c8107031c0418581014a1e6c016867305de168222bc0570a0e049c9a096150dda480a0c8d36b2cee05dc3d0923d03221692228c3150f4e58ac156971d0f410d8638086ed0c1237ba164c62109620d82111c2c900463eac04e802320e6435c043911108a21b3c22b9103044617540c48485069656b466c8801055a306439084471271115e0119109216a3cbc79680870af611e400c938d05b6236487284ff09620cac521838c88a3008c8888f2f0f4e064424282230af61e6a111d073216a11bc04391030baa062411182df23e623646ed4439835210e484490830d9e11e4843907708a20b247ca445180024204011908b27920d1483f4439a1124214368905d0312008c84581a9210641e49778811102a20bc5358439204e4e14821962b20f61b74846443980024204011908b20ba41e4977881511a606a4841969b2086342484644238f72103e2ea8e7a87e70b1c20b962685bf115c9eb82de87e30fbc1d785c2878f1bf42c283af0872170a1d7c5850eea0e32123c7010d020faa0c7c6eb031d06660cc96c7048d06a626b81a8868f14a451b94dc80c301843169308858b435c31090d2835306a4b8a42958b8617143da845b274e1f2c03d82c507fa05f485141a980460ebc14a83470d9e0c4c3688087019e4f241e380850cea250c1f983f120de42c488581a920a90fce83390e7215241340d4c5db08de0b040d443f18c420fc416088e10962419486c904b0bb6195a1f8d061208e429c0c284b112b50f1e1a38087019e4f2436783130da20f1c85890a9068a423a1e3c313010e0d1c06793c90d9e0f1c84e909511c20f662589092878f0c4c1a38087019e4f243678307068a31d21e2c25b00ea352442f8fc32b5a35146a387e11a410ebe18984d30da2429c83292ef03122054469951f21b10d6601190f0869b12e44ad434780020c8216bcb4511e21c1a15dc2bb05ad0d16162855f2789091e2c38b4d048d09469dd8286807b049c01e850704a25854b1292870dda340a128c47904a1087e01f80850cea087c43a91f31fe21844304840f05be0dec273838c86734724237928a843f47cc0e7840f005a087c16f43158f4e1cea00cd3bd00320c5219bc4170d010cbe64c8d2f036a3472149c5d505250cae28a9334864712fcb114315a4c24ef4b4e840c85df006c3a18021143e5a8405242eb8c3e1a9a002c23505d6001496f42eb857a08d417792df10d2002443e42dd8082120c02c847685370a6c17a402380020b7401190cc85bb1354011800105531b148774251824e00f428389e329aa22fc01080e8831f1bb428484f88237237c23041198972432a03ac1192e3d008e362818f0d9a046c86a9065214e0aa485c84650046412c0c2815904a2424c042867b081a0fc40bd82548047046c86a807500450aa608d90d5031e0b74011418f8d9a046c011808721aa419478890a721a206240c790b909ae433c154904b114e175486c418f8236419486881890d9a43540118087031e06846cf90a720ca1b2439d90d90f4a088c60c89e3013d063e08d90d5010e) (q (ReplayFast.packedGroup 6 0x605f808d03d609040c28001250e187c04e8107049e03fc9e480a1034a134c0178201031224fc071829503420a4c0934295814a19d436a424f897613c4272424d89a600ba120c0bf047f135436780a884631a943dc812683d702fc0f584d3004a0624108c0bf0403135436280a883d74a1cb12809d043607ac017866125f6278a0f5c4d3017d077626a80a883970d841708c830c22120201cc18100710716040840c83874e140c385d5038506a6281850b168900060009002834b000480341a1800240120c8c00120250626000901e830b000480d417d80023e32093c0012041041e000900c81ff000480a40e38002402a05fc001202102a6000901c8143000480c408f80023ec2046c0012011021e269800c80ff01fc17e406f8202236c29a4057a59e4e12027c4f101fd00fe00d800f01c500be000901680470dfc2ac843c8043093419d400d80023e8c04c90168003061400084d5001a0b8c01780210002008c341808721ae434478a8f11058215ec832809f2792432cb51861725d24e9c86988170f6a21b42e190d90a4254940c584ad2d5200fc12796f10c1e26ea01dd13d1d6609fa00cc3f1071900360c880210032003486840198002027436984d5003206140be80231f3a434c162935700de0d3200cc02f0002008c0c28019289d008601d802f001a013c01081a9219e5a6c82590652a1220544698d0921b1013e01190d68043008400096f7000202740af4021805e0004b7b80010046102c0c2803b024e535411f85ab05824f3c40b890523621a9c30f928700424d8c83a81890002013c0e282f6809f1324083403b80760004050818500ae02a40be804f011a593c04385ab017e00bc0008023038a3ccc87384f7219205cc0d0408d809e42a483090b70baa1ee40c481850b0216ac01192f3102e20544828a6b11a61a9436e85b9214a126c0b98972809f013c8308241208d013e18582c1034a02348339075009e023a0d2d041038a416a0d0d4bd0776374c16f89de81530004011840b00ae02844c680a920ce013c9d387b920e902a600080a1015207141eb40a9931a41849f68817120a46c485b40578142021c04f817d00ae0004943861f015206849d6815e83430034825408d8146227a03cc3e328f9015e000802f010e061404f961d0a464a1c30f8057018e36fc01186832a5217b49e08d0302e601e44c682b305b61a0435387750ef6241c18888191ac635ac2d8808c80f305cc2c08087013e031c017800100461a0c5a2867f0a0a16847db917f0e561c7ca338579056e237c03c8145034242dc83090a50baa0f4a0d0c00105821a9c483886f09aa25bc1784191801a429a050c0a1030b000434181a927a90286050802e82fb0004011840a81430004011840b014202a6b278000814300ec04e80a11f5a542440988730da6442c19190d88143175401d87b9031202742d58023010e0c6418b817d0eee10fc73d81a11b6a11a4b048bdb036e042c63f81731f3500ee4c18000801b13540004009899619c4339868f2bd1000605486d300020034877800921c600ec98891008077003488790b3004644340e2907080130034011910d21660024160800121de41c4969881110b2531484f881710da204c0d490f921aa00ec0278f291e56531c862910f08de071496682f3220207742bd83fd0fe2224c0508a1f26c102a600680a900461b52054c00d220e000487781a921f2008c88680090152438c00c8317013a4404887817d20e23ea43dc85d50eee08c46a440a9801a441c011910d001202744488fa8801b1b44006402f83520004043802e801b06a40008087001a00ba041d0dd0966433a01ed0d309664382006c023035200f40548185001a3c2c06390ad034a15ec041838c801b00f405481850d9e003400481db03520b040c890bf126e43dc2328c5f1f464f2496690dc832300f405486cf004600640c841858d9e008c0d4906b20c241bc23c8019030a419a054c03d001a02a4830906320da41d40048297058206a483584670a2e417c33a94cb259a0c2ca949066815300f40068023015242bc0c484850a3a42dc2ea87b91992522c73d40a9807a003405490c1219207160e292ee815300f416080230012076c0d4829708ca02a487a92cd2d2a532c86f88670aca21642c0860d11d502a62328009052e00f416086fa807b00340118009035243ec85a9073218e0a5c23290d7007a1b3c00c84852222442488185d50bf6364434c8e72807b008c0d490fb21ae42d4839800d218e1194004829703b6439402780a9220606249b388111026211c43992e31f56072c3679109007a17ec0f5903c8397021c16d82af11b2326c8898d5e8153008c0d490fb08f20aec850400d804600240d4800d21f641cc18a962b21ae40f482c80530076028c05490e5255a0d6c0e5910308f24282054c023035243ecb159059062a40f4051907300a642d404386cf019e0064054910311b22f3a006c023001206a4043820120d6418400690670d9e033c00c9075015241b428b905e801b06a4835962b20820c5481280a320ca0b047808009009e0844836830b28ba2044409800d115a417c17c84c520dd08460d4906b0d9e11e40c2906e8403008c0d48201215a0c54b1590a72056411c10890a9048242bc367847921620b248474241852642da108c6cf216e006414990ae8403) (ReplayFast.packedGroup 6 0x100e1b4938687f7049c3e887750c010bf609382fc87f31bf437787ab125e322a19ec00106d20dd40c9843c81ff0cf407f42c5858a432a1f8c3a5074e15d20f1cc0b190e078c61d43e38b9a175c8ec43d9881222721ebd0d11cca432a039d069209e0e0c03990aa87a73ad46fe929f24390ac6158847d17e50f3e82e907320de4194a009066878b2f6c5ec87d717750ede830823520dd043e088810f20490e4e29d82b485ef551400042b585ee559c00082f709e6143c04c812f000612f45e082b512190bde000850f0132433c097906505ee433203cc0792e310e0e088854886b7000409181270b0e0f320b6c16d20e10d665c88b6f036a2e22108c1270002161c1b7819714be10343029545158611fc33b954f04220b221a6c127000201742c3964d071a5ac409142c1824e15ec4fa82c0868b049c2bd89f5298614b400c433b86ba4c549c642ff800215ec4fa80c7038a19fc33e95e905fe530a123c1270dfa091a171c0010132000a08ec06305c60ac409b825b2daa215c67840d7870e11ec2d140c3823a030c06b81b903762dca02bc15700ad0cde0888e0e8657168caac85a886471c043768512813b146404e4321896652ca14dc23501ca3d2c14d431d898e104c99043198afa51a48918fe4862f0edc0a5414988a605240d142e18dd6589a16fce791cae105c16382950e5233320bec1cf147a0f2c99041478336537204fc1cf00b6090c1658224810302047fc967129424cbc3568abf0b7a0e3204dcbbb16da2f5c5ed84850842023e3e98bd88007000cb7c40878e6e0f3a001c17d0136027c7cb800323e63e64362808f010e3e4c0a3836b1dee3bd47768303055f11bc211424f8f7239ea0a3c17d0102000c7f88737054a510c33a82f9028e0034127892c828f021c7d28f931f5a17547cc846f0d8a3eac3dc80031fe20eac0be867505f2023c43d8f91236e051c7cd848502ce3162047c087013e000c9758ff1011e02043bb428b8baa5862043c09f1f2e11e404341eb832e048c9bf88ee813f021c0f58f931f32027c2378fac813f3e4c36780031f5a3e9c15782df1f421d2414584851f360b84348809f014a05647c842e18ea23652145cfad1f4e3e843a48ee51dce049c15681cb0ea20a2a16fcf931f5a1b147d58ee7024e0b047d287770baa1ee473d86bf1b790abe3678fa71f5a3b9477381271f321b140018289051a3e6c0e58f8f055e1d447d0874905150abe7d68fab1dce049c7c982c12c563e941498f9085173e4c7d0896b025e12245e340039f2a1b3c157800303b6049c7cd8fad1f460b847c9859505be176c1888f9904b601d4237809f19de3004690828b080e10847cb867505061a7c75986df0f290c4604d800085c3000404d8fad055e3e8c7d285cd0d8a3eac3dc81db07890abe3628fab03d63e640be80031f363eb415782a70d223e5c0e285171f490abe0018f9b0f4e07ac0ed80751dce031c12d8f9902fa1b147c982af099619d433986710d1a3e5caf482e105163e84244812f16f10abe7c98fad03b607147d287b90baa0f120f5c09b02f9000e0008f9d0102076c7d385fb0006026c7cc86c504b601d414b8fab1f4a3eb43bb87b919f21a646a840038006026c7cc40038d8a07ac9e6800283d73eac7d38f9f09a620d400684791f2d000e0ed82e304b63e4c2328fa7045e0a5c2fd8ee51dce0f447d0896b00063e3c269800d08f2011c7cb82af12ca07aa04fc6c51f561b1404f8fad1f4a1ee47c985d5024e1ddc73d94cd18fd027e7c986990d221b3c04f8081038a250c0068fad0bb60c2c156825b1f4e0c44a668e571ce6193c6904311980231dc3278c5c861712140bd8c4e860f071434a8b2485bf00047c9816505be3e3a17ec41725e1021e0438f9c85f302041c642df82aa056c5008f9085b75cac16d811105f10b6e00082db2e560b7c11a809912d601c44048a6b2bba0fe217cc2db06410bde2c785d909125adc5e642dfae56000431e815b05be0174b97967105df02044a195892c990b7e0b2892520610b6e00093cd060d0aee2bd8019078e091c15d42c98af627d489b84dd27810b0628a80c70af60e340568526857714d429983750f950ace04488e282271f540898382853f5b5433742958e3e1ea2127c6470c89093616e91f305964b72083c1070fc61f746ae424181020e4c12d93131512016c0e6847a80af061c02b423f81021e6c2d042318f7234aa10fcb91171e151c5ca421182e60f22100c01d1fb64c8415941eb99ce1a74674409d821602720eec3fb079e114c04a41a5a376061c8be41a18cbe0f820c8c51d0bb634820c4c5d3178906165dc8e5703663312093c0810001041e69587d51a51038e23785db1a421b3cb6a40cfa6d64c246368d30817f12fc00240a98a32027625985df0611017e39a831d1db900be026803508ca3d3403640258e520b1a000c0bf049a00042c78241030a08440c48025017e069401780a9013a087c08380e305b6049c15e846f00be126431084b11bc6376418686388153033c017405f80be0642050c6cb29f64e32046c5a308421682017c0a909aa02fa000c0bf03ba1b44000823f030900060ee810709a600bc046822f0bf600040c884b10d8a0624310883501c6194c23c88f30142233c11840ff82de039a000c0bf000205f404680cf013e02a4369831728e6061409b84bf28c5))))) (q (q (q (ReplayFast.packedGroup 6 0x12cc01a84f70016139c03a84b5223e04444048a6b0d125a2c2e785b902b210fa03ac0c70a021a22005c68309ee1454423882f0a2e00d403180c72722061c25a86890d9e0c5425885cf2a860564272813d027e114400584f300ea17ec0f383db03d11a0e28b80352d36165c2739391096903b62438683098a142425d804d0a2e12cc9fa84e7100622a434580ed05ed1a2e28b84f70d1612d416086568d17145c278804d006a54fc410880926ed1a0e26285b90d06121c0268517096612ec28484b127ea4ebc40284cd105e4e1432b85ff09ed1a2632b85168d07145c25985ab0d9218cc25d85d52c321332243c4d30a2d0b0624382c08cfb05d46e985490c521492324c55f0bfb0ebc3e542b185621f8c3f28c8c856331f43f08c7a845f1b94833822f21960264367800321ce438c116846f0bfa0ac2117d0cb1e2e438411780992d36000c82696bf09aa20248718a6b062a140485d90df08ca56f2117d0cb21c217ec1178f170c92076cb1a90db289e438c023904d0132000c12d80e516fe2014423874d212a11e486f949b030e32622f0c129024214b2257c17f02f601042f0435d8b161722083c1070e350c462f4835c85630a6425782f480e70c44039416d86220ac203cc31100f1049e188816c81af049c06b4241824e1e42000c00106220902339c1270e6d021e093808685df0bbc000415f8622057a183c3070001027e04f80008103020400042df824e0b7a18cc31900010c2e188830a828f051c000466f8622454a100c311040200020c8c311032107760ee800082fb05f4000466786225c4a0f5c1eb000107160e28000863b0c74000465d8ea600022cac1270b2908fe11f80008577049c15d43c7824e0f1a00cc12700310ebe09383ae87e7049c1f940ad824e02b2037c12700dd008e011800085bb0b74000465786221fd209dc311027509561888254858f049c163420f824e083a0b8c12702e1069e09381a68a7b0c4429e4653824e2662327c93d0001192644a80008c8f0c444b74645ac9a0002321c885000115162a2800086830d04000463faade0002319c1270eed18c644c80008c5f4c840004621824e220230ec127104d185e42e80008c130c443bf46078f9a0002301d5710001180630180008663049c19845ff8dc2000228ec3110a3917e651e8000898f131c00041f3824e07ca17dc2fb00010e161c2800083170c440c541178622045a014c311005111ce18884728247048c000435786ae0002106c20d0001179eaeb8000802f005c000434b86220d2a261c1270985178e0938eb68957049c255447d862211f203dc12700f510f621e80008947049c25145df86224b6a10cc12704310fae09383ea86df0dbc0004075862201d2249c127092503ee09380fa8923049c248448d891a00022ebc1270f35173e18890a48b730c4485b45b5824e5af22d8ce03000116beb388000890f049c24345a7a84e00022cbd5e30001164e8e080008a031404000458ba73200022bad4a10001159ead180008acb4f340004195832a00022b1d54f0001120609384808ac32afc000455faa56000223fc12708fd157609394a28ab347a40004557a87600022a7c3112999152e1888c508a933fe40004541862232e220ec1270839105e09384168a672804000452da2460002294c311139d149e4938000879b049c1e64395824e0e52292c3110da9025604a800080b7016c000405980b2000228dc3112165145e18890a68a2b0c447854509862242b21c6c12707190e1e093838685b30c4416c44f78622411a16ac2d500010b2e165800085a70b4c00042d185a2000227ac31124b50ade18882b6859b0b34000425f8622097a04cc09900010146028800084b70c4412d44f3862241e2016c1270059065e0cb8000833b06740004193832600020cdc19b0001024604880008127024c00044e7862242ba272c311211d133618890b489930c4481544c5862242a225dc31120c112d618890aa89630c44858405d80ba0002257c03310ce21a442394f8891f08d424744ad862229dc854448fa806538a245d5a100010ede18883b689135264a719102878b0f142448be10fc62efa244c7d50fba2ef2047cbdb011e2f5a012c1270049026e230847b08be026a14fc3112daa0a7c92f44859aba35543518d0682370c4408d4483862220ac870410f821e0e0c834447b99de33dc3ef8cf487230e444d58b288227302c6008b6318122f8c0d9811288ef000404981050b7a052414344698002024c6d844618ef211843ef87d90fca3a1a230c4610fba1f8c77144619d061f5474243178622566c19e409b81365cc46d18067172d026e1888d9d00ce026a110c0010622024c1108316849b475425f91c282c712fc25c8461049a0004188823508ca0f4486c90cb205e4f340b190d10baa52c4421886d2aba0bcc146863f0bcd09361888001097218f425f8895018e0f44865805d261211a414685e721264bfc1264469800212fc25c8461046a436486593cd21a2175444a80c72aba21ac53588fd2afa412c02390cf0f1a129c36290d688c313044b344579b92372c3ef8dbc8397049c15681ca88a3049c15281cb125910fe2ee96968873049c2bd8018881b1ee42ea95b0881722940928534880f061c95e43d78b56419486681870b9e0f5a17cc1270002105c2ce87ab05c20be20f0c1e10001) (ReplayFast.packedGroup 6 0x2c941ff841701324fe41e58bb5175e151c5d6400d801a15ec4fa806f00ea0da41b8837506f214bc17d84fd078e11fc758406f801a15ec4fa81c51f6e4fe40378099271a2c940bb80df01ba031406881a901221072068c3ab046253a41c796d2818b19d43288f0d1dfa0eb478240998af6170c06281fa80df003403782e30142243c04c84a3018b07142bd85c30eea0cc204cc90f038a15ec4fa8b2502ee031404c80c70351026604c8230818b07142bd89f5018e194204cc07929d22564088821e80eb01bc006857b038a0b8c7db83ab01420314068823103b208fc9c68b2506aa56ec0bb805d01ba142c20e82f100f253a44ac8099071e044403a90c523022e4a11fc0a1001a01bc7db83ab047e167c15083fe85532e445c481bb16c90a862bd89f5038a194c15a8651064a303c786423f8af627d411f829d80f253a40f741d9acea12a49c640d1801a03140e2867b08f215ec4fa82b30a6a01743278525290e031c9f440c5801a15ec4fa81c51f6e02841b180c508f2224c1fe82c902ee06a49c6829d0f561c7c6668c36818b01bc17180a1046212f4062807929d225640888b8a818b0d8c006857b13ea071433882c9058605da037c00d05c604bc15083c704f204d40ff836306ce0d941cd80c503b256eca4e938d0dde01bc0488a5f065a272a037c2792b7644dc068938d293a07142bd806f0566130c34a820283b315ec0e293f90122035c2f881d905520cc624683ee855307142bd80d70be2005401389f5055219bc2f1833b0c1e0cc213cc19b01fa4fe2062c00d038a19ec15082e3025e3edc1b183650752057406280d501a24e3413c802d065302444e58a5e84f3071423c800b014209e40e782730ade046c194822d1b0d0ca667a855319d90c1e050813b28ee33aa150c00d05c604bc0e2857b0ff604d40ff836707360c1c33d82a0860f15ec02e80d706520bc40e285f1002a0764154866f0ab20cea178c57b13ea0714161c651047d0aa60e285f1065215ec4fa82e1048e1a04255876f01aa4e32150c00d05c615ec3fd813507520d94097805d01ae0ca40ff81c51f6e16ac050847907fa073c0ae8273023603543e5829d263636446ca8d991b1a08d45f3429d88f214744ac8646852f09e416c4231a172412c1d69092801b05ec0b080a10462142400690bf20d6433c25e846518920284835800d0222433c25e802916d609ae1d0813484635cac082c4870142176426990b908ca0c2a080c19711dd033e1b3836505b102868669567003f007c16182a880e712fc36490ec803f433400f80cf219a0b8c01a90f1130a43b427990db01423c7479080730f4e0d8415685a11f961844a9c40cfa19a0b8c01a90f1130a43b427990db00ba08d425f84b50142420402884d5054217ec8779097054e033a065c7b90baa2f6a050d0f320d212d485e846521e20b8c8668fb70142420411682a1052e425c17a88670e8e0a7487786cf08f201448758633046102867db9069096a42f423290f1219a3c840808423019643ac2bd80a109aa11842eb90ee820312d487890bd20d24eec31983af0af610e42e08eb10f9615841ba81010a6a054c159904f125a09ac84b40cb9f6e12d48789069217a119478e8f21084643ac2bd81c50872048c52f819d020a413c048826b212e0ff41058675039e032c15995ea81970bc40bb8041005a032c5a842f1838a2c943299137056a1944af69324856b0c1c329407380e658ac15a4073a0d21b3c17190ed09d63c7479080730a06142c3288481071a07142cd85490c7e15d406c92d52af20d2c0614073a19a12fc827903302ae01ca15ac5810c1a425c2ff90f1219a12d485e828d0d9e0b8c05f90ec81e3164c1ad80f1056904b615e828f05e1018e031812c826b018c09a404380c6010a097c063025d097e031825e84b7018c3fe405180c6096a001c0510005182e33e85ae822724d408945f79b7e5802185c161061500be259802e85370a6c0ac42db85b6121a2a2c0c72bd1063e378818e88ef132c23b41c382ae070a05fc0bf02b10ce619c8516800b00140ac45298e82151205ec15701790c5e7de815880fb0dc418b400180fa0002040c55901010d8637a836081cb03940ac45019c8a145a27bd6bf02b113ce11a926889cb0b4429444c9846a4b82188c69306210cf61b8833c87bf0f7c0ac422580b60892262c2cb2c21127e16894fe880b0174a32434d832e50b211ac23502b10cb62bd848d159d09f6186834b0aad051626384050c5d0336825906502b6433a04cc0990aea137402e93090c5218b4367862b1b7e167c2cd83550aba031c6818659040609f40a2850b019a03745a296db0059051604c805d008605dc1a68145121109f62cf805d02ea05cc021832d2cee00b413c827d0ac217dc216445181265c3c2c5432d85c24fc4289404b8776029c0b7804b0442537c26582870c2e0cb400a944087b750fc049860a82b3056425d81110a2e12fc31e85b90e9214ec2dc85dd1d3648b45e2415982b212ea0f4c5ed2781079e020864c82b312d409f84cd001615942738517097e16e4319828a827f145c3628656827b2ee45e487db178d03b623085b880eb17a4309400b801601ae28b84d30a11002e26284bb01da145c01a84b3009a002c40288ab26ee01ac08484c9096a013428b84b32dca127a005c0ed099212ec341804d0a2e)) (q (ReplayFast.packedGroup 6 0x4dac319907502ce1ee44128d390dda23a4631806482cf19d4a7b8287054e190a0a0c6c512b100de4ac803700ea0b041f3403792b2055c0a0906f076e049c82080350d8a41cc279906705b6159483580a12d160534812810f02aa13c401b41578d9e2562093c127024503c60788074828312f425f84b321da159412641278b0e065c1e6807b277655342af411b83a6089208bc4bf007904161be836b00c637da07fc36306da250206fc3a100c5032e20b8294815312dc4ca40a3897249b203cd3f1071900660c5801901be19a201cc39f04bd00660c5807908fa0a2405180a105c6049c07f80390d920064065828f214611bc082909b0aca10e40549094820b428c85085ab0baa1ee43198e9f17b639ec259830107422b942b0909481971b2417180c70a2a002c26685b90aca15d432e860b09ce18cc295802100c6032a00cc0390d92049c28d909f00324404886910f0c660af423781018baa1ee421183011be900e607f818b01460284171803509aa146c84f8039220e443427b84f31016438c482966f0b5d03fe09380a301420b8c03c847d0212042caba81168147049c171853b01be006488085d31e56062c03c847d006a12f4088939121c60174051905703ce04bc5e240a38a76037c00c9101031600d49c890e300f211f4ace811700820d0c0ba809d910e15d201cc01922023cac063851b00f21b24125910720ae049c171910f031601e423e818708de225c08b9575021213dc42095d880333cac063851b031601e423e81c505c6049c00c9107046a12fc04e82110cee415c88783bf08de045c0858157014613dc40e880909d613c4535938d014206fc3d28038813b062c1718019220e12fc11a851b024e00d484f910d09e60af4871856501420c5c405886d05e611bc8874019824e0a2423e82e30af6031c0c580790d9203fc050856504d2438c08b809d003103fe12382e3038a3cac28d853b097a0aec2d7910f0cc219640f4846f0bba080c20c8e5681bf13540c540dd86d60e9453c95cb27c1036633981dc81a72f8c5b181b31801034607e83a90ada04d2066c0cd030a2dd40da8bc4819b04240c281bd0362334a000c00101410316331821b074e097a053cbbb00ce348204cd4e921920e3c45f80d301be0a742bc90f2809736646ca87d91b210006000804b00d6022e23790d88097134c0454001811602641718111018a000425e84c121a2034406c90d302aa059c06685af0ab242e405382210ac218c40c088d7108a071a000c08b013201ac1718111018a03742ba85190096000486880d121a605540b380cd046a039485c880b101221b453588cd038e22240c084eb0ac2537ca9e82b9077641f428082ec81bb022c26980d9813201ac1718111018a434406890cb019a09242758104809714ec02585372c82185409594f5011602641718111018a2ee45e0802909da2d3406680d0809714ec49896ad0116026403582e3022203140b485590b5e134c86b862d01a205540b380cd2172012c110909300fa185c15e92d501b203fa045c2e30222026429d90f5219e00d425e939121ba15d40458bc51cae03f413540d984d63762045c08b00d5000617184bd006a02640358111018a134c87a90f7272213dc86e880900ba29ac0009051030e576487e400185c643dc27b880914d6202c43688051142211c26a90f9046a000485f8465038e060404a82b905e5000617190f7046a00d40b783db2132000424b874d09d654f4841400182de17d41228ded28aa00042b440d1813201ac1718111018a433c86880d109d6036486984c1046a03949d88809030e29ac8258555217205bca9e80511801036686890cf05c6036406e904a81b3034427590d1219e026403582e302220314082855901b20402082d0d1219e432ca4c84d1115e41f4535953d0aaa08ea080c5610aea060428c81c081bb044429d83d7030e070428c857481b30ae486890d700d60b8c06c884310762414454949921960bac2d740d985c60cdc86c40d1a19e135c86a86c505c6026486881110492432c29d80c50d9e434c2608e8b178a036431f40c58a760b8c28796b7025e2f3204cc5d90ba643d203ac2e3001a161c0cb835b00ea04040a98a5f0036192203ac00d00ea07ac006809904f60fa204cc00d06de161c0cb85cb078210f405083d501320e941d48075072614cc0698095001e0d9c2b0835b071a224c17b82750c765274542811b023e19b41834099801a0f0405080750726026413a83e8813300340cb8095001e0dbc2c385cb087a0cf42b080a701420bdcadd80e9073a0cfc08d81ee80eb00340cb835b04450036171800d2e5a0414050811102f6058428490bf219e119425e8b6b189201be014826a801b0034050857b05c607144fa806f00ea031408880d101aa142c2818099018e19440d4807929d22e1a068c0a100de0314006938d01a2003417180a100de0314088938d082e05040e281d901ba07e40e2867b0af609e409a80d706ca0ca206ec1cf04e6046c06e41f9a71a105c0508baf1756154c0fc8bb483b301e4a74817101bb2e1c6c08d7f04f204d42a983a91b0903460e286750d2a05c47db851d1af638bc2ee8608818b15ec4fa81c51dfe4194161895880eb07142bd89f500de44dc285850301323edc03a4099864e2d14ad94075854244da037c0a105c600340978177021e) (q (ReplayFast.packedGroup 6 0x12c4006808b025a01e2045c5af0c5215640638345164901e62d786290ab2017406c8dbf001a031c0c285a708560384195407780ba03646df8071001a001400c80c700ee04b404585590aea16bc0c286290862530c2718078825b017406c8dbf001a031c1a18c83008210ac21994c3110e10140c2408b85c6001409b96d500a23a5467840779b7e031c0e2838b0c4217b42d740718052003400280c700e207142bd838b13ea18842f686770b5e0aea038d04b0a2e0b8c00280a121a2435484981870ba63994865808b00df044428b81c7108620fc4368873025a039486b855921a500a609e82e2801b0b8c0068071027a05c4002801905c606b401481af00de26dc0ce8076835b0b8c0db81bb035a2e440198ca8805305c4002801905c606bc0378029132601da0d7cd91035e06e46508033171101c61718005003205c460880a1046212f460a400d801a3edc038407783622e1c5b78077172106c60d581b9195101c6038840305c60696061813c80e3100c1b2836706d205c4002801905c607fca4f839b181e431486081a500e20b641fd85612c82329a0d2c23509aa069464940718b9e06c4038825883631b2428e91be80e31b247c4404f817e4682023c45d087900e68a69175242648341499214806703e409a400585c61b3c0024009808600b2002c0c7006636fc00284b121a6442c05f846f0aea146401c82c1009e002487f9039014a17544cf4039817e028425e81110bba395c5e2834b04d500160238159007202fc25f823500661b142d780710362024c67f81b51a3a11bc17390a3000a44420dac6c51f6e0c34572962b276a071420141b180ba0254180832e80e31b1410d93b504be071405280cf08061582023c039017e12fc11a803307aa1b149b585af0aea14a423b8fb7125a01441974039846a056401986c521ae436409e85af08de011c16090d10c6617543dc84231a920c3401c4047827a0284a3f84c1045500ce02386c5018e00cc01a80311e2a434c86590d720fa40bc1ef81cb125a424a023c00b0d8a06c405f804721ce120c87084bf00e240c40de82c1036906f687290e70c660a2c86f4071801611bc36290e5021601c4405886d05e60af484a867508f2029486f81c32099011e05f86c509660134023910b221211bc0de903927ea200c454943d0a3210e4319828b21fd06f602780a1272206d487f404f8d8a442488582c1062a18cc87f8fb70845011e25980bf0d8a031c27984c922223cbc401880908de22a453588cd009e40f40239059037a0b0418a9103218e1754abe41bd8d8a028424481b5ad1601d2027c6c5222202fc08581b5009e02820dac6c51e5e444406382c10012440c05281c320b106c686990cb09e6435a0c9d6d5020d028ea3b90ed097e028a0c2c34b0602264c04a416f81f607fa054c0a9238612f48e8413d817e4192095c21704bd000e02d8003284a3f6c1cc825e80ff03e4039c3a90269007e063816f082e06143d5801f0e7a1d6c3ae824b0805007e0b78417030a1eac17180c7003e01cc01585790ae20f8412580fd0e02100c0318175065501ce17180c70a0e166427f8105161a0e3200fc16f082e06143d582e3006a002c00c812b003e16641c68677062201cc03f84031226097ca7990ed018202fc237830480ff16641c683110cee0b8c0c9807f06d60dec09a825f178653cc876407f8b320e3433b859f082e0b8c06384ab0bc602bc1fc812f037901ce2cf80c7069611344a0840913260dac6d984aa803f05bc20b81850f56007c1a5808d0b02264a00fc12b02de105c0c287ab05c6024c120801f15c210a42d193f70b021b042018913163a097c60683b9025e043c5e180730279007e00c807f003d061617180190dde1e9438f87291f6e53a42a6892900fe01cc21b851d1b1505be0488241036a06c437681c10806061457284cb0b421c8c0b741c18dda1bac37482e300321604af393932e2215147db94e90e4604bc087846125222e2a0dac67308a60774af383c8836306c404982e300320904063858f0d4206d41b58367080625c405293932e2219dc5868a1f09ba04bca7d81bd821e2f0c0398b8a836b002c00c8ae50eba362494891cf1b4636846be8d8b1b4a1c2c2208465126506c612094e92bce100c572875d02dd03be35b81f3048202541ba8365001e007429c861d0ae614143ae40998b02132c171809907521ec43ae85750dda1c840c280ef0d6e1ef40ab809481df1ec42ba83a90eba1bb411c873d03160b4c181825f0772041c11a90ff007a03bc0d88cd10b5a334a0d8c5b304e23a4a0c5c0c7087a1b041b98636830b024c48982410c6e1b0204cc5810afa0b8c063818506ea0ddc1b9836505aa097c03180410a0e0f8402e85610a92181c305860113263f2ca74834904061efc07582fd08c202620c2c5810afa07ccb1685df02d20f842cc816f88c20ee20b4c5af0ac215249974167818e0de416981e082af016c02c806304be4df41a182008283166423040bf817e419c259814109aa41c41f386cf20e6419c25d906f079e0f7c247905f0bea19d4152960f125902fe26a90710d8a059c82f84bb20e60af40ab906f006e135483884bf076e16bc30f80bf0d4e0a34480890720c623d4437865505e61d1422f84d320d618cc83a87a708c1059e4ac86cf12b200dc83683b720de12fc0a090730b5e) (ReplayFast.packedGroup 6 0xb4430286c9018e131c16b82832b021e94303911a803f133c08e4017803e0124364803101de015c00b801f001a1b24171803101de01240389575018e37dc12583f700ae001400c80e1013201742ba808d02d215242958523187e157406c89930806530c7e5825f01361c9421640ef800a006407840998062001400f804900321b2407082e300ae043c08c90d28063001400f813f0092003436480c705c62b840ed8057002e01c46fb9575006101c60248057002e003436480c705c600140388dbf0aea05a4295860b0496100c0314017801a031c0e2857b13ea005c5c085210cee110a038c1db003e04fc024800d0d92031c1718071020a00c612590d3046a412c09e902f1e1e3c4c01890d080e30034283873b190604a411c83e080af003436482e30d5e1acc1e681c50b5e15f489580ef04820dd41b285b100c6006c007850702ea54ea00fc2e3027e012400280190d9203840858235097e043404c810f003e015c69c81f703ea07b40388d67074e0192038c00d0d92031c171825f06f6086c10c824b03a201c200fc0e10d92001400c8099021e0b8c69781f703ea07b4088812d04be04ac02d821b043202540e880710c8a007a038c37b06e605340388166829b0dcc00682e3020a059cb3b8b80825b359c1d3884c82230034063800500ba36fc2ba860b005a092cb3b405785c612fc11a803501c200143ec87dd05ea21a443988f509aa132432a805721c5043e6ce810f1b49026600686c9000a1abc35983cd038a16bc2be809901dd043e3ec87dd0faa36846c5834f1b450436002801905c62b840288cea82170014364825680931b241718049017b05642584049800a53a40708fb7001a006436480491b220b8c6c580bd21aa12fc08691eb0aca175495140bd800a0064a748fb70d9201246c580bd01e242e40708fb7001a364436480050f16365c20b84a30f5645fc38f8003109615c41e6860109c102f600294e901c23edc00c80491b220b8c25984bf0052175400680052de61594870404981c200142a584d508e500c60858031040a4e14416846308d611944188873103e01a405e871d0091038607090d881e3145c17196d500a2001409b96a519e10396085903081af0684006408d800a16bc356852480af187c2d7400d81420b8c00680d702ea04bc0148057097a0444046805701c300141dc40d7814200a402b807501c200a41718057097a14f2046c5dd1789015e86680290a2e003406b817502e640bc825805721a215ec86c82e3006200340ba812f005204440aa85dd08de0cdc5dd883d011a201c27594fc81af00a4171800d02aa001486a851d0222145c03a90b921b2434414d843f0f16434c421883b11aa22a4253949921ae156486540af85a219ec2fc808b80de025203cc6290b5d01de00584b3097a08bc90b403386f20dec1b3837305960782006c0af00f20b8c09e80a1022200cc25e800d01c22f1462e808b00ee035c07281cf008205bcabf40e585c6001474a813b026e0144698407785c600cc05084bd027a01e407080050d9218cc74f81df00ee1ee41dc40e18ba601da06bc00509aa3b6a057c2e3025e01e409e80a1022200cc25e800503125bca055c24106be149a03cc033001a031c0ae80f100f100ce00680c7006602ac0ae814c81570b8c05090d1015e412c2c080d7205e46ac865857501564b542d140d7801a4344057904b014a3c5406381a92d3102be05082e3027a00cc86b81110a2e061c86c95d911061032019c2e3027a0284088800521aa0034168867b08e218140e2857f209643440c385d31cca432c364856121a6244c201817d046a00cc12d88c7026e2e0a04ecfb7069605144c9801d0bcd01be1c692b30ccd0036006809d015e284404881810426165c28b82e3000a04f405090d51e2a424c86890d90222079c2e9846f20fa01bc268822e815f00340528581018e168ca088323278202bc36c409d801a001400c82e3027a0284088809d04264e4caf3841308120aa4045d699142202440528581018e0b8c04580d70be2188204ec2e3027a028408884bd013a02be00682e3025e04f405081110b02001400c95e70b461e9428980af1b660fe420482a8813b0b8c0978005003253a45c5400d85c60034097809d07ee043c09e80a10aa22db204ec2e3001a001409e80a100f25bcca3d800500ae25e203cc2e3021e04f40508079038a05341ff93f91702060435c84a5209a4f0c818407985c600d40029143272220144038077226e13ac26a8679207501de00296f2801b0b8c03b8035000a0034570804129d20d0c04e807909aa0284171813d000a04b49c890e2813b01dc05082e3027a04440028019013a056411a80e509aa202c436955d221d027603b800504ad01de05082e3027a0444002800d29d22b8400c8517209601dc869823501ca202c436955d21b101de78a8041068601dc04e80792195027605082e3027a001424c804d096e0aec20390d081170df41b5813480f3022c04e40778c4e031c27780c70c4216a2038c0c70af627d41df400d85c601dc0058071006a00a400680a1022201e4070939109aa04b606380051e5644042bd838b05760f1c2f140e1845e41fa03cc07100ee00a400680052d760b8c0508111006a031c00293910612200c45484d509423cac880861f038a0efc15d85e903a101de171807702b2)))) (q (q (ReplayFast.packedGroup 6 0x2ce401580d10aea08d40438e7b0b22022c3f784b30cca4a32045c005219d021e002807100de0b8c083803b00ce0f1459c802b0e2a03441d480c70e7a1f543b38e6b0a7e136c04485ab02460d74234808706160de42b78ddb1c5e0f440318e390166022c739849509f622dc54d8af5266e0af43e0408b8d32199429240898faa0f1459c802b05c603442ba803b00f2045c24a86651ce501e686887b921ad00ee03c8e5f0076398203cc0791d3a1f7475740798fae04ca038c5fd03e501be1d1894080d30014b94815b20ae0a64821405f897e43fa029c7f70f29012624d8624806700142864031800a4a4c1f180052526478c2e891d6805b001437486f30f5100ae015802d1d7e1f5c75e402d8fba1f8c763402b9cd2399c3ea8e62802f00140aa8264801b0174062865b26f9001601880170c66003417180050056141c0824005801a001401680530b5e031c01880492aae374c20b80890f5600cc2a6404980a600b402f800d01c216bc02480310e02224c019814107c1017e00685af018e01240188fb7069601346e987010dda224c29c80330aee177c1d08449063101361b58377128100b602f8fb7005a014c00685af00620134283802b00660f8202fc02d00a600342d780c700620b8c0b9817500be0d2c2a789930a720234024873d074609f4181801d0129017e0ba804d805a014c00685af00620384171810500660f842cf84608067001400b8525018e012400686650eaa4d6c5a28fcb071900b60638053009200c400b800d000a1bdc26c86fd0e0215f427f808500de022421083d102e605d42138429082a00cc01684e9004e155c1f887bf023e1d64292402d8a320b8c2d780e100be00b43dc8069027a0b8c026803121a20c8481b40698062437a016c005002e0384292863d001a00b402482630a7601a43db807108de175473a8e2f1cc6384c1d8871d11163ed40fe94211ce6199473b407185c6005c03c405f85c6005c02f806900e201e605f91cc80e300b4070846f081d01a601880172205017e07082e3005a00c4014846f00be398486884b321bd017e01682af01c1014e0248031002e0034002874100a61bf438087050afa13fc03785a3011205cc019863b0a4615d2029c05f0e8200b40248031002e038400682e3000a031c292865900e207a41c680a50afe01e4230859901ae15e402e95ff0bee1c1c045818d0bc201a4233813d00a6108ca364053a1ae014c6254079800a005c006852500e2031c3a0803105c63edc1a58dd300f2035c29c8507011b037c2bb405f80920384006805f071a16742cd807108c215e47db854f070a177a038c017000a197c292405f8e82012426585ed0cfe01bc23a8741099617b4024867f00be01be2a2800c80bf012433f80050f56128c38f800d1f6e15e40c6805f00d300c486080e11f6e00b400b82e3218e0abc09e405f805a00c400b80e105c6119c09e84d521a2108c86b402d8062005c070800d05c6001400585750b5e14ac29186330a4a197c0168fb708c2128c2da944d02be0632016c2e3001600342d78005002e149431480610cbe00c431985750a4614ac6df805d018e0124a618dd30c160d0407695e7132659dc0218561005a14b41668297074223941c640498092057c02480050a35015e3618e248093001400c8031002e0384171804921a2435c84987b9057a23ec483886f2a4a04f2024c0e10062005c319800505c602fc237804909aa427c88082bd0201012600280172c6d00ee3ea8e568063005c070800d05c600142bd89f5006215940058439071a049c01d8ae90b4216940bb856b11720bfc00c80490f6a01ec1d780970abe113c2a280450bda17a43368227005211bc06682f510ca21a4467887300ae00d425980e500d1015e86b88fb212501260028017001a049c2bd803b0b4a2ba40bb82ff0032055407084390b4222e42b582e314be11840ce854f12820e7c04d403b801a00c4093857b071a005c21c80ad018e27d40a382e3000a00a401d8653129644dc0f48fdf0be217a42b588b90cda02c40248a5f01220674016820b0085012600b86b1061e030a01dc417002e00140248eb127761f2c2af801d00760a2413f80188077012400b80e1082e1f2c2af801d001e10d43da815505c60034018856500161e04014846f0c7a14ec00280570f5645fc0bb82f90076063c39585410212063411382f510ce2194435888f119e29ac47e81bf0fce135485c90d720961004354818307120afc02f4057802e038420b87cb06ca1ac41de82e3001a1594005802908de15ec0a3842904d2364465080632cbd012607083bd05c600340188565001600a4237857b071a005c05680c713ea051c0028a5f0122012417f8429084e09a4a6180191b32364405885f10bd21f640168d95008619ac10140498f2600c40068091082e15ec1c680c713ea005c00287ab02ee0be40c78129070e09cc2284031800a149400bc6c9018e03841718005002e1814168867b08e207142bf8033013a02ac245803108c222fc062804900de022c0b4800f003a27f42a092c080930b8c07080170cf6071405580310c0a02742458461018a041c36480050bf25b540af829e8063005c238857d0ace031c018831d03ae530a018c017006219ec0e284710afe003400284e50f56190c38f854c806319ec0e280ab091611c42be857f0ace) (q (ReplayFast.packedGroup 6 0x19ec16880090bce122c362809b001a037a03fc35f0a4e50c2027c00700560b8c03f8043048200e2021c3a315c900e602782e28057001c02482e3005600e403f8043009f041c1e280670075010e0ce811508e201c201cc049000e010c01c807100560b8c33d82d106b6149c2f3820d227a00741d482810822069201cc049000e00ac01c404386ea0d94166864f08da1d7c04a86ef003a14d44a685c90d920942015c34b0746188c0378ae50ebe17243278854800f001402482e3018e001c2b2802b061a0e8c311806f15ca0c0c22485c9012a277c29383fd272e034427c808c8057001c2b28049018e1cf401580430cf60b442f3805900b61b14364838d007210ec48887c70ec60d5c09b875704b9010e002802b000e012417180c707fa00e40388eb12776157c4ef801d050e094c1f78525272e034427c403985c6041c01d80970b9100ae003856500920b8c063873d012606740cd802b07fa01c4083803b00ce0f141d480d106fe013c1f781d30cbe1ce40a882808057001c17185650016012433d809105c61b14364838d015e5b542df8106800f012401c80070156002602482d10cf601bc1718107007611c403383c50752083406b80f902921312003c03900de012417180c70e7a1f3c083803b00ce0f141d480d11672022c2ba802b001608b400396d50cbe1d54367935b005211bc07284db0012013c1ab843d024203dc02180fb04ee57c41a88005085a0e3c0bd9702809f024c07c811b06fd00263e782b70012024c07c81a307760382004c357087a016409080f704da0022003c03900de1f3c17181070076019c1e283a90116012400387550e4a150c2924007800a0b8c01c806f020e00ec03383c501a215d400583a901162ce402480c70e7a1d7432f86cf26b6027c1bf937900b203e404a8007190a1c1c04285890e9605e45f6804f189612cc23791d2809f001445a90d4800f00140e791af02fe050c502826f000d00e6002853b00920b8c063873d06ea0dcc1b282cd011602c406b80990b5e4d6c00580a50eaa1b3c01c81cf007e3edc083803b00ce0f140688b3900c601045a896ff092202443a7816118c2119c625914104a900fe0e782a30aad00e600282e30b5e002c024935b059a0d94063873d01da2b94224809500360074af8827f050e3f942a794ef0996034c01f874b022608b401c804e81a70d941ba80d116724c7c0314039800a0b8c005803f0e96034c116803920fe12cc07a8c650faa3172076c2e30b5e002c024935b059a0d941ba80c70e7a041c01d822d00ce0f140688b3900c600ac014846f01ca136c07084530786037c288870681cb39ac73787d51ce1038600280e1243e468c211921881c303842e685db2349038673c8e751bb639ec7178e730e2a1e1468d40df859a025422e801d076a0adc14040a585c602642d7800b00920b3429280a523e6064a06bc0050162031c24584710d921d7437786eb0dda163430b8636816302ac31940a580920b341b2837315ca023404a40898a5e15d2024c049011202c417186c50d6e1acc36486af003216bc1c688bf001602fc04880a501ae022c9be8ae1003d035e1d4802908de348464b81b316f9029604882e3001622fc11a96d526fa022c1d48029014a033205fc601022a0252058c08900920b8c3648107007608d403383c501a215d4052c03d05c5022602483a30c4601bc57283030112026e30183a30e7a1b2460c86ed0315022602486770d92188c02483a30d8a0064171806f15ca180c00585b1061a306445f86370e424df457096d519de022467b4087801605642ac84b0809301240438301089a0254007801d01361b7ca1994ef26f9026e024808706e60c04227844d0ac2025404682e300160264367801915c2026c0528dbd19de36746b18db7045a02b4351878924490296570801905c6002c3ea80f519f202b411687892351026e570801905c6002c6e58cf71ad2368c6e2822d0d4602b426b9224811b0b8c0058c19117e18e4223872126fa5b5404680891a7a353c6aa84851a6e190424a9288811b350c6a48d3b1a8234bc6808641092a03ca044c00518321c8422387d501ea34fc6ab80a51aa1021e02482e3013216bc005809b00920d940458099010e1b3c04682e30b5e02b40588633020e019c04485db0051022673c80891cf502c600c836506e60dd417180c70e7a067401485db014e3644068807315c20d742e2894d0eaa2142056c005015a12cc86e40ad800a5bd2046c2e30b5e002c1b2837500764eec22d802908de033472f8e571cb6396471680d11672018c2ee85db0bca1c4c18f87691caa394c05986e6810f0b8c04c85af00160d9404588bf0eba1c8c046885f0abe4df4b6a80871a6e34743f18d2e810f0014043809d1a4a34a468f8d23014b164424a864124f90276171800b013711bc09e408785c634846a18d410c82021a046c2e3013216bc1b28373018e1cf4083803b046a019c1e280d106ba045c19c808d00f301e473d409986ca0dcc32f88370c690126171806f00e2041c024800b007615d404bc06701a20f12024c04908de00a2043c11706710126037807105c6041c01d8067078a0ea40458b39005603441168229046a021c73c8e6f1cfa125438c808d0cbe0124740408d800a47242ed927c81171994390875c810f0014038806f05c6041c01d8067078a) (ReplayFast.packedGroup 6 0x19b41c682c7004a1bb402a8565002218ec907800880ab00140038025071a0494063813501422f0c0f785350b7a0064327835680a7001401e80c70056005c1e8800709961dbc1f982c7052a155c13e852d04fe1cac02d8645044a10542928005000e18f4316800b081631ac29d813d08de214c0348d6f045a013e3618d94807b001c347803c80931b3c11c403d800e1e8c3ce80c707d61b3c3838239006e017405e803d008b2b9401fc303012900f600382390056005cb6a803990a604f201bc005000e1e74015801700165b544f785f30c720c3404e9316805700140038fc30eda272c2af837300ba007401586ed0f521b3c31c86972cf900ae002873f000e3f0c4e5837506da0d942af801d00ba003c00d876d1d624eec0158425085200d4092876515c20fd414380eb0996018c2bc840a806b1e8c34a83eb0e0d00ae00389cb06e63f0c2af805d0c761cfc1ba836d06ca0074005876d061e005c2ab802b0f461c1c018c68f07d500ae00280071d761d94014801908de00ac674401785c60144367806e802315c42de83e0801b00141f98007800e005c1cf894105c6008c3678017009a0c347db8007073e0d2c07f845f15ca0b8c12d803f18c61584005822700320bd4434809510e60114008800d00da00d486a4011800a135c8678011006a01b200bc017009e5c54362804f05c600e4005804908de005c2ed8007006e00c417186cf13a639d401e84bf0589013e17180390016012423780170bb60b3a01bc2e30072002c024846f001a00da024d72b002f0b8c01c8017027900e6171800700ba00e4230803b0c0202040f9403b8c9218ca01cc0c50b5d005e171800b08de005c01bc03105c6031c003803b1cae397c39f87df1cba0e9c335812b0a4a008c21e8115079900c617180070d9e1b1401d807100470dcc1b2825e802f0b8c008c005010500261b9843c800f0b8c00480070022005c0118d590fca351a011c7e10fc6351200bc0071a4e34a43ef8d208023002400384610022005c319807106ea0d9422c819d0abe04d42b0801b0016008c367802908de033405385db0159008e002800b06ea0d9409a823521da5b545e183932b7606642db4017800a08d423086c50d921acc35b839521da16bca3b80c1001611bc17491ed1bcd00460028009000e031c29d823508c21cfc0088565075e002c119822d002e0e3403d83cd068e0fbc1b28435033a157c22a85210036003c01187090dda083c018857900c600e4346872f0a4a0b8407595eb04c655441e8804908de00dc8d04049809e1b0c0248e12809f385c74187f91c6901263ef86c31c3100e6399866d06925b52018c72d0e624df4015c66d2da9008e06393350e0e2d742924017800a001c004846100220ebc75985650016161c2df85bb012a15dc2b8800f003a016402d801700e20d9403180db01aa008c9dd842f02c1008e003819f0562315c3ef8c54802f00142b2800b018e1cfc3e386c50d920dfc9bc96d507362cd41034011800a07cc319835f04820dd41b286010f8a1b1436483cd0c06006c007801d010e5b5430e815700c603242c683e101aa052a004c03100120b8c1a580070022002c04085650ac209ac22580710046014a008c01700120b8c018834b1f6e0c34003801100a608d4011826b0a76012401c40238046013c0154011800e113cb808011075e3acc038809500aa1b247eb80192daa11ea00bc03100120b8c7db80ff009a165436286cf00ee005c00385c700a6160cb6a82ad23165b5a018c00905c6001c03780732b5a01dc02982350061013e033804e80ef00141718159090e1b3c27a40738d8a01be002971727a9015e0028d9e80ab179c00e8144806300c429d80390056019c024804f809e2f843ef8bde809f1f543ec8bdc80930b8c11682331f6e0f441a583a100aa177c1818063089202cc02787d50fb233846ff8e271c9e0b94199876b0092371a027c2e3045a3edc1e8804f1c561b0c771404f85c608b41198fb707a21f7c7008e291ca2338c1728717066a1da422b804990e2153c54d83b30f0d00e6171822d04663edc1e8834b100220a4033808f074201542ef830308921e5c17280490072015c76b40499daa1b0c71140399f6e0f443e987671c4236e47248717066a153c4388c7b15360eca018c34b04d600c4011c82900ce023a00bc44f00e1002600482e2801b435425990e280132b941d08397000e002411a800d00ce008c2268017005700ac3ea87df1d5900ae75587d91d5d008e5728397074208d400680671d3a2b941cb83a1046a00340338e9b15ca0e5c1d08235001a019c3e98e9f089a005a006c093001a2f645cf8ba517ae08dc3e98b9100222f6a006c44d012600345ee87d917c2005e08a807a801b1f543ef8ba117be2e9c00882371729002600380530012001c69a82ab1a5d00262268ae507420d2c0048197048100260d185c117a215dc0504007800a0b8c0248007269200ac018804f00fe0024006830d06960e8c037830304d611243af9675012a15844ef86ef0e121c8400d800f003a14c431d80e9050e09fc05c84cb002e309c63f8c7118f2300463e8c3518ee31a43b384db0d4608f2006c0090092001c015804f00fe00c417180c70e7a00e408483a901a201cc097857506ea0de4011803b001601dc054846f00f1002602480070056013c03f934905c6))) (q (ReplayFast.packedGroup 6 0xa417180c70002003c101803d005a049400685251a06069c01082430b5e54f403e819507c22a241c1835880170014014800300320b8c0638001001e080c0048007005a076c1e88017082e009414a8123002a59fc70d81cd074a0d7412f80fd0c7a07fc2b2853b001611bc0278d6e802f00140148003018e00040079425001200f4003802d024a1db41fa855f0f9650942af8203003600741d28016803b1adc17d40179c36005c21580c3032e1ef200bc005002e05e42c3847e8037080ca128215042e59fc322801701b210aa008c601280d003e0028003000e1c9c1634009800a000c01e8007005a0494000841b083e031c00482fd284a080c6318094801300140638007083e106c001803d005a04940008ae5073e0bf41014003800e1a5c00380030836000415686e3284a0112001c6cf000e1a5c0028001055a1b1400482e3000e1e8c3f987c30006080c2b4842718d659e425f87828007000415686c50012001c3d187f3001e1f0c17180c70f3a000c13080a30c3600446b080270082124c06e825e80230b8c0638015020a4c02001c005001e000415680070f461fcc00186c500120b8c6df936b0b5e15d46b092030436138c36d801504be46dc03e82ef074a5132007c0070d1e0e32004c2e3018e001c39f8fc3139600ec0118fdb04ce130a000c0010d8a00043648005000e3aec0008009027e0b8c02896d50022003c2148c0317f211bc42b400f800e000400482e300a204fcb6a8011001e006400f400f800a003c0048001000e127c3b98415052a31aa007c001027e1adc00086c500021b240074017800a10542b181788023108420f8409093e05b2007c00500020b8cb6a8051000e3aec1e680bf003a0c745708019023a33bc67885db07a5002600280070012104c21283e502aa031c00082e307a21b143648011004a00b457080510e3e0c74168867b098a11c4293801d2bf202fc3c1874b07ba59e40ca823502b212fc1c088531a5e34b40b58d0e80130014000800700121b140088417004a0064395849f0776003a004c0010012004600280070d8a0b1a004c00902aa000400386eb0e521cac38f87a30856003c1dd801106b60d7a008c2e30d92014409f96d510a60472007c00502aa1d2cafc831d001e0772004c00502aa001c20d80090e96005c008872901ce0e84022800f8036003c07540178d8a0002008c005058e001a004c04d000e10240aa80c700021b1401e80090e3e010c0a74009800a001c00086c5058e00140038ebb081205541a6831b02720c34026841b018e0b8c1e887090e5200240ca8381073e0e840088dc91b5e370c6bc8b9919f2156c11a96288023004400b8b8d1afe0e446d4401787da21c428f8a9b122a2ca45c38ce71b0a08d40814011970a33946b68d711aea156c11a844516510026003840902aa0d3418d81390836000417183d129be0f64043801b012a16c40228c630bbe0e040088017170a339464e8d71035602dc0044017802e2e346768ca5035602d4004401787da21c443c8a9b1ffa2ca464f8b8703e23612008ccb11b5e35e45cc8cf9017606ac004c22d227d0006171813d000a0044000801700560024018803321a243d42ed86cf00be34ba019c5d50f723522018c005129d004600086cf0275000629280170056002400280070d1200cc163871f004a049400880c7027a000401883e10ae214ac030822d00ba0dfc429844d007d00ce00280071d760b1c38f866d004a00f4092836906ce18ec2ba944d07421a2409e8005000e0b1c38f8853045a00c6002962f20f9005600281790e9631aa004c005000e00540928031002e00440048ebb006a1594019813d0d1211bc0508005000e0b1c39587810726177416f84210742039a01ac005007a0d9c003863b019619b2018c525002b001c34b80070f461e7400b802b002200241b38015073a0e8c367875b017a159431c80350d3600c201ac0c70126033c34285c680630014b6a856f027a11bc2ed8cfd1a56348c6868d2519d21a8c0f2921e802b1b3c0188007002e00ac0088009017a5b5400a805d0d1e0e349b585750b7a02540678285081200e200ac005002e00ac008800906ce18e405e96d5000e1e8c3ce80c70d1e048c1f58d4b0e0e421cb90935b019e41bc42984210836442460281e30d462fd2008c005000e1d0437486f50e7a36fc026802d00164d2c30c8d4b1f02038c7a84009800a001c004871f04721b3c1634009800e002420983e5018e00ac00b801500622b84008852d008e162c11285250c5a002c09e846f10a600d472b884f00c900d6005822d20fa12cc25640318d36001a00ac0070012031c00e80150b1602541368fbe802b031c0ea81d315c21e7401a4009800a031c0158017000e00240188ebb002200dc01e80150cda149200ac015004e083cb6d821d0c9e0dfa01ec00511f2001a01bc0050196001a018c00700920024003879d0f460074063802b002e00c438386cf0bd617bc0ea80bd0b165b5404a8d4b0606214c83740318062001a004c0c70056005c003800900b20dd41bc819b012a0b64008879d0f460f5433a85830d9e1c1c11c8089006d0046002819b000e004400280071d76031c002819b00b202541bc800706ba1494163852f0cda1bb49074011852a16142e34009800a00f400380cb000a014c003803d1d76049406380170a4a) (q (ReplayFast.packedGroup 4 0x1c7c00180090c7a08d40288d231a4e192c68e4009800a000c0008fb705c604f4003800909be04ec028819080130014000800702621eca001c005000e00043d9800302620014171813d0006002487a85d50a12000485f851d1f6e001c3d981631cad00260028003219e142400090bf05c604f400387b3093a01d484c86cf0aca0a3487b90dd046a00ba001c0050002001c3d9841715b64adc00482e3027a14742ed8003093a07ac1854009800a05540b0814300823f72001c0010d0e001400380010f661b143198313000a00047db80070f66105c3d682e3027a176c24386e9256e2b6c1a9851d018e000c8688c4b02fe12bc16e810921360724adb892080070b8c09e85db000214747db824e800300140008029000e000c00687a90e4e1ca4005842900120044284800f219d004600285db00d611bc627400f88de312a000c0050052001c001800d0f521ca4000805721f2056c0b290572a7a40ea006c417000d002e00280070006002c39582c6801700140078009000600040039425001632ec64281cf0bf20a541048013001a005470a95690776132c0498152801b001c7e1855f1395002e000800f284a001c005800d00223f0a006c0050052000c00c8009000e105c14a800d027e11bc025400d800a00240018019000e105c14a80250016) (ReplayFast.packedGroup 1 0x60014000829080074364000c005000e0004171813d1f6e105c28e83530f5a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38850 : (runProg 6 (evenMask 217) (s38850,get4 s38850 0) p38850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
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
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h38 h70 h72 h80 h98 h104 h120 h128
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u40 := (R u104 Z2011 104)
  have u103 := (R u120 (R u104 (R u72 Z2047 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2056 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2057 72) 104) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38850 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3341,Z6875,(R u1 Z3 1)⟩,⟨Z930,Z4302,Z7509,Z930⟩,⟨Z1526,(R Z5081 u112 112),Z1526,Z1526⟩,⟨Z2563,Z5585,Z2563,Z2563⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3577,(R (R Z6952 u6 6) u70 70),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1091,Z4450,(R (R Z7758 u98 98) u128 128),Z1091⟩,⟨(R Z1654 u128 128),Z5178,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2748,Z5745,Z2748,Z2748⟩⟩,⟨⟨(R u91 Z554 91),Z3821,(R (R Z7028 u6 6) u70 70),(R u91 Z554 91)⟩,⟨(R u72 Z1235 72),Z4602,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2147,(R Z5333 u112 112),Z2147,Z2147⟩,⟨(R u121 Z2942 121),(R (R (R Z6044 u6 6) u70 70) u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z724,Z4132,Z7349,Z724⟩,⟨Z1394,(R Z4945 u112 112),Z1394,Z1394⟩,⟨(R u101 Z2311 101),(R Z5447 u112 112),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3158,Z6660,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3417,(R (R (R Z6900 u6 6) u70 70) u128 128),(R u65 Z28 65)⟩,⟨(R u91 Z980 91),Z4336,Z7557,(R u91 Z980 91)⟩,⟨Z1542,Z5103,Z1542,Z1542⟩,⟨Z2600,(R Z5635 u112 112),Z2600,Z2600⟩⟩,⟨⟨Z406,Z3633,(R (R Z6969 u6 6) u70 70),Z406⟩,⟨Z1123,Z4492,(R Z7839 u128 128),Z1123⟩,⟨(R (R Z1788 u33 33) u39 39),Z5211,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2806,(R Z5774 u100 100),Z2806,Z2806⟩⟩,⟨⟨Z595,Z3866,Z7083,Z595⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4646,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2197,(R Z5366 u112 112),Z2197,Z2197⟩,⟨(R u121 Z2974 121),(R (R Z6076 u6 6) u70 70),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z772 u80 80),Z4172,(R (R Z7401 u80 80) u98 98),(R Z772 u80 80)⟩,⟨(R u91 Z1426 91),Z4976,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2376 u102 102) u112 112),(R Z5470 u100 100),(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,⟨Z3201,(R (R Z6724 u6 6) u70 70),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3472,(R (R (R Z6917 u6 6) u70 70) u80 80),(R u65 Z69 65)⟩,⟨Z1018,Z4380,Z7636,Z1018⟩,⟨(R u27 Z1566 27),(R Z5131 u112 112),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2650,Z5682,Z2650,Z2650⟩⟩,⟨⟨Z482,Z3718,(R (R Z6987 u6 6) u70 70),Z482⟩,⟨Z1158,(R Z4528 u112 112),Z1158,Z1158⟩,⟨Z1838,Z5255,Z1838,Z1838⟩,⟨(R Z2858 u103 103),Z5804,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z647,Z4058,(R Z7191 u80 80),Z647⟩,⟨Z1348,Z4686,Z1348,Z1348⟩,⟨Z2226,(R Z5397 u112 112),Z2226,Z2226⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6158,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4218,(R Z7441 u80 80),(R Z799 u8 8)⟩,⟨Z1487,(R Z5012 u100 100),Z1487,Z1487⟩,⟨Z2427,Z5497,Z2427,Z2427⟩,⟨Z3237,Z6755,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3536,(R (R (R Z6934 u6 6) u70 70) u80 80),(R u65 Z130 65)⟩,⟨Z1041,Z4416,(R Z7691 u98 98),Z1041⟩,⟨Z1608,(R Z5152 u100 100),Z1608,Z1608⟩,⟨(R u120 Z2680 120),(R Z5716 u100 100),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z505,Z3764,(R (R Z7005 u6 6) u70 70),Z505⟩,⟨Z1200,(R Z4566 u100 100),Z1200,Z1200⟩,⟨(R u121 Z2100 121),Z5310,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2924 57),Z5862,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z681,Z4092,(R Z7254 u98 98),Z681⟩,⟨(R u27 Z1377 27),Z4904,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2242,(R Z5421 u100 100),Z2242,Z2242⟩,⟨Z3102,(R Z6445 u128 128),Z3102,Z3102⟩⟩,⟨⟨Z896,Z4264,(R (R Z7473 u80 80) u128 128),Z896⟩,⟨Z1508,Z5056,Z1508,Z1508⟩,⟨(R Z2460 u40 40),(R Z5545 u100 100),(R Z2460 u40 40),(R Z2460 u40 40)⟩,⟨Z3277,Z6823,Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3355,(R (R Z6887 u6 6) u70 70),(R u1 Z10 1)⟩,⟨Z934,Z4310,(R Z7522 u98 98),Z934⟩,⟨Z1530,Z5086,Z1530,Z1530⟩,⟨Z2574,Z5593,Z2574,Z2574⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3591,(R (R Z6956 u6 6) u70 70),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1095,Z4462,(R Z7764 u98 98),Z1095⟩,⟨(R (R Z1658 u80 80) u128 128),Z5184,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u38 Z2772 38),(R Z5753 u100 100),(R u38 Z2772 38),(R u38 Z2772 38)⟩⟩,⟨⟨Z565,Z3830,(R (R Z7032 u6 6) u70 70),Z565⟩,⟨(R u72 Z1239 72),Z4614,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2159,Z5339,Z2159,Z2159⟩,⟨Z2946,(R (R Z6054 u6 6) u70 70),Z2946,Z2946⟩⟩,⟨⟨Z733,Z4140,(R Z7358 u98 98),Z733⟩,⟨(R u27 Z1398 27),Z4955,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2320 101),Z5453,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3172,Z6704,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3436,(R (R Z6904 u6 6) u70 70),(R u65 Z32 65)⟩,⟨Z995,Z4348,Z7571,Z995⟩,⟨Z1546,Z5109,Z1546,Z1546⟩,⟨Z2623,Z5651,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z441 65),Z3642,(R (R Z6973 u6 6) u70 70),(R u65 Z441 65)⟩,⟨Z1132,Z4504,Z1132,Z1132⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5215 u112 112),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R (R Z2830 u39 39) u53 53) u56 56),(R Z5782 u100 100),(R (R (R Z2830 u39 39) u53 53) u56 56),(R (R (R Z2830 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z607,Z3875,Z7111,Z607⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4654 u112 112),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2203,Z5371,Z2203,Z2203⟩,⟨(R u121 Z2978 121),(R (R Z6090 u6 6) u70 70),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z776,Z4184,(R Z7408 u80 80),Z776⟩,⟨(R u91 Z1430 91),(R Z4992 u100 100),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2381 u102 102) u112 112),Z5475,(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨(R Z3205 u128 128),(R (R Z6728 u6 6) u70 70),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3491,(R (R Z6921 u6 6) u70 70),(R u1 Z90 1)⟩,⟨Z1028,Z4388,(R Z7648 u98 98),Z1028⟩,⟨(R u91 Z1580 91),(R Z5138 u100 100),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2657,(R Z5690 u112 112),Z2657,Z2657⟩⟩,⟨⟨Z489,Z3724,(R (R (R Z6991 u6 6) u70 70) u128 128),Z489⟩,⟨Z1176,Z4536,Z1176,Z1176⟩,⟨(R u101 Z1899 101),(R Z5261 u112 112),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 (R u104 Z2891 104) 120),(R Z5820 u112 112),(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z660,Z4066,(R Z7200 u80 80),Z660⟩,⟨Z1353,Z4698,Z1353,Z1353⟩,⟨Z2230,(R Z5402 u112 112),Z2230,Z2230⟩,⟨Z3069,Z6219,Z3069,Z3069⟩⟩,⟨⟨(R Z803 u8 8),(R Z4228 u112 112),(R (R Z7449 u80 80) u98 98),(R Z803 u8 8)⟩,⟨Z1495,(R Z5020 u100 100),Z1495,Z1495⟩,⟨(R (R Z2433 u103 103) u112 112),Z5507,(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨(R Z3258 u128 128),Z6762,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3547,(R (R (R Z6939 u6 6) u70 70) u80 80),(R Z162 u8 8)⟩,⟨(R (R Z1065 u5 5) u53 53),Z4424,Z7724,(R (R Z1065 u5 5) u53 53)⟩,⟨Z1622,(R Z5158 u112 112),Z1622,Z1622⟩,⟨Z2688,Z5724,Z2688,Z2688⟩⟩,⟨⟨Z509,Z3784,(R (R Z7016 u6 6) u70 70),Z509⟩,⟨Z1206,(R Z4578 u100 100),Z1206,Z1206⟩,⟨Z2112,Z5316,Z2112,Z2112⟩,⟨(R u121 Z2930 121),Z5963,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z690,Z4100,Z7279,Z690⟩,⟨(R u91 Z1381 91),Z4910,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2252,Z5429,Z2252,Z2252⟩,⟨(R u57 Z3112 57),Z6482,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z907,Z4272,(R Z7480 u80 80),Z907⟩,⟨Z1512,Z5061,Z1512,Z1512⟩,⟨(R u121 Z2519 121),(R Z5550 u100 100),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R Z3288 u56 56),Z6836,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3384,(R (R (R Z6891 u6 6) u70 70) u98 98),(R u65 Z20 65)⟩,⟨(R u27 Z945 27),Z4318,(R Z7528 u98 98),(R u27 Z945 27)⟩,⟨Z1534,Z5090,Z1534,Z1534⟩,⟨Z2585,Z5599,Z2585,Z2585⟩⟩,⟨⟨(R u72 Z331 72),Z3604,(R (R Z6960 u6 6) u70 70),(R u72 Z331 72)⟩,⟨Z1100,Z4470,(R Z7793 u128 128),Z1100⟩,⟨(R u38 Z1723 38),Z5192,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u120 Z2783 120),(R Z5760 u100 100),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨Z583,Z3854,(R (R (R Z7036 u6 6) u70 70) u128 128),Z583⟩,⟨(R u120 (R u72 Z1243 72) 120),(R Z4622 u112 112),(R u120 (R u72 Z1243 72) 120),(R u120 (R u72 Z1243 72) 120)⟩,⟨Z2166,Z5355,Z2166,Z2166⟩,⟨(R u57 Z2950 57),(R (R (R Z6062 u6 6) u70 70) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z747,Z4148,Z7379,Z747⟩,⟨(R u27 Z1402 27),(R Z4959 u112 112),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2341,(R Z5457 u112 112),Z2341,Z2341⟩,⟨Z3180,(R (R Z6715 u6 6) u70 70),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3445,(R (R Z6908 u6 6) u70 70),(R u1 Z37 1)⟩,⟨Z1005,Z4360,(R Z7592 u98 98),Z1005⟩,⟨Z1550,Z5115,Z1550,Z1550⟩,⟨Z2639,Z5657,Z2639,Z2639⟩⟩,⟨⟨Z455,Z3649,(R (R Z6978 u6 6) u70 70),Z455⟩,⟨(R Z1144 u70 70),Z4512,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1821,Z5221,Z1821,Z1821⟩,⟨(R u120 Z2836 120),(R Z5789 u112 112),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R Z614 u80 80),Z3881,(R Z7134 u98 98),(R Z614 u80 80)⟩,⟨Z1324,(R Z4666 u112 112),Z1324,Z1324⟩,⟨Z2217,(R Z5376 u100 100),Z2217,Z2217⟩,⟨(R u121 Z2982 121),(R (R (R Z6098 u6 6) u70 70) u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z783,Z4194,(R (R Z7422 u80 80) u128 128),Z783⟩,⟨Z1469,Z4996,Z1469,Z1469⟩,⟨Z2392,(R Z5481 u112 112),Z2392,Z2392⟩,⟨Z3209,Z6735,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3512,(R (R Z6926 u6 6) u70 70),(R u65 Z115 65)⟩,⟨Z1032,(R Z4396 u112 112),Z7656,Z1032⟩,⟨(R u91 Z1590 91),Z5142,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2667,Z5706,Z2667,Z2667⟩⟩,⟨⟨Z496,Z3752,(R (R (R Z6996 u6 6) u70 70) u98 98),Z496⟩,⟨Z1190,Z4548,Z1190,Z1190⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R Z5269 u100 100),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u120 (R u104 Z2901 104) 120),(R Z5841 u112 112),(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨Z669,Z4076,Z7209,Z669⟩,⟨Z1357,Z4706,Z1357,Z1357⟩,⟨Z2234,Z5407,Z2234,Z2234⟩,⟨Z3076,(R Z6336 u80 80),Z3076,Z3076⟩⟩,⟨⟨(R u65 Z866 65),Z4246,(R Z7454 u80 80),(R u65 Z866 65)⟩,⟨Z1500,(R Z5029 u112 112),Z1500,Z1500⟩,⟨Z2441,(R Z5525 u112 112),Z2441,Z2441⟩,⟨Z3263,(R Z6796 u98 98),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3563,(R (R (R Z6943 u6 6) u70 70) u80 80),(R Z166 u8 8)⟩,⟨Z1072,(R Z4432 u100 100),(R Z7736 u98 98),Z1072⟩,⟨Z1627,(R Z5165 u112 112),Z1627,Z1627⟩,⟨(R u101 Z2732 101),Z5731,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3792,(R (R Z7020 u6 6) u70 70),(R u27 Z518 27)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4586 u100 100),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2132,Z5321,Z2132,Z2132⟩,⟨(R u121 Z2934 121),Z6018,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z704,Z4114,(R Z7302 u80 80),Z704⟩,⟨(R u91 Z1385 91),Z4925,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2270 u100 100) u112 112),Z5434,(R (R Z2270 u100 100) u112 112),(R (R Z2270 u100 100) u112 112)⟩,⟨(R u121 Z3137 121),(R Z6542 u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z918,Z4280,(R (R Z7487 u80 80) u128 128),Z918⟩,⟨Z1516,Z5072,Z1516,Z1516⟩,⟨(R u121 Z2532 121),(R Z5569 u112 112),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3321,(R Z6845 u98 98),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3390,(R (R Z6896 u6 6) u70 70),(R u65 Z24 65)⟩,⟨(R u91 Z970 91),Z4326,Z7552,(R u91 Z970 91)⟩,⟨Z1538,(R Z5095 u112 112),Z1538,Z1538⟩,⟨(R Z2591 u98 98),Z5606,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3616,(R (R Z6965 u6 6) u70 70),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1108,Z4480,(R Z7829 u128 128),Z1108⟩,⟨Z1765,(R Z5198 u100 100),Z1765,Z1765⟩,⟨(R u120 Z2792 120),(R (R Z5769 u100 100) u112 112),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z589,Z3861,(R (R Z7072 u80 80) u98 98),Z589⟩,⟨(R u120 (R u72 Z1247 72) 120),Z4638,(R u120 (R u72 Z1247 72) 120),(R u120 (R u72 Z1247 72) 120)⟩,⟨Z2170,Z5361,Z2170,Z2170⟩,⟨(R u57 Z2954 57),(R (R Z6068 u6 6) u70 70),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z766,(R Z4164 u112 112),Z7388,Z766⟩,⟨(R u91 Z1422 91),Z4965,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2361,Z5463,Z2361,Z2361⟩,⟨Z3184,(R (R Z6719 u6 6) u70 70),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3460,(R (R Z6913 u6 6) u70 70),(R u1 Z44 1)⟩,⟨Z1012,Z4368,Z7618,Z1012⟩,⟨(R u27 Z1558 27),Z5125,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2645,Z5662,Z2645,Z2645⟩⟩,⟨⟨Z475,Z3708,(R (R (R Z6982 u6 6) u70 70) u98 98),Z475⟩,⟨Z1148,Z4520,Z1148,Z1148⟩,⟨Z1828,Z5236,Z1828,Z1828⟩,⟨Z2843,(R Z5797 u112 112),Z2843,Z2843⟩⟩,⟨⟨Z618,Z3891,Z7182,Z618⟩,⟨Z1331,Z4674,Z1331,Z1331⟩,⟨Z2222,(R Z5381 u100 100),Z2222,Z2222⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6122,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z790,Z4206,(R (R Z7433 u80 80) u128 128),Z790⟩,⟨Z1477,(R Z5002 u100 100),Z1477,Z1477⟩,⟨(R Z2407 u39 39),(R Z5491 u112 112),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3219,Z6748,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3519,(R (R Z6930 u6 6) u70 70),(R u65 Z125 65)⟩,⟨Z1037,Z4404,Z7673,Z1037⟩,⟨(R u91 Z1597 91),Z5147,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u120 Z2674 120),(R Z5711 u100 100),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨Z500,Z3758,(R (R (R (R Z7000 u6 6) u70 70) u98 98) u128 128),Z500⟩,⟨Z1196,(R Z4556 u100 100),Z1196,Z1196⟩,⟨Z2064,Z5283,Z2064,Z2064⟩,⟨(R u57 Z2916 57),(R Z5852 u112 112),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z674,(R Z4084 u100 100),Z7242,Z674⟩,⟨(R u27 Z1368 27),Z4726,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2238,Z5415,Z2238,Z2238⟩,⟨Z3098,Z6390,Z3098,Z3098⟩⟩,⟨⟨Z878,Z4256,(R Z7469 u80 80),Z878⟩,⟨Z1504,(R Z5040 u112 112),Z1504,Z1504⟩,⟨Z2448,(R Z5532 u100 100),Z2448,Z2448⟩,⟨Z3270,Z6806,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3569,(R (R Z6947 u6 6) u70 70),(R u72 Z178 72)⟩,⟨Z1081,(R Z4442 u112 112),(R Z7751 u98 98),Z1081⟩,⟨Z1631,(R Z5173 u112 112),Z1631,Z1631⟩,⟨(R u101 Z2740 101),(R Z5736 u112 112),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3811,(R (R Z7024 u6 6) u70 70),(R u91 Z544 91)⟩,⟨(R u72 Z1230 72),(R Z4594 u112 112),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2140,Z5326,Z2140,Z2140⟩,⟨(R u121 Z2938 121),(R (R Z6030 u6 6) u70 70),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z4122,Z7337,(R (R Z719 u70 70) u80 80)⟩,⟨(R u91 Z1390 91),Z4937,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2275 u100 100) u112 112),Z5442,(R (R Z2275 u100 100) u112 112),(R (R Z2275 u100 100) u112 112)⟩,⟨(R u121 Z3144 121),Z6586,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z923,Z4290,Z7495,Z923⟩,⟨Z1520,Z5077,Z1520,Z1520⟩,⟨Z2554,Z5574,Z2554,Z2554⟩,⟨Z3333,Z6866,Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3351,(R (R Z6884 u6 6) u70 70),(R u1 Z5 1)⟩,⟨Z931,Z4304,Z7510,Z931⟩,⟨Z1527,Z5082,Z1527,Z1527⟩,⟨Z2565,Z5587,Z2565,Z2565⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3578,(R (R Z6953 u6 6) u70 70),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1092,Z4452,(R Z7760 u98 98),Z1092⟩,⟨(R (R Z1655 u80 80) u128 128),Z5180,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2753,Z5750,Z2753,Z2753⟩⟩,⟨⟨(R u91 Z555 91),Z3823,(R (R Z7029 u6 6) u70 70),(R u91 Z555 91)⟩,⟨(R u120 Z1236 120),Z4604,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2150,Z5335,Z2150,Z2150⟩,⟨(R u121 Z2943 121),(R (R Z6046 u6 6) u70 70),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z725,Z4134,(R Z7353 u98 98),Z725⟩,⟨(R u27 Z1395 27),Z4946,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2313 101),Z5448,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3160,Z6692,Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3432,(R (R Z6901 u6 6) u70 70),(R u65 Z29 65)⟩,⟨(R u91 Z982 91),(R Z4342 u112 112),(R Z7563 u128 128),(R u91 Z982 91)⟩,⟨Z1543,Z5106,Z1543,Z1543⟩,⟨Z2616,(R Z5636 u112 112),Z2616,Z2616⟩⟩,⟨⟨(R u1 Z411 1),Z3637,(R (R (R Z6970 u6 6) u70 70) u128 128),(R u1 Z411 1)⟩,⟨Z1126,Z4494,Z7843,Z1126⟩,⟨Z1811,(R Z5212 u100 100),Z1811,Z1811⟩,⟨Z2824,(R Z5776 u100 100),Z2824,Z2824⟩⟩,⟨⟨Z600,Z3868,Z7093,Z600⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4648,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2198,Z5367,Z2198,Z2198⟩,⟨(R u121 Z2975 121),(R (R Z6080 u6 6) u70 70),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4178,(R Z7405 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1427 91),Z4979,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2377 u102 102) u112 112),(R Z5471 u100 100),(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,⟨Z3202,(R (R Z6725 u6 6) u70 70),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3473,(R (R Z6918 u6 6) u70 70),(R (R Z87 u70 70) u98 98)⟩,⟨Z1019,(R Z4382 u100 100),Z7640,Z1019⟩,⟨(R u27 Z1570 27),Z5133,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2651,Z5684,Z2651,Z2651⟩⟩,⟨⟨Z485,Z3719,(R (R Z6988 u6 6) u70 70),Z485⟩,⟨Z1160,Z4530,Z1160,Z1160⟩,⟨(R Z1843 u40 40),Z5256,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u120 Z2886 120),Z5805,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z648,Z4060,(R (R Z7192 u80 80) u98 98),Z648⟩,⟨Z1350,Z4688,Z1350,Z1350⟩,⟨Z2227,(R Z5398 u112 112),Z2227,Z2227⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6162,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z800,Z4222,(R (R Z7444 u80 80) u98 98),Z800⟩,⟨Z1488,(R Z5013 u100 100),Z1488,Z1488⟩,⟨(R (R Z2429 u103 103) u112 112),Z5498,(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,⟨Z3251,Z6758,Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z141,Z3539,(R (R (R Z6935 u6 6) u70 70) u80 80),Z141⟩,⟨Z1042,Z4418,(R Z7693 u98 98),Z1042⟩,⟨Z1614,(R Z5154 u100 100),Z1614,Z1614⟩,⟨Z2682,(R Z5718 u112 112),Z2682,Z2682⟩⟩,⟨⟨Z506,Z3776,(R (R Z7006 u6 6) u70 70),Z506⟩,⟨Z1201,(R Z4568 u100 100),Z1201,Z1201⟩,⟨(R u121 Z2102 121),Z5311,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2925 57),Z5872,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z683,(R Z4094 u112 112),Z7272,Z683⟩,⟨(R u91 Z1378 91),Z4905,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2243,(R Z5424 u112 112),Z2243,Z2243⟩,⟨(R Z3103 u128 128),(R Z6454 u98 98),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z898,Z4266,(R Z7474 u80 80),Z898⟩,⟨Z1509,Z5057,Z1509,Z1509⟩,⟨Z2488,(R Z5546 u100 100),Z2488,Z2488⟩,⟨Z3280,Z6826,Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3357,(R (R Z6888 u6 6) u70 70),(R u1 Z15 1)⟩,⟨Z935,Z4312,(R Z7525 u98 98),Z935⟩,⟨Z1531,Z5087,Z1531,Z1531⟩,⟨Z2578,Z5595,Z2578,Z2578⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3593,(R (R Z6957 u6 6) u70 70),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1096,Z4464,(R (R Z7765 u98 98) u128 128),Z1096⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5185,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2775 u53 53) u56 56),(R (R Z5754 u100 100) u112 112),(R (R Z2775 u53 53) u56 56),(R (R Z2775 u53 53) u56 56)⟩⟩,⟨⟨Z576,Z3835,(R (R (R Z7033 u6 6) u70 70) u128 128),Z576⟩,⟨(R u120 Z1240 120),Z4616,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2162,Z5340,Z2162,Z2162⟩,⟨(R u57 Z2947 57),(R (R Z6056 u6 6) u70 70),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z735,Z4142,(R Z7359 u98 98),Z735⟩,⟨(R u27 Z1399 27),(R Z4956 u100 100),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2322 101),(R Z5454 u100 100),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3173,(R Z6710 u128 128),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3437,(R (R Z6905 u6 6) u70 70),(R u65 Z33 65)⟩,⟨Z999,Z4350,Z7572,Z999⟩,⟨Z1547,Z5112,Z1547,Z1547⟩,⟨Z2626,Z5652,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z443 65),Z3644,(R (R Z6975 u6 6) u70 70),(R u65 Z443 65)⟩,⟨Z1136,Z4506,Z1136,Z1136⟩,⟨(R Z1815 u100 100),Z5216,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2831 u39 39) u56 56),(R Z5786 u100 100),(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨Z611,Z3876,Z7113,Z611⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4656 u112 112),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2205,Z5372,Z2205,Z2205⟩,⟨(R u121 Z2979 121),(R (R Z6092 u6 6) u70 70),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z778,Z4186,(R Z7411 u80 80),Z778⟩,⟨Z1447,Z4993,Z1447,Z1447⟩,⟨Z2382,Z5478,Z2382,Z2382⟩,⟨(R Z3206 u128 128),(R (R Z6729 u6 6) u70 70),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3508,(R (R (R Z6922 u6 6) u70 70) u98 98),(R u1 Z91 1)⟩,⟨Z1029,Z4390,(R Z7649 u98 98),Z1029⟩,⟨(R u91 Z1584 91),Z5139,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2661,Z5695,Z2661,Z2661⟩⟩,⟨⟨Z491,Z3725,(R (R (R Z6992 u6 6) u70 70) u98 98),Z491⟩,⟨Z1186,Z4542,Z1186,Z1186⟩,⟨(R u101 Z1901 101),Z5262,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2892 120),(R Z5821 u112 112),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z665,Z4068,Z7204,Z665⟩,⟨Z1354,Z4700,Z1354,Z1354⟩,⟨Z2231,Z5403,Z2231,Z2231⟩,⟨Z3073,(R Z6234 u80 80),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z836 1),Z4230,(R (R Z7450 u80 80) u98 98),(R u1 Z836 1)⟩,⟨Z1496,Z5021,Z1496,Z1496⟩,⟨(R Z2434 u103 103),Z5508,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R Z3259 u128 128),Z6775,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3548,(R (R (R Z6940 u6 6) u70 70) u80 80),(R Z163 u8 8)⟩,⟨(R (R Z1066 u5 5) u53 53),Z4426,Z7727,(R (R Z1066 u5 5) u53 53)⟩,⟨Z1623,Z5159,Z1623,Z1623⟩,⟨(R u120 Z2691 120),(R Z5725 u112 112),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z510,Z3786,(R (R Z7017 u6 6) u70 70),Z510⟩,⟨Z1212,(R Z4580 u100 100),Z1212,Z1212⟩,⟨Z2117,(R Z5317 u100 100),Z2117,Z2117⟩,⟨(R u121 Z2931 121),Z5993,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z694,Z4102,Z7280,Z694⟩,⟨(R u91 Z1382 91),(R Z4911 u100 100),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2253,Z5430,Z2253,Z2253⟩,⟨(R u57 Z3118 57),Z6486,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z909,(R Z4274 u100 100),(R Z7483 u80 80),Z909⟩,⟨Z1513,Z5062,Z1513,Z1513⟩,⟨(R u121 Z2523 121),(R Z5552 u112 112),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R Z3289 u56 56),(R Z6839 u98 98),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,(R (R Z6892 u6 6) u70 70),(R u65 Z21 65)⟩,⟨(R u27 Z954 27),Z4320,(R Z7529 u98 98),(R u27 Z954 27)⟩,⟨Z1535,Z5091,Z1535,Z1535⟩,⟨(R Z2588 u98 98),(R Z5601 u112 112),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R u72 Z334 72),Z3613,(R (R (R Z6961 u6 6) u70 70) u98 98),(R u72 Z334 72)⟩,⟨Z1102,Z4472,Z7818,Z1102⟩,⟨(R u38 Z1724 38),Z5193,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2784,(R (R Z5761 u100 100) u112 112),Z2784,Z2784⟩⟩,⟨⟨Z586,Z3858,Z7056,Z586⟩,⟨(R u72 Z1244 72),(R Z4624 u112 112),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R Z2167 u98 98),(R Z5356 u112 112),(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R u57 Z2951 57),(R (R (R Z6063 u6 6) u70 70) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z761,Z4154,Z7383,Z761⟩,⟨(R u27 Z1403 27),Z4960,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2342,Z5458,Z2342,Z2342⟩,⟨Z3181,(R (R (R Z6716 u6 6) u70 70) u80 80),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3449,(R (R Z6910 u6 6) u70 70),(R u1 Z38 1)⟩,⟨Z1006,Z4362,(R Z7593 u98 98),Z1006⟩,⟨Z1551,Z5116,Z1551,Z1551⟩,⟨Z2641,Z5658,Z2641,Z2641⟩⟩,⟨⟨Z459,Z3651,(R (R Z6979 u6 6) u70 70),Z459⟩,⟨(R Z1145 u70 70),(R Z4514 u100 100),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1822,Z5223,Z1822,Z1822⟩,⟨(R u120 Z2837 120),Z5793,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z615,Z3882,(R Z7135 u98 98),Z615⟩,⟨Z1328,(R Z4668 u112 112),Z1328,Z1328⟩,⟨Z2219,(R Z5377 u100 100),Z2219,Z2219⟩,⟨Z2998,(R (R (R Z6100 u6 6) u70 70) u128 128),Z2998,Z2998⟩⟩,⟨⟨Z784,Z4198,(R (R Z7424 u80 80) u98 98),Z784⟩,⟨Z1470,Z4997,Z1470,Z1470⟩,⟨Z2401,Z5487,Z2401,Z2401⟩,⟨(R Z3210 u128 128),Z6736,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3514,(R (R Z6927 u6 6) u70 70),(R u65 Z116 65)⟩,⟨Z1034,Z4398,Z7667,Z1034⟩,⟨(R u91 Z1591 91),Z5143,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2670 u56 56),(R Z5708 u100 100),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z497,Z3754,(R (R (R Z6997 u6 6) u70 70) u98 98),Z497⟩,⟨Z1193,Z4550,Z1193,Z1193⟩,⟨(R u38 (R u37 Z1910 37) 38),(R (R Z5270 u100 100) u112 112),(R u38 (R u37 Z1910 37) 38),(R u38 (R u37 Z1910 37) 38)⟩,⟨(R u120 (R u104 Z2904 104) 120),(R Z5845 u112 112),(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨Z670,Z4078,Z7211,Z670⟩,⟨Z1358,Z4708,Z1358,Z1358⟩,⟨Z2235,Z5409,Z2235,Z2235⟩,⟨Z3077,(R Z6342 u80 80),Z3077,Z3077⟩⟩,⟨⟨(R u65 Z868 65),Z4250,(R Z7456 u80 80),(R u65 Z868 65)⟩,⟨Z1501,Z5033,Z1501,Z1501⟩,⟨Z2442,Z5526,Z2442,Z2442⟩,⟨Z3265,Z6799,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3564,(R (R (R Z6944 u6 6) u70 70) u80 80),(R Z167 u8 8)⟩,⟨Z1075,Z4434,(R Z7737 u98 98),Z1075⟩,⟨Z1628,Z5170,Z1628,Z1628⟩,⟨(R u101 Z2734 101),(R Z5732 u112 112),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3793,(R (R (R Z7021 u6 6) u70 70) u128 128),(R u27 Z522 27)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4588 u100 100),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2135,Z5322,Z2135,Z2135⟩,⟨(R u121 Z2935 121),Z6022,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z707,Z4116,(R Z7304 u80 80),Z707⟩,⟨(R u91 Z1387 91),Z4926,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2271 u100 100) u112 112),(R Z5436 u112 112),(R (R Z2271 u100 100) u112 112),(R (R Z2271 u100 100) u112 112)⟩,⟨(R u121 Z3138 121),(R Z6544 u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z920,Z4282,Z7489,Z920⟩,⟨Z1517,Z5073,Z1517,Z1517⟩,⟨Z2537,(R Z5570 u112 112),Z2537,Z2537⟩,⟨Z3325,Z6851,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3412,(R (R Z6897 u6 6) u70 70),(R u65 Z25 65)⟩,⟨(R u91 Z971 91),Z4328,Z7553,(R u91 Z971 91)⟩,⟨Z1539,Z5099,Z1539,Z1539⟩,⟨(R Z2592 u98 98),Z5607,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z3619,(R (R Z6966 u6 6) u70 70),(R u104 (R u72 Z389 72) 104)⟩,⟨Z1110,Z4482,Z7833,Z1110⟩,⟨Z1773,Z5208,Z1773,Z1773⟩,⟨(R u120 Z2794 120),(R (R Z5771 u100 100) u112 112),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z590,Z3862,(R Z7076 u80 80),Z590⟩,⟨Z1254,Z4640,Z1254,Z1254⟩,⟨Z2175,Z5362,Z2175,Z2175⟩,⟨(R u57 Z2955 57),(R (R Z6073 u6 6) u70 70),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z768,Z4166,Z7389,Z768⟩,⟨(R u91 Z1423 91),Z4967,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2362,(R Z5465 u100 100),Z2362,Z2362⟩,⟨Z3192,(R (R Z6720 u6 6) u70 70),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3469,(R (R Z6914 u6 6) u70 70),(R u1 Z45 1)⟩,⟨Z1013,Z4370,(R Z7622 u128 128),Z1013⟩,⟨(R u27 Z1559 27),Z5126,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2646,(R Z5671 u100 100),Z2646,Z2646⟩⟩,⟨⟨Z478,Z3712,(R (R Z6983 u6 6) u70 70),Z478⟩,⟨Z1151,Z4522,Z1151,Z1151⟩,⟨Z1832,Z5247,Z1832,Z1832⟩,⟨Z2845,(R Z5799 u112 112),Z2845,Z2845⟩⟩,⟨⟨Z621,Z4050,Z7183,Z621⟩,⟨Z1344,Z4676,Z1344,Z1344⟩,⟨Z2223,(R Z5383 u112 112),Z2223,Z2223⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6130 u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z793,Z4210,(R (R Z7434 u80 80) u98 98),Z793⟩,⟨Z1481,(R Z5005 u112 112),Z1481,Z1481⟩,⟨Z2420,(R Z5492 u112 112),Z2420,Z2420⟩,⟨Z3221,Z6750,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3521,(R (R (R Z6931 u6 6) u70 70) u128 128),(R u65 Z126 65)⟩,⟨Z1038,Z4410,Z7674,Z1038⟩,⟨(R u91 Z1598 91),(R Z5148 u100 100),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2675,(R Z5712 u100 100),Z2675,Z2675⟩⟩,⟨⟨Z501,Z3760,(R (R Z7002 u6 6) u70 70),Z501⟩,⟨Z1197,(R Z4558 u100 100),Z1197,Z1197⟩,⟨(R u57 Z2067 57),(R Z5295 u112 112),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2917 57),Z5854,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z675,Z4086,(R Z7250 u98 98),Z675⟩,⟨(R u27 Z1372 27),Z4728,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2239,Z5416,Z2239,Z2239⟩,⟨(R Z3099 u128 128),Z6402,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z883,Z4258,(R Z7470 u80 80),Z883⟩,⟨Z1505,(R Z5041 u112 112),Z1505,Z1505⟩,⟨Z2451,(R Z5535 u112 112),Z2451,Z2451⟩,⟨Z3271,Z6809,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3570,(R (R Z6948 u6 6) u70 70),(R u72 Z179 72)⟩,⟨Z1083,(R Z4444 u112 112),(R Z7754 u98 98),Z1083⟩,⟨Z1632,(R Z5175 u112 112),Z1632,Z1632⟩,⟨(R u101 Z2742 101),(R Z5737 u112 112),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3817,(R (R Z7025 u6 6) u70 70),(R u91 Z546 91)⟩,⟨(R u120 Z1231 120),(R Z4596 u112 112),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2141,Z5328,Z2141,Z2141⟩,⟨(R u121 Z2939 121),(R (R Z6032 u6 6) u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4126,Z7338,(R (R Z721 u70 70) u80 80)⟩,⟨(R u91 Z1391 91),Z4940,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2304 101),Z5443,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3149 121),Z6588,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z924,Z4292,Z7499,Z924⟩,⟨Z1521,(R Z5078 u100 100),Z1521,Z1521⟩,⟨Z2557,Z5575,Z2557,Z2557⟩,⟨Z3335,Z6870,Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3352,(R (R Z6885 u6 6) u70 70),(R u1 Z6 1)⟩,⟨Z932,Z4306,(R Z7512 u98 98),Z932⟩,⟨Z1528,Z5083,Z1528,Z1528⟩,⟨Z2568,Z5590,Z2568,Z2568⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3579,(R (R Z6954 u6 6) u70 70),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1093,Z4458,(R (R Z7762 u98 98) u128 128),Z1093⟩,⟨(R (R Z1656 u80 80) u128 128),Z5181,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u38 Z2770 38),Z5751,(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u91 Z557 91),Z3824,(R (R (R Z7030 u6 6) u70 70) u128 128),(R u91 Z557 91)⟩,⟨(R u120 (R u72 Z1237 72) 120),Z4610,(R u120 (R u72 Z1237 72) 120),(R u120 (R u72 Z1237 72) 120)⟩,⟨Z2155,Z5337,Z2155,Z2155⟩,⟨(R u121 Z2944 121),(R (R Z6050 u6 6) u70 70),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z726,Z4136,(R Z7356 u98 98),Z726⟩,⟨(R u27 Z1396 27),Z4953,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2316 101),Z5451,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3161,Z6694,Z3161,Z3161⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3433,(R (R (R Z6902 u6 6) u70 70) u80 80),(R u65 Z30 65)⟩,⟨Z985,(R Z4344 u112 112),Z7564,Z985⟩,⟨Z1544,Z5107,Z1544,Z1544⟩,⟨Z2618,(R Z5637 u112 112),Z2618,Z2618⟩⟩,⟨⟨(R u65 Z434 65),Z3639,(R (R Z6971 u6 6) u70 70),(R u65 Z434 65)⟩,⟨Z1128,Z4496,Z7846,Z1128⟩,⟨(R (R Z1812 u100 100) u103 103),Z5213,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R (R (R Z2827 u39 39) u53 53) u56 56),(R Z5778 u100 100),(R (R (R Z2827 u39 39) u53 53) u56 56),(R (R (R Z2827 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z605,Z3873,(R Z7097 u98 98),Z605⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4650 u112 112),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2200,Z5368,Z2200,Z2200⟩,⟨(R u121 Z2976 121),(R (R Z6086 u6 6) u70 70),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z774 u80 80),Z4180,(R Z7406 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1428 91),(R Z4984 u112 112),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2379 u102 102) u112 112),(R Z5472 u100 100),(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,⟨Z3203,(R (R Z6726 u6 6) u70 70),Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z88,Z3475,(R (R Z6919 u6 6) u70 70),Z88⟩,⟨Z1021,(R Z4384 u100 100),(R Z7643 u98 98),Z1021⟩,⟨(R u27 Z1571 27),Z5135,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2655,(R Z5687 u112 112),Z2655,Z2655⟩⟩,⟨⟨Z486,Z3721,(R (R Z6989 u6 6) u70 70),Z486⟩,⟨Z1164,Z4532,Z1164,Z1164⟩,⟨(R Z1844 u40 40),(R Z5258 u100 100),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u120 (R u104 Z2888 104) 120),Z5814,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨Z650,Z4062,(R Z7197 u80 80),Z650⟩,⟨Z1351,Z4690,Z1351,Z1351⟩,⟨Z2228,(R Z5400 u112 112),Z2228,Z2228⟩,⟨Z3052,Z6179,Z3052,Z3052⟩⟩,⟨⟨(R Z801 u8 8),Z4224,(R (R Z7446 u80 80) u98 98),(R Z801 u8 8)⟩,⟨Z1493,(R (R Z5014 u100 100) u112 112),Z1493,Z1493⟩,⟨(R (R Z2430 u103 103) u112 112),Z5501,(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,⟨Z3252,Z6759,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z149,Z3545,(R (R (R (R Z6936 u6 6) u70 70) u80 80) u98 98),Z149⟩,⟨Z1044,Z4420,(R Z7694 u98 98),Z1044⟩,⟨Z1620,(R Z5155 u100 100),Z1620,Z1620⟩,⟨(R u120 Z2684 120),Z5722,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z507,Z3780,(R (R Z7007 u6 6) u70 70),Z507⟩,⟨Z1202,(R Z4570 u100 100),Z1202,Z1202⟩,⟨(R u121 Z2106 121),Z5314,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2926 57),(R (R Z5954 u6 6) u70 70),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z684,(R Z4096 u112 112),Z7276,Z684⟩,⟨(R u91 Z1379 91),Z4906,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2245,Z5426,Z2245,Z2245⟩,⟨Z3105,Z6458,Z3105,Z3105⟩⟩,⟨⟨Z901,Z4268,(R Z7475 u80 80),Z901⟩,⟨Z1510,Z5058,Z1510,Z1510⟩,⟨(R u57 Z2490 57),(R Z5548 u100 100),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3283,Z6827,Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3359,(R (R Z6889 u6 6) u70 70),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z936,Z4314,(R Z7526 u98 98),Z936⟩,⟨Z1532,Z5088,Z1532,Z1532⟩,⟨Z2580,Z5596,Z2580,Z2580⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3598,(R (R (R Z6958 u6 6) u70 70) u128 128),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1097,Z4466,Z7783,Z1097⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5190,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u120 Z2780 120),(R Z5758 u100 100),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z578,Z3837,(R (R Z7034 u6 6) u70 70),Z578⟩,⟨(R u72 Z1241 72),Z4618,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R Z2164 u98 98),Z5341,(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨(R u57 Z2948 57),(R (R Z6058 u6 6) u70 70),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z737,Z4144,Z7366,Z737⟩,⟨(R u27 Z1400 27),Z4957,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2325,Z5455,Z2325,Z2325⟩,⟨Z3174,(R (R Z6713 u6 6) u70 70),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3441,(R (R Z6906 u6 6) u70 70),(R u65 Z34 65)⟩,⟨Z1001,Z4352,Z7575,Z1001⟩,⟨Z1548,Z5113,Z1548,Z1548⟩,⟨Z2630,(R Z5653 u100 100),Z2630,Z2630⟩⟩,⟨⟨(R u65 Z447 65),Z3645,(R (R Z6976 u6 6) u70 70),(R u65 Z447 65)⟩,⟨Z1139,Z4508,Z1139,Z1139⟩,⟨(R Z1817 u103 103),Z5219,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2833 120),(R Z5787 u100 100),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R Z612 u80 80),Z3879,(R Z7132 u98 98),(R Z612 u80 80)⟩,⟨Z1307,(R Z4662 u112 112),Z1307,Z1307⟩,⟨Z2207,(R Z5373 u100 100),Z2207,Z2207⟩,⟨(R u121 Z2980 121),(R (R Z6094 u6 6) u70 70),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z780,Z4188,(R Z7417 u80 80),Z780⟩,⟨Z1455,Z4994,Z1455,Z1455⟩,⟨Z2388,Z5479,Z2388,Z2388⟩,⟨(R Z3207 u128 128),(R (R (R Z6730 u6 6) u70 70) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3509,(R (R Z6923 u6 6) u70 70),(R u1 Z92 1)⟩,⟨Z1030,Z4392,(R Z7650 u98 98),Z1030⟩,⟨(R u91 Z1585 91),Z5140,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2662,Z5699,Z2662,Z2662⟩⟩,⟨⟨Z492,Z3729,(R (R (R Z6994 u6 6) u70 70) u98 98),Z492⟩,⟨Z1188,Z4544,Z1188,Z1188⟩,⟨(R u101 Z1902 101),Z5265,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z5829,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨Z666,Z4070,(R Z7205 u98 98),Z666⟩,⟨Z1355,Z4702,Z1355,Z1355⟩,⟨Z2232,Z5405,Z2232,Z2232⟩,⟨Z3074,Z6276,Z3074,Z3074⟩⟩,⟨⟨(R u65 Z859 65),Z4234,(R (R Z7451 u80 80) u98 98),(R u65 Z859 65)⟩,⟨Z1498,(R Z5022 u112 112),Z1498,Z1498⟩,⟨Z2438,Z5509,Z2438,Z2438⟩,⟨(R Z3260 u128 128),(R Z6787 u80 80),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3550,(R (R (R Z6941 u6 6) u70 70) u80 80),(R Z164 u8 8)⟩,⟨Z1069,Z4428,(R Z7734 u98 98),Z1069⟩,⟨Z1625,Z5162,Z1625,Z1625⟩,⟨(R Z2697 u100 100),Z5729,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z511,Z3787,(R (R Z7018 u6 6) u70 70),Z511⟩,⟨(R Z1222 u8 8),(R Z4582 u100 100),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2128,Z5318,Z2128,Z2128⟩,⟨(R u121 Z2932 121),Z6012,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z697 u6 6),Z4110,(R Z7294 u80 80),(R Z697 u6 6)⟩,⟨(R u91 Z1383 91),(R Z4914 u112 112),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2259,Z5431,Z2259,Z2259⟩,⟨(R u121 Z3132 121),Z6516,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z910,(R Z4276 u100 100),(R (R Z7485 u80 80) u128 128),Z910⟩,⟨Z1514,Z5065,Z1514,Z1514⟩,⟨(R u121 Z2525 121),Z5557,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R Z3290 u56 56),(R Z6842 u98 98),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3386,(R (R Z6894 u6 6) u70 70),(R u65 Z22 65)⟩,⟨(R u91 Z964 91),Z4322,(R (R Z7530 u98 98) u128 128),(R u91 Z964 91)⟩,⟨Z1536,(R Z5092 u100 100),Z1536,Z1536⟩,⟨Z2589,Z5602,Z2589,Z2589⟩⟩,⟨⟨(R Z352 u103 103),Z3614,(R (R Z6962 u6 6) u70 70),(R Z352 u103 103)⟩,⟨Z1104,(R Z4474 u100 100),Z7819,Z1104⟩,⟨Z1726,Z5196,Z1726,Z1726⟩,⟨Z2788,(R Z5765 u100 100),Z2788,Z2788⟩⟩,⟨⟨Z587,Z3859,(R Z7058 u98 98),Z587⟩,⟨(R u120 Z1245 120),Z4626,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R Z2168 u98 98),Z5357,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2952 57),(R (R (R Z6064 u6 6) u70 70) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z764,Z4160,Z7384,Z764⟩,⟨(R u27 Z1404 27),Z4963,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2345,Z5461,Z2345,Z2345⟩,⟨Z3182,(R (R Z6717 u6 6) u70 70),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3452,(R (R Z6911 u6 6) u70 70),(R u1 Z39 1)⟩,⟨Z1008,Z4364,(R Z7595 u98 98),Z1008⟩,⟨Z1553,(R Z5120 u112 112),Z1553,Z1553⟩,⟨Z2642,Z5660,Z2642,Z2642⟩⟩,⟨⟨Z471,Z3658,(R (R Z6980 u6 6) u70 70),Z471⟩,⟨(R Z1146 u70 70),(R Z4516 u100 100),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1826,(R Z5228 u112 112),Z1826,Z1826⟩,⟨(R u120 Z2839 120),Z5794,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R Z616 u80 80),Z3883,Z7154,(R Z616 u80 80)⟩,⟨Z1329,(R Z4670 u112 112),Z1329,Z1329⟩,⟨Z2220,(R Z5379 u100 100),Z2220,Z2220⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6114,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z787,Z4200,(R Z7428 u80 80),Z787⟩,⟨Z1475,Z4999,Z1475,Z1475⟩,⟨(R (R Z2404 u39 39) u45 45),(R Z5488 u112 112),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3211,Z6739,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3515,(R (R Z6928 u6 6) u70 70),(R u65 Z117 65)⟩,⟨Z1035,Z4400,Z7668,Z1035⟩,⟨(R u91 Z1592 91),Z5145,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2672 u56 56),(R Z5709 u100 100),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨Z498,Z3756,(R (R (R Z6998 u6 6) u70 70) u98 98),Z498⟩,⟨Z1194,Z4552,Z1194,Z1194⟩,⟨(R u38 (R u37 Z1911 37) 38),(R Z5271 u100 100),(R u38 (R u37 Z1911 37) 38),(R u38 (R u37 Z1911 37) 38)⟩,⟨(R (R u120 Z2907 120) u128 128),(R Z5850 u112 112),(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨Z671,Z4080,Z7223,Z671⟩,⟨(R u27 Z1363 27),Z4722,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2236,Z5410,Z2236,Z2236⟩,⟨Z3092,(R Z6362 u98 98),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z872 65),Z4252,(R Z7457 u80 80),(R u65 Z872 65)⟩,⟨Z1502,(R Z5036 u112 112),Z1502,Z1502⟩,⟨Z2445,Z5527,Z2445,Z2445⟩,⟨Z3267,Z6800,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3566,(R (R (R (R Z6945 u6 6) u70 70) u80 80) u128 128),(R u72 Z172 72)⟩,⟨Z1077,Z4436,(R Z7738 u98 98),Z1077⟩,⟨Z1629,Z5171,Z1629,Z1629⟩,⟨(R u101 Z2736 101),(R Z5733 u112 112),(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨(R u27 Z531 27),Z3795,(R (R Z7022 u6 6) u70 70),(R u27 Z531 27)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4590,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2138,Z5324,Z2138,Z2138⟩,⟨(R u121 Z2936 121),Z6024,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z716,Z4118,(R Z7310 u98 98),Z716⟩,⟨(R u91 Z1388 91),(R Z4927 u100 100),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2272 u112 112),Z5440,(R Z2272 u112 112),(R Z2272 u112 112)⟩,⟨(R u121 Z3142 121),(R Z6554 u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z921,(R Z4286 u112 112),Z7490,Z921⟩,⟨Z1518,Z5074,Z1518,Z1518⟩,⟨Z2541,(R Z5571 u112 112),Z2541,Z2541⟩,⟨Z3326,Z6852,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3413,(R (R Z6898 u6 6) u70 70),(R u65 Z26 65)⟩,⟨(R u91 Z977 91),(R Z4332 u100 100),Z7554,(R u91 Z977 91)⟩,⟨Z1540,Z5100,Z1540,Z1540⟩,⟨(R Z2593 u98 98),(R (R Z5610 u100 100) u112 112),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z3620,(R (R Z6967 u6 6) u70 70),(R u104 (R u72 Z398 72) 104)⟩,⟨Z1113,(R Z4486 u112 112),(R Z7836 u128 128),Z1113⟩,⟨(R (R Z1786 u33 33) u39 39),Z5209,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2797,(R (R Z5772 u100 100) u112 112),Z2797,Z2797⟩⟩,⟨⟨Z591,Z3863,(R (R Z7081 u80 80) u128 128),Z591⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4642,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2193,(R Z5363 u100 100),Z2193,Z2193⟩,⟨(R u57 Z2956 57),(R (R Z6074 u6 6) u70 70),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z770,Z4168,Z7390,Z770⟩,⟨(R u91 Z1424 91),(R Z4969 u100 100),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2365,(R (R Z5466 u100 100) u112 112),Z2365,Z2365⟩,⟨Z3193,(R (R (R Z6721 u6 6) u70 70) u98 98),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3470,(R (R Z6915 u6 6) u70 70),(R u65 Z63 65)⟩,⟨Z1014,Z4374,Z7624,Z1014⟩,⟨(R u27 Z1564 27),Z5127,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2647,Z5678,Z2647,Z2647⟩⟩,⟨⟨Z480,Z3713,(R (R Z6985 u6 6) u70 70),Z480⟩,⟨Z1152,Z4524,Z1152,Z1152⟩,⟨Z1833,(R Z5251 u112 112),Z1833,Z1833⟩,⟨Z2847,(R Z5800 u112 112),Z2847,Z2847⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4052,Z7184,(R (R Z640 u5 5) u45 45)⟩,⟨Z1345,Z4682,Z1345,Z1345⟩,⟨Z2224,Z5388,Z2224,Z2224⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6134,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z796,Z4212,(R Z7439 u80 80),Z796⟩,⟨Z1482,Z5010,Z1482,Z1482⟩,⟨Z2421,(R Z5493 u112 112),Z2421,Z2421⟩,⟨Z3233,Z6752,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3524,(R (R (R Z6932 u6 6) u70 70) u80 80),(R u65 Z127 65)⟩,⟨Z1039,Z4412,Z7679,Z1039⟩,⟨Z1603,(R (R Z5150 u100 100) u112 112),Z1603,Z1603⟩,⟨Z2677,(R Z5714 u100 100),Z2677,Z2677⟩⟩,⟨⟨Z503,Z3762,(R (R Z7003 u6 6) u70 70),Z503⟩,⟨Z1198,(R (R Z4562 u100 100) u112 112),Z1198,Z1198⟩,⟨(R u121 Z2093 121),(R Z5296 u112 112),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2918 57),Z5860,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z677,Z4088,(R Z7251 u98 98),Z677⟩,⟨(R u27 Z1374 27),Z4730,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2240,Z5417,Z2240,Z2240⟩,⟨(R Z3100 u128 128),Z6432,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z884,Z4260,(R Z7471 u80 80),Z884⟩,⟨Z1506,Z5054,Z1506,Z1506⟩,⟨Z2454,(R Z5542 u100 100),Z2454,Z2454⟩,⟨Z3274,(R Z6819 u98 98),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3572,(R (R (R Z6949 u6 6) u70 70) u98 98),(R u72 Z184 72)⟩,⟨Z1086,Z4446,(R Z7755 u98 98),Z1086⟩,⟨Z1634,(R Z5176 u112 112),Z1634,Z1634⟩,⟨(R u101 Z2745 101),Z5741,(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3818,(R (R (R Z7026 u6 6) u70 70) u128 128),(R u91 Z548 91)⟩,⟨Z1232,Z4598,Z1232,Z1232⟩,⟨Z2143,Z5329,Z2143,Z2143⟩,⟨(R u121 Z2940 121),(R (R Z6038 u6 6) u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z722 u70 70),Z4128,(R Z7343 u98 98),(R Z722 u70 70)⟩,⟨(R u91 Z1392 91),Z4941,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2307 101),(R Z5444 u100 100),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3150 121),Z6590,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z927,Z4294,(R Z7502 u98 98),Z927⟩,⟨Z1522,Z5079,Z1522,Z1522⟩,⟨Z2560,Z5578,Z2560,Z2560⟩,⟨Z3337,Z6871,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3353,(R (R (R Z6886 u6 6) u70 70) u80 80),(R u1 Z9 1)⟩,⟨Z933,Z4308,Z7513,Z933⟩,⟨Z1529,Z5085,Z1529,Z1529⟩,⟨Z2571,(R Z5591 u112 112),Z2571,Z2571⟩⟩,⟨⟨Z300,Z3589,(R (R Z6955 u6 6) u70 70),Z300⟩,⟨Z1094,Z4460,(R Z7763 u98 98),Z1094⟩,⟨(R (R Z1657 u80 80) u128 128),Z5182,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2771,Z5752,Z2771,Z2771⟩⟩,⟨⟨(R u91 Z558 91),Z3825,(R (R Z7031 u6 6) u70 70),(R u91 Z558 91)⟩,⟨Z1238,Z4612,Z1238,Z1238⟩,⟨Z2156,Z5338,Z2156,Z2156⟩,⟨(R u121 Z2945 121),(R (R Z6052 u6 6) u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z728,Z4138,(R Z7357 u98 98),Z728⟩,⟨(R u27 Z1397 27),Z4954,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2317 101),Z5452,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3170,Z6702,Z3170,Z3170⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3434,(R (R Z6903 u6 6) u70 70),(R u65 Z31 65)⟩,⟨Z989,Z4346,(R Z7568 u98 98),Z989⟩,⟨Z1545,(R Z5108 u112 112),Z1545,Z1545⟩,⟨Z2621,Z5650,Z2621,Z2621⟩⟩,⟨⟨(R u65 Z437 65),Z3641,(R (R (R Z6972 u6 6) u70 70) u98 98),(R u65 Z437 65)⟩,⟨Z1130,Z4502,Z1130,Z1130⟩,⟨(R (R Z1813 u100 100) u103 103),Z5214,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R (R Z2829 u39 39) u53 53) u56 56),(R Z5780 u100 100),(R (R (R Z2829 u39 39) u53 53) u56 56),(R (R (R Z2829 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z606,Z3874,(R Z7108 u98 98),Z606⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4652 u112 112),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2201,Z5370,Z2201,Z2201⟩,⟨(R u121 Z2977 121),(R (R Z6088 u6 6) u70 70),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z775 u80 80),Z4182,(R Z7407 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1429 91),Z4988,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2380 u102 102),(R Z5474 u112 112),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3204,(R (R Z6727 u6 6) u70 70),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3489,(R (R Z6920 u6 6) u70 70),(R u1 Z89 1)⟩,⟨Z1026,Z4386,(R Z7646 u98 98),Z1026⟩,⟨(R u27 Z1572 27),Z5136,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2656,(R Z5688 u112 112),Z2656,Z2656⟩⟩,⟨⟨Z488,Z3722,(R (R Z6990 u6 6) u70 70),Z488⟩,⟨Z1170,Z4534,Z1170,Z1170⟩,⟨(R u101 Z1898 101),Z5259,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2889 120),Z5816,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z654,Z4064,(R Z7199 u80 80),Z654⟩,⟨Z1352,Z4692,Z1352,Z1352⟩,⟨Z2229,(R Z5401 u112 112),Z2229,Z2229⟩,⟨Z3064,Z6187,Z3064,Z3064⟩⟩,⟨⟨(R Z802 u8 8),(R Z4226 u112 112),(R (R Z7448 u80 80) u98 98),(R Z802 u8 8)⟩,⟨Z1494,(R Z5018 u100 100),Z1494,Z1494⟩,⟨(R (R Z2432 u103 103) u112 112),Z5506,(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,⟨Z3257,Z6760,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z161,Z3546,(R (R (R Z6937 u6 6) u70 70) u80 80),Z161⟩,⟨(R Z1063 u5 5),Z4422,(R (R Z7696 u98 98) u128 128),(R Z1063 u5 5)⟩,⟨Z1621,(R Z5156 u100 100),Z1621,Z1621⟩,⟨(R u120 Z2686 120),Z5723,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z508,Z3783,(R (R (R Z7008 u6 6) u70 70) u128 128),Z508⟩,⟨Z1203,(R Z4572 u100 100),Z1203,Z1203⟩,⟨(R u121 Z2109 121),Z5315,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2929 57),(R (R Z5956 u6 6) u70 70),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z687,Z4098,Z7278,Z687⟩,⟨(R u91 Z1380 91),Z4909,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2249,Z5428,Z2249,Z2249⟩,⟨(R u57 Z3106 57),Z6478,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z906,Z4270,(R Z7477 u80 80),Z906⟩,⟨Z1511,Z5059,Z1511,Z1511⟩,⟨(R u121 Z2516 121),(R Z5549 u100 100),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3286 u56 56),Z6833,(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3382,(R (R Z6890 u6 6) u70 70),(R u65 Z19 65)⟩,⟨(R u27 Z941 27),Z4316,(R Z7527 u98 98),(R u27 Z941 27)⟩,⟨Z1533,Z5089,Z1533,Z1533⟩,⟨Z2582,(R Z5598 u100 100),Z2582,Z2582⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3599,(R (R Z6959 u6 6) u70 70),(R (R Z326 u5 5) u39 39)⟩,⟨Z1099,Z4468,Z7791,Z1099⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5191,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u120 Z2781 120),(R Z5759 u100 100),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z580,Z3840,(R (R (R Z7035 u6 6) u70 70) u128 128),Z580⟩,⟨(R u120 Z1242 120),Z4620,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R Z2165 u98 98),(R Z5342 u100 100),(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨(R u57 Z2949 57),(R (R (R Z6061 u6 6) u70 70) u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z739,Z4146,Z7367,Z739⟩,⟨(R u27 Z1401 27),Z4958,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2329,Z5456,Z2329,Z2329⟩,⟨Z3178,(R (R Z6714 u6 6) u70 70),Z3178,Z3178⟩⟩⟩,⟨⟨⟨Z35,Z3443,(R (R (R Z6907 u6 6) u70 70) u98 98),Z35⟩,⟨Z1002,Z4358,Z7584,Z1002⟩,⟨Z1549,Z5114,Z1549,Z1549⟩,⟨Z2632,(R Z5656 u112 112),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z450 65),Z3647,(R (R Z6977 u6 6) u70 70),(R u65 Z450 65)⟩,⟨(R Z1142 u70 70),Z4510,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1820,Z5220,Z1820,Z1820⟩,⟨(R u120 Z2834 120),(R Z5788 u100 100),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R Z613 u80 80),Z3880,(R Z7133 u98 98),(R Z613 u80 80)⟩,⟨Z1319,(R Z4664 u112 112),Z1319,Z1319⟩,⟨Z2214,(R (R Z5375 u100 100) u112 112),Z2214,Z2214⟩,⟨(R u121 Z2981 121),(R (R Z6096 u6 6) u70 70),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z781,Z4190,(R Z7418 u80 80),Z781⟩,⟨Z1461,(R Z4995 u112 112),Z1461,Z1461⟩,⟨Z2389,Z5480,Z2389,Z2389⟩,⟨(R Z3208 u128 128),Z6731,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3510,(R (R Z6925 u6 6) u70 70),(R u1 Z101 1)⟩,⟨Z1031,(R Z4394 u112 112),Z7653,Z1031⟩,⟨(R u91 Z1586 91),(R Z5141 u112 112),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2663,Z5705,Z2663,Z2663⟩⟩,⟨⟨Z495,Z3750,(R (R (R Z6995 u6 6) u70 70) u98 98),Z495⟩,⟨Z1189,Z4546,Z1189,Z1189⟩,⟨(R u101 Z1903 101),Z5266,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 (R u104 Z2897 104) 120),(R Z5840 u112 112),(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨Z668,Z4074,Z7208,Z668⟩,⟨Z1356,Z4704,Z1356,Z1356⟩,⟨Z2233,Z5406,Z2233,Z2233⟩,⟨Z3075,(R Z6308 u80 80),Z3075,Z3075⟩⟩,⟨⟨(R u65 Z862 65),Z4242,(R (R (R Z7452 u80 80) u98 98) u128 128),(R u65 Z862 65)⟩,⟨Z1499,Z5026,Z1499,Z1499⟩,⟨Z2439,Z5521,Z2439,Z2439⟩,⟨(R Z3262 u128 128),(R Z6790 u80 80),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨Z165,Z3551,(R (R (R Z6942 u6 6) u70 70) u80 80),Z165⟩,⟨Z1070,(R Z4430 u100 100),(R Z7735 u98 98),Z1070⟩,⟨Z1626,Z5163,Z1626,Z1626⟩,⟨(R u101 Z2729 101),Z5730,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z512,Z3789,(R (R Z7019 u6 6) u70 70),Z512⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4584 u100 100),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2130,(R Z5320 u112 112),Z2130,Z2130⟩,⟨(R u121 Z2933 121),Z6016,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z703,Z4112,(R Z7296 u80 80),Z703⟩,⟨(R u91 Z1384 91),Z4922,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2265,Z5432,Z2265,Z2265⟩,⟨(R u121 Z3136 121),(R Z6534 u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z911,Z4278,(R Z7486 u80 80),Z911⟩,⟨Z1515,(R Z5066 u112 112),Z1515,Z1515⟩,⟨(R u121 Z2529 121),(R Z5566 u112 112),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3319,(R Z6844 u98 98),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3388,(R (R Z6895 u6 6) u70 70),(R u65 Z23 65)⟩,⟨(R u91 Z967 91),Z4324,Z7532,(R u91 Z967 91)⟩,⟨Z1537,Z5093,Z1537,Z1537⟩,⟨(R Z2590 u98 98),Z5605,(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u72 Z385 72),Z3615,(R (R Z6964 u6 6) u70 70),(R u72 Z385 72)⟩,⟨Z1106,Z4478,(R Z7822 u128 128),Z1106⟩,⟨(R Z1736 u33 33),Z5197,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u120 Z2790 120),(R Z5767 u100 100),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z588,Z3860,Z7065,Z588⟩,⟨(R u120 (R u72 Z1246 72) 120),Z4630,(R u120 (R u72 Z1246 72) 120),(R u120 (R u72 Z1246 72) 120)⟩,⟨(R Z2169 u98 98),Z5358,(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨(R u57 Z2953 57),(R (R Z6066 u6 6) u70 70),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z765,(R Z4162 u112 112),(R Z7387 u128 128),Z765⟩,⟨(R u91 Z1421 91),Z4964,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2348,Z5462,Z2348,Z2348⟩,⟨Z3183,(R (R Z6718 u6 6) u70 70),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3456,(R (R Z6912 u6 6) u70 70),(R u1 Z43 1)⟩,⟨Z1011,Z4366,Z7601,Z1011⟩,⟨(R u27 Z1554 27),Z5124,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2644,Z5661,Z2644,Z2644⟩⟩,⟨⟨Z472,Z3707,(R (R (R Z6981 u6 6) u70 70) u128 128),Z472⟩,⟨(R Z1147 u70 70),Z4518,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1827,Z5235,Z1827,Z1827⟩,⟨(R u120 Z2841 120),(R Z5796 u112 112),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R Z617 u80 80),Z3890,(R Z7173 u80 80),(R Z617 u80 80)⟩,⟨Z1330,(R Z4672 u112 112),Z1330,Z1330⟩,⟨Z2221,(R Z5380 u100 100),Z2221,Z2221⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6118,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z789,Z4202,(R Z7431 u80 80),Z789⟩,⟨Z1476,Z5000,Z1476,Z1476⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z5489 u112 112),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3214,Z6744,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3517,(R (R Z6929 u6 6) u70 70),(R u65 Z118 65)⟩,⟨Z1036,Z4402,Z7671,Z1036⟩,⟨(R u91 Z1596 91),Z5146,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2673 u56 56),(R (R Z5710 u100 100) u112 112),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨Z499,Z3757,(R (R (R Z6999 u6 6) u70 70) u98 98),Z499⟩,⟨Z1195,(R Z4554 u100 100),Z1195,Z1195⟩,⟨(R u38 (R u37 Z1913 37) 38),(R Z5276 u100 100),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R u57 Z2915 57),(R Z5851 u112 112),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z672,(R Z4082 u100 100),Z7232,Z672⟩,⟨(R u27 Z1365 27),Z4724,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2237,Z5411,Z2237,Z2237⟩,⟨Z3094,(R Z6364 u98 98),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z875 65),Z4254,(R Z7468 u80 80),(R u65 Z875 65)⟩,⟨Z1503,(R Z5039 u112 112),Z1503,Z1503⟩,⟨Z2447,Z5529,Z2447,Z2447⟩,⟨Z3268,Z6802,Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z175,Z3568,(R (R Z6946 u6 6) u70 70),Z175⟩,⟨Z1079,Z4438,(R Z7750 u98 98),Z1079⟩,⟨Z1630,(R Z5172 u112 112),Z1630,Z1630⟩,⟨(R u101 Z2738 101),(R Z5735 u112 112),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z541 91),Z3799,(R (R Z7023 u6 6) u70 70),(R u91 Z541 91)⟩,⟨Z1229,Z4592,Z1229,Z1229⟩,⟨Z2139,Z5325,Z2139,Z2139⟩,⟨(R u121 Z2937 121),(R Z6028 u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4120,Z7336,(R (R Z718 u70 70) u80 80)⟩,⟨(R u91 Z1389 91),(R Z4930 u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2274 u100 100) u112 112),Z5441,(R (R Z2274 u100 100) u112 112),(R (R Z2274 u100 100) u112 112)⟩,⟨(R u121 Z3143 121),(R Z6556 u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z922,(R Z4288 u112 112),(R Z7491 u98 98),Z922⟩,⟨Z1519,Z5076,Z1519,Z1519⟩,⟨Z2553,Z5572,Z2553,Z2553⟩,⟨Z3331,Z6853,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3415,(R (R Z6899 u6 6) u70 70),(R u65 Z27 65)⟩,⟨(R u91 Z979 91),Z4334,Z7555,(R u91 Z979 91)⟩,⟨Z1541,Z5101,Z1541,Z1541⟩,⟨Z2594,(R Z5616 u100 100),Z2594,Z2594⟩⟩,⟨⟨(R (R u72 (R Z400 u70 70) 72) u80 80),Z3632,(R (R Z6968 u6 6) u70 70),(R (R u72 (R Z400 u70 70) 72) u80 80)⟩,⟨Z1122,(R Z4488 u112 112),Z7837,Z1122⟩,⟨(R (R Z1787 u33 33) u39 39),Z5210,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R Z2804 u102 102),(R (R Z5773 u100 100) u112 112),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z593,Z3864,Z7082,Z593⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4644,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2195,Z5364,Z2195,Z2195⟩,⟨(R u121 Z2973 121),(R (R Z6075 u6 6) u70 70),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z771 u80 80),Z4170,Z7392,(R Z771 u80 80)⟩,⟨(R u91 Z1425 91),(R Z4972 u112 112),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2374,(R Z5467 u100 100),Z2374,Z2374⟩,⟨Z3194,(R (R Z6722 u6 6) u70 70),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3471,(R (R (R Z6916 u6 6) u70 70) u128 128),(R u65 Z64 65)⟩,⟨Z1016,Z4378,(R Z7633 u98 98),Z1016⟩,⟨(R u27 Z1565 27),Z5129,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2649,(R Z5680 u112 112),Z2649,Z2649⟩⟩,⟨⟨Z481,Z3716,(R (R Z6986 u6 6) u70 70),Z481⟩,⟨Z1155,(R Z4526 u112 112),Z1155,Z1155⟩,⟨Z1834,Z5253,Z1834,Z1834⟩,⟨Z2850,(R Z5801 u112 112),Z2850,Z2850⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4054,(R Z7188 u80 80),(R (R Z642 u5 5) u45 45)⟩,⟨Z1347,Z4684,Z1347,Z1347⟩,⟨Z2225,Z5389,Z2225,Z2225⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6154,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z798 u8 8),(R Z4214 u100 100),(R Z7440 u80 80),(R Z798 u8 8)⟩,⟨Z1483,Z5011,Z1483,Z1483⟩,⟨Z2424,Z5496,Z2424,Z2424⟩,⟨Z3234,(R Z6754 u98 98),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3525,(R (R (R Z6933 u6 6) u70 70) u80 80),(R u65 Z129 65)⟩,⟨Z1040,Z4414,Z7682,Z1040⟩,⟨Z1606,(R Z5151 u100 100),Z1606,Z1606⟩,⟨(R u120 Z2678 120),(R Z5715 u100 100),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z504,Z3763,(R (R Z7004 u6 6) u70 70),Z504⟩,⟨Z1199,(R (R Z4564 u100 100) u112 112),Z1199,Z1199⟩,⟨(R u121 Z2096 121),(R Z5297 u112 112),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2923 57),Z5861,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z678,Z4090,(R Z7253 u98 98),Z678⟩,⟨(R u27 Z1376 27),Z4732,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2241,Z5420,Z2241,Z2241⟩,⟨(R Z3101 u128 128),Z6442,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z894,Z4262,(R Z7472 u80 80),Z894⟩,⟨Z1507,Z5055,Z1507,Z1507⟩,⟨Z2458,(R (R Z5544 u100 100) u112 112),Z2458,Z2458⟩,⟨Z3276,Z6820,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3574,(R (R Z6950 u6 6) u70 70),(R Z191 u100 100)⟩,⟨Z1089,Z4448,(R Z7756 u98 98),Z1089⟩,⟨(R Z1653 u80 80),(R Z5177 u112 112),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u101 Z2746 101),Z5742,(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3820,(R (R Z7027 u6 6) u70 70),(R u91 Z550 91)⟩,⟨(R u120 Z1234 120),Z4600,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2144,(R Z5330 u100 100),Z2144,Z2144⟩,⟨(R u121 Z2941 121),(R (R (R Z6042 u6 6) u70 70) u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z4130,Z7348,(R (R Z723 u70 70) u80 80)⟩,⟨(R u91 Z1393 91),(R Z4942 u100 100),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2310 101),Z5445,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3155,(R Z6652 u128 128),Z3155,Z3155⟩⟩,⟨⟨Z929,Z4296,Z7506,Z929⟩,⟨Z1524,Z5080,Z1524,Z1524⟩,⟨Z2562,Z5584,Z2562,Z2562⟩,⟨Z3339,Z6874,Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38850 ok38850)
