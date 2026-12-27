import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s24660 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136351925076026) (lf 57349) (lf 57349)) (node (lf 15503581351) (lf 7305757406889440149516) (lf 15503581351) (lf 15503581351)) (node (lf 1513271053890756686) (lf 127557308317776) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 8523849851)) (node (node (lf 9887652997285959254020) (lf 1117002669220626460) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1387172460663054356) (lf 8707655914397899292686) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 1144037465621446814) (lf 8560226106682844512324) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 116061638510497148122693696)) (node (node (lf 101715631349897) (lf 9372081028500401651824) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723570745373) (lf 107762072190996) (lf 68723570745373) (lf 68723570745373)) (lf 136904835915977) (lf 3522871)) (node (node (lf 122606352326811) (lf 8707800026287440527368) (lf 122606352326811) (lf 122606352326811)) (node (lf 9445602264933595480224) (lf 8707908122574102265882) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 70926084186161) (lf 3449251))) (node (node (node (lf 872488965) (lf 16913072252) (lf 872488965) (lf 872488965)) (node (lf 15637880969) (lf 8560226075896518934540) (lf 15637880969) (lf 15637880969)) (node (lf 5704818709) (lf 103365904662576) (lf 5704818709) (lf 5704818709)) (lf 141304224719085)) (node (node (lf 10403111059) (lf 9297996777246626889772) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 130851414065166) (lf 1515577) (lf 1515577)) (node (lf 141302345375905) (lf 9445804930211334963268) (lf 141302345375905) (lf 141302345375905)) (lf 9482770504547611443392)) (node (node (lf 102265051635858) (lf 7231763262812585050120) (lf 102265051635858) (lf 102265051635858)) (node (lf 9298023808194401697964) (lf 8707908119275567382548) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 62129722712109) (lf 3211591)) (node (node (lf 8191210140627843104910) (lf 78074720927756) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12027664488512300269574) (lf 8781442900588476366880) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 141303419347177) (lf 105563317338136))) (node (node (node (lf 1006706695) (lf 138554572243056) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877965025420) (lf 81373390077966) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 118211594469526) (lf 127555160834096) (lf 118211594469526) (lf 118211594469526)) (lf 141304358887647)) (node (node (lf 117110136348821) (lf 9298023803242437673012) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622809) (lf 6936696429023057936404) (lf 16711622809) (lf 16711622809)) (node (lf 15906676963) (lf 8560289163674697580624) (lf 15906676963) (lf 15906676963)) (lf 3326221)) (node (node (lf 4093911069) (lf 7231817306008113594376) (lf 4093911069) (lf 4093911069)) (node (lf 12953575583) (lf 1261594) (lf 12953575583) (lf 12953575583)) (lf 16980484269) (lf 3539287)) (node (node (lf 106113677893785) (lf 6493947545257412608012) (lf 106113677893785) (lf 106113677893785)) (node (lf 1044949476249747652) (lf 8781650066171335786528) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 2056419) (lf 136349911810076))) (node (node (node (lf 1122313) (lf 900814493943431196) (lf 1122313) (lf 1122313)) (node (lf 1071961176731410574) (lf 87970459942926) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1567305452923551772) (lf 114361826410556) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 70927023808625)) (node (node (lf 10671546503) (lf 9298276011418640646208) (lf 10671546503) (lf 10671546503)) (node (lf 35738222026781) (lf 7231916391796985692180) (lf 35738222026781) (lf 35738222026781)) (node (lf 131407143526599) (lf 140753327095916) (lf 131407143526599) (lf 131407143526599)) (lf 3326235)) (node (node (lf 846764701413228684) (lf 127552476479496) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 96718788228421268288241696) (lf 8781496940485470027802) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 131957436235950) (lf 3195245)) (node (node (lf 1482925) (lf 9445453618654073847820) (lf 1482925) (lf 1482925)) (node (lf 1941645) (lf 127555966140476) (lf 1941645) (lf 1941645)) (lf 16712114357) (lf 139649520484396)))) (node (node (node (node (lf 90119) (lf 117660629778496) (lf 90119) (lf 90119)) (node (lf 11879637129) (lf 8781496932788888633356) (lf 11879637129) (lf 11879637129)) (node (lf 16175079633) (lf 1818718) (lf 16175079633) (lf 16175079633)) (lf 17114833147)) (node (node (lf 9961593097067773902854) (lf 9150593952646429409308) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12685058197) (lf 8781496933888400261134) (lf 12685058197) (lf 12685058197)) (node (lf 8657838175) (lf 127556503011396) (lf 8657838175) (lf 8657838175)) (lf 141304359002305)) (node (node (lf 828750302635278472) (lf 6493884492663606050824) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 103916399665309) (lf 9445615752638705991700) (lf 103916399665309) (lf 103916399665309)) (lf 16712081641) (lf 3309885)) (node (node (lf 122606352326799) (lf 129751499767816) (lf 122606352326799) (lf 122606352326799)) (node (lf 581699) (lf 96767761055776) (lf 581699) (lf 581699)) (lf 62129454063665) (lf 3416479))) (node (node (node (lf 4630618117) (lf 139652204838996) (lf 4630618117) (lf 4630618117)) (node (lf 59927477755949) (lf 122055186694156) (lf 59927477755949) (lf 59927477755949)) (node (lf 117112082825364) (lf 8191237171017337569328) (lf 117112082825364) (lf 117112082825364)) (lf 1153060609606975724)) (node (node (lf 1220629) (lf 1080973873275338796) (lf 1220629) (lf 1220629)) (node (lf 4362543129) (lf 9445732842930482954254) (lf 4362543129) (lf 4362543129)) (node (lf 1153045214564843680) (lf 122059079008326) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3514795)) (node (node (lf 33537319477275) (lf 5903624711100845686792) (lf 33537319477275) (lf 33537319477275)) (node (lf 9298023808193998979228) (lf 9445795896623801139220) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 62129722662957) (lf 3244363)) (node (node (lf 35736342749209) (lf 5903624713299868942348) (lf 35736342749209) (lf 35736342749209)) (node (lf 127008023044231) (lf 7674728328156437577760) (lf 127008023044231) (lf 127008023044231)) (lf 141303419314385) (lf 94568469331996))) (node (node (node (lf 4764852231) (lf 139654889193596) (lf 4764852231) (lf 4764852231)) (node (lf 61026184060943) (lf 81373390077966) (lf 61026184060943) (lf 61026184060943)) (node (lf 1007707) (lf 8560289146082511536176) (lf 1007707) (lf 1007707)) (lf 140204578824383)) (node (node (lf 7822230218758660702340) (lf 8855301948771138011194) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105016045559963) (lf 8707583860102396117012) (lf 105016045559963) (lf 105016045559963)) (node (lf 16443613413) (lf 8781695128555888640080) (lf 16443613413) (lf 16443613413)) (lf 3260687)) (node (node (lf 4093878285) (lf 8707556831907562078216) (lf 4093878285) (lf 4093878285)) (node (lf 17114325179) (lf 130852219371546) (lf 17114325179) (lf 17114325179)) (lf 62129856929839) (lf 3162463)) (node (node (lf 1008894837821505688) (lf 7674539165976971395084) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1044949476249731208) (lf 103365904662576) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 2007157) (lf 117658348077086))) (node (node (node (lf 145137145552900) (lf 9297942725255005323292) (lf 145137145552900) (lf 145137145552900)) (node (lf 62126769446957) (lf 103363622961166) (lf 62126769446957) (lf 62126769446957)) (node (lf 69825498701911) (lf 130854501072956) (lf 69825498701911) (lf 69825498701911)) (lf 70927023743041)) (node (node (lf 1253401) (lf 1117018065336205412) (lf 1253401) (lf 1253401)) (node (lf 68723570860085) (lf 8191147083631627206676) (lf 68723570860085) (lf 68723570860085)) (node (lf 1044962122311188646) (lf 9445804944504986124382) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3326241)) (node (node (lf 18144022454295) (lf 7231916385199915925512) (lf 18144022454295) (lf 18144022454295)) (node (lf 106115557171377) (lf 8560172040397571784730) (lf 106115557171377) (lf 106115557171377)) (lf 62129856946281) (lf 3211631)) (node (node (lf 1876149) (lf 114358605185036) (lf 1876149) (lf 1876149)) (node (lf 7449747535) (lf 1605700) (lf 7449747535) (lf 7449747535)) (lf 16443547861) (lf 131953073193006)))) (node (node (node (node (lf 1106053) (lf 138551351017536) (lf 1106053) (lf 1106053)) (node (lf 1450121) (lf 8781532961585907662860) (lf 1450121) (lf 1450121)) (node (lf 5839167571) (lf 2097280) (lf 5839167571) (lf 5839167571)) (lf 2072701)) (node (node (lf 10604372102) (lf 9150666010240467468316) (lf 10604372102) (lf 10604372102)) (node (lf 1396149973103722518) (lf 108861181181966) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 70925010329633) (lf 8560289157077627813956) (lf 70925010329633) (lf 70925010329633)) (lf 141304358772929)) (node (node (lf 85232590957989897477251082) (lf 76974940848136) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115557138589) (lf 9445669795834234535956) (lf 106115557138589) (lf 106115557138589)) (lf 7315742819) (lf 3547567)) (node (node (lf 105014032031887) (lf 8707908112678497615880) (lf 105014032031887) (lf 105014032031887)) (node (lf 1459221259480481796) (lf 114359947362336) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 141303419363565) (lf 3506559))) (node (node (node (lf 1122437) (lf 126458870415456) (lf 1122437) (lf 1122437)) (node (lf 12685025453) (lf 140746884644876) (lf 12685025453) (lf 12685025453)) (node (lf 1761367) (lf 7674737344151785357360) (lf 1761367) (lf 1761367)) (lf 1153060609204256956)) (node (node (lf 83418980840616371454885892) (lf 9298167914032467279916) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1515701) (lf 9445804900524521013262) (lf 1515701) (lf 1515701)) (node (lf 15504007331) (lf 8560289158177139441734) (lf 15504007331) (lf 15504007331)) (lf 3211529)) (node (node (lf 1946378261) (lf 81372987424776) (lf 1946378261) (lf 1946378261)) (node (lf 8523358271) (lf 7674566195271317061658) (lf 8523358271) (lf 8523358271)) (lf 13429788191944845590572) (lf 3260753)) (node (node (lf 53330676293657) (lf 7674512144379207122956) (lf 53330676293657) (lf 53330676293657)) (node (lf 126458200121478) (lf 108862389141536) (lf 126458200121478) (lf 126458200121478)) (lf 9445818464107209818288) (lf 105563585773596))) (node (node (node (lf 10134560903) (lf 900814493674995736) (lf 10134560903) (lf 10134560903)) (node (lf 105015240155279) (lf 84671925010446) (lf 105015240155279) (lf 105015240155279)) (node (lf 6510305309) (lf 8781695110963702595632) (lf 6510305309) (lf 6510305309)) (lf 1153061709118423230)) (node (node (lf 5838675991) (lf 8412724209487914467392) (lf 5838675991) (lf 5838675991)) (node (lf 104466222637210) (lf 108861583835156) (lf 104466222637210) (lf 104466222637210)) (node (lf 1892455) (lf 9445804936808404729936) (lf 1892455) (lf 1892455)) (lf 3326229)) (node (node (lf 86322065875085) (lf 6936696422425988169736) (lf 86322065875085) (lf 86322065875085)) (node (lf 9371810785588751483038) (lf 96767358402586) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 110620845065368920025317422) (lf 3391845)) (node (node (lf 1008911880453062808) (lf 87970325725196) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 647179) (lf 1441840) (lf 647179) (lf 647179)) (lf 8121131061) (lf 102266124582956))) (node (node (node (lf 900803497552822404) (lf 8855247889082935050268) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1369155863667154990) (lf 1163278) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 105784551419033653416149022) (lf 8781713131959281877052) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926889590849)) (node (node (lf 10330428896601853558792) (lf 9150666047623862812768) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738221977629) (lf 7231970434992514236436) (lf 35738221977629) (lf 35738221977629)) (lf 66527500755045) (lf 3178801)) (node (node (lf 34636831121423) (lf 103363220307976) (lf 34636831121423) (lf 34636831121423)) (node (lf 141300197728433) (lf 8191246166121964421146) (lf 141300197728433) (lf 141300197728433)) (lf 62129856913457) (lf 3482023)) (node (node (lf 1026919682631024772) (lf 130851279847436) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 5302181903) (lf 130855037943876) (lf 5302181903) (lf 5302181903)) (lf 13872528070710125199416) (lf 13423247412)))) (node (node (node (node (lf 1335431) (lf 15302459492) (lf 1335431) (lf 1335431)) (node (lf 1908873) (lf 8560181039900245147660) (lf 1908873) (lf 1908873)) (node (lf 117661972979858) (lf 129757942218856) (lf 117661972979858) (lf 117661972979858)) (lf 8389500989)) (node (node (lf 1812111379) (lf 7084360466799689891884) (lf 1812111379) (lf 1812111379)) (node (lf 1564839) (lf 9445669792535699652622) (lf 1564839) (lf 1564839)) (node (lf 70925010214945) (lf 8707908145663846449220) (lf 70925010214945) (lf 70925010214945)) (lf 141303419248833)) (node (node (lf 102814874558611) (lf 5460875831733246869512) (lf 102814874558611) (lf 102814874558611)) (node (lf 139100905971885) (lf 130851816718356) (lf 139100905971885) (lf 139100905971885)) (lf 13355992209000642732130) (lf 3260741)) (node (node (lf 122608365592719) (lf 5682236762817187397644) (lf 122608365592719) (lf 122608365592719)) (node (lf 125908377215173) (lf 129753110380576) (lf 125908377215173) (lf 125908377215173)) (lf 132507192074417) (lf 16107044931))) (node (node (node (lf 1220741) (lf 139653010145376) (lf 1220741) (lf 1220741)) (node (lf 130304812916909) (lf 9445777877827245113356) (lf 130304812916909) (lf 130304812916909)) (node (lf 122609976631495) (lf 114361021104176) (lf 122609976631495) (lf 122609976631495)) (lf 14093889002893577404478)) (node (node (lf 99516339626131) (lf 8855274923874838855732) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526425) (lf 7231817312605183361044) (lf 12953526425) (lf 12953526425)) (node (lf 59930430971973) (lf 122059750096976) (lf 59930430971973) (lf 59930430971973)) (lf 3195149)) (node (node (lf 18143888187405) (lf 8781316786604770230280) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228243487) (lf 103364428267546) (lf 4228243487) (lf 4228243487)) (lf 139104396091565) (lf 3408215)) (node (node (lf 88521357631641) (lf 8707529812508821061644) (lf 88521357631641) (lf 88521357631641)) (node (lf 114912455614601) (lf 122056528871456) (lf 114912455614601) (lf 114912455614601)) (lf 1666398940121808978) (lf 123155772080156))) (node (node (node (lf 11208351879) (lf 8264852999531353325596) (lf 11208351879) (lf 11208351879)) (node (lf 131404458745999) (lf 8191048001141289992206) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510256157) (lf 8781532987974186729532) (lf 6510256157) (lf 6510256157)) (lf 70927023841401)) (node (node (lf 10268893319) (lf 9371954901322555981888) (lf 10268893319) (lf 10268893319)) (node (lf 137451705688218) (lf 127553281785876) (lf 137451705688218) (lf 137451705688218)) (node (lf 131407277777123) (lf 129757942218856) (lf 131407277777123) (lf 131407277777123)) (lf 3522841)) (node (node (lf 103914654638229) (lf 107761266884616) (lf 103914654638229) (lf 103914654638229)) (node (lf 70922862567457) (lf 8781442897289941483546) (lf 70922862567457) (lf 70922862567457)) (lf 132507192058031) (lf 3457383)) (node (node (lf 1482915) (lf 87970325725196) (lf 1482915) (lf 1482915)) (node (lf 1941713) (lf 130853695766576) (lf 1941713) (lf 1941713)) (lf 7852564533) (lf 123156845821996))) (node (node (node (lf 1155085) (lf 8855301932278463594524) (lf 1155085) (lf 1155085)) (node (lf 16174817457) (lf 140747018862606) (lf 16174817457) (lf 16174817457)) (node (lf 140202699579551) (lf 8191246189211708604484) (lf 140202699579551) (lf 140202699579551)) (lf 70926621089889)) (node (node (lf 88520954929289) (lf 9372063005305799114848) (lf 88520954929289) (lf 88520954929289)) (node (lf 68723839311901) (lf 8560136008302017871892) (lf 68723839311901) (lf 68723839311901)) (lf 1621361844068098150) (lf 3391797)) (node (node (lf 86441664369572614550798358) (lf 8707745983091911983112) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 141300197630113) (lf 130852219371546) (lf 141300197630113) (lf 141300197630113)) (lf 70926084186217) (lf 3473779)) (node (node (lf 1892519) (lf 7674638245168773726220) (lf 1892519) (lf 1892519)) (node (lf 1712209) (lf 130855172161606) (lf 1712209) (lf 1712209)) (lf 1153058410180968632) (lf 105565599039546))))) (node (node (node (node (node (lf 90117) (lf 138550948364346) (lf 90117) (lf 90117)) (node (lf 1450151) (lf 103363488743436) (lf 1450151) (lf 1450151)) (node (lf 184725470445649) (lf 129756331606096) (lf 184725470445649) (lf 184725470445649)) (lf 8389615675)) (node (node (lf 94568470126724) (lf 1135017067730141212) (lf 94568470126724) (lf 94568470126724)) (node (lf 12685090997) (lf 8781442890692871716878) (lf 12685090997) (lf 12685090997)) (node (lf 139652943757470) (lf 8781587035567761784900) (lf 139652943757470) (lf 139652943757470)) (lf 116061638501487749844697152)) (node (node (lf 720660063086346376) (lf 5460866824533992112136) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 95509714830349899919622172) (lf 8560172037099036901396) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 16712016103) (lf 3391803)) (node (node (lf 88521357582479) (lf 9445669789237164769288) (lf 88521357582479) (lf 88521357582479)) (node (lf 9445602264933327044768) (lf 8781695098869074690074) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 62129722499121) (lf 3506553))) (node (node (node (lf 1409359877) (lf 17047289982) (lf 1409359877) (lf 1409359877)) (node (lf 1044936280432230536) (lf 8707800028486463782924) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 117112149942421) (lf 7305793455477668479024) (lf 117112149942421) (lf 117112149942421)) (lf 141304224719037)) (node (node (lf 14161207443) (lf 8265006130714777223212) (lf 14161207443) (lf 14161207443)) (node (lf 4362543157) (lf 140747018862606) (lf 4362543157) (lf 4362543157)) (node (lf 140752589668560) (lf 114362497499206) (lf 140752589668560) (lf 140752589668560)) (lf 9482761497348356702400)) (node (node (lf 102265185853586) (lf 78074452492296) (lf 102265185853586) (lf 102265185853586)) (node (lf 9298023808194401697948) (lf 8781695095570539806740) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 68726792478821) (lf 3227975)) (node (node (lf 8191210140627843072142) (lf 8707502790911056789516) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12027736546106338197510) (lf 103364830920736) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 132507057856689) (lf 13423018008))) (node (node (node (lf 1543577607) (lf 139654083887216) (lf 1543577607) (lf 1543577607)) (node (lf 1433647) (lf 6493920524759159963662) (lf 1433647) (lf 1433647)) (node (lf 122060220711062) (lf 129754184122416) (lf 122060220711062) (lf 122060220711062)) (lf 141304358887615)) (node (node (lf 6641530511650192507012) (lf 9298167918430513791028) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1531963) (lf 7231844334202947633172) (lf 1531963) (lf 1531963)) (node (lf 15369789637) (lf 8707863116264642429008) (lf 15369789637) (lf 15369789637)) (lf 3162383)) (node (node (lf 33537050976269) (lf 7305604282303086018568) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114341567) (lf 122056126218266) (lf 17114341567) (lf 17114341567)) (lf 1135039063399366828) (lf 3195229)) (node (node (lf 123705863938201) (lf 6936669403027247153164) (lf 123705863938201) (lf 123705863938201)) (node (lf 936859236700815496) (lf 9445732852826087604256) (lf 936859236700815496) (lf 936859236700815496)) (lf 2056403) (lf 138548935098396))) (node (node (node (lf 1188963496369373188) (lf 8855211860285916020764) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1450033) (lf 8191075022739054264334) (lf 1450033) (lf 1450033)) (node (lf 1567320846489042972) (lf 122058407919676) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 70927023808609)) (node (node (lf 14429708439) (lf 9372062987713613070400) (lf 14429708439) (lf 14429708439)) (node (lf 68723839311931) (lf 7305703368091958116372) (lf 68723839311931) (lf 68723839311931)) (node (lf 131407143297191) (lf 140753461313646) (lf 131407143297191) (lf 131407143297191)) (lf 3408159)) (node (node (lf 846763051944411276) (lf 129751499767816) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691421857) (lf 7305793443383040573466) (lf 106115691421857) (lf 106115691421857)) (lf 139654084812974) (lf 3244397)) (node (node (lf 1417349) (lf 96766418878476) (lf 1417349) (lf 1417349)) (node (lf 129756332327052) (lf 129754989428796) (lf 129756332327052) (lf 129756332327052)) (lf 16980549861) (lf 102266258800686)))) (node (node (node (node (lf 155655) (lf 123158187999296) (lf 155655) (lf 155655)) (node (lf 15637815463) (lf 7305793435686459179020) (lf 15637815463) (lf 15637815463)) (node (lf 132506252353737) (lf 1900648) (lf 132506252353737) (lf 132506252353737)) (lf 16980598971)) (node (node (lf 9961593105863866925062) (lf 9298167905236374257692) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16443220149) (lf 107761669537806) (lf 16443220149) (lf 16443220149)) (node (lf 6510338081) (lf 129755526299716) (lf 6510338081) (lf 6510338081)) (lf 141304358969537)) (node (node (lf 828750302635262088) (lf 6936606350433440595976) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 103916399599773) (lf 108861583835156) (lf 103916399599773) (lf 103916399599773)) (lf 16175145161) (lf 3350935)) (node (node (lf 122608365609119) (lf 130851011411976) (lf 122608365609119) (lf 122608365609119)) (node (lf 1613893) (lf 103364830920736) (lf 1613893) (lf 1613893)) (lf 70926083956785) (lf 3539325))) (node (node (node (lf 4630683653) (lf 123159664394326) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416781) (lf 127552744914956) (lf 59926672416781) (lf 59926672416781)) (node (lf 134154714497172) (lf 8560172052492199690288) (lf 134154714497172) (lf 134154714497172)) (lf 1153060609606975676)) (node (node (lf 46731190542357) (lf 1135017068803883052) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120705081) (lf 8781695092272004923406) (lf 8120705081) (lf 8120705081)) (node (lf 140752589553824) (lf 127556637229126) (lf 140752589553824) (lf 140752589553824)) (lf 3547567)) (node (node (lf 2214830107) (lf 81372987424776) (lf 2214830107) (lf 2214830107)) (node (lf 1564735) (lf 9445804903823055896596) (lf 1564735) (lf 1564735)) (lf 13429788193594314408036) (lf 3178833)) (node (node (lf 53330676293663) (lf 6936642381429482881036) (lf 53330676293663) (lf 53330676293663)) (node (lf 126458200129735) (lf 107762877497376) (lf 126458200129735) (lf 126458200129735)) (lf 141303419117745) (lf 95667980976156))) (node (node (node (lf 4764917767) (lf 7822122132363240767512) (lf 4764917767) (lf 4764917767)) (node (lf 61027123585039) (lf 8707529813608332689422) (lf 61027123585039) (lf 61027123585039)) (node (lf 745499) (lf 8707863098672456384560) (lf 745499) (lf 745499)) (lf 140203773386943)) (node (node (lf 7822230220957683957892) (lf 9298023806540972556346) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 138001528627387) (lf 96766955749396) (lf 138001528627387) (lf 138001528627387)) (node (lf 15906676933) (lf 9445777915210640457808) (lf 15906676933) (lf 15906676933)) (lf 3326223)) (node (node (lf 88521223397525) (lf 8781343808202534502408) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819226783) (lf 140747824168986) (lf 12819226783) (lf 12819226783)) (lf 69826572574823) (lf 3211615)) (node (node (lf 8265006124671624773784) (lf 84671790792716) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 647235) (lf 107763951239216) (lf 647235) (lf 647235)) (lf 8389599349) (lf 123155906297886))) (node (node (node (lf 10268778631) (lf 6862999529118679597084) (lf 10268778631) (lf 10268778631)) (node (lf 1369129474381430828) (lf 107761669537806) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 53332690001951) (lf 140750105870396) (lf 53332690001951) (lf 53332690001951)) (lf 70927023611969)) (node (node (lf 18143619751945) (lf 1117024662405972080) (lf 18143619751945) (lf 18143619751945)) (node (lf 33539064438813) (lf 8560081965106489327636) (lf 33539064438813) (lf 33539064438813)) (node (lf 1071984270166769830) (lf 8781713156148537688168) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3375405)) (node (node (lf 18144022454287) (lf 96766150443016) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557171361) (lf 8707745992987516633114) (lf 106115557171361) (lf 106115557171361)) (lf 62129856946257) (lf 3285391)) (node (node (lf 1876101) (lf 1146892) (lf 1876101) (lf 1876101)) (node (lf 5436465167) (lf 122058944790596) (lf 5436465167) (lf 5436465167)) (lf 16443416757) (lf 138550143057966)))) (node (node (node (node (lf 1204357) (lf 139650862661696) (lf 1204357) (lf 1204357)) (node (lf 1908913) (lf 9445615748240659480588) (lf 1908913) (lf 1908913)) (node (lf 14430150867) (lf 127558247841886) (lf 14430150867) (lf 14430150867)) (lf 8658067565)) (node (node (lf 11678113926) (lf 9298239962830412316700) (lf 11678113926) (lf 11678113926)) (node (lf 1564857) (lf 8191246159524894654478) (lf 1564857) (lf 1564857)) (node (lf 8657838161) (lf 8707863109667572662340) (lf 8657838161) (lf 8657838161)) (lf 141304224751841)) (node (node (lf 85232590957988797898440714) (lf 8559919828922833928200) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 139101174472885) (lf 122055723565076) (lf 139101174472885) (lf 139101174472885)) (lf 8255283307) (lf 3178821)) (node (node (lf 122606218076303) (lf 8781713103371979554824) (lf 122606218076303) (lf 122606218076303)) (node (lf 11953940565910645915652) (lf 1310752) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 132507192107185) (lf 3539327))) (node (node (node (lf 13221568645) (lf 131956428636256) (lf 13221568645) (lf 13221568645)) (node (lf 11879686285) (lf 8560289126291302236172) (lf 11879686285) (lf 11879686285)) (node (lf 1540282755446358038) (lf 108863462883376) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 2089087)) (node (node (lf 86321931657363) (lf 9298239971626505338924) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416622745) (lf 5903651739295679725588) (lf 12416622745) (lf 12416622745)) (node (lf 126459139874978) (lf 8781650087062056714310) (lf 126459139874978) (lf 126459139874978)) (lf 3227913)) (node (node (lf 33537051025421) (lf 8191020976244990836744) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341807) (lf 87971265249306) (lf 4228341807) (lf 4228341807)) (lf 13429788193594314358828) (lf 3293521)) (node (node (lf 10625756950164884652056) (lf 81373255860236) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 128106595147973) (lf 114359947362336) (lf 128106595147973) (lf 128106595147973)) (lf 9445818464106941382832) (lf 13423050780))) (node (node (node (lf 11208302727) (lf 9150395792063801491480) (lf 11208302727) (lf 11208302727)) (node (lf 131404458762415) (lf 6493947546356924235790) (lf 131404458762415) (lf 131404458762415)) (node (lf 8389353557) (lf 8781713125362212110384) (lf 8389353557) (lf 8389353557)) (lf 1153061708313116862)) (node (node (lf 5838725143) (lf 8855446067257749012544) (lf 5838725143) (lf 5838725143)) (node (lf 137451705696443) (lf 114359142055956) (lf 137451705696443) (lf 137451705696443)) (node (lf 57731273482311) (lf 129757271130206) (lf 57731273482311) (lf 57731273482311)) (lf 3375385)) (node (node (lf 103914386186389) (lf 8707583853505326350344) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581121) (lf 8191147086930162090010) (lf 1581121) (lf 1581121)) (lf 110621361578709332567638062) (lf 3457381)) (node (node (lf 1368227) (lf 6493974566855176880140) (lf 1368227) (lf 1368227)) (node (lf 876635) (lf 122057602613296) (lf 876635) (lf 876635)) (lf 8389566565) (lf 105564659515436))) (node (node (node (lf 106507) (lf 7084387479601361141788) (lf 106507) (lf 106507)) (node (lf 1369155863667154988) (lf 127552879132686) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 105785658228184424664121374) (lf 9445804925813288452156) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70926889525345)) (node (node (lf 10330428900450345598984) (lf 9298240000213807661152) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723839311925) (lf 7305757411287486660628) (lf 68723839311925) (lf 68723839311925)) (lf 66528037642343) (lf 3211569)) (node (node (lf 52229017165839) (lf 8781496930589865377800) (lf 52229017165839) (lf 52229017165839)) (node (lf 141300197728417) (lf 9445669799132769419290) (lf 141300197728417) (lf 141300197728417)) (lf 70926084202577) (lf 3359091)) (node (node (lf 6912598055) (lf 140746884644876) (lf 6912598055) (lf 6912598055)) (node (lf 7449862223) (lf 140750642741316) (lf 7449862223) (lf 7449862223)) (lf 1693423836756607032) (lf 123157382692916)))) (node (node (node (node (lf 1335443) (lf 15436677222) (lf 1335443) (lf 1335443)) (node (lf 12416589961) (lf 9445624755439914237964) (lf 12416589961) (lf 12416589961)) (node (lf 1744981) (lf 130857453863016) (lf 1744981) (lf 1744981)) (lf 114852675792889672658419772)) (node (node (lf 10134659219) (lf 8264952087519248678956) (lf 10134659219) (lf 10134659219)) (node (lf 1564823) (lf 122055320911886) (lf 1564823) (lf 1564823)) (node (lf 141302345490641) (lf 8781695121958818873412) (lf 141302345490641) (lf 141302345490641)) (lf 9482770506747171700960)) (node (node (lf 837756402579759250) (lf 78074452492296) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 139100905971869) (lf 140747421515796) (lf 139100905971869) (lf 139100905971869)) (lf 1941613) (lf 3293509)) (node (node (lf 7010483411371519295630) (lf 5903597691702104670220) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1026937276696404100) (lf 130852622024736) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 141303419363537) (lf 1080987063388209163))) (node (node (node (lf 13221666949) (lf 131956697071716) (lf 13221666949) (lf 13221666949)) (node (lf 12684992653) (lf 8781713105571002810380) (lf 12684992653) (lf 12684992653)) (node (lf 118211661586583) (lf 8191291214212866113584) (lf 118211661586583) (lf 118211661586583)) (lf 14093889002893577273406)) (node (node (lf 117108525670547) (lf 9297996781644673400884) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711688377) (lf 84672327663636) (lf 16711688377) (lf 16711688377)) (node (lf 64328477483077) (lf 127557308317776) (lf 64328477483077) (lf 64328477483077)) (lf 3244301)) (node (node (lf 2214830101) (lf 9445399573259522048008) (lf 2214830101) (lf 2214830101)) (node (lf 8523341855) (lf 107762474844186) (lf 8523341855) (lf 8523341855)) (lf 16175177901) (lf 3424599)) (node (node (lf 106113677910173) (lf 8781316788803793485836) (lf 106113677910173) (lf 106113677910173)) (node (lf 128106595147913) (lf 127554087092256) (lf 128106595147913) (lf 128106595147913)) (lf 2056437) (lf 125354795368476))) (node (node (node (lf 13355835527) (lf 6641602571436743295004) (lf 13355835527) (lf 13355835527)) (node (lf 855780697969049742) (lf 8559982882616152113166) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8389402653) (lf 9445615774628938547260) (lf 8389402653) (lf 8389402653)) (lf 70927023841393)) (node (node (lf 14429659287) (lf 9150666030031676768320) (lf 14429659287) (lf 14429659287)) (node (lf 1548349) (lf 129752305074196) (lf 1548349) (lf 1548349)) (node (lf 128108608643271) (lf 130857453863016) (lf 128108608643271) (lf 128108608643271)) (lf 3162395)) (node (node (lf 103914654638221) (lf 114358336749576) (lf 103914654638221) (lf 103914654638221)) (node (lf 70922862469153) (lf 7231970438291049119770) (lf 70922862469153) (lf 70922862469153)) (lf 140203907735727) (lf 3309929)) (node (node (lf 1876131) (lf 8191075021639542636556) (lf 1876131) (lf 1876131)) (node (lf 1712269) (lf 107764756545596) (lf 1712269) (lf 1712269)) (lf 16980582645) (lf 131952938975276))) (node (node (node (lf 1206980094170578948) (lf 9298023790048298139676) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1080969475564880044) (lf 7231916388498450808846) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 139653010940118) (lf 8560181070686570725444) (lf 139653010940118) (lf 139653010940118)) (lf 70926621089857)) (node (node (lf 88520954912905) (lf 9372081019704308629600) (lf 88520954912905) (lf 88520954912905)) (node (lf 33538661785629) (lf 8707709960891962720276) (lf 33538661785629) (lf 33538661785629)) (lf 1621361844068098148) (lf 3473717)) (node (node (lf 88521357615255) (lf 8781532959386884407304) (lf 88521357615255) (lf 88521357615255)) (node (lf 7121298999747529801888) (lf 140747824168986) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 62129722695761) (lf 3252619)) (node (node (lf 11745419427) (lf 96766418878476) (lf 11745419427) (lf 11745419427)) (node (lf 1513271053890756686) (lf 140750776959046) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 140754200461496) (lf 13423296570))))) (node (node (node (node (node (lf 155653) (lf 13423345728) (lf 155653) (lf 155653)) (node (lf 1368201) (lf 8191201122429109239820) (lf 1368201) (lf 1368201)) (node (lf 15101206729) (lf 130855843250256) (lf 15101206729) (lf 15101206729)) (lf 8523833403)) (node (node (lf 1171471) (lf 8265105201110486532124) (lf 1171471) (lf 1171471)) (node (lf 103916265447573) (lf 7231970431693979353102) (lf 103916265447573) (lf 103916265447573)) (node (lf 1843297) (lf 9445669822222513602628) (lf 1843297) (lf 1843297)) (lf 141304359002361)) (node (node (lf 828750302635278484) (lf 5903588682303826657288) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106115557187765) (lf 8707745989688981749780) (lf 106115557187765) (lf 106115557187765)) (lf 15638257865) (lf 3473723)) (node (node (lf 122606352326807) (lf 122054918258696) (lf 122606352326807) (lf 122606352326807)) (node (lf 9445602263833815416992) (lf 8781713113267584204826) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 70926084153425) (lf 3187075))) (node (node (node (lf 4630585349) (lf 123159530176596) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 8781587004781436207116) (lf 1417261) (lf 1417261)) (node (lf 134704470204565) (lf 7674728336952530599984) (lf 134704470204565) (lf 134704470204565)) (lf 141304224653501)) (node (node (lf 14161240211) (lf 8855301941074556616748) (lf 14161240211) (lf 14161240211)) (node (lf 3825639449) (lf 8707863079980758712334) (lf 3825639449) (lf 3825639449)) (node (lf 123709957996704) (lf 8191291226307494019142) (lf 123709957996704) (lf 123709957996704)) (lf 3252619)) (node (node (lf 1286173) (lf 8707502788712033533960) (lf 1286173) (lf 1286173)) (node (lf 9298023808194401632412) (lf 9445777882225291624468) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 59930565189677) (lf 3162443)) (node (node (lf 8191210140077751713934) (lf 9445372553860781031436) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 127008023060679) (lf 8191201133424225517600) (lf 127008023060679) (lf 127008023060679)) (lf 141303419347153) (lf 116558433779736))) (node (node (node (lf 4764803079) (lf 138555109113976) (lf 4764803079) (lf 4764803079)) (node (lf 26941189316623) (lf 6936642382528994508814) (lf 26941189316623) (lf 26941189316623)) (node (lf 778331) (lf 130853695766576) (lf 778331) (lf 778331)) (lf 141304358756543)) (node (node (lf 7822122132367603810436) (lf 9298239976024551850036) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1414164371881811994) (lf 87970862596116) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 15906709733) (lf 8781650092559614853200) (lf 15906709733) (lf 15906709733)) (lf 3211535)) (node (node (lf 1946329101) (lf 84671522357256) (lf 1946329101) (lf 1946329101)) (node (lf 12819325103) (lf 127553684439066) (lf 12819325103) (lf 12819325103)) (lf 1957999) (lf 3277149)) (node (node (lf 123708011454621) (lf 7231817308207136849932) (lf 123708011454621) (lf 123708011454621)) (node (lf 8560226109437932765320) (lf 8707908125872637149216) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1859795) (lf 139648446742556))) (node (node (node (lf 145136138895364) (lf 8855220867485170778140) (lf 145136138895364) (lf 145136138895364)) (node (lf 35737416622125) (lf 8707583856803861233678) (lf 35737416622125) (lf 35737416622125)) (node (lf 1567320846086340636) (lf 127555966140476) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 70927023808577)) (node (node (lf 14429642887) (lf 1035953272043389028) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504365) (lf 7674638249566820237332) (lf 33539064504365) (lf 33539064504365)) (node (lf 1071984270166999238) (lf 8781695136252470034526) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3440927)) (node (node (lf 846764701413179532) (lf 130851011411976) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115691323553) (lf 107762474844186) (lf 106115691323553) (lf 106115691323553)) (lf 139654017630382) (lf 3309933)) (node (node (lf 1876141) (lf 103363488743436) (lf 1876141) (lf 1876141)) (node (lf 5436465223) (lf 130854501072956) (lf 5436465223) (lf 5436465223)) (lf 16980549845) (lf 13423198254)))) (node (node (node (node (lf 548871) (lf 131954281152576) (lf 548871) (lf 548871)) (node (lf 15637733513) (lf 107761535320076) (lf 15637733513) (lf 15637733513)) (node (lf 131956429430984) (lf 1933420) (lf 131956429430984) (lf 131956429430984)) (lf 17114816699)) (node (node (lf 9961593105864873598986) (lf 9371954881531346681884) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16443154581) (lf 8707745986390446866446) (lf 16443154581) (lf 16443154581)) (node (lf 70925010329681) (lf 130855037943876) (lf 70925010329681) (lf 70925010329681)) (lf 141304358904033)) (node (node (lf 1269787) (lf 7231754255613330292744) (lf 1269787) (lf 1269787)) (node (lf 139100906021037) (lf 8191246162823429537812) (lf 139100906021037) (lf 139100906021037)) (lf 16712016073) (lf 3408193)) (node (node (lf 87421577519247) (lf 8781650052977196253192) (lf 87421577519247) (lf 87421577519247)) (node (lf 1459221260487139394) (lf 107762877497376) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 111225898279995991730552880) (lf 3383707))) (node (node (node (lf 9463472261) (lf 139652339056726) (lf 9463472261) (lf 9463472261)) (node (lf 59927477723149) (lf 129751768203276) (lf 59927477723149) (lf 59927477723149)) (node (lf 1098995421161226388) (lf 8707746005082144538672) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1153060609606910140)) (node (node (lf 46732801155093) (lf 1144024268058640428) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639513) (lf 8781713106670514438158) (lf 8120639513) (lf 8120639513)) (node (lf 6913040483) (lf 129755660517446) (lf 6913040483) (lf 6913040483)) (lf 3383707)) (node (node (lf 15944730714125) (lf 6493920521460625080328) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592315) (lf 87971265249306) (lf 4362592315) (lf 4362592315)) (lf 13429734148749317144620) (lf 3211601)) (node (node (lf 35736342732825) (lf 7231790286609372577804) (lf 35736342732825) (lf 35736342732825)) (node (lf 117661167575174) (lf 8191237162221244547104) (lf 117661167575174) (lf 117661167575174)) (lf 9445818464107210014928) (lf 98966515908636))) (node (node (node (lf 4765048839) (lf 8264843990133075312664) (lf 4765048839) (lf 4765048839)) (node (lf 97318524477583) (lf 8781316789903305113614) (lf 97318524477583) (lf 97318524477583)) (node (lf 6376087579) (lf 8781650074967428808752) (lf 6376087579) (lf 6376087579)) (lf 1153061709118554334)) (node (node (lf 7822230220957885309060) (lf 9298167921729048674362) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 138001394393243) (lf 103364025614356) (lf 138001394393243) (lf 138001394393243)) (node (lf 16443547845) (lf 8781713142954398154832) (lf 16443547845) (lf 16443547845)) (lf 3227925)) (node (node (lf 88521223397517) (lf 9445426594857286320136) (lf 88521223397517) (lf 88521223397517)) (node (lf 17114325167) (lf 7231916395095520575514) (lf 17114325167) (lf 17114325167)) (lf 62129856897071) (lf 3318163)) (node (node (lf 1008911880453079196) (lf 8559982881516640485388) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 745551) (lf 108863462883376) (lf 745551) (lf 745551)) (lf 8121131109) (lf 139648580960286))) (node (node (node (lf 10268778629) (lf 7084360458003596869660) (lf 10268778629) (lf 10268778629)) (node (lf 1369155862660497452) (lf 108861181181966) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 69825498701855) (lf 8781695117560772362300) (lf 69825498701855) (lf 69825498701855)) (lf 70926889590897)) (node (node (lf 31338296188937) (lf 1135039060915486832) (lf 31338296188937) (lf 31338296188937)) (node (lf 68723570860077) (lf 8707655917696434176020) (lf 68723570860077) (lf 68723570860077)) (node (lf 1908841) (lf 9445804952201567518828) (lf 1908841) (lf 1908841)) (lf 3440941)) (node (node (lf 52229017165851) (lf 8707655911099364409352) (lf 52229017165851) (lf 52229017165851)) (node (lf 141300197728441) (lf 8781532969282489057306) (lf 141300197728441) (lf 141300197728441)) (lf 62129856946225) (lf 3309935)) (node (node (lf 12148121733) (lf 127552744914956) (lf 12148121733) (lf 12148121733)) (node (lf 6375989319) (lf 127556503011396) (lf 6375989319) (lf 6375989319)) (lf 9298276040562678857908) (lf 102266661453876)))) (node (node (node (node (lf 1335429) (lf 14228717652) (lf 1335429) (lf 1335429)) (node (lf 1515657) (lf 7674737324360576057356) (lf 1515657) (lf 1515657)) (node (lf 14295916691) (lf 129757271130206) (lf 14295916691) (lf 14295916691)) (lf 70926889492541)) (node (node (lf 11678236815) (lf 9298275991627431346204) (lf 11678236815) (lf 11678236815)) (node (lf 1515687) (lf 8560181040999756775438) (lf 1515687) (lf 1515687)) (node (lf 6510223393) (lf 8781650085962545086532) (lf 6510223393) (lf 6510223393)) (lf 141304224751809)) (node (node (lf 87421711769747) (lf 8781280757807751200776) (lf 87421711769747) (lf 87421711769747)) (node (lf 139101174472861) (lf 127553281785876) (lf 139101174472861) (lf 139101174472861)) (lf 7449960547) (lf 3195205)) (node (node (lf 122608365592731) (lf 9445804897225986129928) (lf 122608365592731) (lf 122608365592731)) (node (lf 14295834821) (lf 122056528871456) (lf 14295834821) (lf 14295834821)) (lf 141303419363561) (lf 3309953))) (node (node (node (lf 10000375941) (lf 136354475212896) (lf 10000375941) (lf 10000375941)) (node (lf 15906250925) (lf 8781650055176219508748) (lf 15906250925) (lf 15906250925)) (node (lf 1540278906820018198) (lf 8191246178216592326704) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 70927023726687)) (node (node (lf 99516071190675) (lf 7084387492795500675124) (lf 99516071190675) (lf 99516071190675)) (node (lf 16711622837) (lf 84672327663636) (lf 16711622837) (lf 16711622837)) (node (lf 1876069) (lf 9445732873716808532038) (lf 1876069) (lf 1876069)) (lf 3326217)) (node (node (lf 1946378253) (lf 8559955857719852957704) (lf 1946378253) (lf 1946378253)) (node (lf 4228341791) (lf 9445453626350655242266) (lf 4228341791) (lf 4228341791)) (lf 16175177957) (lf 3342673)) (node (node (lf 10625756967207516225564) (lf 8191020978444014092300) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 110514274869385) (lf 8191291205416773091360) (lf 110514274869385) (lf 110514274869385)) (lf 9445818463007429755056) (lf 116558702215196))) (node (node (node (lf 13355786375) (lf 7822284261949826400280) (lf 13355786375) (lf 13355786375)) (node (lf 131403519221903) (lf 6936669404126758780942) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107602973) (lf 7305793462074738245692) (lf 6107602973) (lf 6107602973)) (lf 1148555359906676926)) (node (node (lf 10268893331) (lf 9150593972437638709312) (lf 10268893331) (lf 10268893331)) (node (lf 1126004373065261210) (lf 1212436) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 61029942616135) (lf 130856782774366) (lf 61029942616135) (lf 61029942616135)) (lf 3408153)) (node (node (lf 103914386186381) (lf 96766150443016) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221944865) (lf 8560081968405024210970) (lf 35738221944865) (lf 35738221944865)) (lf 110621361578709332299202606) (lf 3408231)) (node (node (lf 1859747) (lf 6936696424625011425292) (lf 1859747) (lf 1859747)) (node (lf 12175328519692063621130) (lf 127555160834096) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 8389566517) (lf 13423181868))) (node (node (node (lf 122891) (lf 9297996768450533867548) (lf 122891) (lf 122891)) (node (lf 12953460911) (lf 129751902421006) (lf 12953460911) (lf 12953460911)) (node (lf 140202833862871) (lf 7674737355146901635140) (lf 140202833862871) (lf 140202833862871)) (lf 70926889525313)) (node (node (lf 88520954929301) (lf 9372026976508780085344) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738221912093) (lf 103364025614356) (lf 35738221912093) (lf 35738221912093)) (lf 66528037642341) (lf 3309873)) (node (node (lf 52228882915343) (lf 107761266884616) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115288670369) (lf 122056126218266) (lf 106115288670369) (lf 106115288670369)) (lf 70926084202545) (lf 3391859)) (node (node (lf 1433767) (lf 7231916387398939181068) (lf 1433767) (lf 1433767)) (node (lf 6375989263) (lf 1622086) (lf 6375989263) (lf 6375989263)) (lf 1693419988130267192) (lf 131953475846196)))) (node (node (node (node (lf 89070240841860) (lf 16107765872) (lf 89070240841860) (lf 89070240841860)) (node (lf 15637881009) (lf 114358605185036) (lf 15637881009) (lf 15637881009)) (node (lf 5704933445) (lf 140753058660456) (lf 5704933445) (lf 5704933445)) (lf 141304224768237)) (node (node (lf 10403094675) (lf 9297969755648862617644) (lf 10403094675) (lf 10403094675)) (node (lf 1368215) (lf 127552879132686) (lf 1368215) (lf 1368215)) (node (lf 123710025113761) (lf 9445777908613570691140) (lf 123710025113761) (lf 123710025113761)) (lf 9482770506747171700928)) (node (node (lf 86871888846994) (lf 6493893499862860808200) (lf 86871888846994) (lf 86871888846994)) (node (lf 139100905906333) (lf 8707863083279293595668) (lf 139100905906333) (lf 139100905906333)) (lf 62129722712165) (lf 3342661)) (node (node (lf 8191075032088930599054) (lf 78074720927756) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1630279) (lf 7674638256163890004000) (lf 1630279) (lf 1630279)) (lf 141303419363505) (lf 85772107743256))) (node (node (node (lf 1613957) (lf 131956831289446) (lf 1613957) (lf 1613957)) (node (lf 15906349229) (lf 9445804899425009385484) (lf 15906349229) (lf 15906349229)) (node (lf 122609976533143) (lf 8707800048277673082928) (lf 122609976533143) (lf 122609976533143)) (lf 14093884496544365527102)) (node (node (lf 99516339658901) (lf 8265006135112823734324) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515673) (lf 8707556838504631844884) (lf 1515673) (lf 1515673)) (node (lf 13134604257418583777378) (lf 129756331606096) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3260685)) (node (node (lf 33537319477261) (lf 5903651732698609958920) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953575611) (lf 108861986488346) (lf 12953575611) (lf 12953575611)) (lf 16980484325) (lf 3473751)) (node (node (lf 123705863954589) (lf 9445399575458545303564) (lf 123705863954589) (lf 123705863954589)) (node (lf 128106595131529) (lf 129753110380576) (lf 128106595131529) (lf 128106595131529)) (lf 2007267) (lf 126454307012636))) (node (node (node (lf 13355901063) (lf 6862963500321660567580) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176731410598) (lf 8707556835206096961550) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8389304349) (lf 108864268189756) (lf 8389304349) (lf 8389304349)) (lf 70927023841377)) (node (node (lf 10671546515) (lf 9298239982621621616704) (lf 10671546515) (lf 10671546515)) (node (lf 35738222026805) (lf 130851816718356) (lf 35738222026805) (lf 35738222026805)) (node (lf 131407277777095) (lf 140753058660456) (lf 131407277777095) (lf 131407277777095)) (lf 3195163)) (node (node (lf 103914386137229) (lf 1114120) (lf 103914386137229) (lf 103914386137229)) (node (lf 96716463925156082222497824) (lf 7305757414586021543962) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 140203773452463) (lf 3539307)) (node (node (lf 12148121763) (lf 8707583855704349605900) (lf 12148121763) (lf 12148121763)) (node (lf 1941701) (lf 108864268189756) (lf 1941701) (lf 1941701)) (lf 16712114405) (lf 136350985551916))) (node (node (node (lf 1206988890263601156) (lf 1026930676673052700) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1387172460931514421) (lf 96766553096206) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 123160269340830) (lf 9445624786226239815748) (lf 123160269340830) (lf 123160269340830)) (lf 70926620958785)) (node (node (lf 101715631349909) (lf 9298276037806919712880) (lf 101715631349909) (lf 101715631349909)) (node (lf 68723570810925) (lf 8781496937186935144468) (lf 68723570810925) (lf 68723570810925)) (lf 15638257893) (lf 3522869)) (node (node (lf 88521357615247) (lf 108860778528776) (lf 88521357615247) (lf 88521357615247)) (node (lf 9445602264933595545776) (lf 8707863086577828479002) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 62129722695729) (lf 3375481)) (node (node (lf 15503515811) (lf 8781442889593360089100) (lf 15503515811) (lf 15503515811)) (node (lf 184724396580942) (lf 1704016) (lf 184724396580942) (lf 184724396580942)) (lf 136905574121656) (lf 123157785346106))))) (node (node (node (node (node (lf 548869) (lf 116561118134336) (lf 548869) (lf 548869)) (node (lf 1908903) (lf 8560136003903971360780) (lf 1908903) (lf 1908903)) (node (lf 16174948553) (lf 140751448047696) (lf 16174948553) (lf 16174948553)) (lf 8255266875)) (node (node (lf 9961448981879698046982) (lf 8855446047466539712540) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12416622741) (lf 103363622961166) (lf 12416622741) (lf 12416622741)) (node (lf 6510338129) (lf 122058944790596) (lf 6510338129) (lf 6510338129)) (lf 141304359002337)) (node (node (lf 828746454143238280) (lf 76974940848136) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115557187741) (lf 8781532965983954173972) (lf 106115557187741) (lf 106115557187741)) (lf 16712016101) (lf 3522875)) (node (node (lf 105014166282383) (lf 127552476479496) (lf 105014166282383) (lf 105014166282383)) (node (lf 565315) (lf 9445804907121590779930) (lf 565315) (lf 565315)) (lf 70926084153393) (lf 3219847))) (node (node (node (lf 1409392645) (lf 131955623329876) (lf 1409392645) (lf 1409392645)) (node (lf 33538393350157) (lf 9445669791436188024844) (lf 33538393350157) (lf 33538393350157)) (node (lf 134154714497220) (lf 107763951239216) (lf 134154714497220) (lf 134154714497220)) (lf 139104664527037)) (node (node (lf 945840594210685075) (lf 9298023798844391161900) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 8120639541) (lf 8781650056275731136526) (lf 8120639541) (lf 8120639541)) (node (lf 140752589668512) (lf 9445669823322025230406) (lf 140752589668512) (lf 140752589668512)) (lf 3318163)) (node (node (lf 18143888236557) (lf 5682263782215928414216) (lf 18143888236557) (lf 18143888236557)) (node (lf 9298010295745849426076) (lf 8781713109969049321492) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 68726792478765) (lf 3195211)) (node (node (lf 1318945) (lf 5682263784414951669772) (lf 1318945) (lf 1318945)) (node (lf 127007083520135) (lf 8560136014899087638560) (lf 127007083520135) (lf 127007083520135)) (lf 141303419347121) (lf 123155503644696))) (node (node (node (lf 1543626759) (lf 139654620758136) (lf 1543626759) (lf 1543626759)) (node (lf 61027123601455) (lf 7231790287708884205582) (lf 61027123601455) (lf 61027123601455)) (node (lf 745555) (lf 140749300564016) (lf 745555) (lf 745555)) (lf 140204578824415)) (node (node (lf 7822230220957885309074) (lf 8265006138411358617658) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1414197357364871227) (lf 8560009907512451268628) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 15638241477) (lf 9445732879214366670928) (lf 15638241477) (lf 15638241477)) (lf 3244303)) (node (node (lf 4093878293) (lf 8559982879317617229832) (lf 4093878293) (lf 4093878293)) (node (lf 12819325087) (lf 129752707727386) (lf 12819325087) (lf 12819325087)) (lf 62129856929895) (lf 3342685)) (node (node (lf 864779649745649816) (lf 7305604284502109274124) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1044945627757707400) (lf 9445795903220870905888) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 137455329886418) (lf 13423067166))) (node (node (node (lf 145137145552902) (lf 9150368772665060474908) (lf 145137145552902) (lf 145137145552902)) (node (lf 62125695688749) (lf 96766553096206) (lf 62125695688749) (lf 62125695688749)) (node (lf 1826911) (lf 129754989428796) (lf 1826911) (lf 1826911)) (lf 70927023743073)) (node (node (lf 7895918115861830975622) (lf 1080989268317175908) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33539064504349) (lf 96766955749396) (lf 33539064504349) (lf 33539064504349)) (node (lf 1071984270166999206) (lf 8781713150650979549278) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3211553)) (node (node (lf 1302559) (lf 140746616209416) (lf 1302559) (lf 1302559)) (node (lf 141300197744801) (lf 8191237158922709663770) (lf 141300197744801) (lf 141300197744801)) (lf 1974385) (lf 3342701)) (node (node (lf 1482885) (lf 107761535320076) (lf 1482885) (lf 1482885)) (node (lf 6376005711) (lf 114362363281476) (lf 6376005711) (lf 6376005711)) (lf 16980549813) (lf 123156980039726)))) (node (node (node (node (lf 548883) (lf 136352327729216) (lf 548883) (lf 548883)) (node (lf 1515697) (lf 8707745985290935238668) (lf 1515697) (lf 1515697)) (node (lf 1728595) (lf 1949806) (lf 1728595) (lf 1728595)) (lf 139654890217658)) (node (node (lf 95668115988614) (lf 8855464061865049227292) (lf 95668115988614) (lf 95668115988614)) (node (lf 1098981675520925844) (lf 9445615749340171108366) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 53332689952801) (lf 140750642741316) (lf 53332689952801) (lf 53332689952801)) (lf 141304358904001)) (node (node (lf 85232590831888008332066826) (lf 7674476113383164837896) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 139100906021021) (lf 8781541973183208931348) (lf 139100906021021) (lf 139100906021021)) (lf 7449976939) (lf 3522881)) (node (node (lf 122606218076311) (lf 9445732839631948070920) (lf 122606218076311) (lf 122606218076311)) (node (lf 1459212463387459588) (lf 108862389141536) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 132507192107241) (lf 3408255))) (node (node (node (lf 10000343173) (lf 125359358771296) (lf 10000343173) (lf 10000343173)) (node (lf 1351139265865973805) (lf 130851279847436) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 134154714382484) (lf 8781532981377116962864) (lf 134154714382484) (lf 134154714382484)) (lf 1139548161054703804)) (node (node (lf 83418980732527781374738436) (lf 8855446056262632734764) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953526453) (lf 9445795893325266255886) (lf 12953526453) (lf 12953526453)) (node (lf 15504023779) (lf 130855172161606) (lf 15504023779) (lf 15504023779)) (lf 3178761)) (node (node (lf 33537051025429) (lf 7231790284410349322248) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362592303) (lf 6936696432321592819738) (lf 4362592303) (lf 4362592303)) (lf 13429788193594314407980) (lf 3244369)) (node (node (lf 53328528777241) (lf 7305577262904345001996) (lf 53328528777241) (lf 53328528777241)) (node (lf 126457260597382) (lf 8707745996286051516448) (lf 126457260597382) (lf 126457260597382)) (lf 8892402629997261095088) (lf 102265050841116))) (node (node (node (lf 9597689991) (lf 7822131139562495524888) (lf 9597689991) (lf 9597689991)) (node (lf 131403519221927) (lf 9445399576558056931342) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510305365) (lf 8707908134668730171440) (lf 6510305365) (lf 6510305365)) (lf 1153061709118554302)) (node (node (lf 2080579607) (lf 9298239979323086733370) (lf 2080579607) (lf 2080579607)) (node (lf 138001528610971) (lf 107762072190996) (lf 138001528610971) (lf 138001528610971)) (node (lf 9003074085041039229124) (lf 9445795929609149972560) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277077)) (node (node (lf 103914654638235) (lf 87970057289736) (lf 103914654638235) (lf 103914654638235)) (node (lf 17114325151) (lf 7305703371390492999706) (lf 17114325151) (lf 17114325151)) (lf 69826438324271) (lf 3514795)) (node (node (lf 1008911880453079192) (lf 9445426597056309575692) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 876623) (lf 114361021104176) (lf 876623) (lf 876623)) (lf 8121131093) (lf 98967589650476))) (node (node (node (lf 13490135177) (lf 900818891990007836) (lf 13490135177) (lf 13490135177)) (node (lf 11216124835161333678124) (lf 114358739402766) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 69825364418591) (lf 9445777904215524180028) (lf 69825364418591) (lf 69825364418591)) (lf 70926889590881)) (node (node (lf 10330428900450345598996) (lf 8855464099248444571744) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738221977645) (lf 8781442893991406600212) (lf 35738221977645) (lf 35738221977645)) (lf 62129454243941) (lf 3457325)) (node (node (lf 18144022421519) (lf 7305757404690416893960) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557105825) (lf 9445615755937240875034) (lf 106115557105825) (lf 106115557105825)) (lf 62129856913489) (lf 3441009)) (node (node (lf 15369412741) (lf 129751768203276) (lf 15369412741) (lf 15369412741)) (node (lf 7449731143) (lf 129755526299716) (lf 7449731143) (lf 7449731143)) (lf 2039929) (lf 105565196386356)))) (node (node (node (node (lf 1204359) (lf 15034024032) (lf 1204359) (lf 1204359)) (node (lf 1908921) (lf 108861046964236) (lf 1908921) (lf 1908921)) (node (lf 14430134419) (lf 130856782774366) (lf 14430134419) (lf 14430134419)) (lf 8658067517)) (node (node (lf 95668115988614) (lf 6862999537914772619308) (lf 95668115988614) (lf 95668115988614)) (node (lf 1515671) (lf 114358739402766) (lf 1515671) (lf 1515671)) (node (lf 8657838113) (lf 9445732872617296904260) (lf 8657838113) (lf 8657838113)) (lf 141304224686305)) (node (node (lf 102815008792731) (lf 9445363544462503018504) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996946589) (lf 129752305074196) (lf 103915996946589) (lf 103915996946589)) (lf 8255299691) (lf 3227973)) (node (node (lf 122606218043535) (lf 5460875833932270125068) (lf 122606218043535) (lf 122606218043535)) (node (lf 13490495621) (lf 127554087092256) (lf 13490495621) (lf 13490495621)) (lf 132507192074449) (lf 15033171979))) (node (node (node (lf 1155205) (lf 138553498501216) (lf 1155205) (lf 1155205)) (node (lf 103915728511117) (lf 9445732841830971326476) (lf 103915728511117) (lf 103915728511117)) (node (lf 1540282755446259734) (lf 8707755012281399296048) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 69826438225983)) (node (node (lf 117108257235091) (lf 8264979113515059462196) (lf 117108257235091) (lf 117108257235091)) (node (lf 1581241) (lf 6936669407425293664276) (lf 1581241) (lf 1581241)) (node (lf 57731139264581) (lf 9445777909713082318918) (lf 57731139264581) (lf 57731139264581)) (lf 3178765)) (node (node (lf 4093878299) (lf 8707529810309797806088) (lf 4093878299) (lf 4093878299)) (node (lf 8523341883) (lf 96767358402586) (lf 8523341883) (lf 8523341883)) (lf 16980517101) (lf 3359063)) (node (node (lf 10625756967207516209176) (lf 8559955859918876213260) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 128107132035271) (lf 9445669802431304302624) (lf 128107132035271) (lf 128107132035271)) (lf 811091) (lf 117658213859356))) (node (node (node (lf 10134610055) (lf 8265096191712208519192) (lf 10134610055) (lf 10134610055)) (node (lf 131403384938639) (lf 84671925010446) (lf 131403384938639) (lf 131403384938639)) (node (lf 8389402709) (lf 107764756545596) (lf 8389402709) (lf 8389402709)) (lf 2105473)) (node (node (lf 10671562903) (lf 9298167925027583557696) (lf 10671562903) (lf 10671562903)) (node (lf 137451571470490) (lf 122055723565076) (lf 137451571470490) (lf 137451571470490)) (node (lf 13208364209916567371814) (lf 140752387571806) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3490073)) (node (node (lf 88521223348365) (lf 103363220307976) (lf 88521223348365) (lf 88521223348365)) (node (lf 70922862567473) (lf 8707655920994969059354) (lf 70922862567473) (lf 70922862567473)) (lf 140203907735783) (lf 3424615)) (node (node (lf 1417379) (lf 7674566187574735667212) (lf 1417379) (lf 1417379)) (node (lf 1712325) (lf 129754184122416) (lf 1712325) (lf 1712325)) (lf 7852564565) (lf 117659287601196))) (node (node (node (lf 221195) (lf 900825489059872796) (lf 221195) (lf 221195)) (node (lf 12953460909) (lf 130851414065166) (lf 12953460909) (lf 12953460909)) (node (lf 123710025162911) (lf 108864805060676) (lf 123710025162911) (lf 123710025162911)) (lf 70926889394241)) (node (node (lf 84122774184073) (lf 9298276029010826690656) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723839311917) (lf 8191201126827155750932) (lf 68723839311917) (lf 68723839311917)) (lf 1621357445551800420) (lf 3326257)) (node (node (lf 86440483642843358226989070) (lf 8560172030501967134728) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 141300197695649) (lf 129752707727386) (lf 141300197695649) (lf 141300197695649)) (lf 62129856716849) (lf 3424627)) (node (node (lf 1368199) (lf 7305703363693911605260) (lf 1368199) (lf 1368199)) (node (lf 7449731087) (lf 127556637229126) (lf 7449731087) (lf 7449731087)) (lf 140754200461544) (lf 138550545711156)))) (node (node (node (node (lf 1089541) (lf 16644636792) (lf 1089541) (lf 1089541)) (node (lf 15637815433) (lf 8191291194421656813580) (lf 15637815433) (lf 15637815433)) (node (lf 7852433477) (lf 140753327095916) (lf 7852433477) (lf 7852433477)) (lf 139105067180221)) (node (node (lf 14161191059) (lf 7084387488397454164012) (lf 14161191059) (lf 14161191059)) (node (lf 104465954029718) (lf 129751902421006) (lf 104465954029718) (lf 104465954029718)) (node (lf 141302345490593) (lf 8781713136357328388164) (lf 141302345490593) (lf 141302345490593)) (lf 9482770506746634698944)) (node (node (lf 102265185861787) (lf 6936615357632695353352) (lf 102265185861787) (lf 102265185861787)) (node (lf 7084401006900703232156) (lf 8781650059574266019860) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 68727060930667) (lf 3162439)) (node (node (lf 8191210140627843104918) (lf 6936615359831718608908) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12027736550504854511682) (lf 96767761055776) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 132507191877809) (lf 94568200896536))) (node (node (node (lf 1105927) (lf 136355548954736) (lf 1105927) (lf 1105927)) (node (lf 15906218125) (lf 5682263785514463297550) (lf 15906218125) (lf 15906218125)) (node (lf 122060220809366) (lf 122057602613296) (lf 122060220809366) (lf 122060220809366)) (lf 141304358985967)) (node (node (lf 117108525703317) (lf 8855301945472603127860) (lf 117108525703317) (lf 117108525703317)) (node (lf 2039993) (lf 9445426601454356086804) (lf 2039993) (lf 2039993)) (node (lf 15638241507) (lf 140751448047696) (lf 15638241507) (lf 15638241507)) (lf 3293453)) (node (node (lf 2214830093) (lf 84671522357256) (lf 2214830093) (lf 2214830093)) (node (lf 12953575599) (lf 114359544709146) (lf 12953575599) (lf 12953575599)) (lf 15906676909) (lf 3490135)) (node (node (lf 123708011454623) (lf 5903651734897633214476) (lf 123708011454623) (lf 123708011454623)) (node (lf 128107132035209) (lf 140748226822176) (lf 128107132035209) (lf 128107132035209)) (lf 2007251) (lf 131951865233436))) (node (node (node (lf 13356032135) (lf 7084324429206577840156) (lf 13356032135) (lf 13356032135)) (node (lf 1071953480082833550) (lf 87970459942926) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1567320846489043028) (lf 8560181066288524214332) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 70927023841345)) (node (node (lf 14429642899) (lf 9372026958916594040896) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026797) (lf 140747421515796) (lf 35738222026797) (lf 35738222026797)) (node (lf 128108608413863) (lf 130857722298476) (lf 128108608413863) (lf 128108608413863)) (lf 3277083)) (node (node (lf 720662262378037388) (lf 122054918258696) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 96718788228421268288241712) (lf 8191201130125690634266) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 139654084813030) (lf 3178861)) (node (node (lf 15369412771) (lf 8781370831999322030092) (lf 15369412771) (lf 15369412771)) (node (lf 1613965) (lf 1540156) (lf 1613965) (lf 1613965)) (lf 16712114389) (lf 138550008840236))) (node (node (node (lf 1206988891270258698) (lf 1080973872201596956) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11363716799950966136852) (lf 8560081961807954444302) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 139653010940062) (lf 8191291225207982391364) (lf 139653010940062) (lf 139653010940062)) (lf 70926084087873)) (node (node (lf 101715094446217) (lf 9372063014101892137072) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723570810909) (lf 7305793440084505690132) (lf 68723570810909) (lf 68723570810909)) (lf 16175145191) (lf 3408183)) (node (node (lf 105014166282395) (lf 8191246156226359771144) (lf 105014166282395) (lf 105014166282395)) (node (lf 9445602264933595545760) (lf 9445732849527552720922) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 70926084186193) (lf 3408249)) (node (node (lf 11745419399) (lf 7231970430594467725324) (lf 11745419399) (lf 11745419399)) (node (lf 184725470322766) (lf 122059750096976) (lf 184725470322766) (lf 184725470322766)) (lf 140754200363192) (lf 131953878499386))))))
set_option maxRecDepth 524288 in
private def p24660 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14ba487c90f1766024400b8dfd012a09645fa83e51c4e0d5c66782d104860f3c6668e230a5d333e7088cce9c471d843c386f304d9333617182f30fa207843f647578f021d5a487cbb317ea0fb41f2890f130306245ff490f97ea0f944878125029204dc0a38e228def1c2c37b490f97ea243c1f28e2707a22604511807f19871afc3a686f504e526065fa890f07ca389c1e786190a5e1d843c386f304e5243e6ef8bf507ca0f441e78cc3121e37044c04cc397ea0f941f683d1079e330c5fa8ccd07ca389c1ab8e2d18062ecc5fa83e51bc238445134e2d87ca0f4430c8a23004201fc715c6b90f0e1ac46894e278452300a666c3cf07ca0fbc6668a2507a23702710c4130b8d2ece5fa8bb307ca31823bac7750b712ece5fa8e211c4e2eca714c03502a202740654e2784520f3c30c852f0ec21e1c379835504e5389600b809097672ecc5fa4cc3943e37046614bb387ca2eca094c1291391388e4e48ddd136138861f28c029c3f0f4403f46a5805212e435243cb87960e3c22b88329c3b035c6d54e1b88c238666f4872c9c2f1d843c3872c80d306046ee406780d200040334d1d8326058267fc3d1079e00a468e8cff01011b363bd86cc8db71b6c3c287128e771e0439d4e1583ea09726f2c47d0122104c6f24e1385820a7a374c70b0dd138460c48de69c1f0e04120885e99670fa41f38cb29c1b156c452c2411149382e07480c49c13192c23f45c18b7a17043174e078b36381632085629c07166c12088629c030d1c6ffc60b05a537f60a6811c9bf71224231475f87a20f343af87650f0a1d3436d86bf021e00140404df981fe0a7a6fbc0fb00e137d612087da9be70624048805700b2005c04a849d08fe0d346f88163024618341694df181fa0a7a6f7c04f012537b60c98ddc9bd71c2c3604de98f0e1d0a6f3c49f1b99379602b84409bc705042314de18042370a6efc04f0121377604e811c9bb7008403e4dd99b6a1cca6e1c3cf1b85375e2cc85609bab14ec29b83289ba701ec35b86b90f0a1e1c36d86b1021e002c0324dd1804201926bac1271b5a02646ba46df8ed61b7a6e7c59d0ac53736320847e9b9701541da83ae9b9313742af4dc780b637160c480909b8736f403e4dc18c3208b40a4852f19fe01fa6dfc36706ee0a7a6deccff0a5d36ee24a8bb89a4f00846934db989ba0ecc1d74db78926323a6dac74d0de936ce320869a9b631cd43a383fd079a11826b6c0291ad936be67c83ae9b5b01cc013813900f536ae0388da9857a04126d3c183030e0a7a6d2c4950805368e3a687649b4300f41cd4d9f81be10fa6acc3491ab1367604e801c9b370afc11146c38d861e1435749d3826a274a6ccc297052606926cbc7150e5936560148d9380fa36461fe8d8f8d821c2c39a4d8d868e0b426c5c6bb00ca1ace3bd86b29b1316ec2fd4d878f0e1d826c2c2c11a21360e14b82930335360615f85f89aff11340ba810e9afb0a6c1c14d7b838a0e026bccd6b00f935de36287158f0e1c526bac10f1ae7340c35b4d6d9ada01ea6b8c50d1a7d35be20984409adb0e3c6b5c6c10e161c72363c7230ef61b1a6b4c7490f0a1caa387c70f0e221e2a13fc0ad04fd359e1a5825a957304d455c493d826a24f21aec70d06b9358e19f8d629acb0afc6ab4d6383ea09d412d4d618a0e17e22fac2a70be91df61a6856084f30adc1a1827906f91cde3be87368dfb052457c46ab8d561bf26afc6090c991e3635480f08f070c4c15785e78bce0a3a3bec78d0ef91aa635487829abb0abc14745f58bea09f40d0c6f90efd06760ce829b0341356e09889be8ee704d455b47598bce1824315473d8e7a1dc43ac46d38bc20ad42fc46ad8d5a1dcc2dc426184c21b4a36ac6d50df31e2437c4d598c1a19426abc5db0bf12ace09f8ab29aab18242e346d781ce0a7a354c6a90dad354e30685c6979308b45e442618f1a1cda12fc25f053209826a8c2bd1a9f036c08346cf8ed61b3a318c17f02f60a7a316c6310b7618b26a6c60b05ad352e06d84b1882610fa1c2c5dd1a6507f60fe84b109cd042e2dd85c30855040e085829702050e061c282930701352615f85df0bf9351e46c88f50cf623e247fc8db11fa197c47f4d45868619423adc2bd044513de38d84f70d4f1a9c3ad47638ec61c5e3bd87169a870adc111829906f9350615d85fe9a7f0afc2ff442f856e0af40e74429885216fc2174d3d8b76170c2134d3b857a34e606d81089a6f037467c4d3583f213aa699c2bf0bf934c616085fc9a5f12bc2734d2d8bba17da695c0e308f20d3c694c43f0b861942693c07d1a4b09b4691c6b90f0e1bca690c091012601c4071834b057a33e268fc387097200941c846a580fa1aec35287170721347625c852c963703ac58d4d1b8d7a34663b587449a2f012468ac249011501f6039807c9a2701140324d118bb617ea045c0750115343e21985b90e721e243ba471f8f0a1c7a686c4dd075d342e024808a9a131adc683c7850d85341607c829e9a071e1436d4d018dba1e1c3624cff8eca1d3435f4cfd865a0b7c1634cfb882210ca67cc1f9053d0b1616f82c485ab0d2430682d499ef076c0f5801c91d713bc4754cf583f2139a282c1f90a0a0e942744cf389de12b425e4cf185460bbc13e4cef81b610fa105c21d04160a7a429c4ad09ad078e0eb81e300390aa615182a910a5) (q (ReplayFast.packedGroup 6 0x3772690c5c308811c36381870c9a3b074c00e47938846171a383c7070f25342e0a28027010133fe2978cf187a6118a5d2c14b17490e4e210839299db190434f4ccf81f2082257bc03915ed330e681844b021e003c37f4cb3889602640894ca389aa0e8a639c707058d31c6010807a98df09540494c6d8082022262dc22b1bb5136607a8df0897f12fc26c84b297ff095404a4bc78082022a5d9c05b012d2e9604e80c496bf01f4000808a91d711fc452c60d06920b4a3cac24916691e260ba874f0f0f002c044421b80b636e2104c20904360a7a3c2c05b01211e0602086b71a0e022a3bdc04f1a411de60398d6c8eef01dc6ba477581b637c23b8c3e507fd1d7611486c08d4b0e1c35245f58ba217d23a7c0771afd0e3e1c3838e87270e1c1c9438d870e0e321c8c3870721044e03b8112822301dc088439f87120e7a1d1c38907450e8627888ea821f01dc087408d80ea0232043c075010d022603a808886670e241d042c586660b1203dc07300f501fe039807e810301cc040471182962292385c3e519651c1e38887068db31c4436c45b98f0216e2370c70b0dc11b4638586d08d971c2c36547258f0e1c9239fc74f0e7d1d4e3b887528ddf1dc437747518f121dd23a6c7890ea11c0e3c487028e931d343ca47098e9a1c22391c77b0e451bfe3c286fe8e531e143a445b98eee16e2393c7790b7114663ae851887ab1ca41ea47258e4e0f5237fc72507a90a4637f8290966b0fc403a8d0a9663105c6cf4b2f857e358213cc68f04f10aa615582a88a0f176467843858a0e0e1257bc29f01fa0a1c0614a3b8e2a1ac23b6c24d053d1d8e3a6876c80a70144029829e8aa7143c2a9452d8ec614b2504c02914111ad638586b494130ffc39686b900f5281630c846293cb085c14f49df80b2095c049499b831a0a7a15cc2b91336328a3a1c1610f511b9e3a187870dce06d2380c221053d04a6380813d02511c064eb813316610f2e14887110e010ae615c83e507951b763c386dc93370f945fe462f803603221e5c58319590ae63178bf507e22a1c31786f317ea0fb41e5812505720f6c502899b026a05145af88a515ed266e1f6813f17490ae61e581250c5e1bcc15c83db024a1d7c3b5c19313351d7e3af89d50256270a3afc13f026a2cba360c22b13c90f2e3178bf507961b0237ac6b10d731e1c35c46c187da318a1e5c6f307b618bc3798bf504c61bd424e81891bbe0f2c4ef824113ca1f6c1e8c22b17c50f2e1f783d118e228244b9822b00fe3784360870b0e3a0f2a37ac62f13ca18bc633822b0de6098c37a84091be91bd637983d704562fd4317875f04c62cd43168a3b0dea165c0c981610f8616a467f876a947708ac51d4b359c0634746e649978042344a3b5c61318dd1d961ad8c6a8b53184c62d43cb87de184c63983d718b233fc0148c6d0b520f2a3afc3ef18d118be5fa875f0c5e0fb41f88a9a8c5f1bcc1ed8765024a1d7c3178bf507e2052409b8147133201a44cb47458e8a1dac38c47658de60f6c3b24a97884229223b2c75f17ea0fc454f8bf50de61d7c1f889a104520f441e786190a5e1d943a686bf010200a41eb8a8a9337389408e48a582fa377215cc49d0312377c04a80910392073419f805900ae0ae424e847d1be2353a3afc6f317ea1d7c45283db133528ee1318df493c30084661807c93bb00846e9475f8de60f6c3af498b9642108464c475f8de618bc131898b0482277c4ee875f0fb5277e24e81890de9277611487da931718bc0c480950486377c5fa83ef13ba262c51d8ced1326089c1ab802100fa348c137498b8c5e06246ef8bf507de08a430c8a2f1bc2262a459c24111652776379862f0312024402b8059093a36fc0e68df3039d26fe06481628c5f1bcc1ed8bf50c5e22945fa862f13370fb451483d1079e3702452c3ed19a518be3798bf507de0fc431788a507b60494487899b0326047408f8017014a028404b844104b2120c32382d2933705040a4899a921f05040a48137137d22961ed81410292277a317c6f307b618ba3b0c8131016198c40746f5812a156c23f462f8ec21bcc5fa83f10c5e22944d18a65044e387c1aa86bf0d821d3438586f50e8e09bc121890f1c0e2aba487c3cd0c2e241624b8462914b18bc3b086f3114a0d543af86f304c624140c981611c06383a482c26313020e044f082631209229613189dd044e22940c981611c060e043168bc706ae185c43d48a593ba089c1318981070218b45e383570c2e243a3afc22713dd18be13182290ebe0d5454b86f30ec21d7c59a83550452098c24d859b0c82229423d834106f6038c22082bb0b7e170c317869a966b0d541148263166a126c54bc3810c5a2a5a59ac47f0c820e04316861910212a5e30c890e93c3102445249059b9a0e0423f8e0d01291d7e11487610de62fd41f88263079e2a5c48281670326058470183810c5a186443d852f06ae2cd43af89e0952f0f441e78dc1133524166ef89051303126c6e6490587a20f3c4c08dc1120926061148263070218b430c8de113c20d5c487c241114d1d8637983db17ea0fbc66f8bf507de18641148a2f079e14bc3b2874d0d7e387a379cbf507ca31845fa83f107ca2a5c5d98bf507da0f944c08bf507da0f945ff8bf507ca0fbc602890f17ea0f94713809504860f3c13786f30f0e1d846018ccd8c32) (ReplayFast.packedGroup 6 0x3c0a7b3c3e907fd1c9e28785170e4d3c967928f2c9c870124683871f1c86022a7b2c44b0256043a7b1c141091611145024f61804a0e3a78bc029071d3a3e22287291a0e122c72e8173007e3a3a781c71f1a0e0124781808908623c5a7afc04507453d76115807c9b8708ac6e14f5b898a150a7acc439014a10627abc6250a853c46788807e9eab16246934cfb81a633ea7a9c2a70be5397e02e8e5e9ea3009c03d8d8f0ee1362e0208d8a9d9b3b340314f4f80360054064462f807218bc0f84f4d85a60482398c73107f936466c8807a9e97162c2014f3380820fac63686c31e653d2602d83ac9e8f0fa42bb83fe9cb7048472d811c9e8b0b7c3f74f4387e23c0a7a0c79d0f5a02b43da4f3f87d60ff279ec17518d9217e2f2862890bb0d3c32942eb85ea0bec17588b490b7217479d885b05ba217a79dc85d05c20b9c44c46df80821b7c032489f9832225e1168be090bb217444b82f1113d3ce61138bc917ad228679c88a7113a0b744504f399e72227c17488989e730b8c17988969e6f00946b08f329e6b0dcc0e640d581b2035400e4f33804a018a798c02900f91e266818d0707ea1e22797c6b90e5a0ffa796c4b9072139560148e549e5701247714f2981be0072793c3eb07fd3c966cb83fe8f170ffc0158ef28be317442f846ab8d561e2a6bcc0291af20e3a791c04100c93ace02e83ae8de700e4061426f84de1bcc6da8eb28a0314042fe4f219a0e2cd274fc0391d3e031278fc5890ee13c7628783e90dfd3c6e2c184009b9f19046e74f19845615b42974f1782ce11f278ac1350896043a789c1451dee3c4668d84609e1f3afc786c72d0e2a38d2785c44507ce1c92784c04907453c1e1a5825c9e0b038406b80709d9f00a47674dbd9b7a0202781c04906651dee01983b50ef502c665980b105d211926f8c44b1be11d1e3a284648dc31b843a34f01871e3bfe3a284609dfb05f46ef4efb9b1e100277cc0411ba13bde013814500f53bd602283329de7365c1c74ef1826a3626014807a8c9b194c32682931b1114362868d3289cf080427341fb803a07ec14f4eef802200640f84eed84b2061c04a4eeb877601546864ee98d421a7c773c5db1a653b960d286a980b6024a077c5cf01de1aa42f943318cbe0cc41b040cf819e02b40774ee387d60ffc365808a9dc318243284dfb888a37ea76fc5930ac13b761f4856f07fd3b6e0228ed98d9215bc39187709cff124c2b983fa8b6f1d5c39d84d70b6e10ca224c045088a1122729ce7f1bb91e4e0118e52884b10943c94ed782a2377276aced11da7363c75f4ed180423b3e09f807a9d9b3af41fe46df8dbe1aba034c14b00d13b2e0c481cc9d931b7c3954ec7892a05ac762c3eb1d820ff2365c6cb0e693b0e37f872a9d831cac6838c6c9d7f12541fe4ebd8d6a1cd24cdc0450042266a75dcdff02451c8e391872e9d73363c03d4eb780f63ad635d86b3132d3ace39983fe9d63363c03e4eaf88961c92756c18917fd3aae0c4847e9d532ffc753c20f1b4d1bc668386f089bf137c14f4ea59a0e3a52751c715071d35de6bb83909d43085410281e31d3f026c14f4e9d803a02e40f84e9b8d6a019274cc76d1d2f065c0484e9580920fc40444e0b804a0e3c70580628893112422380250666018c0688e949c17106c7054e95871e0e4419983a3083e12b46874e939bbe0d2c6f74e918332377a747c47108620eb2700c1211c0204723bdc055075e1dec1d64e8d884238d4745c7451a0917c615385f09d130a7412e4e878e321c7436786b51d0b02bc741c00b00c53a0630683490c9d39fe1a381209c6b00ac71a4e7d8326377a73dc16703651d2e36e874a9c3b38740384e7982ce3772380c20d0e0139de2268e7587e61bfa3b6c0910eda024a739ce45010139c612b8259053d39be0cb8199053d1db61a5876c9cdb105c2204d0589163412735c09d024139a635886b918e1399e21c84189ccb03a40d94e3d83be0072651c1d3053d266e09c8e3d1ca51b261f78ca2832306444cd43cb889605ac364810e81db03b41e587409cc710ec20c4e61806201c272fc05f053d39761fa81730111396e1a382d29cb301241f8816b024e34260448d0900f5395e01484b91cab391403d4e5381d6018a728cd6b072517ee2f085fa9c9f0fd40ba808c9c9b02740618e4b83b200722f5c0c30bd60312724c1891bbd391e4ef8da71bbd0e7e1f784d5073d39166b583908e9f0264096874e9c870e8c12184d10ac117ee15a85fa9c83027c20c4e3b9c76265a066c3a30d8e2cd2063c0cd0026031a3aacddb0e9b1bd46e844bd8eaa1d3425e4e3f868a37fa6e6c12d1b9938f637a807a9c771bd46ed4e39828a10843bc474b8e9611c26fac0331be938de31085c69c6b10841c74e338d461a8430486549c630d2430686548e4f12f43a987269c5f1a143154e2d848609b2713c09100ae0a7a68ac3f71a29388e22581129a0b111423041018202341270fc43d01cd383e38f87129c1b17943154e078e3e1aba701c0370466020a6fac3b500aa01c26f9c64108f537c604c8131021d378614f8dd381ba038400e46df9a0e0222364c6df0d9202226e6c099021d367e210802b0a4e14942328745072535fe00b8070875713741d54d758e26112c37f4d6d8c2616042974d6194760e4268ac0411a29353e09a807e897f075425f4d238296))) (q (ReplayFast.packedGroup 6 0x274387905689ef3a4c6ef8e1d077600c4027819f01c603741d8801d03b213447bf841b172e12e427b838ca0bb4174419505f809e16bc2ac89df0762415c071819ea0bb123c6dd505b9726160c82c87170e5e1c1460450599c6a2b5226fc3bb0442137c1d75055868a09720cbc19720a9415e10a8190a0ab085414f4ccd84523332712c1931c4a048a829cb310039413e225904ea0a3090c354504f82561182248c35b092206d2826c07708963e84825cf1d0e55279610389e499873e84661872aa09302840915047813a05440625045813a054c379502980ee40a2783c7851e0e1aa2821c04f00b60f1a820c251012a0d0413d4ab3828a04d45594e3d83de38f273bc03f00c92e565ca8b9b1cee2cb281fc165207b40340b04d1b9a36020274bc0571d2d40ee144815920730dbc194503784a202523b6c05b0f0a060c3b64b61829204d45b04ac1829205145604eff88423bfc71a50358826109a6b5c0811ad60e3a819c251030e023a36dce350db637c2818c4870926263a10ed031049a094410e8e26a063024c04a8057030e082a070c59301c13fbe7f78e34a05f00a4758ceb107fd2f0e2438493178540b61f4856f07f53fee7fd8e9aa0570f9c814c44d0dfd409e07480668b47168c7ad5025808a1b22088c44d02da0442811c0dd01ae1bca810c03903e2006c37980cb01d2106c0338a3b1ec1407e0c98090a03702740a9901aa03b027480dc0390512032a80cc04f1bed1c162478704a02f0e3c6cbcd97080540563968f74a0273bec03d501187920eba807c1890129403604e8122a0170c840a782d89dbf40241d84e279b4e389a070c2551dbe31bc2b1827b012a03841a782b719f14026071829ea00f0c8408b8328a00b00a47fd8770a0070fb43954f998722365c7f34f719b1e3e82239c3cf08e53cee06f8f988663197c1984e4d845a3dc21e5c12b0795379601c8e4c998701dc66145d18f0a379221bc5d1086d2d7e1f58b5e821f04d408743618ce20d82162c2df05890bae1758f3a9d6f0f9475f42a580423ada077c2ad01dd033e15280ce9b3f0f4c6cf4dc180e637020d0c2a703413e8e2c48fa29f5f127c7d74f3985b63ce25e4c22b17913b7e12a8ede9c3f017470f4e39870e38e21c9c02b07253f562778fd49eff00bc7bf4fd1854e3f42784c3f11e1114062ef85009bcf06046f34cb3826232ca296c52d07212cbe3498d848bbb17745975001908e204c33888489fff3fec1ff4ffd8b123c9a7fdcd97072135a61c88d971db911c622284708a9f01546fb4473888a121c2a4854f1eea35a42394da1807236827ccc0db08763e627fcc02f00e12e9601780fb17491df63be855e89fb12bc27e8cf49ca300a47288ef69e4b15ec7924da185121c3c26c86f2898f131c6d04779870e1de27fbc3e51ebd3fd66cb83fa9d1b04ec7464ccf829e0b240bf811a841308246678070841301441044ff38302053c08e4ff189163eb62228f129bef00bc6fb4d1780920fc47d68d169fdf35ac6854fed9f42363c7d54feb89aa20f270ec04f005a37bc70e8dde9fd310a43da4337866e11ca7f3c3e7090e0ff274dc3e71d353f960208e5c9fc708ac3524fe18e0e347a7efc151013a382a368c495004a1084075813b1b621ad43688e849fbb05446f64fdb8bbe17da7ecc3e90ad60ffa7a9c021132e1bd47ae43ed871211141f686fe8e6311841f38d190e613a3e1fa8e8e9d830fac7608ebe9d37123c1fe4e75823e048c04e81648e6f0fac75f47079d361c7231cc4451ce917c62bd8770886f03447a98737086d0cde19b8605058e1c1c31c41a19fa206842f8490f813a046a387c05f1a39180606d81048663180438783308ebf243c3af4fd788d633ea7eac1f30a9a214a7e9c0e30349172e1a2825a86c30aac2e582e30c060d84387c70f0c3514262848d3e9fa3174413e4fcf8d2a0aec6884fcd8ba23d4a7e5c34d0ca518ee300863a9f930d142b14e4f8d96393a6b9c34d1dc1043e225810f1ae601fa7e3c17316e939a601080411cd201927e2cbd11f87089c5ef4fc1896a3952686c3b71a193eee2f08fba9f7f16241ff4fbd856a0a3a7ddc2b50bf9390e1f88e429f7304fc09a8b32825b04b45a04fb78d1211fa7dacfb514c205b454d4fb582ea05ac5dc4fb3845630327d8c13113953c160be8e251bf938761a580711e0a387407f81f5053d3ebe322818b08fd3eb636386c89f5704fc03f4fa9805a3e1a7d3c227029201fa7d2c50b00e13e8e1f580411f1d3cf61fa8f3c8de31bc41364fa1892a10027cfc0451f221dc27cec431076106de07481b69c3338642314f9b84aa1aa2761cec307f5011e023816f01113e662f5842701893aa64ef8ea8803300640fe83ae9f2f01541d744e5895e13927cac0e9090a073a7c9c3eb00820ffc7c8cebd00c93e3e1ff8f8d9d7a37427c5c7711c0f3af44cb4d13808a344c70386c882b7056c11b80829f1302840bd811c9f0f056c0414f8580b634327c1c1531bd93e060ac837306513dfe04d80f70191043e09a810e9efb346c03f4f7b899213042e34f799df63bda7bbc1bd0f093dd6243870587ce1002377c3e907ce3252162c265058a08bc37787049ee700cc1cd4f718c32143c6de4e7f87d238d46cb8e7e9edf006c0e98af69baf09546eb4f6d804a1cbc3598d129ed70fa42b584009ed316242014f0387e2) (q (ReplayFast.packedGroup 6 0x8b4074812518c238e4602808902ce072c34b903b15a5021e1098d6114e2021c25c837900520e4438d87171b461a9c85784a1199e39a427d8965044a080c107827b045a01cc1c3825312ae0a7c84d895f07ea11141ea85ef024a05646cf892a8bdf17bc0e84ccf80520e4438e8deb0716376c0408d0b024a04d40a4904512ae24ac49f809d199e36841e350af84263584538808712b639a625c80291b170e444c3c71d0d6a3c8a043c987044a0de460084a104f6090c4b080411cd2374409286af039a341c04349879b16261a2f7c0d7039913ee287856909f614ac2f786110d45426e0c281cf01b611f2822c5ab2089425e118903aa0db1c3c14f4d6184263584836508585e61f3a6b0c02907d63c948428d6112c14216014807d0d761acc1f58f251e462582836c213005241b438d871d0e2e368c6f5872f00f629cc25c857b1e4a100c1e7845b0a5541d61e4881ca0db00a47968a9ca0cf143c2b5852ea08b12842064ef39de60ffa814c21112b90efe1df895c9c9b05247264d7788a61bfa602c3f71809358602080291f2601942948d60978f010401483eb1dc62f1c2948d769d47106c7514d8b8052362c03e4e2b805238aa80bc12503993e7635d80410d663742043c167010d241609f861312093e1e21089389e0f0a2482243f392be0fcc49f40c5818a2f42723c04f042a00c47249096818b03145fe4dfd842a391a062c0c5005230347ae86b90e5a160c201822b1d62370c22b8d789be3075400e4ddf840213aa692cd251eb9065e1f481968e4f00a479245158a2a1c9a66ac4ff0b5d2fe624c840296eb00dc7c346e180b60ebc35482011e0d03160628bfc87e70fcc81445b1813e109a2a9c4610dc237c20cbc50f0aa103160cb89eb1bbe2f4401b80c51bfa2fe406285831bfa3c1403083870b622dd42a98f4696eb33546e38cae8b63416c06245538e661cac3b1907716ea0fa41c581891b8e403c1e18243103a154c2d88633093e11fa6fec0c50b060094030838b1dda277c6fe8467090e405c836841b20ba2b540ab8bf500b6421426c909a9bfb277c77680610716416c6fe81571f3a32a4713805b210a0a5c5988af69f3b055c6e28e97002e2bda6fecf05071610a46fe8dc70f0a2dd483a8b129bfb0e2c1e18b0b08422052062c0c51885307e69e82d8818b031400880351bfa02440b38b170db62dda062cc1f07ce03142438fe720ce1cac02d87291f39031660f84671e0a01841c58eed13be121c7f3872d1eda2ddc6f48715195a11847b0805b210a2c5c20d8b3102ae031260fcc1f20ce371c6695067995a337c7b68f46983f334c6e390671b8a00fc74b8dc70312277c656905d1eda162c1fe8485183e42ba5fcc58307ce0ffc39687150e561ca46c383871e0a121c71a90b317f2143c83b8ccd156a42d68388b3897f341745fc47459c6a1d142304dfd802605f46fe50b380b63e763c286a91e0e059c1008f9d08e1416e022858320b61dc2858c091002e030c15781c688c3112c210813108c142be01286af0e26018c71a80e9039e07240ab8dbf1651307e0c4871f1dea10c42408641183d03be33280eea15b0a1c063505d9eda1dc26efc19713d630346ef905d12b942ae2e190a98882120a82ece491e0a417461f9089070e3dd43958b5120ee311282ec5831c9241746044ddf9bbe257282ec38b1eea1cb438a8e3520ba2b526efceed1bbe060c380804f1c9200b46ef8183071642ac85483c0a157013c4ef8eed020201c2854c215212d3e1e11d8f86a14f277c77682af1c4d429625c90a38452428630c8532a13f0784063509d8926100a062c4d90189426e59880c4a13301140128064a12f1aa43c281871b4e07ec100909596620ec270bce170a65424e19f837ca0bb00c402780fb040a085482e8da70f09065e0cb8bfca123143c31c508f86ae2eda677c41319de030a846c3870e3e112437f508b80361bca813c50f07de1c92687c41f083a343a743c02501d638d4210813b1d0d0576144815d204e031a69cc3430ca5065e0cb8d3913d542262b58c44a10f00947924d399a722f42842c3ad076213741e4508389c60ec282dc0251f2134e682d8b9285672cc406580c5056634e2705c151013a0114705505b981a160c4ae8da50b0600943968de91b0e1c547b08391083612d4841905b092a41fc5ef50838da22b52838c03720e141de03b9076a10308a430c850f0a5d41fe114861919ff050467f507d92be37b449f507b8c8e183a82dc0370476416a83cc4b50719416e0ae828909af032c25ec01b03e112b625684bd09ad065e0cb8bfc9c3b03fc82d4197832e27ac70e8c0ca0ef112c78e507582ce1b6a70ece1d17253a2614d8e88a0bb01c410c83c09c3b38745e84e918142007270ece9100de3872748ce910716160c83a802d009e3e94252905c9d230e2c83a8e911d2e1c0283ac3c11c3941ce1f283e7186941c611d9064a0df00ac792506d8056108480b506b9c6a2c5a834c57719bd419e1f28cac9fd715bc7f54dd987fe3764136506582ba020a831c02f01ee026c0625061842a081414f505f82a6048282dc2870de5415e07b809b01cd065e0cb89ea98a315ec2b58c50832f2f440cb8c0c99d715dc2c48cea89ef12945de905d0b1233620cbcddf1d2613dc102819689ef160c6f78ddf1c3a0eec749803120b6129482f905d09ee) (ReplayFast.packedGroup 6 0x2e5a76dcbfd042242cc49582131db62b62859c99b07be0f845fe8211042642fc85983ef092a0fec39687151c6a256285fc3ef008a1e4c359872f1d7d42f67078e34a177064c04b50b9832611f285bc72f0ee142ce2b5856f132140a67ec8988933740a45c989eb13362b52857c1930239426e0c9900ca11b027482f507d97fa41965f483db2097049c4f54e578c3231aa30ac6151cad409668f8e0f9c1e409281dc3db13b140ae1ed89ea9b9b0f7c4f5474b87c2322a226c44d0e963732810c3d717d108de11b9064a03b0fa41f38a349ff70f844f54fd78652401c0af4afb828a2bea3b9c1490ee52b162108ac48c23184475b4fc181ae067a6d3cda701213e76091811d029e0b4a03ecefb00f93e5609181629e7f0564144831e89af0a2426b493d827e24f279bc7bf0f6219a43e244d78072135a77cc3c90f65395e1ac83028f0f083c101829e8db705ac3c38f6489af0e441c784b50836135a230ce350e32346436784210db6026423081671f2a02ba723ce3915a907fe1f283fc83f707ec0ff829e9c570f947b683fc95f7052457d4dfb80aa0ee46fb4ded826a1e226f5c14912e1365e04e814b024118c6318811c9a3700a40a48d1b0c2e37ea11cc2391ead32ee1f48aa697f300a403e86bb0e2e0e4435c872d0d6e1c7c6838d79010e2cfc79f4bb3824a3f025cdc09d0296030a5cacdff0a852e460938c0c971f0eec1d64b3f8a5a1cf2596cd970721214e09a8a5c82e705cc74a473d9e123d0c74a8b3503e6214c39e8fd68f030d0c2b1424f849e1e024adc1531bb9227e80382d906411e06129829e824f0844093471b8e6e18466c78ece8a5b2cd42a68f08824f049c4ae445b824202942e34127999e347c38e8deb1da2116c6678d1f024e1844014871d1bd60204031852d0126016404a8135165a083c0c8452d8a5a3cda308c063044a184479b809300b2015c5cd859f041e410414f46119a3e1c4c38f806300e60e1c81286110d522e3a308c50f0a8a09345c78785041e06447378b94824f347c38e86b51bd6395c352822d1c8e36b40938ef914d2290403380e91e0e295a22dc45b12b6184468f871d0d6a37ac22d8e570d4a08b46308b911b5a049c569806701d23c1c59f461188b6084c65d445b8426116c031802912c212e4796871d0e2e37ac3978e69129e3fec6d68e57024a049c48d907d1255116e109845b0d4a302a22dc213044a08b43c0845b0c2215ec68f8e570e3a1c5c35a872f080606bc0334611844a08b422d8bf90e36184456c889f1c562ecc5fb4bf981d636b45e3c6bb0d66019a44fc225045a1c6c3088029113e39547fd8125024e304c6f68b44913f146c44f8289044a01cc1c384b50a4a083c8108203024a054c7378c71168a304c81586b68e3700a41f58f251815116e0318029172e12e42bd8d1f1e4a395c38d8717079e368c397852b08b6100a3c0c0630052090c3c0901d0c2209545e3903b15b23e7460d4bc780522f1c25c8e571ad23fec0928127182e37b45a44bc797f2306a308c02914d229cc25c857b1a3e3c9472b871b0e2e0f3c09281391b461cbc520852b178e0a243088a7906e20ca281dc0290972395c6b48139163140765cb8a5f097209546b48b9a9f3b0fa42b58f2f1b593cde12a8b9a9d4f143c7ec872d0e561cbc38a86b32119391e0318b929c570f940228f6d1c5641741fe8c710a5206bc79b4bf987d23b525c8c06317212f1e2bf8bf88f0300a41f58bc70f0201f2719c6330ec2199433588348cab3bb44ef8e268ad338cc7748d330b761952296c50f097215a42964da1841e1db2250c14b0941018e0318da10126025402c8ea69b43018c1268251041e389a6bac7850306391a6b0c7631a531ccc7ec435d8df20d7244bc4dd07563acc2af877d1a5115e623a855e89f7005c1d6406380c61a94667406380c613ec5388ccf005212e41c8871d0d6a1c6c6d18ef9042212e44b3892b0af2225a667c213181529be6ba8e34912f184c0a28cce8bd7397c21e83b089f7084c27d85eb0d4a08441ea89608bd713ec03180290bd6225c25c83910e36368c53c85790a661854534489784262a722f5c4fb0426018c014823102b20a2481c861114e612e41c8871b1b4614cc2bc8a7889f7084c031851b005208b42f58a6f18d6225c25c857907221c5c3978e6918c235842cf862d09f53586635802909720e4438d8da317ca184c6b04a6f8bd60894031851b00520dbc0ac828920720c7c3058a6f09720e4438e87170d6a1cbc6d08e691f3a167c13d82530c520b642f2901c9f3b3be4108895a9cd315ec7934da18972089414481592072184401483910e36368c6b0871d0d6a3be46cfc21112c929be2f5821300c600a453783910e3a1ad41088ef912c129be1b7822502b20a2418f90390c1600e428d84b503e2006c42f80ca8bd708b45348029042629cc25c83910e36368c112803900c6146c1b78159051240e418f86110c16358453b8a790af214ac1e7872714de167c107827b0406094c314829f09b2026c2f54d618a1e15a42954ccf9b3e14aa602d04b1fb1005600d8015019502361f58f270d9602322cec3d308bd13ee30988408943027457b43f5828602021eacf9d1bb5021e1f58eb080c708445388d610426021c2d58c0112b600a425c83910e3a1ad46f587131a0e16742d583790082376c0318e57044a)))) (q (q (ReplayFast.packedGroup 6 0x3361f880cc82d700947228dda801f0fac0b583cb0112003c3628d070e5621ea386c3eb0e261c5c683871f0e5e3a547a1846b07f917363e0870d0f7617342f9470d8f8207a4789435f84ca33f4386835e9e273f343d64ecd88423c4a230c13108c13a6e7da8b331f8e295a680c3e118191f8e46182dd11ad16f62e285bd084d0cb6196832f0fc5110e598801d07520394221410980c2042259fc0251fc124061f584b30e6d22761f2802900e6330c17dc7791caa282435c82fb1139229e74a86cb03fd227639681fe913306140c59060891f3c74247476f86820df23a7c7231e4d10563a78d011e790c060a282b285ff011476642fb8d6e1c7c68390cb167d0be62108ff0812f096404b42f5882a0482178c2f105ea0c0417d88c085eb0bc445382ff11310bc617a82f905e222723abc7570edd23fe158829e916b185c3098c6685db0bf417688b491770b7c17b82ef1175237e471905511fe240446f4e5d9d361b2c72e47059cba1b2c3824be39e722f8a82ac63320bd394e332905499d7160c6754c518b0631425e1c49517850d86196836083ab13040ea45a7813a394a11cc5a70471415e02890569cdb177c81a45a3846a168a23bc0e308ed037e06f8e6c84df0fe41374daf9cbe36ba4eec07713b93a7601c8e9ca1b3155c23d50d7813a394c42d50d582fa1e127d6c3e51f5a1e5239ecd070e3e1cf2869c09d02a2059c08e40cd809219042b1855f048613440664d7f9afe078406141978ad6065a26fc05509bd434635c872d0805433e325836506a12f8e5e48be2a19b01a45ad50cb8d6e1aec38f87171e1213bc1c846db87c22e32259c72d0db61caa0eac1d509c212ca864c1571c0531be63780570b3241041054ecd87ca3b32863c77d04b53c662878f18885717142de842aa18b10fc1d64eb39d6612c223bc4770961395e3098e5688c300ac2304d7f802635fa861c0fb02b2071a274c4410b8a13a2860ce39162d42fe0148390a17b399412e50b3867e0d2c0e7507da002417e83e88ff1202417a83ec6610cd2196c47049018cf61994480505f8cc2196446e49018ce2240282ac6590cc6235a829cc2708422b9a814c275056e424a6cccd99085d1bc6378808aa04b15942b086410b693eb62bb8d070e563e8236dc6dd1a0e1b6a7b8c05509fa0eba7a6c6c50e421cb42968f269e1f407c0c98e2500b2415404a4f018a1e15b46664d6d832611fa676c49f19d933c624a85831f421cb46f48d8720fd24161158fab0d7e1af46d18d191ada0f4c4824873826a31c2436c57707d21002435c04f012d14c603f86bf0d7a368c68c8cf10a61216e214809d1c3a00c4029885b01ee347414f485b8852027469e8f071e990bae42d82eb10e621ac16f886c90e70bbc172887291c73c0447188d50cd223e2471c6670cfe238a780c67b0cf2198446c40d980720a240f840d781ae036404849c3935604c44e14edb8912121c65f4ed18cb2204275ece33107132e666b849319713a961f28f6d1f7d3996049834b0121364601882b120c2014c7484cc3826a01ea601c41701be029a600c343067a183a5e2c05b075d2ebe7a386cb1a292e3610880c496bf1ff43f982e9106d2b1e2438fac8a97206c2a5882293971cb439586b91a0e2d7a036cee30002021a035c06d00d600724bfc49500563c3c21083cd1e0125be1f28f0e92bf008c2c48f9e92871fbc3fc82e9102124f617982e3117124c61e9846490f737a41f58075092a04ac2258fa10e4a147c231448f8e563daa1f9cea50d6d0ace0138d90836721ec174887283231ebc3d682dd0f61001e3a681b317fa001c0c88a170ad60fa42878211126204fc6e08fa112de1cb43958f830d72250c600807a8323001c5fe874d142e15ac287821100e624c44bf87050e5a1ae409f8bc51e15001e601821303662ff40038cc303222b1c4e541918a8a123c7b587350dd200ec02d809d003a00641ca803b0321001e2878211198624c45d7872d0e561ae4159893d00f6001c1f942b38a8a08445d7872d0d721cac01d807300b6027400e81fd07620acc03d80071e3a11144af42b3824a00ec10882b308462e32661c545042200e402d83c91e9200648294ac78ad60fa42878ac71985383e0b389cb198704ac661400d8012003478e4191813a1c3c3c2809d0072059c0c88287019603240928e649807016c101820f180536b625a841b07350b3604e82cd20bd300e737809092fb016c80f41b38e9a08440d9897d0e9a06cc5fe8a1712630fa42b58f711da106ce5fe8211036624c44884c01800e41da498c2111262146c1088dad0d721cb48144bc5800e01ea5d7c56b0e0a26120d9cad517fa125409d8f6b0e6a1ba407581b2891f123c5144b97891632e25c6c43f01c61e12564c48b198d06ce0d98ac782ce1e12297c52f0c322f7a561d0671b461ccc3b8474d972608443a6895c93d341dc395474d93d20f7c3a649e987de2ff476a89ea925302740b0474d97d20114012874d07de3e4475f474d8e9a0f841c5907d18051d36563874d12520114118821313d230047078ac28e9b1d34563c61113d51d36630804513d204f43a68d88846f00d411b4ac3804a135c09280650dea36224cdc0450ee23af43c9494f87c22c5a494c99b04220f841ef8edb0426253c5618ac912524094563494f929e2ebc4a990bd1789253e4a78b8d204a) (q (ReplayFast.packedGroup 6 0x1cee2c880cc8603121c18045cf846609542e744338dca1cec21944ad9ffe3bcc2eb84ac9d4f0f947534a058292281284ec57f2139441610889749c4317a4710477788961dda881c65f0cca21121e5c04907e20f2c0028e5885cf0ba417387c283f70d340fd43a387ca0e8c3b849d3827e274c599476780b61aa4121876707614406179827ca1ff04f4116807ea1fb36d413850fb971a2a7a391c3e503fe0e8e39183a29d930ffc7648ef2a1f307d42b0495388422c5a4a4c9890d572ef40758b168c3725244a98901124917566308d95140509f62ea827d0d56186a87bc227142d358e6b185628a0f0b942fa435d84ca0d742834e2f8c12176c71750f599d631446274e73805239ca858c09916ed413614b829d044525fe039897e84bb0d3412e41ed813607b2189c3430625411e02a83ac92e308444b842ed85ee0bb24e2c2bb1389409e01a90468d2b176c34a4449879a112207ec0fd216128262b5904c8bd70a5c2f5497f87ca282209dc13b12fd001e0d38006860b0e2481342af867a0abc182837ca1e70c2c45250f18bb6182431449ad867e1e02449c893191512ce25989aca1c729ac8718bca84fb0a8c13e50ef826a2d6a1afc2b706bd3bee77d807ea1db15dc758452d9a0e1c7c2964e8d9d1a331a790c2dd18d5100624a84008f1b390c395478b87e200a41c78d791de61c4c1338f2085f70fc4014807305f63622097c4210f150266097802b0131178e2f184ce8be700bc0a8808283db03dc70f41dd83ba07b2156c0d1055a1e342f94b97892a2e5a6bec2971af92e3e02a8b8e90eb272409889b0836706cc16e82f310e943ae0a78181023d43a631f860e9cb72ae472d45b1818e16c40615049804a3e62365c7950d963d1a7eac6490ac52ae60528f7a8e8f05ec824454d8b0a311a259c145157105062a6814109650e4e3a383928d2b1a542374dcf98d6089c6234d2584a6373a1fbc56d04560fdc12480011a493a461d983aa95832edc0a68a2693530d040dd837a84db15b413690668a9b2b042598147135112ce2a6813f0965153656089d480a3014474844ef86820cfc04a435f867e09d41c1410783e60d7a06ac4ef0a9901ae15e80d500d6041a6bfc02f1afd09de15b827706f91d5e15b827706f5163627a81a08a9b15347ea87570b193cbe797807e9577397c1d847cd8f9a04b455d50e78abe08042b144b3827605044d5440187d612cc20050a18b06184c24990a0a1cb163c2af50e384922fc2360c6c117c608a44f14e4f9c9e3dd22e8c1890ba13e063128289047a3e02870c23d0a85437e0148f5ca1bb0a2400a852aa1b70a2411e832880fb0fac03e50a19b8628ea841c8f111e619c4469505f906a19c44054a3b9eba363c78d48fb9476019a47cc25504f5236647c88fb0ce2236255dc1351575340e31285a10a851c6614b829303451b3e1498297037a045c0cf452b847a0362058c3d30a55026604c844b084238d438987191a061b3c68c80b0a0ab0a641498222a0a30d040d1408987d6022436587369d9300047644ec3890e11147614731890e11143985041890e3de2319c6330ac53fc602080250e0d3f8674a86cb0be13f3638987171e061cbc24281fe911b199433e888c9f8f1be43bf85cc9f7b1efc13487b09f6b39940cf4d8b804a362a59fc041167d3ec602f84e3075d0fee70d83fa9e73361c8504f2985c61fea474c0d502091e461a785628e7f0f247a446d58c3e171a31dc4a5095617862c88e048b9f024c02b90410f0d09fe3428ee0819f0aac2e781a9019e1b5413f446f857617e2208c34b1bc109f62ea82f304f903ce06880f2867711bc19d88e90c761cfc3c843138d120c4c1be42618bc23ef2078c1171b1903960728f28815b034420880ad086a09840784d5b9ab601443804d5b80e208340804d1389ea207a5ffc17d17fd1d9e26881968def016c80846f18042344a1fbc24907ee1bc2136c7670dee09241364d2785ba0682473d0511a4d200e0108eb08fef1fdc16e88028a5300942948f92912b20d441b865910710e661cc842891272f2c11589e6910f224c44488e7110d224e44988950ce62242449c67911252ace1088f39070527161a1868b0705269e55989a6935b271409889ac934f269c6ad89a8934f04ec09589a69e7b00b404146998d3216d279cc341067e21aa78ec0c518593c4e2108aba905b04d409889bc8f9b3ec44d946c198421b0463347cb8f861f1432c87c08f9300dc041446b9842052409b89c088d31f2c23587cd08d21f22236cc6b18c61234630446b88d611b44164edb8122096a766c7b919733b6c65c488b9112222c32c888c9387017c84148938cde224a473c66d11cd1dce3b989cd026e281a3b9c14917c1050e0a181450ee5050e0a189c295f32be40a28a069c8b051457848e988de33ea0f6c1ed00391f2e41c882b08de1f2a2d4c6170b52319a473c8950cf2222a472c0fb0791050e0a18147026e269a0a1c1430ee50e861d088e911ca13cc47343a18742206a298c22d0c3214c268ecddd05a133f619e82d2849b0164048408f80b20934047489d913a30bc2b58c24913b160c2b68c8286bf153425641f783ee3472197c32f06bd21ee09a889c88bf11142438ecc87db111424384211c6a1c4c38c871707da3464397845f0a3e3dd212ec55b04b91d3e0008e5c8d930124364856f0e9d) (ReplayFast.packedGroup 6 0x1294320855e82570fe42ca84ab0a16205a076c003001e26841098003001e2424001800f07f203b40628a0e81db000c00780ed222e2432076c003001e2e4c8938a0c808f256c452400f808e08445c985f30256012400780ed12c22d1475b8ec10e5e059c35987931dae2b62076c0470b322e4c095878d1d6d011e5c985f30256011c5ea8049001e125428d854507ca0fe42c18cf1168a3c6c38287330e561d246838b351d2a090c0b387970cae184c1ad85b50c661a02023c21907be3adc024849507ca1cb4395872f0e2a341c38f86b302e62cd40238e9502e22554678824502da03b477a416d92b2255c838912481db1e4c0768acf20e22f6a095cb93025608441ef83e502da3afc39786b312c242645f6416d82de29ac893891a82570f7c5c985f3129604ac2c18bcb07f21b6c533412b87ca3afc0b48bcb0e5a37a424a851b07ca0e2467885110256112c22384630a4e29ac3998db502d914461fc8b650f92251a0b4c3f90db6299c4b783f90db60f9467881110e9a2902088c3e51d7e1cac38f872d0e2a1b746f48495071204ac2258447209e044423185110a26148c1c88001000a0ccc7b281691a1d1d36534874d14a1252e5c985f31296160c1f289551d7d252e5c985f307ca3afc4bb894b0a360fe449f896f018a29024bbc3e519e2255639786b312aa42645e5494b8a360fe4838894797b603145344939804a3e4a2f9c3df172617cc1f08049011224040b38b471dae2b6c4b78bee8be717cc1f08a9e8be70f7c1fc85f312721b6c894493997260f9475f872f0d660f8464c90991321229e1f084488be70f840b7844987f20314645416f846631ba001cb93000617cc0b789a1145e3eb44f1821313d905be5c9816f07be29cc0248495001e11247d68f6b0e56341c74a8167114e24e41088c2b12de2baa49cced71689229e24a8f6b0e56341c74a816700ea1cbc3598049001e229c76b893912ee1e4c581493992de0bfc49a48a7928e3a9c5b44449892a326c4c68b8312de229c73c8b2282df2e4c1ef844902de24e45f4493f92b2266c5674939892a3dac3958d071d2a059c024800f05fe086449f8ed7224905be2248049001e0864024816f12f62db475b8ec10e5e059c35987931dae2c1a0b7c495009225bc75b8723114e3974396872b02ce05bc0b887151a0e1c7c59a8f4303e603b44a58ed71271112653b821908911d360a890d7203511261f284951ed61cbc359872b0e3e1cb438a8de907122824109849507ca1d346788cfb14f6112448e474d8e9a248454280450f2641c4523474d92de1d3451f8915948a1f260aa823b0f911d3601b9071123e382c52a45f3800617cc3a6890987ba28b23a6c0030be627b400185f31726268410c84950e9a3eb410989091c5627d23a6ca111c5624522f9c3df0e9a17ca4c6cc9b155625bc4808b2302a22e0a2f9cb9307c2263430d8c8b12de264c1198a9f12022d1c2f98ada932725bc24a8a751f5a229c4808b5721a62bb230dc495124a25e4453896f02ce186a4c6d11b15591d365c98045092a3adc715872f0d661e4c1f08de31519000e3a6800313d50cde11e8d0280072e4c4c983df0a3612541c483f9000626342878f6b183a1cb45f583371e1526361fc898d1b3e146c1f283f9018a30bc895811104762db40aa87c8931b325436d898c8007146c1c483f91d6e1cb47ee856b0a1e30745f58f0b00063e7a7eeceb70e5e1acc84c8bf08e9b27ac5c9899307be3f7489683f90e9a367a896c3e50a360fe40628389191a28245b28e7d12b13f7602283df1326146c1f28b9307f2125475b872d0e5e37a43598793225a33c467d844b225e1d3484c8b071fba2db2897c0c515c23f745a6512d87be44b40228eb70e5e1acc3c983f90e9a4264583823718b144b675b80450e5e1acc3c983df0a360fe40628b010a360fe40628eb70e5e1acc3968de9092a0f7c7ee912d02ba106c8278b3aa25b0f941c48b5b14123162058c619016233ea895cc2f19e231624c9c9930e9544a61f08c9893272e4c1fc83e11326449e24a8e2aa24b25bc495512381d626ca3a5c3df0e9544861ef8be8a23f0f840624cff81d62b3a17fc02505fd30763a680c493272e344c980c486b31d9462383591841304e028829e8f2f307460d8be118260554320811d01be120a248c619092a3e843968de91b0e33fa19bc4a50f2d05b67168dee82230e241f284951e361cb422287350dd21cac39486dd19e204ac83b816d0222124419b511d82aa3cf26f1c9010112059c6f1511b892a327c4b788a712022c9c0b38ed7170944661fc90fa9bc72c1476b8b6a99f718646f1461b926e3b5c30d49938e9a264a17fc56b1f3d03b601282ff1ec203b467d511797263adc395871f092a0e2c1fc83c3102e129425586410b22157c88ac4d11fee2442761c6b321311d961aa87649d5f03ac17f444780ee3aba219c5150e490c162c4902e8497143c2b5804900ea0f941c48fd913d23b8c761872d0e56092c1828d070e3e111c74a833301a610cc0bc51138c92183a888c64109492e261158b88a21f160c758510d847a3d6a885c0a31ef544263c687708e871d7c3a143fb888a0fea639c57718e527a64f48fd89c2f160c70b4c7384923b8a28ccc730a31441e3c4872a8e7b0f9439e83fe9c2f12e470b8fbe8e7b1cb43958de91b0e1194231873d0a65))) (q (q (ReplayFast.packedGroup 6 0x3afc4b78f6d022205bc0bc81f382d244920b7c16912020844493411187ca056c5c98ebf1eda25bc0b483f902de0ce41c9811103e50e4e0ad83f902d22e4c4b7816f07261b6c1f08a4a8727056c0b48b9307ca3afc7b69124867324b436d8a4282df25bc0b489011569056e0ad851b034e0f941c482ff005638d42108f250e261c5c7798d070e3e1cbc2b3856b0b0605bc7f3839301a6295c10985cf170507ce0b48ab482f31b6c52040d39d2a2cd47848f43067207cc06981790b6e1b921c9c3f9018a294c7e68b5282df108403b844b14de04c428f851d0725056e01b816f07c2056c63390b10665112601280450e0d05be0b483f907c20314224816f14ba1c347e68b7c889305a45ba8c6701322c5a199c169129d0bfe0b48ad483531d1404c8461092630841b98c4682df38d455e416982d205bc1ef83e507c243245c98ebf0e5a37a4701823702a2322c5ed849519f6112c59d416f835205a40b7833307be2f2c1f285891e3e1ccc6da83e1089229ac17f90711726322c6788bda88930f8478f872f0d661cb46f483e507f20e741e285f3092a1a342248cf117b625640ae8067083603a4827868f9e0e2cea346ca8d19e241c454245f387f22e4c0ab8a6b1e0a41c43d98947026e2cea17fc03502ae37bc17f8082835305a40b783e1066606a4108868d0af617c47f08f2b0e56059c1ef83f90d1e17cc5c9468f810a055c07d81c9038e438c34c8e428d1b0f7c645463382ce18cc0a88b468c6737745a341a982d206a41ef90c91726012404481670be7240476b8b3a83530ccc1f0804902d205bc1f286331726125475f808912021cbc35983df02ce0fe41ce8b93078a2fbc2f988170af6207434c88050352019a319c33307c205a40b783df17de17c439786b30e5601242bd83a309a23cac1218fe102ce055c76c83f917e2256403380e91c8615942da868f0d1a072a2f9ced712810cce0b78c0a82d30ccc108863306660e2c0b785f3172605a431983f906660f8487d46338666084402486331db20f84199816f07ca0fe42f98b93092a3afc04489011cba1c8c395816709a2341c59a82431dae2d0c8128b488be70e2c1fc839d0be51c1607d909e8c670fe4199838b02de01e41ce80030be7055c07d8f3d078235fa199c33300f20e742f9800317260f841f284951d7e1cb47b68de91b0e0cec2bd84b9016208dc4b8433b97260f9475f8f6d12c50cce03c839d0be6000c5c983e107f205bc1c583c507ca031424a8ebf102e1cb43958f6d1bd2361c38a871f0c3615ec25c8f25103a02c41c6800120e216d434b8333123e195c346882101120cec411461b87ca2e4c75f8f6d07f203141c5861a8be743242f983e107f20314319870520ba3a942bd8a808e0b0fe4062891a8d0342b474f46338be60f840248ed912ba41747b68ea50ace15ec2c28fe718a6312c0668c468be743241f0816f12c205bc620816f20ba16762c18cd8820f0094396872b0e2a341c38f905d1ec20e4459a8f09083e041a0b7c3e102de30322cccf6d124914be2438a9a82df08640b745238a360fe40628a7d0b060ffa288c0c514e105c6325818b090505be03c839d09da000c864817107be14444b58c2702de00940248bd31f223f9a0b7c16f1c56124c6238595019914464ae858320ba2fa20b8c3df02e21442289c91d018a25a2288c51b07f22f2c0628a7c82e30f7c28d83f902e2246c062895882e301e41ce84ed000605bc2c1905d07ca0ffc39683df1b0e37a42c1851b02ae0fe45358511040e19547768beb09b22dd41438487128e031c20d81708a23055c01a8a6b0caa062407e424ba0063f9a0b8c6190b3a33320b7c17102de0f8466f416f80f20e742768003219205bc1f083df02e2229c12585110d962f5a288c3e12231092e61686cb151905be1ef817102de0fe41f0897912da0314365892482e3092c0b8816f1b3d092e0b8851b02de01e41ce84ed00060fe41ef824b018a25ec285ce9304420834713424b82e229dc5ec8079073a13b4001815702e205bc1f2858307fe1ccc3958db51a0e3a540b3896501f63cf40e3822506a609ca0b8c079073a13b40018157006a05c411b8083044a092c6d18d288497143c2b5852e82e305bc1ef856b0a3601e41ce84ed0006055c01a83f907123f644f487331b6a092c0b88f05018a25040418b4d1bde0bfe1128e2c8497069c125417194ce3f643968d87071227a41ef856b21021d3448d416f80f20e74276800321920f7c68083e109da0fe40b78171018a2fc20b8c4ed07c234041ef816f17b2160c53b893917e105be03c839d0006055c01a83f9071215ac0b78f05018a020c1128ac313d218645ba8b5a82df0e2403c839d000627a47ec872b1a0e05bc53e8e9505fe059c6918b4c82df3f643958d070e5a361c287856b199a1e545438fd90e56341c3ca872f0d661cb438a815d08363d84535412b8aee3d1c3958d070f2a4174546400f818a2fa2001c003001e27aa076cb930006003c1f280ed009204ac4898eb71d823b1c72e872b0e5e059c4e68a330e3e1acc77a8793086205b44db412b97263adc39580ed000612540958e4282db120c023c047201903b6001800f13da2e4c75b8003001e2684001800f0e561c7c07691151bad03b6001800f01da241c5c98003001e125409589fb0e561c7c7fb84d1092a0fe42c188330956) (ReplayFast.packedGroup 6 0x10960898599199e0f740898111084a173c013807b0d721cb45e58f470225173e2128ace8b33044476c8edd00023ae2212c11112fe1de42bb90528227084419c8112859b0b34212901a8a5b051437e452b8b12336a269d0bd0125111e09a844688bb0564295828901f6422a122c13f028a04d45c98b0500d22daa0dbc149028a04d463190cd15e1044e10c811282db0f0480c4113836e05b45c985cf17da2f2c0888f1f0e5a1cac35c8d071d2a059c0898ef71676348c56741b782da2e4c2e78111036e11743c58245083621ec4c58ba51701117608882fb10f638e40a48b5707462bb2122c11105f6049401483e51e3e0c14113872d044a319c38a84d7218204420dbc11105f609140db845d10f638e40a48b5907462bba22ec11107ca3c7c18282270e5a1c5471c84d2848b044417d824510f638e40a48b5515d60e8e61082b381f63c1a122c11117f20bec01482450f1506de0db83a3188e161415943a382220bec0a48c21047a38e439d8f810a4614b457442b382220bec0a48c211c72049401483e5200a3bcc25a841b21ba2b2a0dbc11105f601241f2878b0b123c7c1828f2b200a0e8c399826509e21d24884859108b211743418c1082db173c2db8bed0222012472e83e51202125439b8089027e1cb4395873502ce0acc35c8d070e3e1ba459a8f4308622b3c0db8b4d02da30a20dbc1111f5604fc24a8265036e16622e7c5cf172617cc5f88c1b022200a41f28607150638e42c48f1f060a29344bf872d044a089c092871509ae2a22303c04f042a08146d344d395ba134c5f245f38be637f453945f38be637f453545f39bfa17cc2c48a668be737f4088802907ca1dc4779872d08361ae47788e390be5134e07d84d28be729045d28a508b9f2fa42dbc611022116660888fab044e2f6c089868e8a9316442af4547847a148a20fc4bb083e0e3228cc9071bfa2672269c28902b21bcc063801b083641e42954247848e18dc2aa41138b120f9409a8113044e3cba223cc63148a01a452a4335842225ca089c7710e5a1b7435c83e5071204d422584471986000400283a31e2a044c2698607066a1462296c70d096a42fa291c5911ead147e2438d928867107421944ad8d5e1acc29690b68893128c41943ed82021b5a19dc07307ca0e247a686b900f6114439285490a8e2cd43638f5e86730f746064245848a099c59a8d070e5611640ff424587ca1dc43958d070e3e2cd4784824509590cce785901485ff187434e416f809e05ba0f9c495027e404a0b9c619126237020b7ce651ab505a61f2802101d904ae1ee8bd68223000c4f541079fce121c3958d931a0e099c04540ed8456443a001c0ed0422000c0838111172604ec1994111822205340768b7500060f8463383f9020e1b6c1ef81690256292c21081471fd104ae024869918e61a3466f41078e96000e076806107be05a403c83e507f20e740838b9300061254088812b02763c94000872309a2147c2f8872b1db2341c2bd84ed0a3605a41fc81731e56090c56e902515ad04ae0958bcb07ca33c40b7823b223905be28d83f9128d04ae2f8872b0e3e341c2bd84ed010a05cc7958f0904861344871851b07f240945f5410781da2dd41ef816907ca0444782814d1e7a0894083812b148238d438b872f0a4504ae0a68f3d044a2dd40b483e5025617c42bd84b920de1cb479c8acc825701d408681a707ca0fb417f410794d6146c1f283f900922b3c383824321c62f2c2c1810707462f6c27684d10c32051c8128792820f05bc5ed40ed87be041c0768449172604ac1f0833a825705a40f98339025507ce1f08b0481db041c1ef807907ca0e742248b9301da15ec2cc908703e516662248b9302d224fa224ce03029a0442083c1070b6e0f7c1f0861b17dd04ae1f08978820f041c2db83df07f2044478283e1151a173c492812b20ba1664556858b1fce2abc6f38aa4820f16dc1ef816907c2041c5f785f31c6a1e54224896c8be724dc7528aec820f04441f081a70b6e0f7c0b4810717ae04340248c730e7a322a083cb05126e2bb436581070dc916de1ef8079073a16dc0768b9302d20f942f9833920de1c4c4b445b787be16dc0b483e50be641bc5e5871392be25622f9c3e5159e421c49545b787be044478285f30b6e299c1f2858307fe1cb438a8e3514d517ce782810d034e0f9403a80490f2e1c1c3e490e307db0fb471a842100561c4c779856b0be51f2608681a70a8a1f2444e909d1fce311c2f98de70e2638d4614489d8e5a1c5471a8bca8f930f942c183ff0e5a1cbc38a86b31c6a25640118f228e0f0fe40458ee30d8a341c2bf85830e2a1cac6238e351fce1c1c44e479782d22b2c0b48acf20b624aa3cac95f12c51e4e643878d888a121c70c8f748e9b33846f38cd28e8b229408f46e58dca2c9a39ece350e261c342f947218d8a1c8406947079bce30a20b7c3e50b060ffc3968d87009231cc0b745f39a0e1c7c0694107a0ba3fc4083858b0be51b962248e348d332bb46168e350e1a3f34625468d87ca1a341ff872d0e2a41aa346c5670b16390c389872b0be738d45948fe71bce2c722e7cf1d150116de0b48a408a3f24ac52086db159d14760519060872715ec2b78c528673008c24a8eae82f312545c94111822244820b7c1470c3233341e9873c82b7441c7f3411182b62e4c0b483e507f2)) (q (ReplayFast.packedGroup 6 0x128a19dcebb0a850cd65d2814b1a4605fc42d42398472048a17dc8a51ce90b6609b89c88567009c1fa42a5847a013400d80d88497062c70442458912289a11cc8a50ac5038611a80e0846308f4144862e843b32e4251881683ff000c5fe41b78c121a1c31541878d0e3b820b4d0c70ac105164a98c8a826731841ac908f173904ae01c80c912521a02088c421136503b65118523144d034e1c98c4e800704441228021000601cc1f283891daa2e4c17d812b01a610cc6ed821d1dee330c0a483ff07fa3f9c19d80ed092611440998e690a420e72099c13307ba339c0348b8482672c9c5778afd1656132c11c412b85f604ac0998213022209140b4908903fd04ce17d812b048a04442198133026a0f9476a8b9303fe15ec2b58aab0e222e0a099c111048a04ac2198135028a049417d807314822ad456e876b0a1e092c56b412b8266084c0c3812b0005061e17d81b720d207fa099c18702220a940a48135024a0bec12283e51daa2e4c00183f907ba319c0ff8ceb153e0acc118836f212e3cfc099860b0e220b620c3c111054a05140c342fb848a0f940888ed500e60e242a282fb086604d419a80d31bb608741ff8e6907fa3f9c2908451073b1c94390433587ca044412282fb02d210cc0a48135028a3b545c98335073e0bec122811102d210cc09a814907ca3b545c98145066a0e74118836f03fe29c42b388f8873f29a43888b38873b000c088824502d230840ff857b17aa12fc1668b36866b2b2c5208bff15690bee12283e502223b545c980210006034c10e8cc307fa3f9c24983dd0e9a2dda159c3dd0e222d5a152c433048907fe0888f8b048906de1ee8002830f000c1ee8ada826709440c3827b039a1a5c2d6403d813a00f41188289059a37c42618eee81db099c4cb86c31669034e75a8110811f04cc797404581da258a001c08f000604441f28ed5008a10cc09a81b703fe0a944cb86af0d6612b4683871f0e5e327c7f38e6901a50a960db81ff0222000c0478433026a01141f28ed50a8a265c35786b31a0e1c7c39783fd1fce12140698f031cd2324a0dbc1110006023c219804507ca3b545c98049036e3e347f341ff8222023c219804507ca3b545c985f30b9d023e001839f12ea044417d81491c720e7c49585b712ad000e0478a8b0222000c0ff843307ca3b545c9808f054a04d409283fd1fce12140db836f1d9607340be8b66854b07fc10ece07022107fe04791050005023e02281111c72000c093839f03fe052410e808f126e16dc633421d8222052471c839f123216dc48f408f82220f9400181ff08e608941cf8135128a04941ce861117260fe410e817d01c21dac1e2808f09d6206c1528fe7022201cc1f283890e5a1cac38a8f17217e175c22a841d0dfe0acc26a8514856704440a4839f066a16dc7c342a58222052471c839f18c616dc49941ff8222049c1cf8989022201cc1c483e51b121adc3bc86b90e5a07fc22786ff1caa10742eb839f046a0a9449180e11b3d0a962cc85148007107c088800305660444152841f073e25d220fc425008b107c0228110884b107c0018111073e37aa20fc425048b0e7c4ae4003873e0444001824508b2051409f81351726144c20f85f08a2724bc0b48ae088b304440018245083e0e7c08883e5052225a220fc169184d0916001851b073e04441f283f90052031407685131c7210942db8a428007107c22c85cf073e044400183e5027e04d45c985f1004217cc1228c931126147a2f9c11107ca3e044cb86b30e5e36dc1fe45f192421c444a045cf822205145674459883e11642dbc111005204941cf83e50c2204d42398b93044a135c38e87170d6a1cbc4cb8fe7128a01a44c24459883e04441cf8e391256011671584591e2e0114088871d0d6a3742239cd7908b2365220fc39f083e25d4219c2a50221107e1cf83f9073a0f0c08886111726107c0ac87b2883f0e7c0888e39084a107c11e8936883f04446c486b90e5a07fc72a84b5073e38e4249841f084a24dc681893a884b04446c48ec30d75107e0888e391b121aec359897f073e426449a858912590e8e76990fe873f08440258bd08567052462b404d85120564379404b8222012c1158583009a0f947f68b9301f60acc09a814917be3c1c5a0404d809a0864159804b073e044439686b900f6009c565439f8be23102159c11100960f94148c58304563cba025c04b1819044e10c8291009604441cf8113026a052409f8b8118ce0acc5c9411387f2012c08985450b5e0e741d1439f8096044c2cc8c1885230fe402581130a8a16bc088839d05220e7c1d1cd351fd50e7e0a28b2085231514088859921ea3d44590404b84220f7410c804a848f0524610417788aa10ca025c247009605dc088813f026a05245c98b3b05662f6a025c17702220a44025813f026a05245c983a316a9012e025811285230444014812502ee044c1f285771de6401420d84b521ba04441f2802921da089c5f0804b8b6e012a123c1130b322fb42cc811105f625fc6c485770d7229fc3968eb71fce013c5c98dc5189105de212804d8222051456a404b8222052409a83e51dba1cac38f839f0e661a9c3b18db50e5a1c542b78ed900023ac4025804d0d92135403983891de642fc20f8455083a12dc39285171a1e1d4435686e30dd608bc1238177052211cc13882ab09f1) (ReplayFast.packedGroup 6 0x11de0e884770d011b6e13b83771b7e1b5e67c90f88d5f052439045cd8d463084635858b091a420a2c2c5e51aa914061ee80390eae140402a90610ac3026c79d80f72046039a280c0390152029428d84e30ebe0274061870f0eb5138e3df87ad0f761ec42ec82a305021bec37c87530efe33cc3de84e31b361f0433d85cc873f00e43af8501073e0cea280d023053e0e7e70e8ef8871b289c5888e5119090dfe0a4814713610b660a482d886eb150c706862e853b32e4364424591ca0dfa052c0a517f9087672a838d143e3a2c4eb4203848a287a052c21d03d20a742c98235073e02941ba81630dfe00e41ee821d053a08440ea820f0406397c26c80c91a7a38843404379a06a039a1bac29d0b2616141ba825306ca1c1c2b188a506f10dd610e81e9014a0b44357829d04220f741bc83751cbe15821bcc6af014a16140a1821d09920a741088593046a0f7410783790bf21402357c21d03d21aba2c2c21d053a07a42c246c39cbe0072357c21d096a0a740528f9b046a0f742c9858502861abc12983650ac622941758c630db6056c3988b5b08422ada357c21d04220f7410781db03d61e1c72f80e50d0116161088593046a0f741cf845980721bfc06183c906ff3ec426c421d853a02942c982350a86353410e837f02c600e410785850dfe1c3c22c829e8b0b094c0c590ce88b3136422c437f843a164c11a8543053a0f741bf86d70b0a1b922f7c641093e1a822c2c039041e1bfc38786df030a2bda1bfc21d014a164c11a85431a9a0a7410883dd1dde083c1bf814306f2355c28083650ac31e1c21e86808a030bac63583c90a010de6692849f06f217bc3c3437f9dde00e40f8801507921794361421d814a164c11a85431a9a0a740d3821d02c6050c372837f0656094c1b2856305d6190c7178c6b0ac21614667456190c621944488871111e21e4153835c8a0321fc43b867b11010dfe052821d0286058c2c982350a86353410883dd03aa3bbc3c3837f1dc2158c13a82eb1e6e31aa1bfc6210c3a09ee2e3843b0d0108762c98235053a0e7c1bf8235041e00e42c98543053a08440528f9b07ba075437f8e5f0e1e3a7414f84d904f6039c21d83c907f63d3c14685c70c3a08721fdc5e5206909ee2c984d91cbe0494108823502ce06f40dd8fd30d5e09ec1d881d90aba3d3c20d85010d420fec36484932062121c5bf8561146d1cf64718d4711e21994469473b96fe263c4398a3687f7318c63583e711c612341fd437f846a164c2a183dd04721b5c1bf4721826e273a36bc59304a6158c321875886ff0f74107803904221bfc36f870f0dad08e601c84bd04710a767cd860f014a164c11a8721053a083c3c3843d0bd6120c2ae864106fe09ea391c55f074a120a14ec60f07ba360c0cd829d0d5e08441e44721833a05843af8637094a3a6c42c470d8dfa1bfe04d87868dbf00e4387833a8c1f08d435a433b853e397c79d83ad20ae0f2211cc0390de63bbc06582111a961a02052c593046a08e419d80691bce060405284c90a7a1b7c0508ab904c23574323907d0abe183c2418c6b02320e9438686eb8292051c4de46df8302048c34682cf0df902962c986eb0e0e0292176c6df11420bb446082e511951b0e81a83ac8d2f027401c86971cb634f406542398676084436182390e0e1bfa388c7111caa325c584871d87ce0c02389c69d09451c4651b8a132092245a386c88310c20bdc43b4707846a164c14985e703d2150a37fc59303d2029611a80a50a8508e619d8593014208e419d86eb01421bf61078e5f19ed0bf637e82fd11860bbc46b42fd85fa0bdc45e46fd913622c417988a28dd702842c982350a86029411cc25302fe08e2052c7871bfe1d1a050c593046a004c00d80a1014a07c47bd820f0f0e093c7ea46db950a2914728899e8d87164c1ee814b0d86094c0bf8047808e158a19dc59306761b6c0f482350a861b9610785e68dc738042a146db867605940a08bdf046a1ea435a87ad05fa0b943e18dff0f5d0cee108833a8d973d3c7bf8df8836b1cc436586db03691b7e1a988bb11411b6e3748db08d97276c72a8bac867700e404e870f17be164c11a83dd0d6a1b2c1438e5f1c7a0cec36bc3c90d5d1b2e1e486c68d931fcc3ec82fd05ca20dc6ff87fc8d8f1f543f882fd05ca20846ff87fa8d87027401c82350d2e032c06183c91a960eb402e87868d6b164c1298563068609ea357c5930d5a094c3c846ada0121a6672f83ac8d2f027414385a71c02397c71e85428d1f00942f8468d914a3f2416944818316192c240468380be05a2340c3c9075918de2438dba8c57156437b461b828e3bfa308c34f1dc116de2db86de8c0f1f3c3e882dd0fa517ce0968ad28be316247c945d38b22128a083c3eb008200840838f928b9f11d425445b782ce348a2d6c8330cda20d22ccc4790761158609a854d889627722a4c1370f11148e6c78f6882eb05d42438ec48a430f9c182451f9f6a0242005c00b1a1114560178d9c85f70bec23f451386b21ec2275c1ff1865130e1ac87d2897f38e456844ad988e346c61d44739996346c6604459830a387a228c9c3053d10ce0148087084b16242a6441f83fe2fd21fac487088a386c7ba43e587ce0fac549439f84a60d9413d4201893e164470286410a9208041ced0b304b50cc62e983308727402c81c438986e6))))) (q (q (q (ReplayFast.packedGroup 6 0x58404e870f00aa1454365841b024a0f742c8838101e241840c786c88167029405982870266017e02f82228267029482a80b3050e029400a8591070200e482681d903c2088c6ce874313be05840cd875f1a3a1ec43d7835905be2e2a05ac6a913be156476f40b3802a02cc29d8eee8167029482a8039002a16440598785016a04940b0809d03c61c3c3ad812b083604cc254829d0b0909f67199000826712ac17d40b587023474487875f0f621eb43d7813305ba30841c0890f0ebe1ec41ac8a5f12a22e9c7d189d4816702948269055007200542c88381008e066c04e870f03c614dc3ad825b1bca12ac07884b1016a30846358493012f202c3f382650fb1011e354855907ba1bda00ac039002a011c02a8731008e1d2400a83750efa02cc1d28171012e1d241ba8477008e03ec0528293055a073c02a8015024a075428d84a30cae190c2b1834506f234cc2ed84b118c230842c487ff0fea210440688430c0a09f21bcc03905fe027c064841b03c60de204bc74906ea11dc02380fb014a0a4c1568055002a02cc04b86fb0c9608046b88c6519ba31041ab81b68df7029400a8125008e0f741ba84770e9203ec14982ad039e00e40ea84a30c86158c1a286fb0836032404f82ff1dce1d2e2588c6485ff0bfc71b869c8e930dd400a8161013a02ea059c0551bee3fe40b080b301750dd60238055002a00e41ba87318172392a1bac047014a0dd4398873f9bfa01546fb820502d20e9482b90608e6300e402383751bfa00540a582d101f601541ee8125014a06ec10a820502d234dc064841b20c21c1e0c286c98df63a841bcc37905ca16162c28c6085cb1b241728f448d931fb417787f88b0b1cc463143798c0e0c4a1bac039008e015400a8161013a145438786cb06ea0de21fac3f50fc623321fac3f505e60ba446343f5916e0b8c45e437982c202741ee8d3d0d1a048a1bac015008e058404e80390e1e015428a86cb08360f7409280a520c23a840c784a50df60dd4364863717ce1de450f848b13ad0dd62528c61184218dc2c48832862731846108c630b120fd2023c0a520aa011a0dbc80d101e198440940bb88ee048c167868c808f029400a8375008e0a3414380b9017a397c05d816106f206dc8738edb0ac506de18981b7039d0de60ee85428177048c0ee8b94808f029439f8d9b014a1cfc00a804702960b441ee824506ea0de405d878504b6158c2c28e1f0402191c14f8e0d085e07141e484b118c23084635858b103916161688585209a1c1a39fc29502511c1e217829e8b0b106c09281c50792061c2588c6118420e7c2aec58910390de601c8015008e052c16880a507ba09140d3837503aa146c064862f002e027c09482b7052a3b6c2b185410bda12c42e38c61184218fc635858b0ffe20fc420836110190dd600a8375050e02e41ee80390e1e0de21bac3dd008e091405283dd0e0e0dd473689c31b350dd63838047002a06ec0a582d1014a15740c4820106ea0e9e873825b0ac50dd605d84790c8e270c706837502d212c46308c2118d6078c2c583a71039157600a8707017602941ee8047037606f40a582d1024a075482681a51dca016c0f185430aba1a842c28bcf18c21b2410182270c0d1616350841b0e7e0e7c21287db0b0a203239fcc6318d6123475e458585de0b7c45c455d8aba161420983b08e43068c6304707814a0f7400a8047029600e406480170136027c09482950e0e096c0d2856308f21a02383cdc7087e1cfa239ca2108e632022e6c93d118a0b7446744b192861fdc17182f30fd9068e2e68c6281ef1a8c31f8e36808f00e400a80a502c2027438780f70f0a096c02340f7814a00540b0809d00721c3c3ad801502c2045c052809d00721c3c07b825b0ac605a4095904d04460adc0d186470c8238341ba81e3074e2f7c4028f2910410de61e486ac81ef00540b0809d00721c3c09583dd022e016c712818d096102d663081330fa61fbc17287f8802b075400a828d01ee1df423b83790e0e027404f80b50b8e19242b1833f038e01543af8e6103c20e942a184830c3a12947664707802a0de402a80391c951bee1cf8a210ef232021cfc39f0ef21cc4648439f8e6228ca1bcc0a520aa03de00a83dd01ee0e7a16cc2d918c103de1438e5f051a00e40ec906101ee418c04d8dd306f11b5e14f85c987923ec21cfc0a5002a0a1c094d04d0dae088a00ac0a5073e0a4c23b90550b920e7c052801507ba415402a8c610df601bc1d68707013a04a43d947078072032c1fd81e30a851bee6308039018e37942d88d3d0252179434682e78f5a0b9c3d746e587ba41842b0c0550072158200ac0a5073e0a4c23b801520aa172607d81c7055b0d9c8498780802b0e7c1498299014a0f7401c8223055a150c0f8801b002a030c1fd806f208d0ab6052851b07ba0e7c14c82930446015401c81d70a2a1d7c156806f075a007459885c90c9634fc69985630cae176c19f834503671eb43d787c30f6206cc301827c8b932cc43258563067e0d142e48ee91e6e1b8e0c88c6a8b9312ac2a0869c855b01843be80390152031c2d88d7f1a9217242f283a50a02129431b8885110e2224156884c8a0311dc325872288ef0d3c1a58562873f0f7401c847703e2006c0e980c30dc613641cf44778a02091437980c7002e026c83086db08ee071a258c4b10d01) (q (ReplayFast.packedGroup 6 0x16ec12d86eb085a016c0488d8d022e138a1fecc61184231ac2c58377908220fc338880c86970ea419fc46906950b3e3758c6a84031a3430682cf21ce0a7a0bec477030205f477090e71ace158a0d0c0150342080402a82bd040a01bc1d680db0c0236fc10081a1002a164415e806f00aa0eb430080db1f2e0cfc310861d1a6217bc3468b3119f211dc7ca859103aa116c0a187b2867f16442a18ced05bb2cc40f142018342164405282bd20aa04a20d0c591002a029410086210c3a06841ee803100aa01c4102842905ba37f40b483a5042a179c01881d50a8207c42e3801b08310b762c882010c3a0684018801500aa08542f3868d0c4201c428680a50282059416e8689067e0dea16ec6570f761efc3d887c10f5a1ebc27a8d26834308042c88657002a029416e905506ee10440b18687039e05f41ee854102520a5415f82b102d23bbc1fe81a085cb0b9430341a18c061b1c40f81a10fe11a1e82a85910d0e3ddc1d343778d120ddc873822288230b74100859103a21a1c34990e70821180e40e8d131031138e7a084e28823029482a8591209a23fc30e8657002a0754346845b028615041ee82eb0792180a1fec3a50d010b76100861d0b22195c00a80a5028205943dd87bf20aa04a415f82b1056e1f043d687b109ea068416e868d0f5d08062c88015014a150c1ee82250d1e00c402a8071042a08140f181d703c210446fe81690d1608040e781c906ce1b6c02881628403164410a820502d21a2c10084850d22071c092816302320ff22e6c5cd119222fc17488dc87fb12c41fe46918d22358a345c4771a6d10460f081d70062081410a85910282059420886cb0a1a16ec34686df0eae1a2c19fc33f0ac51b7e32b851b03651b2e351869b0c861d5a208c5910c76129420886410e451b261e486ad9f621ab2347c0a50b22150c1ee83c91f6207841118d9b056e1a74452874b096231842ae8c2087f70fec57c462b8d3e1a8c3218e12897b004c25e452d98c21e3463143fb8a5a051c4db439f87f627e2189cc6106260e7a301c86f10fe21f42c6888088b7188430e868d08b51766601801c8bab0994433867110d1174e6308c6b0926100c39686b900fe280a2ccc17f0d59161683083ad1c122cc229cc6790cfe2382282c70f024622943468563059e096a256c8a51f920b421fecc6118c60f9c1fe872d0d7201fc2ea89fe8943180c88043f5a1060fd447b867b11ad0fee2568c2487eb19d4339866d11a90de66308c2108da162c4794133958232147f78b1081672c9464e8fef1471005605280b302660a1c00a80fb05c70f7402fc3c91f62088a00ac0150a6e04cc1438039014a017c05c82e30e1e088a1a5ccb9112a335a171c0551c950b5e400884505c6203a146d00122063b44407405f82660a1c14680b3002a1644052837500be0f7402a833505ae128a02fc0a5002a16440598133050e0dd402f834a86eb07243b781d080bf0a1c146806900be0b5e2c881d505ae0d460e381a5055e41ec2e3434b8ba6005217ec7af0f821f0c1b087b085bf18ac04941ed80aa07b216bcd8d0316061483d829f0b8e10e44e141ed8aae34ac1d841a588720ec42ab8482826702cc00a8591034a0f7407d81330a7218bc69e8e0c826700542c881a51a7e01540598df7026607b401c80fb173602941ee856705fa18bc69e82d7069603c6859859103aa03c413c81bb0aca11fc28282de869712140de81c50946192c1a88243096231846108c6b08064004399910321f90bf629d801485f732e41fa42df88d232e45af8c6281e3073c078834f05f504ce01c80b3034a03ec00a86f3003604ca122c0291ad507b601c80b3034a03ec5cd80a500aa0f7400a85910dca0b44092821520c20df47bf841b03da1c1c0e741ed837a07b425141a5814a415405982df0296049405280150b220b440d28d430f0a09140e782fd1dde18bc7ed83dd07920ebc1d6855707f612c463590012206201217ec567044a14e425880a51842318424283dd08061cb435c807f140e242c4ff868f133d069605982df02960b4400a8591014a06f40dd904d05fa069428485910a763bbc197853705f50cbe2ab859885fb011c00a42fb89620bea16fc0a520aa0b7a173cc6b0d5e0b9a16fc2df014a02cc00a85911a86071c122c3dd04890b7e0529055204600e405980151ede04ce29d81f0816b00e404e870f094102ce059805502660bf405a80150b2204cc052838105be37743af87b106b22e4a16fc6d307020d3c1a3834b1cd61d7c0f084ab0f721f043d787b10f8a1eac3a1867d0556181416f832e816b02cc02a8133016a0bf60b081d90a290a7646c8e5311ee197c46a42819b9e27aa05ac0b3002a04cc14383dd016a418404d86de816b0f74140828700aa00e405a819b03b2374a140c28700720274387829f10b6418a099c0b300aa029400a8591070204cc149829d095617fc1408161013a078c81e88a508fe14dc151ccb904fa0bf4635428189560e040548ddd0ebe1eec3d687b10f721f0415185d9050219f47e3429d8266029400a859107020d3c1a3829d02c206542548537096234fc17dc27d18d50a760998347069e029400a859107020a743af8d3f09561f043d8888d0dc50a761a38e6a826700e4059805507ba1b940b0809d0a2a1c3c36581331a7a0b4c81f4133802a02cc05280390dca) (ReplayFast.packedGroup 6 0xf74009823d051202e406085930a6a14dc06c904d20aa074c14f875b056e18bc60f83208183004c060815905120f7411e81d501c2189c30f853d1dde171c34084131a7608c2070c3dd0792004c11e854301c2070407a40f98b5a20da07ac013018205641ee80b9047a150c0708fb105120c8482690551b36067c07a8017013e431207accf7094a1a8c6ac834b0abd0386307870c8183004c144823d01820c9c194833d01c2164c29a80d9209a0adc65140e1802608f414480c1064e0f7405c803903aa150c07084c921ce1c3c04f8d528183004c14483dd047a14f406c823900360302070c013051208f419481c1002608f41448329064e0cf401c845906d203840ce833a81730a2401c8f07013a054c4ad901b0b4e1c3c1e490231a961ab457b8f490e31004e1f08012814b2d0c56b809917d501ae5e18bb716223a346424013802614d400980b9070a03d4052806b135a045407c8121840a040207cc0310992357426581ff03b641840288163028610a403080e5015b1eb43e0879d0f6a1edc15380ac80d7004c05c838501ea04ac02a814101f201ac0dc81c300de161467b406b828203e4018805503b601bc1d6806b082e0484053414180aa0854018820503b605040b1805119ee14f414f8ab90232444a0a0c031038e11dc6e99060825703d405c8031002604ac10a81db11d104ae0b2814100aa00c403081ff00e207a41cc8cf70242300c3d887ad0f3a1ed43db82a9015904860ed81908237015401883ad03b6039483040f5802607a405c80f50026029429a80310992132c4d6811501f608542d889a90e7d045610a837a81eb004c0f480130a6a004c29e80b9022a004c0f2811b070a029425682ed01ea0ff208dc05503b6145208bc2fb0e41045600985350235039e35191110d3902e60098535017103061e486f31f621d6a05ec43b01cd02e605281c1002607a405c40bb8e220e3205ccbdf0026029405c81b302c614f409082ed022e04643c280bb114a0e9a05cc1b30026045429e80c1017202f414380131c7a397c3be847701760ea40b081711c82073c7bd8fbb0c921c4a08ac0130a7a04840d9812b05da04540a584ac822b048409582ed014a00e40d9811502c104ae05281b30026068407a84ad0072045604e81170f0a141207ac1250026132c052811519da0c4c20d825b00721c3c06481c301ea18aa08acc610072049400984c90996029481f816108ee045438782010626129420d81a31a6204aa100d09b1ace17820d9c1b3014a07020d9c01303d2029410081210026132c29e81b318c2308413083fb0b1241d2130cfbd0f51096e04f90e91ef5080600981e9014a046c0e0d055056e04a208dc0130a7a004c09080a5023606840d9c2f105fa1ec417787ac834317741fe411b814a048400981a10a36195c25682eb023506862658696824314fc009411b8366318461087730b1220343ff87f509422102078cc61184231ac236858b06f223c432c88f4802b048c3a3817f20c1004e00980550062068400a80a50a3604840788261042a179c29d811b02ca058c0d381d9003a364408c81150402096c0e090291af601c42b2847f074a0cfa12dc28d18d60a0416b87d30fbe0d843e842018aae192c84a411b80aa085414785bf0bce098401881d9003a046c0a180a718061ea414d83b105020df42ab828c8237076410a85e704c2364408d817d055e0d0408f411b83da1d12078c0150242004c0d080a5040234fc08d816502c614dc01881f10036085402a825b04ee07041be8c011af633f4078807084ef0a3422d425b83da2294091411b8a6e00c40f8801b040a085408d838104f20df46008cfd0c62050c3e582e68237159c12d817d0ab607b4452811b05ca050c61085d30baa1ec2100c53b024105f614682f68243004c00a8121042a179c0f085428243004c01881a1002a0294090854303e2006c100816502c637f40be85048403150c6b28e01028612b43d487bf0f761eb43e087af09ea141a090c0130062068400a80a5042a075c13b812102c6150402885ff07fa0804258427787020ab413b41218822050c25687bf0f62048433d86751e6e1f0471787c28823075c0c8c21500620144830820108ee047a090cc6b0dd60642009c0130a6e048212dcc6b0dd61ec43d682ef0f510486052801520aa04a414a8013034204840b2816302fa1e1412d842e836f06dc208867b0cd2211a12dc25b0ac6061c304847507ba3e741e484fa8243029482a80131bfe048225ec37f18c1104641f866510850486052801520aa04a415881a11a7e350c09081430f7e1ec43e087ad0f5e19ec7904121814a415409482b10026150425e8e008027104405281a11a7e350c00a812102c6004c4528119051a14ec22d82b103ce07dc111445b98d610b614082fd8fa642143ef4013802a04840b181650822159c05281a11a7e41546a1904d0a760f7417e81230026006c0f885c911fd0bf609281bd022a060417e84b1056207640f386c285fb31ac236905f0a59048620880a5034234fc6a180150a360bdc14688a50242050c28982fc85ef31ac37582f70f621f0c0f082f30f590486090811e85ef31ac37587b10f860bdc3d44121a0aa14ec1ee81210026006c0f882b10d9110461ee80a5002a415409482b1057a0afc14a81a11a86146c1fe84b1114a0b4c2b1907d0b86))) (q (q (ReplayFast.packedGroup 6 0xe2425240f98992058c02385fd0a6a04644d68353006214f41f084b507ba03e40d283830d36052c31f801b03a6077c7bd829f0876106420d84290ac2415c0928167036618dc10e8b97175106ce0da821d175231fc3738d04834b084402340f98992058c00980470bfa14d408c89ad0062015429e823d04220dcc65c820503b641846e98edb106603e40cec171188d046602380310a7a14d426483dd0026058c2fe81190946129434e8f81029618fc32184290036074c7bd8e63053d046626481630026011c2fe80550a7a14d41f0823d0d46067410881e9040a33dc1908329023235640af8563013639c42e5419d82c6011c29a805519ee2cc41d683b100de1a2c0e74163842a011a035cac51755011e02382b700d5011e023806b80d60b8a094c30920f502862a186270da9011e00980a10a8e04a42558013047a0a0c0b18537064237540508eef00d60a543ad83dd0a8e34fc094804703aa0a940de83c9085206941d785ed1aa615641468c470faa201413287e482c70284009823d05063bbc1ee804703aa150c313861f033902862658129008e14d429e8163135a06e40d980a08373004c094836b06da12aa0b1c5350a7a132c094804702c606cc05084770c96120a0d9c4cb08ea10e40dc85631ef60d1483d416380d60a5429e8163036614d46cd80e68367058c255812883471e7c3ee87d7086e1f3a0cfc809101e1fbc21b87a083370ddc0cd86750cf621120cdc80f0cda20420b1c0130a7a08f41418329064214d426484cb0252011c0ea814f037a05641e4842902c6120c1d68d53002e10620b1c4751806157c1d48cf6825301ac023801302c6151c0d18129056e0e0c1a08e088253068c0b1801300d6011c1ee823d025214dc0cd90550381066e14b829305063bbc80885590aae1aa423f9007033504a60358013047a058c02381d50a86189c30f85c7087211f423b8129008e004c0b1823d0a86189c0ea861f0b8e10e41ee819e8347004c0b1804707ba068c29b824b03820dac0d941c19cbe06e423e832f08f506e621e86d68367069c11e82db0a360a84141842f1dde0cbc1e488231042206419888048347004c0b1804707ba08f40ea85430c4e187c2e38439138611f42408185053e067e1418eef0d0105c63ec82670fcd02e605c8833107e19f440640b9817219fc33c880e81731fcc41a80b90be9058e0358535038201ac29e85350026011c1ee823d02c6270c23e847b08ee191c44f828303be07bc6f0416388720f247bd907b0c1a1a7c69688df188e201440e82690fa90456339853881bb14d4873847f0ac63aac6b3406b808e03742c983dd002608f40ea806b0a8e150c10786270c3e171c21c84ab02e202861e4869880d70f8406e80130a7a04540358371095501ae307823d00d607a437f83290142057a08ac3dd0b2608f41e4811502c6158a08ac20f03d6076c08a40dd8026011c307859307ba08f40ea80dd0a86083c313861f1cbe06762e384390d010376023860f00d607ac0ed878701ba039423e416383d20302015c025005600a4481410d97862b245db40cf8ec238cc75e867d108d01ae30786fc808f004c023861f0a6e18940358d4521ce158c15b8275044501ae00980470c4a01ac77080cf20a903b65098b090602325a067c013047a011c312806b0d6a3b8205cc67b09ea2342035c0470026189425180cf002608f402386270c4a360429b80b907ba03b40db8c4700d620cc40582690fb103b606780ed0026011c29b83e10172033c873862507ba0b6c1418d650eb607440928cb90e7a02ec41988350b1a1fca067c0470a6e158c87380130c3e189c1ee81d5041e094c72f827b053d011e00980cf0b22164c0238283021a06742ab83431a8a2aec2e1904d087d04360678591008e004c141859301720f741f0823d0a3606742ad85571ab20c940f3905504462aec0fb8c03021a053c0b185cf033d058e035816309322e4a0cfc7e710161f6416287fc833b033c0098593008e0a0c076405f905a273c0968abe808f033c2c983dd008e0adc02f4191905e1fcc41a883109e217d2023c0cf002608f42c8832906420b0c6ac8191008e12a20c8c0cf0b2614d4009823d0b220c846ac80ed052a0ca469f90551dde02e41ee83e1033e057c13e9007188e3b6c035809681db4154826822319f207d42b240478026053c09280cf0b2234fc29a856701720f8411e851b090a011c14680ed08061cb435c86dd03220004002819c81db03b45b98b111306331c20a8a98833f004c11e8329029e033c29a8eef07ba0b7c6cc419d8e76388c1f3894d1f1e273a0c8c6b90dba01ec4e78cb31379058e1018ad31c722f9a067c013047a150c0f480ce829718fc3218f7b1cbe0074051841708a104ae05d84b3105a273c7288abe819f004c11e8543096a02e41ee83e10256070482a812906520c8415f82bd024a052c6ac86a30d9e033a0a9c2650fd1033e16d83c908521f1c40287f1103e1e8c067881482971a740a540f581ea03e20a5d07d0175050640588330cd220e2095c013047a150c05c83e1041e04ac30786fd0f0e397c05080a301ba057c7bd8091064e0ca43068d628257083c009823d0a86076c0f583dd0182158c1e4811481830dbc19083490c1a030208ac253049e397c07283ac81eb0384421865d1081038633c8667108d03061b783928173) (ReplayFast.packedGroup 6 0x78482a904d0ca634fc1fe819b09620b4405a83dd02fa02cc099842500e301c442040bb84921fa2038c80d05e61fd2028c0510a86132402581a11b0207a40cd842c80a3150c26484c10996012c00982111b0207a4072805120fa38c4176846d09460fd2028c543096a31ac17682f1068e02ec6918c0700a2395448b8d8b134901465478c9702b62dba025c12b07c208f42a184cb096a030403880bd06c6048483080d100a22fec623804b0719034604d804c80a302f41b1823d07c204ac060807120c200c42a181db00a2132423780131a72146c06e87cb01a2044c2f9887481bb071407a40bd847a0f8409580c100e2150c26484cb096a004c6c081e906420ca4740815920fa146c5fd8113071901c62a1801309ca132426583c501ce208440e80dd100a11bc69c8071017a152c0018cc881bb19d406e40c1847a150c00983e10992132c25a909706de084406086531b0207a483e812d065104ae11e85430982132c0098cb9094604ac02a8cf5212a33da095c3c9102d03061b78543096a0a4c2fc81e901820c8483e82c9025504b60a7812a81cb076c1078cf50f0e07ac0728aba81c304b4070883f0cc6210a096c839106a198441940d398a2034a094c07913a504661f490ec80ef01dc08c411b8a361b0208cc38714dd043632b85a88203128c0a040f7842e3442079c381056e01bc1ba40e7878a1f52009c1ff00262fd205ec81d103e13cc40d4053842a014c75040ad831242a2051c0ad014602f407980f706ae185c4088837070207140df87c301ce052409b8d23138d03e612389f681ef30c44fb8c2320e63652079c0f31841039e07980e7097a0f941828147135d03ce62a8c6114020f9418240e795fe051c62a40d181a226bc09889c681a304b456840bd892611b450a8ca51a3631d205ccbdd21ee2f3204bca1b1b9e025a056cca7143631f465b8cb50a42311a051ca19196231ec68d8c5e8143317c6308a0118c631542908c20812f329c50d8cb7196a31ac2128096813f128c151409782920f9c797405f86420bb402f40719042207c40e866d194e32dc2c48c4680bf31845008c6318aa011e0148f988027004c02384dd0b1e1df402f858f09ba1df487281d51dc2061c13f868901ee085c4f2843b1575011e009858f09ba1df4023805f8bd62792023c0130b1e3d6c26e85a3008e081c0b4404789ba016c16e83b08027004c023809f0a8e017c03884ab1a7e025c15b821107060d0c1a0847e812f151c25581d5012e192c05680a10b8e10e423d40a1847a0a2c3138321068e11fa04bc547095608541088467047a081402a83dd05b607540ff829f087a17ac74b83ad00de025c313861f0b8e028c05e8e6708f6359c21481ed051202e4623819f034609a40a94097a1b2150a038c05f0026027c2a3804705b6151425480e700e20adc559821106be35f41c1905106560cf41a187fd0aca20e430282c70e061e3c31e8469074a205a038c013013e151c02f80e70952011c018823d00aa018416d81d503fe03e4108880b106a0aac04b806f0f4e02841d8882b00e20344313861f0b8e103c21a87390e821be436c8fd101e61fcc0d6831b0f7102861d28b31003a07640c840978026027c2a3805f01ce12a440b40718a8604342ac8097188d017e0238031002608f404f82050a8e01541ee81d50422117402f84291a7e08540a5811902020a7c03881851c3e006c05181f101421e0c18883508233192c0c580ad0b8e10e424140ad8c3e0b2c83d4071806208f410281d502020a7c0c28e1f0036028c0f885c7038e187c094405f8026011c04f82050a8e04641b1810120c2128c038805f029e3e22038c03103b20c446e981c880bf011c009809f08ba08f42a38dfd1f5201c402f811a80e30464023809f002608f41ee845d040a08541b184290a8e35040808fa900c20b6c0ff8163062a01c43e680ac82c700c40f8801b040a32e425180550a8601c41d883ed0aae06ec3e6888a80e301541028031020201c465c84a3074a064208cc013013e151c251811882970a2c31385ec8233004c023809f029611742a38cb90231052e0a7814b03b23644164817f023d052e0a78031047a07c418f801b059204740bd90608233004c04f8547047a011c7d4811900be37f408dccd716f632fc0ad8aa2823303e4009809f0a8e011c11e811b029601bc0e781d1063604620a5c1d900aa00c42ec83ac823703e40238013047a027c08d806f1f2e043429b880b106a19ec419411b808e027c009823d01f237f410881a7040a151c16d839d039e074408c830f10161f643f9882f0fce0aa4196835c8233150c0f6829c821b150c2ab829c81f3004c04f85471a7d039e0868bc30912125c5da40dd84d2311a04fc4c9008e004c29a853d01f2027c06e863b0956190487381190bfa039c4d6837102361c8c7378d66823303e4023809f002614d429e80dd09560db41c280e681bb132402a8031047a075406e89ad024206fc038872319ee4184323910a81bb015401881e919ee0c8419481c3037a01c439185010a3a354a04fc04701f214f429a84c9002603740b185fd013e26b40d28db30705027e02a853d07c213241ee823d03aa07a467b83210232027c04d8f7b0596418208cc329064210a47eb815f08fe3d646a940dd8422092c06e86471ef610e423e818520c103e6009811901f2)) (q (ReplayFast.packedGroup 6 0x121c7bc8ad482c7117c58c404b866a00a41f38f810096058c7e283048197013c01780fb20320f0435487851cca07d40c188ff1b7e15a47bb80c7019616f467a83b082e305247224169829243ba0b1c57707d21dcc2439012809700a45b0807b0d6e1ae4396804b19ca3ff4553404b87ce3efc025415b800631e463d8aff0b1241020a9c3f300fd052e61e8003186d051e01b8bd082831c540ac84d6816b37d402a83b51dd602d41d64137890e0f9c7bc8ae6826731047758c44826305640e8412d973e25ac0758ae68243000c61940f98006308407c86190f1904061158d0a81eb000c5fd40e582ce3b2204fce17145500de07280371916031401b8c09013e040409080f51fcd0486080809f006e086427b41019812027c062803702022a7c2438fe70e5a1c544c481751d8a3d845bb81671a46254a080cc09013e031401b80e50242086454f8b7518ce121c1f3844519b23efc30d872b0a92040458b412b80aa3bac1dd8df70852254c83488268243302404f80c5006e039454f812104323362090c3e71f7e1cb439587151c6a28b458b8ded02030cd45bb409f997a00de01b80e517d100de5fe8583013e2ff460485831eea1cb438a8037090e0314538895d1d8a05d471a81671682348c56a403797fa30242c18445090e0404062838701ca048407680371dd612943cd848f181d00de02a8583090e00dc1c383e7025612943cd8333025a08ec45785250a4e23bc47985e3095e42546f8412d87ce2e8c6328a870e9e3c92095c583045218642488e17177504861f38b7504322f7c11486191c2e302a08bc57d097220ec42085c10bc5044e0018a0a803f160c1f3822b0006121c2228f751fda3de451d80dd0e5a2e4c57f801f18aa1ae407d8289173601fc09a8b62820f0cd459d410181ca0f8a07bc003195903d63958d07177a26247f28a9e81cb039460640f380aa0eb4598806f13de3de456d40ed80062fd2073c0eb15a103961ef8bfd01ce30245fe80ed01c903c60018a16816b3dc405a40ed93d603b4243822b07ce3c6c39686b900fe28ec01380f101f6000c7d38135167a3c1c5ee40f180062b42076c48707ce3c6c3968a3b004e08ac35c807f024a0ed402a803315aa03ec6f2822b07ce3c6c39686b900fe04947d3813516720a2406583ac81cf160c04f40e597fa30244f5895d07ce00842438a3a81c3104c82340cb966233bc06540dd82923df450240d1888a04fc2458f1081830fac39340bd8a46316a05acd4b1ee502ce014808681470ecc26e8eb31d2102861248196813f129431b8832812f0064221406f81f6013202fc24d1c4d01460128ffe80972aac3c48b82805730245fe80470ae6123431a86570026128c01588f506a6357c32683f4808f004c607402b91ea34e4469401587c20054015804b00a20a041ee8219008d0146009825f047a311c65c84a3012d005600a804b00a2004c02f405184323592025c0150a82012c015801304be00540098d5f094632e407b883301c20672025c02b002600546af805100de012a04bc1711065014612f8050809734fc0db402b84260f74015804b002a31ac0098211180e333c04b80a3013e3d9c39686b912ce02cc6cb86af014102ce16780a0814735346ff83471a460b3c04f8f670e5a1ae44b380a198e227ca015c04b042200540098c07199e14f404b809f07d23d9c39789670d66019c07482a501da00ac7918aa9134a1c74527409f947a2ac4650899500523e4a04bc56f147a33a45588ca1132a00a41f3871d02ea2cac2db8b8680df128c34a80e08097005402580130d2a017e6af805e809700540098d5f1aca32e4251873c802b0f7400a804b1eb6004c2d1825f047e08948868219012e01466238c0700a201bc3f4824914f1025e04b809f0b1615d46308a251906346c662409f9a722104421865d0891025e610839f012e027c2b986171081027e4fe8d1b1899025e12f90e30c2e1faa038c00317b9012e00a8f5b0026168c11f910d0432012c6358c4703c201c4603806f8aee014651e8ce91562041c4ca404b8336193465c8100808f301c5f98aa319ba10cc518401587c20f74025801500a2011c037809f002634e4001809718c2038406e87cb037e0b64691837e813f02e4051406f80260aec369846f07ba0df4264833d0a860894051806f00060e7c239809f0ae2161c668409f8ffe210417487f4808f004c0288d39002a012c11a8543099211bc00982350a86139426584b500be31ac0238ca719a2332c54c8a27190a13540148149107a432c03d40478006286c63e80471969017e25180e080a30f8400a804b00a234fc1ee805e812f311c04b800319a2332c68b8a9880bf08d411280a30026066c02f80031306334466586f1144d01be63080030141014600a804b00a1017e0cd851b17f6044c60340518a86132c69f8013096a07a404f8e3100be0bb40018c60802b0f84025801300a234e46a080b3002a08d410a8cb909460df4078833d03c22d7a00ac0b300620f7402a8013009601442a184c91ee20854251821109fa07a403780f306fa0ec419e8b31206a00544df40b38096014405982351a8502ce2a184c100a2012c0098d4306ca0392028c04b00a208d40598055006234fc0eb81e1042a08142518117016a0d1c0e7806f1f2e110c1d640b598260b42059c051046a089402581a70026) (ReplayFast.packedGroup 6 0x1a6034800500ee021e1dd84ff1f2d01ee3c68a2880ef2ff400180050ace317407b80f10292186403b4069811a00142d78bfd0ace0184034808718cd01a60cf861900f601a428c407b829201ea046c75d17c627ba043cc651fc6280a03dc61900ee01a44d040778052370c148402b809e00bc07d8fa4802b16d400985b2800b2f4400a8013000a00ac7248bfd04be29c42c580bb181d01c62108ad4802b303403883df002901c60028613000a195c00a80770afe2104316807100aa0ed46fb807a80e301c40908077987201c60028613000a195c00a8077083e01541da8df700e201ee1da805500f63dcc2668cf7075a18a45988c030c1643aa03dc5e5021618a203bc0050b02195c316875d116501c62c08840802b2f4400a800517fa195c5ba862d0b1622d44204015802a2f42036c4b9165900566068be913d62ff400a800480d30fac04f401580524282002c00507be2ff4002801507c2311c5ba862d19c2160c72b8840802b00141f08069000a00540cb8e4900da2a2c52b8a49013211841b98a8680db127c0a681811e6a047a034c015093e00140168069033601b40348005002a065c829842917fa209c0698545026615ec621406d97d22ff400a8005032e127c03685890b3901b62148833104e254c22b8421162a2dd408b406997fa001400a8197093e05f40388069184e0fac066806d18862d44573850f00ed01c61f5800318ee01c42c180f680e3000c1ff872d0e2a38d4585406d95de06a45ac406998462d3c571809908c20dcc6104005982200141ee806d17fa001400980151c92048403889fb188a31042b78edd0e5a1ae438a8a7d00d2414c78b8ef715c101a60348f270e5a1ae46138ef116a101b600283dd13d600540028bfd083e01c4009806d1c92021c5358107093e3c9c39686b9191a092463989cb0002089403d812502e218941b983291f761a8a043ce490052021c55083e90aee04647ff8225044e12d47ab8a86810f00a424f83eb010e15dc1248f4702323ffc046872d044a12d40b386b90a86362423f8689202d021e29583eb0052021c7ff8225044e12d42a1862518d101b620f801517fa0014009806d00e30eec5c782211f2e10f421c820d030633e2036c0fb015239240368aa107d215dc7a3872d0d7229ac23380291ffe3cc46c484b5044a089c7ab844680db01a424f806d0aee09247a38c73011a272c396800102ce089435c807b024a072c1b9877302d235a425a8fb70a8501b61f5806900da041c5b68f8118b2089c047406d8a5600a41f58f27010e3ffc3968225096a1ae42a1807b0c4a2d82002cbd117fa00541f1800501ee338400cc3b500aa0eb421e8faf20c100165fe83e3000a005403680f1146239244d0817f076a3ebc02a83ad087a372c2688033145e1c0405087690032361c0a78f01140501b600a8bfd000a0f8c0368e4914e101b660880ed1b9613440368071020101b60bf8add0456160c124806c80e31afc3b1817f0142303a005cfe3181500165fe801500160014623807101f6127c1b981590396062c0c2810f024101c60028c43000a00545fe800b188e01a423589fb0006308430c8bc900fe1afc6d19067186605fc622400b802a00146238bfd001603ec24f815906e6072c0c5802f0242061c3518623051216c2005c0051886001400a8bfd00d211ac724812113f6308430c8bc900fe1afc6d19067184e04cc0608a7c800b2ff400a80710256002c67080f500aa0ed46e583ad03f210f40988a311c922a8c115815900d203ec1f580050396121478d872d0d72353c5a5413186d60d8c14f400587d6059c0028b7a801703ec24f815906e6072c0c581850016043c07b400b81f6127c0ac83730396062c0c2816700d23924005810f80aa0ed426f83ad08f23ba2005c003142e000c1158a9100060fac59e8005826a043c002800a82570054038813119c204c409589f28263127c098412b991e3f8c10c8cdc80e32ff40388c6b19c20684518407197fa04ac00a807118ce127c03480f700aa0ed46e583ad03f210f40bf8dbf1f5e1c046758cf50b820642038cbfd025600540388a03045218640788e49134205fc1368a2e80e32ff400a812b034201c47248a8707ee05fc634412b97be00545fe81a3145a39241138c8b000606740958cac834700545fe8e49045218640d08a0d13420fac10c809e834308a42c181491b820f3c797419f945a067666c8a9f07d60c1200cc3ad003217620cdc3bb1ab63e5c32283670a061a8208fc49f029a0604475811e82fb05340c0817d0239065e24f80fb02ae22640e4418389b6140c0c141918d3e1a8c16a8fbb0b99061e01780fb0396061426f8fbb018e177c2d841839b7e191417f414f86e6127c0a7417f9dd6190402a849f076a0eb47d88ee9087a36fa098c3730261053e0c0814f039905f606f847c82f712e4739413181f604c200ac14707c200520bac44b088a2dc200ac14707ba00520b1c00317ed032e51789b3090e38d42bb8ff4802b27ac00a850b002a2ff40a3801302c6311c0658c27187e00a4829838f0e2e1cbc6208c45090e40b20b1cd7500060f042ae8caa80970fac65d401597a230245fe8147002a0864009810700960f9c8208b008097004c02541078aee162464d404b9516322464682490b12393c083401584322ff40a38013002a012c0b1857707ce)))) (q (q (ReplayFast.packedGroup 6 0x9440c4815701fa017a004c00914e10036012806c801300240378007005600341fc8013004a0e2c4c38145071d0036864800d07f2004c0168901177900ae003806f0056001c1f580251e4a084c4c38e3515b101d60528c6280574324043800d87d6009476b81671e6631b407486c51d46409a004c06f000e01d403f8a7707c200ac046808f148229d4012838713d215ac7ec8ef30e5a1cbc20d8de90d6605740048a5916663d8c52a40099fb21cd4374872f0d661cb438a841b0e56143c1c3815100f6409c004800d01d218e422784551bba39ec531408f805602348648a48811b00942108e351de61c5c2b5872f1fce2a9203fcaa107c201fc1f4808f011a15ac52586d114c90236012808c811f084c1078a9f006a0fa40018025070e3c944f48a9514b63b5c04e818f032a41b203fc3e1219200941f4807f011b2a5c779407f8ad62a7a03dc0351fbd01d6003806f00f601d482c87170e5e1cdc5c94075800e01bc03d807507c201fa043cb4112022e4a03fcbbd120218cc760407580ea303a03dcd01004a01d486489871c6a2c6203ac3eb00ea00941c3856b1fb2301477980510e5a114c6c3852920cd01be1fc800700de27ac0098b9080db15ec036406f80de303a03bcf8119c501be1f4806f000e00941c389eb00e6333c76e856f1ad212dc25d872d205e3bcc35c8d890292107422a87250a2e08bc2dc86ec80df412c003406999fe2eaa029c0eb15a900f61f38a9a807735843b3402f8d721cb47ec401d9fe601a200cc5af028d005624a8b9e800f2f444ae8be907be2fa401e801501da00641fc80ed002a007419c8007172500766e3876d052e151486a86a900b640cc017801d0f0a059c01d80411811007602d8f4907620ecc27381fd0b8a029c1cb801c8077371c3b690d500b640cc017878502ce0fa4218890907ba334c5bb8b17090e1132017c295052e016c0ac828509b200bc06383951e9100be26c803b166210fc00e8423050e3d3a00cc02f07f2001c6d08018808315ac7ba87330e561d8c39487670862014a00ccbdf00322762017cda107ba2e641f48ed513dd00561ef802f067200544f5402f867227ac2b582db07d201041ff872d0d7221cc77b802f14a10106020856b07d23e3a034c1890122005c74b8e251f3a22942e180ac807b303c01e8f9b01d9014e1f3848708e100f65f48a71181e00f41fc804b8026303201ecdcd199e01041f5857b1f1d00be534803d148100b60098b76804f2fc400dc01319150066287856b1b810056010856b1c9a2f7a002c219000a373400d4005800a00542d783dd003500565fe8005002a006c0138567005a00bc02a83b5075a0064598806f026e30fa017c4eb005b2ff40098005002a006c01383df0ace107c02a83b5075a0064598806f005a00bc66983e7090e03ca017cc0904560f9c2438f751ef21cb435c8d4f156900b61da8055075a2cc40378076804f009c00d8033005a0ef40b7402d803600140168005004e392400d877b0ace004c1ef804b029600bc61c404b804e004c00d800507be02343bd82b9009e024c121856700963764630404b804e004c00d877b0572013c04982431dda3bf416880050ace0f7c120808d17fa27ac79787d105c209ba013c04b004e006c1ee8eeb00a5009e00d8005004e00b61ee85ae804f001400a801b00960f7c01685670026009c034801900ee27ec5f1846b00fe1ae43968f7517a5009e009801b00960ed41ef802d184200cc0028567187a27e430c8bc9029201ec5728027056636f435f86bd07a6368c68c85331b5a119203dc01b00d2012e0168121005a30e2017c00301f230d2016c01b083e01ec20f802f0096006c1ef80050ace004c7758015150e006401689a0805f006c20f802f00f70f74029c01b000a014c2d7402f8096006c20f80050ace004c775801517be0f7c034808d003200bc516861900ee050c03d4077842a0ed402a83ad16623ec4019859919ee0e6c070810b087e0a6c7ce402f87d60ed4019802f19a62bec2438efa805f0524113802e8097006c1ee804a80a713fc6e5404b98c2006c20f83df000a159c03b8cbd143a08a4025805280ef107c00d8069876a153a029c3b5006600be03f86bf0d7a368c68c802e809b37041e980dc80970f7c1bf402f8292428c6d68172805b06847d386b90e5a3dd460a401b80362f42015c3e70095007e11383d080372fa400d911f00360f845388be9083e001404380050ace2ff400d8015003e2dd41f583ff025e1cb46c38adb159a429456c401f87d600b407d81570106014c3828367083603940e3401b803635d4017801b1c922ff40028567003e00ac506800318f22bfc1f39040803f00bc5fe811317fa006c017801f1c921bbc0b6815a803f39240098c8b13ce007c0018c78805f006c0628013005e013c7328e150d5100be00d8e49018a004c5fe802f203a00142b3804d0056168403480cb146e39fc4da4069946a26ec7868f74809b006c72480c500262ff4017901d078240640658a28805f006c6ba8bfd000a159c001801b018a004c724870b005e00ac2d08b0b000610847bc8ac7092632d2017c01b17fa05b400184be80372fa44f58e4700d2056407d802f009a0a2400d80c70b6217942f480d900a60d8c1918347218501a610c89eb000a159c5fe806900263f1479886b90e5a02cc54e8edd1541) (q (ReplayFast.packedGroup 6 0x45f3400780022ff2001cc3900030fe400080130006303a002c4c5066d000e0038003005200641f480050aee07ca003cffb000330340038219002a00040018fe3000e0fe45c6800d153900560008003000e0fe45c6800d024e29f2006c00107d6000c393800700130864605400180120002002c01517a1000600a8003001a27ac1fc80c5000a302c24a85831b4a1cb46f48d8720fe1c54796800114e204ec480808902ce2b5476b90b4800b310424a83f9000e00142bd84b91b4a1cb46f48d8701623084838802c801b0fe4006800680130864003400397d200241fc804b0005002600380ed0ef600ac0178009000e0fe400a8005003e2982017c3df003e2682015c01514ce007e1fc8003009600646e6800900323734076800707f200540028df5000601541da83ad01b60af41f5801f1b9613842a2810502660b342bd8019002a100459b401f802a00241d18c2080330fe40038015001b00145c940098b0608ac00f400380062fd400680090671003600383b500aa00cc1fc8005043e08246fb82991b9634bc67a842b1ee50026004800d000e01541da80331b96025c1d6400d816a001a004c019001a001c1da8055075a10f46e580090a3600cc1fc8e61002a2e847b88dab043204fc66a8f73017e034c3df401f892a007a00cc3df001a28ba00ac211000d003600382110ad6001c1da8055075a10f46e583df0012146c01983f9002a37d47b88dab1ed603fc66a8daf1ee61cac3cc80bf20ee169c3df81291381002600482630a36001c1fc80b5003100260068008803f43447d54009800e0f7c6e584d10b060154004822b13a227c47d0850f0e661d8c0508551133a090c43590bb1c1d002600383b500aa0eb421e8dcb0b06098c28d803307f237d47b88dab19aa3dcc05b81e30fb5001e4ae8009000e000c017802b003e01047d18a6c805700bc0048007006a00ac00f822b1eaa1d54121803f0125007e017801f01e100be02280430012001c02080350b0600bc11588031f4600f2022c009000e010c02080350b0600bc1158c5b13c2200c7d180bd0d760d4c1e684850d66019c0748045039e07440b38181024a277452b4045892a2982021c009000e00d42c1802f0456239a015c02b02c501060158c0a805f007c4f5402b803e00ac4f5401f87be007a015c0ed006a0024003801f076600ac01784c70146316c35c872d0b063dd460b402f805600bc0048007006a316c35c872d10da1adc6838d150a5d00ae0048007005e00d400f804118b61adc683822b0042160c6078db9005601741f5807d18da12140b38e0913c900ae26e90a100562a8a020c009000e00d462d86b71a0e3454538402f803e086c01a8009000e303c0178c5a806f0e946f94035981a0f7400fcbe90013257400480370086007c01a8938803f002401b801f0b0624e200fc043000632b40128009006e17c40218cd90086007c004803719be24e42b3858b19c219046e440378012010c1fc82630a2100d613183f90ace00da00fc95d003e010c1fc800904c60314022802507d215dc7798f470e5e1acc39687151b0e2ebc020841b1e02108448a803502a201ec04e8e29010600fc0ee404587f2098c0628baf153d010601283e90aee3bcc5d78041070e27a42108a3e808300941f485771de6106c7a3872f0d661cb46c38baf070e27a4780815d14a9007e0218041003e24440218041003e00a41f480430089007e0128baf1e8e1cb435c857707d23bcc00f83f904c603144d08f5d12a5007e7a3872d1b0e007c1c383f904c603140128baf0d72011c2bb83e91de6106c80d401f975e0fe413180c50aee0fa400f89a31e02267a023c0471eba214c6384047934627a44cc401f803e40ba021c95d1ff60024021804700060fe40098cae808f000c131802507d215dc7a3811900a23bcc39684b508361ae46388125008e437425f404780f202e2021c0090086011c1fc801300be2e4c38d8aa080bf0fe4009806d044a01bc012806509263d2c396814100bd01be7e1806d87aa2a82023c02507d215dc7a38baf02320144779872d044e12d435c8c71024a2f7c20d8e3921ba2922021c043008d01961fc801300ee017a021c3e900863b545c9404787f2011a021c1a707f200243548243004a0e2c1f485771e8e0144779872d0e661cbc35c8db50ec61a9c3598c7100da13b403280670dee09c402180ab09a2155407784f880db01cc2eb838702ed017e71c8b18808300244ae403b9d12147a016cb9f02762b9a015c6410b2a157a004c00917a100361f48c0e801301bc680800300de0024003802b1f363aa40bc800d046631bc5fb402b80de0024003802b005a00ec11b8e0302aa01b402f80410f0a121c0b38b790aa62c62036c025070e0fa44f4856b1e263bca01dc00700de0024015802d1c0600ec6074041978204ec58f403b804a000c1c383e913d215ac7ec8ef30e5a1cbc2108de90d6639dc0488167007605440208b93161a3d8c579404180822c4a01dc09100062ccc28f849501c600ec0ba8cfb16b900b6004802d000d017e0018b9302762c3a016cc0f004a3f6439786b3041e39dc74c402b80de2dd4003806f001200ac7828e03219204940168487088a3f9c77f872d1bd2118c30c8acc805b0e2c03a402b9e0a000c1c5838707f2371c1e1802b195e10a44f48f13102900ae6e28011201e) (ReplayFast.packedGroup 6 0x2e1ec8c0d0016302c0248bf507b627ac0058c0b012a3d4c02d400b8a360f5c25c800d0a36002a006c3db13d602bc0b580b08017007c006805b001627aa006c00d015e012404a8043181e016c6ed86bf1b461adc0398387001e143c78c9091003232a2058c09b0151023e04d808e815f001c1ed89eb015e08ac02d40af80fe3ecc4f540ad83ae374a055c02701060a7a04ec2c1056a0322036c04f00d9026e10a895c812b08644ae403180622572027c04f12b900f60d3803c805b00b40b2408d93c2016a00bc09d002d022e34290f0809301140244069856e01da019c6ab006608ac35280688113022c2ac8407012901f642e8fcb00e9000e03e83d7000501161db8088805700ac055403b85120c8a006c08d0019005e00b809b014d0006022803b000101360268000809301140248000815701142698000805b00b4000402f808a00ba054c6550001029e28f8000814b01141ac40a3808a3852050c4ef0001027e02289c481330114829409781ae000204acbc50001024e732800081233a5c000408f9ce20002046c001008a0312045c6a9000102267c28000810f3bb400040858f0a0002041c9df000102063b5800080ff0114621407d808a309a03dc259000101de022838280070114001404f809e000203ac095000101be048800080db024c000406583260002030cb7b177e1ddc518403d808a0e043b2803c80bb1aac0198045005e3d4c02e405f81d60344589405d81ce2ec2019d12313b10056019801480b701145e840578f72015c3ce405987ea045402c86770cde236a02cc11511ba19f447e4045808a001a02bc1b10f6101161ec8c0d07ae4192013c00100ae0634048402189122ee200dc0210036009a01bc84f10ae06ac42a40279e1e000200dc0010042064c007802b000e39f402e801b004e0f5c1ed8045112601644ad8103085200dc3d29053022208ac4a9405997c6046c4f740458002001c1ed801b004e01740158021001e01147c183810482130a022c001000e0f6c0158021001e0114120802d0ed50116000800f004200ac0038e7d00ba006c01383db006e040c3cf403792ba00bc4a48065120a448a013c00707ae000402282590326016402d80df0246009c7c182d30b863a5c22040278002003c010802b00b201e4022805b01be42bc0038165006e064c091830b1cfa009c12b805d00be35b412e8061078e3a5c10b8e7080c3040c4ae8851115200bc4a48581177d017e0078475080a102445688a91156196c5df405b800201e4003802b0042064c00790b909061014712876b21e600dc3ea4059800e003c81d40458002064c04a4037977a2e244e84027861e38fa010c0070002007402b805f041600040c9809504aa007400b812300ae016c1eb9043008a3a048558001003a015c02d8193012a095401084410b8a0f5c82183d90b7e133c00b90af0246017c1698307061e377c030864f0bee10241d0907d19b9008600081932172120c24d804c803b407c000401b92fa000200ac49b0b3600dc20683d7078d00465c9800f8002001c74b849d1b8e0044007818908fe005423e4019870e1aec38b86b7004201cc1f78d77071d0056690804c8023062424f8dc51d2e403c00b80111d5610bc0fd400f8012371402c8011002e39240c48015001e1274776847d07b6007432a80190eea354200cc1c9039e429c1b589be802b38440158dc500ae016c7568e490312174424e80c5002a35bc1e18d3d00360064013848310be184c476855b201d004e2ed8628801f3ab4009800e80cb2c6c5df4063978e3622030ce251d0235b202fc199206d01760c98980809b193c0cc804c80ab1bd402a405180c2040a01dc03b012501361a68094809723ec68f40278b0215d40134001800229c2023c0170022030a011c023008d01261db86e0808f03ac0574001803e0002022c49b0b561032000c9eb000e408400383d91722001c1ec804100022f441fb8c0c80834084003403f87b2001a01ac00707b23032000c38b0002303a016c30b1c4a057a004c3d7000d0006000804b07b23034000c085008e0004003802d008237ec004402d805a0004003803f006a0022016c001000e010c016803f006a2e4c0198905182100fe0218029005a3d7435b8263000e0004042803f1726002460483b91d1d00b6021812717a10026028895c80032fa40168bf50012010c000822b1c762572004c04300023f8c0044001808600040318bd0805b00ac60640018002010c5fa8b93005a0f2c5b2402d805239645a04001805630345c98bf500862fa4023809d00520194000822b21be017c35f81670e12403408e82c3024a01145ef4001808e00a4032804907e22f7c09e822d005a342435f86b702ce1c24683871f201a022c161805d0c320c0c0d58531009a0004784406580920fc44ad8167027e342202fc13f02a5017609e861480ab3b3c5c94051967e302a023cbe915aa38e4021404586aa18641814043a056001a020c03f0b3e0edc01a9045112d00fe2cb84dd0d06343201bc59b093600dc206403d82c21d7c3d840358b2e00d201bc59b0c82126c01b855e8067166c0194035876e13741d58579081900ce320849b08fe10348738df30772157c07184e8803b25f400e402f80c204b2016c22d010100ae1ec8012803f0f6c00340018002035200cc001184900560008c84801b))) (q (q (ReplayFast.packedGroup 5 0x13c04980a28043013c049809b01550076018804f00de057c4d380a7015a02bc3d4401b809e006400581a706a60f6c24d8091003a057c4d38da900ad0066021800d0016006c66b80790032013c037801d02ce2b5400681a700c1006600c800b15aa3b3c35d86cd0d6604fc014842101d63a0c011401b8032002c17c800d15bd006600683d7191d002e5c9800707ae002a009c17b1815004602a8996801f003c003400d800e0034007c3d9015d003600383d7001a002e0058be8801b001c1ed800d0cae003c00884a70032016c009880a8033125c01040138cae02941ab8ba28023006c32b805b007a0042007c00d001e00640168013004e00444f5805b06b60232013c05b004e0d6c0084027800e2044339880b080a2012009c027000e0f5c32b831d063200ec6c28d11018e011c14a8d3d0056004a01dc657000e009c00c803b019e10240db403b86320c7404883d90c12013431480830c96179414f82bd018d00b60368091011e013c04980a300d9006601380190cae129c00383d7019e01dc2ed8d850bf6344418e830d052e031c02380a705ea109a00cc027000e005c32b84a707ae01f46ac80870032423401d8317007200b43288d3d0192025c7e0810900ea02742ad8058805b0d3c03d8074804f01cc035802d02be009c040805c8033013c036809300310206082805105260064036405d800e01cc32b806b005a0f6403e84a70102022c02c855b080e022402e806c811714246b8840c80d70204039865700d635640f0832280bb01743d1408180e6195c18e808700d702044d3806a810f35cc308807480d7001c1eb84290f621ed404c835b00d501ce00383d70852195c039831d0632021c253808115aa269c7a087b10f8a2cbc33287c0810f001c1eb8657010e0264035835b019e1ec44058d85035e1e82043c00707ae10a441488070cd62092039c65700e6129c03bc0771026204432e880a80ef01dc4248677107101de32f866b106d01ce0168081134e1f143d8865f0f85003632b800c8033001c32b84a700fa35cc328855b0b76103402c83bf0bed003e00380730fc2003c3e986690cd61f6c05087d8801f01cc3f0800f000e195c00c82bb0faa1f7433086630fb6102c3ec4073800e01cc3ed84070fa901ce00383d900e61f4c33d86750fba022c3ef4073801e001c04f87dd0faa19e420287d8801f001c1eb8657001e002c03987e11ab201f404380a907b23b843ef810d06d60ac4190407380ee01cc3ec4077800e01dc3ed80a188161f5203bc65b0cc219a43ef87dd1f9e1f4a039c0070016003c1eb8489190d00b6007802c80d3002c0034019814201da006c0a100d1) (ReplayFast.packedGroup 4 0x1401a800d0085001600280350ada001c6074005800a00d2006cc5b0d7e36d40064007808a001a000c00104d5003600082728013002464540018002001a002c57d18150006000801d00b5000600f800113d5000e027809300050006002800d07b20a240058013009e01b404d80930002000e05580228003013c0498039012a01b400080150145000609f804f00de024c05783d7034e005c0538fc1000202b4064859b0836091400180d10fb632442be8c92802740840058005003202bc71d813f17ea02bc02480850026059c00d401d80160d545ef401b8ef2106c80d854d16ed00660068625000a0d4c11e90db176616947ab400d801a3042002c01f003600641eb800b034e0d4c2148051000a126c56a805313d604e400e8037109601940af401d80e24082002c01b2042007c4f5800500e2002c0d3801d005e1aac115805e803b00940058ecf027e1aec56a86b30d9a3a12002d021003a0064005805b06aa2b5417c800518c500768108c0b003e002c00d801900b60d540109123004e169401280670d621c547438391135612d400e4027a246012c74389b88043006c02d801f00160f5c0d38021027e00cc03140218016006c02d8355003204fc2d280631caa12d40758af5003b1894870401b803e0f6400581a70036007403680210047)) (q (ReplayFast.packedGroup 1 0x2ddc03f8009026a362435f8db5015e0002006c03f015e010c020806909723ee4739400b8486001e0368005803e27ac0058041034e00445fa805b001e) (ReplayFast.packedGroup 0 0x50136001c0008005000500060028095007e010c0058c0b001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24660 : (runProg 6 (evenMask 217) (s24660,get4 s24660 0) p24660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h46 h72 h82 h84 h85 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u20 := (R u84 Z989 84)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have good : Claims4 f s24660 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4846 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z980 91),Z6983,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7608 u21 21) u85 85),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z272 u38 38),(R Z5154 u36 36),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1331 u18 18) u25 25),Z7115,(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩,⟨(R Z2433 u103 103),Z7744,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3288⟩,⟨⟨Z608,Z5871,Z608,Z608⟩,⟨Z1520,(R (R Z7250 u44 44) u108 108),Z1520,Z1520⟩,Z2681,Z3579⟩,⟨⟨Z754,Z6860,Z754,Z754⟩,⟨Z1656,Z7392,Z1656,Z1656⟩,Z2874,Z3861⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1035 84),Z7012,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u46 Z2135 46),(R (R Z7636 u44 44) u108 108),(R u46 Z2135 46),(R u46 Z2135 46)⟩,Z3195⟩,⟨⟨(R u65 Z443 65),Z5452,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1394,(R (R Z7156 u44 44) u108 108),Z1394,Z1394⟩,⟨Z2481,Z7768,Z2481,Z2481⟩,Z3315⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z6738,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1548,Z7287,Z1548,Z1548⟩,Z2757,Z3644⟩,⟨⟨Z774,(R (R Z6894 u44 44) u108 108),Z774,Z774⟩,⟨(R Z1787 u36 36),Z7432,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2896,(R (R Z4740 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4899 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1145 u85 85),(R (R Z7040 u21 21) u85 85),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7669 u44 44) u108 108),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,Z3245⟩,⟨⟨Z504,Z5606,Z504,Z504⟩,⟨(R u91 Z1430 91),Z7191,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u82 Z2574 82),Z7808,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3380⟩,⟨⟨(R u46 Z687 46),Z6769,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u91 Z1585 91),(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u102 Z2799 102),Z3724⟩,⟨⟨Z815,Z6920,Z815,Z815⟩,⟨(R Z1865 u108 108),Z7481,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u121 Z2939 121),(R (R Z4765 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R Z5092 u36 36),Z141,Z141⟩,⟨(R Z1198 u85 85),(R (R Z7075 u44 44) u108 108),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u46 (R Z2351 u38 38) 46),(R (R Z7705 u44 44) u108 108),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,Z3269⟩,⟨⟨(R u91 Z555 91),Z5750,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1503,Z7228,Z1503,Z1503⟩,⟨Z2632,(R (R Z7831 u44 44) u108 108),Z2632,Z2632⟩,Z3449⟩,⟨⟨(R Z721 u110 110),(R (R Z6814 u21 21) u85 85),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1629,Z7351,Z1629,Z1629⟩,(R (R Z2855 u103 103) u117 117),Z3811⟩,⟨⟨(R u84 (R u82 Z920 82) 84),Z6945,(R u84 (R u82 Z920 82) 84),(R u84 (R u82 Z920 82) 84)⟩,⟨(R u102 (R u101 Z1941 101) 102),(R (R Z7584 u21 21) u85 85),(R u102 (R u101 Z1941 101) 102),(R u102 (R u101 Z1941 101) 102)⟩,(R u121 Z2976 121),(R (R Z4812 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4851 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1021 84),Z6990,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u102 Z2051 102),(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),(R u102 Z2051 102),(R u102 Z2051 102)⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z322 u8 8),Z5175,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u82 Z1350 82),Z7126,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u46 Z2438 46),(R (R Z7750 u44 44) u108 108),(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3294⟩,⟨⟨(R Z616 u108 108),Z6719,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1532,Z7256,Z1532,Z1532⟩,(R u84 Z2691 84),Z3603⟩,⟨⟨Z759,(R (R Z6866 u44 44) u108 108),Z759,Z759⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7411 u21 21) u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2878,Z3875⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4875 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1110,(R (R Z7017 u44 44) u108 108),Z1110,Z1110⟩,⟨(R (R Z2165 u108 108) u110 110),Z7647,(R (R Z2165 u108 108) u110 110),(R (R Z2165 u108 108) u110 110)⟩,(R Z3205 u110 110)⟩,⟨⟨Z459,(R Z5469 u36 36),Z459,Z459⟩,⟨(R u27 Z1400 27),Z7166,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2485 u110 110),(R (R Z7777 u44 44) u108 108),(R Z2485 u110 110),(R Z2485 u110 110)⟩,Z3337⟩,⟨⟨Z674,Z6749,Z674,Z674⟩,⟨Z1552,Z7291,Z1552,Z1552⟩,Z2766,Z3665⟩,⟨⟨Z783,Z6902,Z783,Z783⟩,⟨Z1811,Z7445,Z1811,Z1811⟩,Z2902,(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4903 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1158,(R (R Z7046 u44 44) u108 108),Z1158,Z1158⟩,⟨(R u46 (R u37 Z2284 37) 46),Z7678,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,Z3252⟩,⟨⟨Z509,Z5659,Z509,Z509⟩,⟨Z1476,Z7199,Z1476,Z1476⟩,⟨(R u82 Z2585 82),Z7813,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3386⟩,⟨⟨(R u46 Z691 46),Z6776,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u91 Z1592 91),(R (R Z7330 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2810,Z3750⟩,⟨⟨(R Z825 u72 72),Z6924,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1870 u108 108),(R (R Z7567 u21 21) u85 85),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2946,(R (R Z4776 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u20 20) u36 36),Z5113,(R (R (R Z167 u8 8) u20 20) u36 36),(R (R (R Z167 u8 8) u20 20) u36 36)⟩,⟨Z1216,(R (R Z7096 u21 21) u85 85),Z1216,Z1216⟩,⟨Z2388,(R (R Z7716 u44 44) u108 108),Z2388,Z2388⟩,Z3273⟩,⟨⟨Z565,(R Z5776 u36 36),Z565,Z565⟩,⟨Z1507,Z7233,Z1507,Z1507⟩,⟨(R Z2644 u123 123),Z7848,(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3475⟩,⟨⟨Z725,Z6819,Z725,Z725⟩,⟨Z1643,Z7358,Z1643,Z1643⟩,Z2860,Z3820⟩,⟨⟨(R u84 (R u82 Z924 82) 84),(R (R Z6963 u21 21) u85 85),(R u84 (R u82 Z924 82) 84),(R u84 (R u82 Z924 82) 84)⟩,⟨(R u37 Z1961 37),(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2980 121),(R (R Z4822 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4857 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 (R u82 Z1027 82) 84),Z6999,(R u84 (R u82 Z1027 82) 84),(R u84 (R u82 Z1027 82) 84)⟩,⟨(R u57 Z2067 57),(R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3158⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z5187,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7138 u44 44) u108 108),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2445,Z7759,Z2445,Z2445⟩,Z3300⟩,⟨⟨Z642,(R (R Z6724 u44 44) u108 108),Z642,Z642⟩,⟨Z1538,Z7271,Z1538,Z1538⟩,(R u37 Z2706 37),Z3620⟩,⟨⟨Z764,Z6878,Z764,Z764⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7415 u21 21) u85 85),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2887,Z3885⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4884 u8 8) u72 72),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1132 82),(R (R Z7021 u44 44) u108 108),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨Z2170,Z7652,Z2170,Z2170⟩,(R Z3210 u110 110)⟩,⟨⟨Z484,Z5492,Z484,Z484⟩,⟨(R u91 (R u84 Z1422 84) 91),Z7172,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R u121 Z2529 121),Z7787,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3352⟩,⟨⟨(R u46 Z678 46),(R (R Z6757 u44 44) u108 108),(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R u27 Z1560 27),Z7299,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2778 u38 38),Z3692⟩,⟨⟨Z796,Z6909,Z796,Z796⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7454 u44 44) u108 108),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2909,(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4956 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1182,(R (R Z7055 u21 21) u85 85),Z1182,Z1182⟩,⟨(R u46 Z2333 46),Z7683,(R u46 Z2333 46),(R u46 Z2333 46)⟩,(R Z3260 u123 123)⟩,⟨⟨(R u27 Z522 27),Z5732,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z7218 u21 21) u85 85),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2594,Z7817,Z2594,Z2594⟩,Z3420⟩,⟨⟨Z702,Z6782,Z702,Z702⟩,⟨Z1603,(R (R Z7336 u44 44) u108 108),Z1603,Z1603⟩,Z2829,Z3776⟩,⟨⟨(R Z829 u72 72),(R (R Z6933 u21 21) u85 85),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u37 Z1881 37),(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u57 Z2950 57),(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5123,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2404,Z7730,Z2404,Z2404⟩,Z3277⟩,⟨⟨(R Z589 u44 44),Z5847,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1512,Z7238,Z1512,Z1512⟩,Z2649,Z3545⟩,⟨⟨Z732,(R (R Z6832 u44 44) u108 108),Z732,Z732⟩,⟨Z1647,Z7365,Z1647,Z1647⟩,Z2866,Z3830⟩,⟨⟨(R u82 Z934 82),(R (R Z6969 u21 21) u85 85),(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R u37 Z1971 37),(R (R Z7595 u21 21) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R Z3074 u59 59),(R (R (R Z4828 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 (R u82 Z1031 82) 84),Z7005,(R u84 (R u82 Z1031 82) 84),(R u84 (R u82 Z1031 82) 84)⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z7627 u21 21) u85 85),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,(R u46 Z3178 46)⟩,⟨⟨(R u1 Z411 1),Z5432,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1387 91),Z7151,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2455,Z7763,Z2455,Z2455⟩,Z3310⟩,⟨⟨Z650,Z6731,Z650,Z650⟩,⟨Z1544,(R (R Z7276 u44 44) u108 108),Z1544,Z1544⟩,(R Z2722 u21 21),Z3637⟩,⟨⟨Z770,Z6885,Z770,Z770⟩,⟨Z1752,(R (R Z7420 u21 21) u85 85),Z1752,Z1752⟩,Z2892,(R (R Z4035 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4888 u8 8) u72 72),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1136,Z7033,Z1136,Z1136⟩,⟨Z2207,(R (R Z7660 u44 44) u108 108),Z2207,Z2207⟩,(R Z3233 u59 59)⟩,⟨⟨Z491,Z5594,Z491,Z491⟩,⟨(R u91 Z1426 91),Z7178,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2553,(R (R Z7798 u44 44) u108 108),Z2553,Z2553⟩,Z3373⟩,⟨⟨Z682,Z6762,Z682,Z682⟩,⟨(R u27 Z1570 27),(R (R Z7321 u21 21) u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2794,Z3718⟩,⟨⟨Z804,Z6914,Z804,Z804⟩,⟨Z1851,(R (R Z7469 u44 44) u108 108),Z1851,Z1851⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5066,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1194,Z7063,Z1194,Z1194⟩,⟨(R u46 Z2342 46),Z7695,(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3265⟩,⟨⟨(R u91 Z546 91),Z5737,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z7223 u21 21) u85 85),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2621,(R (R Z7827 u44 44) u108 108),Z2621,Z2621⟩,Z3439⟩,⟨⟨Z709,(R (R Z6808 u21 21) u85 85),Z709,Z709⟩,⟨Z1622,Z7341,Z1622,Z1622⟩,Z2839,Z3789⟩,⟨⟨(R u84 (R u82 Z911 82) 84),(R (R Z6939 u44 44) u108 108),(R u84 (R u82 Z911 82) 84),(R u84 (R u82 Z911 82) 84)⟩,⟨(R u102 (R u101 Z1934 101) 102),(R (R Z7576 u21 21) u85 85),(R u102 (R u101 Z1934 101) 102),(R u102 (R u101 Z1934 101) 102)⟩,(R u57 Z2955 57),(R (R Z4806 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,Z5144,Z247,Z247⟩,⟨(R u84 Z1245 84),(R (R Z7106 u21 21) u85 85),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2427,Z7736,Z2427,Z2427⟩,Z3281⟩,⟨⟨Z596,Z5851,Z596,Z596⟩,⟨Z1516,Z7244,Z1516,Z1516⟩,(R (R Z2672 u20 20) u36 36),Z3564⟩,⟨⟨Z747,Z6845,Z747,Z747⟩,⟨Z1652,(R (R Z7381 u44 44) u108 108),Z1652,Z1652⟩,Z2870,Z3839⟩,⟨⟨(R u91 (R u84 Z971 84) 91),Z6974,(R u91 (R u84 Z971 84) 91),(R u91 (R u84 Z971 84) 91)⟩,⟨Z2011,(R (R Z7603 u21 21) u85 85),Z2011,Z2011⟩,(R Z3100 u123 123),(R (R Z4838 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4847 u8 8) u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 (R u82 Z1016 82) 84),(R (R Z6985 u44 44) u108 108),(R u84 (R u82 Z1016 82) 84),(R u84 (R u82 Z1016 82) 84)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R Z7609 u21 21) u85 85),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u57 Z3112 57)⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z5155 u36 36),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u82 Z1344 82),Z7116,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R (R Z2434 u103 103) u109 109),Z7746,(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3290⟩,⟨⟨(R Z613 u108 108),Z6714,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1524,Z7253,Z1524,Z1524⟩,(R u84 Z2682 84),Z3591⟩,⟨⟨Z755,Z6862,Z755,Z755⟩,⟨Z1657,Z7393,Z1657,Z1657⟩,Z2875,Z3863⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1040 84),Z7013,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z2152,Z7643,Z2152,Z2152⟩,Z3197⟩,⟨⟨(R u65 Z447 65),Z5457,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1395 27),(R (R Z7157 u44 44) u108 108),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2482 u108 108) u110 110),(R (R Z7769 u44 44) u108 108),(R (R Z2482 u108 108) u110 110),(R (R Z2482 u108 108) u110 110)⟩,Z3316⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z6741 u44 44) u108 108),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1549,Z7288,Z1549,Z1549⟩,Z2758,Z3645⟩,⟨⟨Z775,Z6898,Z775,Z775⟩,⟨(R Z1788 u36 36),(R (R Z7437 u44 44) u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2898,(R (R (R Z4741 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4900 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1148,Z7041,Z1148,Z1148⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7670 u44 44) u108 108),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,Z3246⟩,⟨⟨Z506,Z5636,Z506,Z506⟩,⟨Z1447,Z7192,Z1447,Z1447⟩,⟨(R u82 Z2577 82),Z7809,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3382⟩,⟨⟨Z688,Z6770,Z688,Z688⟩,⟨(R u91 Z1586 91),(R (R Z7327 u21 21) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2801 u117 117),Z3743⟩,⟨⟨Z816,Z6921,Z816,Z816⟩,⟨(R Z1866 u108 108),Z7482,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u121 Z2940 121),(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5098,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1201,Z7077,Z1201,Z1201⟩,⟨(R u46 (R Z2353 u38 38) 46),(R (R Z7713 u44 44) u108 108),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,Z3270⟩,⟨⟨(R u91 Z557 91),Z5751,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1504,Z7229,Z1504,Z1504⟩,⟨Z2639,(R (R Z7832 u44 44) u108 108),Z2639,Z2639⟩,Z3462⟩,⟨⟨(R Z722 u110 110),(R (R Z6815 u21 21) u85 85),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1635,Z7353,Z1635,Z1635⟩,(R (R Z2856 u103 103) u117 117),Z3813⟩,⟨⟨(R u84 (R u82 Z921 82) 84),(R (R Z6959 u21 21) u85 85),(R u84 (R u82 Z921 82) 84),(R u84 (R u82 Z921 82) 84)⟩,⟨(R (R u102 Z1957 102) u110 110),(R (R Z7585 u21 21) u85 85),(R (R u102 Z1957 102) u110 110),(R (R u102 Z1957 102) u110 110)⟩,(R u121 Z2977 121),(R (R Z4814 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4852 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1022 84),Z6992,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2054,(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),Z2054,Z2054⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z323 u8 8),Z5176,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u82 Z1351 82),(R (R Z7130 u44 44) u108 108),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u46 Z2439 46),(R (R Z7751 u44 44) u108 108),(R u46 Z2439 46),(R u46 Z2439 46)⟩,Z3297⟩,⟨⟨(R Z617 u108 108),Z6720,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1534,(R (R Z7258 u44 44) u108 108),Z1534,Z1534⟩,(R u84 Z2692 84),Z3613⟩,⟨⟨Z760,(R (R Z6867 u44 44) u108 108),Z760,Z760⟩,⟨Z1712,(R (R Z7412 u21 21) u85 85),Z1712,Z1712⟩,Z2879,Z3879⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4876 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1111,(R (R Z7018 u44 44) u108 108),Z1111,Z1111⟩,⟨(R (R Z2166 u108 108) u110 110),Z7648,(R (R Z2166 u108 108) u110 110),(R (R Z2166 u108 108) u110 110)⟩,(R Z3207 u110 110)⟩,⟨⟨Z472,(R Z5471 u36 36),Z472,Z472⟩,⟨(R u27 Z1401 27),Z7168,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2487 u108 108) u110 110),(R (R Z7778 u44 44) u108 108),(R (R Z2487 u108 108) u110 110),(R (R Z2487 u108 108) u110 110)⟩,Z3339⟩,⟨⟨(R u46 Z675 46),(R (R Z6751 u21 21) u85 85),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨Z1553,Z7292,Z1553,Z1553⟩,(R Z2774 u38 38),Z3689⟩,⟨⟨Z787,Z6906,Z787,Z787⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7446 u44 44) u108 108),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2905,(R (R Z4754 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4912,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1168,Z7050,Z1168,Z1168⟩,⟨(R u46 (R u37 Z2285 37) 46),Z7679,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,Z3257⟩,⟨⟨Z510,Z5661,Z510,Z510⟩,⟨Z1477,(R (R Z7215 u21 21) u85 85),Z1477,Z1477⟩,⟨(R u82 Z2586 82),Z7814,(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3390⟩,⟨⟨Z698,Z6777,Z698,Z698⟩,⟨(R u91 Z1596 91),(R (R Z7331 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2811,Z3752⟩,⟨⟨Z826,(R (R Z6925 u44 44) u108 108),Z826,Z826⟩,⟨(R u37 Z1878 37),(R (R Z7568 u21 21) u85 85),(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u57 Z2947 57),(R (R Z4777 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z5115,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z7097 u21 21) u85 85),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2389,(R (R Z7717 u44 44) u108 108),Z2389,Z2389⟩,Z3274⟩,⟨⟨Z576,(R Z5783 u36 36),Z576,Z576⟩,⟨Z1508,Z7234,Z1508,Z1508⟩,⟨(R Z2645 u123 123),Z7849,(R Z2645 u123 123),(R Z2645 u123 123)⟩,Z3527⟩,⟨⟨Z726,(R (R Z6822 u44 44) u108 108),Z726,Z726⟩,⟨Z1644,Z7359,Z1644,Z1644⟩,Z2862,Z3823⟩,⟨⟨(R u84 (R u82 Z925 82) 84),(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),(R u84 (R u82 Z925 82) 84),(R u84 (R u82 Z925 82) 84)⟩,⟨(R u37 Z1962 37),(R (R Z7592 u21 21) u85 85),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2982 121),(R (R Z4824 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4858 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 (R u82 Z1028 82) 84),Z7000,(R u84 (R u82 Z1028 82) 84),(R u84 (R u82 Z1028 82) 84)⟩,⟨(R u121 Z2093 121),(R (R Z7623 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u46 Z3172 46)⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z5188,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R u91 Z1379 91),Z7140,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u46 Z2449 46),Z7760,(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3302⟩,⟨⟨Z643,Z6727,Z643,Z643⟩,⟨Z1539,(R (R Z7273 u44 44) u108 108),Z1539,Z1539⟩,(R u37 Z2708 37),Z3632⟩,⟨⟨Z765,Z6881,Z765,Z765⟩,⟨(R Z1737 u38 38),(R (R (R (R Z7416 u21 21) u44 44) u85 85) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2889,Z3886⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4885 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z1133 82),Z7027,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7653 u44 44) u108 108),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,Z3211⟩,⟨⟨Z486,Z5504,Z486,Z486⟩,⟨(R u91 Z1423 91),Z7173,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2537 u97 97) u117 117),Z7789,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3353⟩,⟨⟨Z679,Z6759,Z679,Z679⟩,⟨(R u27 Z1564 27),(R (R Z7300 u44 44) u108 108),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R Z2779 u38 38),Z3694⟩,⟨⟨(R Z799 u8 8),(R (R Z6910 u44 44) u108 108),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1847,(R (R Z7461 u44 44) u108 108),Z1847,Z1847⟩,Z2910,(R (R (R Z4758 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4988,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1183,Z7056,Z1183,Z1183⟩,⟨(R u46 Z2335 46),Z7685,(R u46 Z2335 46),(R u46 Z2335 46)⟩,(R Z3262 u123 123)⟩,⟨⟨(R u27 Z531 27),Z5734,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7219 u21 21) u85 85),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2597,(R (R Z7824 u44 44) u108 108),Z2597,Z2597⟩,Z3432⟩,⟨⟨Z703,Z6790,Z703,Z703⟩,⟨Z1606,Z7338,Z1606,Z1606⟩,Z2830,Z3780⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z6934,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u37 Z1885 37),(R (R Z7573 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2951 57),(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5127,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z7103 u21 21) u85 85),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2406,Z7732,Z2406,Z2406⟩,Z3278⟩,⟨⟨(R Z590 u44 44),Z5848,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1513,Z7239,Z1513,Z1513⟩,Z2652,Z3546⟩,⟨⟨Z733,Z6837,Z733,Z733⟩,⟨Z1648,Z7376,Z1648,Z1648⟩,Z2867,Z3833⟩,⟨⟨(R u27 Z954 27),(R (R Z6970 u21 21) u85 85),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1972 37),(R (R Z7596 u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R (R Z3075 u44 44) u59 59),(R (R Z4831 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1032 84),Z7008,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z2117,(R (R Z7628 u21 21) u85 85),Z2117,Z2117⟩,Z3180⟩,⟨⟨(R u65 Z434 65),Z5436,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1388 91),(R (R Z7153 u44 44) u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2469,Z7764,Z2469,Z2469⟩,Z3311⟩,⟨⟨(R Z665 u69 69),(R (R Z6735 u21 21) u85 85),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1545,(R (R Z7277 u44 44) u108 108),Z1545,Z1545⟩,Z2753,Z3639⟩,⟨⟨Z771,Z6886,Z771,Z771⟩,⟨(R Z1762 u97 97),(R (R Z7421 u21 21) u85 85),(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2893,Z4657⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4890 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z1138 82),Z7034,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z2211,Z7662,Z2211,Z2211⟩,(R Z3234 u59 59)⟩,⟨⟨Z492,Z5596,Z492,Z492⟩,⟨(R u91 Z1427 91),(R (R Z7181 u44 44) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2555,(R (R Z7799 u44 44) u108 108),Z2555,Z2555⟩,Z3375⟩,⟨⟨(R u46 Z684 46),Z6763,(R u46 Z684 46),(R u46 Z684 46)⟩,⟨(R u27 Z1572 27),(R (R Z7322 u21 21) u85 85),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u102 Z2795 102),Z3719⟩,⟨⟨Z806,Z6915,Z806,Z806⟩,⟨Z1854,(R (R Z7470 u44 44) u108 108),Z1854,Z1854⟩,(R u121 Z2931 121),(R (R Z4762 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5089,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1195 u85 85),Z7064,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u46 Z2345 46),Z7696,(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3266⟩,⟨⟨(R u91 Z548 91),Z5747,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1500,(R (R Z7224 u21 21) u85 85),Z1500,Z1500⟩,⟨Z2623,(R (R Z7828 u44 44) u108 108),Z2623,Z2623⟩,Z3441⟩,⟨⟨Z711,(R (R Z6810 u21 21) u85 85),Z711,Z711⟩,⟨Z1626,Z7343,Z1626,Z1626⟩,Z2841,Z3799⟩,⟨⟨(R u84 (R u82 Z913 82) 84),Z6941,(R u84 (R u82 Z913 82) 84),(R u84 (R u82 Z913 82) 84)⟩,⟨(R u102 (R u101 Z1935 101) 102),(R (R Z7578 u21 21) u85 85),(R u102 (R u101 Z1935 101) 102),(R u102 (R u101 Z1935 101) 102)⟩,(R u121 Z2973 121),(R (R Z4809 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z5146,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1251 u72 72),Z7108,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2429 u103 103) u109 109),Z7737,(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,Z3282⟩,⟨⟨Z602,Z5852,Z602,Z602⟩,⟨Z1517,Z7245,Z1517,Z1517⟩,(R (R Z2673 u20 20) u36 36),Z3568⟩,⟨⟨Z751,Z6846,Z751,Z751⟩,⟨Z1653,(R (R Z7382 u44 44) u108 108),Z1653,Z1653⟩,Z2871,Z3854⟩,⟨⟨(R u91 Z973 91),(R (R Z6975 u44 44) u108 108),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R Z7604 u21 21) u85 85),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R (R Z3101 u108 108) u123 123),(R (R (R Z4839 u8 8) u36 36) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 (R u82 Z1018 82) 84),Z6987,(R u84 (R u82 Z1018 82) 84),(R u84 (R u82 Z1018 82) 84)⟩,⟨(R u102 Z2048 102),(R (R Z7610 u21 21) u85 85),(R u102 Z2048 102),(R u102 Z2048 102)⟩,(R u57 Z3118 57)⟩,⟨⟨Z300,Z5165,Z300,Z300⟩,⟨Z1345,Z7118,Z1345,Z1345⟩,⟨Z2435,Z7747,Z2435,Z2435⟩,Z3291⟩,⟨⟨(R Z614 u108 108),Z6716,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1527,Z7254,Z1527,Z1527⟩,(R u84 Z2683 84),Z3594⟩,⟨⟨Z757,(R (R Z6864 u44 44) u108 108),Z757,Z757⟩,⟨Z1658,Z7395,Z1658,Z1658⟩,Z2876,Z3866⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4869 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1095,Z7014,Z1095,Z1095⟩,⟨Z2163,Z7644,Z2163,Z2163⟩,Z3199⟩,⟨⟨(R u65 Z450 65),Z5460,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1397 27),Z7164,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2483 u108 108) u110 110),Z7771,(R (R Z2483 u108 108) u110 110),(R (R Z2483 u108 108) u110 110)⟩,Z3322⟩,⟨⟨Z671,Z6745,Z671,Z671⟩,⟨Z1550,Z7289,Z1550,Z1550⟩,Z2760,Z3661⟩,⟨⟨Z776,Z6900,Z776,Z776⟩,⟨Z1799,Z7439,Z1799,Z1799⟩,Z2899,(R (R Z4742 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4901 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1154,Z7042,Z1154,Z1154⟩,⟨(R u46 (R u37 Z2278 37) 46),(R (R Z7671 u44 44) u108 108),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,Z3247⟩,⟨⟨Z507,Z5648,Z507,Z507⟩,⟨(R (R Z1468 u21 21) u25 25),(R (R Z7195 u44 44) u108 108),(R (R Z1468 u21 21) u25 25),(R (R Z1468 u21 21) u25 25)⟩,⟨(R u82 Z2580 82),Z7810,(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3384⟩,⟨⟨(R u46 Z689 46),(R (R Z6772 u44 44) u108 108),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u91 Z1590 91),(R (R Z7328 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2806,Z3746⟩,⟨⟨Z819,Z6922,Z819,Z819⟩,⟨Z1867,Z7483,Z1867,Z1867⟩,(R u121 Z2942 121),(R (R Z4767 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z5111,(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1203,Z7079,Z1203,Z1203⟩,⟨(R u46 (R Z2354 u38 38) 46),(R (R Z7714 u44 44) u108 108),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,Z3271⟩,⟨⟨(R u91 Z558 91),(R Z5774 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1505,Z7230,Z1505,Z1505⟩,⟨(R Z2641 u123 123),Z7844,(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3463⟩,⟨⟨(R Z723 u110 110),(R (R Z6816 u21 21) u85 85),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1640,(R (R Z7355 u44 44) u108 108),Z1640,Z1640⟩,(R (R Z2858 u103 103) u117 117),Z3816⟩,⟨⟨(R u84 (R u82 Z922 82) 84),(R (R Z6960 u21 21) u85 85),(R u84 (R u82 Z922 82) 84),(R u84 (R u82 Z922 82) 84)⟩,⟨(R u37 Z1959 37),(R (R Z7586 u21 21) u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2978 121),(R (R (R Z4816 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4855 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1025 84),(R (R Z6994 u44 44) u108 108),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R (R Z2062 u72 72) u103 103),(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z324 u8 8),Z5177,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u82 Z1353 82),Z7134,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2443,(R (R Z7752 u44 44) u108 108),Z2443,Z2443⟩,Z3298⟩,⟨⟨Z618,Z6721,Z618,Z618⟩,⟨Z1535,Z7260,Z1535,Z1535⟩,(R u84 Z2693 84),Z3615⟩,⟨⟨Z761,Z6876,Z761,Z761⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z7413 u21 21) u85 85),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2884,Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4882 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1115,(R (R Z7019 u44 44) u108 108),Z1115,Z1115⟩,⟨(R Z2168 u110 110),Z7649,(R Z2168 u110 110),(R Z2168 u110 110)⟩,(R Z3208 u110 110)⟩,⟨⟨Z475,(R Z5472 u36 36),Z475,Z475⟩,⟨(R u27 Z1404 27),Z7170,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u57 Z2490 57),(R (R Z7779 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3341⟩,⟨⟨Z676,Z6752,Z676,Z676⟩,⟨(R u27 Z1554 27),(R (R Z7294 u21 21) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2776 u38 38),Z3690⟩,⟨⟨Z789,Z6907,Z789,Z789⟩,⟨(R (R Z1813 u97 97) u103 103),Z7448,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2906,(R (R Z4755 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4914,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1180,Z7051,Z1180,Z1180⟩,⟨(R u37 Z2291 37),Z7680,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R Z3258 u123 123)⟩,⟨⟨Z511,Z5691,Z511,Z511⟩,⟨Z1483,(R (R Z7216 u21 21) u85 85),Z1483,Z1483⟩,⟨(R u82 Z2587 82),Z7815,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3415⟩,⟨⟨Z699,Z6778,Z699,Z699⟩,⟨(R u91 Z1597 91),Z7333,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2813,Z3756⟩,⟨⟨(R Z827 u72 72),Z6928,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u37 Z1879 37),(R (R Z7569 u21 21) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z2948 57),(R (R Z4783 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5116,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z7098 u21 21) u85 85),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2392,Z7728,Z2392,Z2392⟩,Z3275⟩,⟨⟨Z582,(R Z5784 u36 36),Z582,Z582⟩,⟨Z1509,Z7235,Z1509,Z1509⟩,⟨Z2647,Z7852,Z2647,Z2647⟩,Z3530⟩,⟨⟨Z728,Z6826,Z728,Z728⟩,⟨Z1645,Z7360,Z1645,Z1645⟩,Z2863,Z3824⟩,⟨⟨(R u82 Z926 82),(R (R Z6967 u21 21) u85 85),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R u37 Z1969 37),(R (R Z7593 u21 21) u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2998,(R (R Z4826 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 (R u82 Z1029 82) 84),Z7001,(R u84 (R u82 Z1029 82) 84),(R u84 (R u82 Z1029 82) 84)⟩,⟨(R u121 Z2100 121),(R (R Z7624 u21 21) u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3173⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z5190,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u91 Z1380 91),Z7141,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u46 Z2450 46),Z7761,(R u46 Z2450 46),(R u46 Z2450 46)⟩,Z3303⟩,⟨⟨Z645,Z6729,Z645,Z645⟩,⟨Z1542,(R (R Z7274 u44 44) u108 108),Z1542,Z1542⟩,(R u37 Z2712 37),Z3633⟩,⟨⟨Z766,Z6883,Z766,Z766⟩,⟨(R u102 Z1749 102),(R (R Z7418 u21 21) u85 85),(R u102 Z1749 102),(R u102 Z1749 102)⟩,Z2890,Z3891⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4886 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1134 82),Z7029,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R (R Z2194 u44 44) u59 59),Z7655,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,Z3219⟩,⟨⟨Z488,Z5587,Z488,Z488⟩,⟨(R u91 Z1424 91),(R (R Z7175 u21 21) u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2541,Z7790,Z2541,Z2541⟩,Z3359⟩,⟨⟨(R u46 Z680 46),Z6760,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u27 Z1565 27),Z7306,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u102 Z2791 102),Z3696⟩,⟨⟨(R Z801 u8 8),Z6912,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1848,Z7463,Z1848,Z1848⟩,Z2911,(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5003,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1184,Z7057,Z1184,Z1184⟩,⟨(R u46 Z2336 46),Z7688,(R u46 Z2336 46),(R u46 Z2336 46)⟩,(R Z3263 u123 123)⟩,⟨⟨(R u91 Z541 91),Z5735,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1496 u89 89),(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2600,(R (R Z7825 u44 44) u108 108),Z2600,Z2600⟩,Z3433⟩,⟨⟨Z705,(R (R Z6806 u21 21) u85 85),Z705,Z705⟩,⟨Z1620,Z7339,Z1620,Z1620⟩,Z2831,Z3786⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z6935,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7574 u21 21) u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u57 Z2953 57),(R (R (R Z4803 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5136,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u84 Z1232 84),(R (R Z7104 u21 21) u85 85),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2414,Z7733,Z2414,Z2414⟩,Z3279⟩,⟨⟨Z592,Z5849,Z592,Z592⟩,⟨Z1514,(R (R Z7241 u44 44) u108 108),Z1514,Z1514⟩,Z2658,Z3550⟩,⟨⟨Z739,(R (R Z6841 u44 44) u108 108),Z739,Z739⟩,⟨Z1649,(R (R Z7378 u44 44) u108 108),Z1649,Z1649⟩,Z2868,Z3835⟩,⟨⟨(R u91 (R u84 Z967 84) 91),Z6972,(R u91 (R u84 Z967 84) 91),(R u91 (R u84 Z967 84) 91)⟩,⟨(R u37 Z1973 37),(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R (R Z3076 u44 44) u59 59),(R (R Z4834 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R Z4864 u8 8) u36 36) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u84 Z1033 84),(R (R Z7009 u44 44) u108 108),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u46 Z2122 46),(R (R Z7629 u21 21) u85 85),(R u46 Z2122 46),(R u46 Z2122 46)⟩,Z3186⟩,⟨⟨(R u65 Z437 65),Z5441,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1390 91),(R (R Z7154 u44 44) u108 108),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2470,Z7765,Z2470,Z2470⟩,Z3312⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z6736,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1546,Z7284,Z1546,Z1546⟩,Z2754,Z3641⟩,⟨⟨Z772,(R (R Z6888 u21 21) u85 85),Z772,Z772⟩,⟨Z1765,Z7426,Z1765,Z1765⟩,Z2894,(R (R Z4733 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4894 u8 8) u72 72),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1139 82),Z7036,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z2214,Z7664,Z2214,Z2214⟩,(R Z3237 u59 59)⟩,⟨⟨Z497,Z5601,Z497,Z497⟩,⟨(R u91 (R u84 Z1428 84) 91),Z7185,(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨(R Z2563 u18 18),(R (R Z7800 u44 44) u108 108),(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3376⟩,⟨⟨Z685,Z6764,Z685,Z685⟩,⟨(R u91 Z1580 91),(R (R Z7323 u21 21) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u102 Z2796 102),Z3721⟩,⟨⟨Z807,Z6916,Z807,Z807⟩,⟨Z1860,(R (R Z7471 u44 44) u108 108),Z1860,Z1860⟩,(R u121 Z2932 121),(R (R Z4763 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5090,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1196 u85 85),Z7065,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u46 Z2348 46),(R (R Z7698 u44 44) u108 108),(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3267⟩,⟨⟨(R u91 Z550 91),Z5748,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1501,(R (R Z7225 u21 21) u85 85),Z1501,Z1501⟩,⟨Z2626,(R (R Z7829 u44 44) u108 108),Z2626,Z2626⟩,Z3443⟩,⟨⟨Z714,(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),Z714,Z714⟩,⟨Z1627,Z7344,Z1627,Z1627⟩,Z2850,Z3809⟩,⟨⟨(R u82 Z914 82),Z6943,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u102 (R u101 Z1937 101) 102),(R (R Z7579 u21 21) u85 85),(R u102 (R u101 Z1937 101) 102),(R u102 (R u101 Z1937 101) 102)⟩,(R u121 Z2974 121),(R (R Z4810 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z5151 u36 36),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R (R Z1329 u18 18) u25 25),(R (R Z7111 u44 44) u108 108),(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,⟨(R (R Z2430 u103 103) u109 109),Z7740,(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,Z3283⟩,⟨⟨Z603,Z5869,Z603,Z603⟩,⟨Z1518,Z7246,Z1518,Z1518⟩,(R u84 Z2677 84),Z3570⟩,⟨⟨Z752,(R (R Z6849 u44 44) u108 108),Z752,Z752⟩,⟨Z1654,Z7389,Z1654,Z1654⟩,Z2872,Z3858⟩,⟨⟨(R u91 Z977 91),Z6980,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R (R Z3102 u108 108) u123 123),(R (R Z4842 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4850 u8 8) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 (R u82 Z1019 82) 84),Z6988,(R u84 (R u82 Z1019 82) 84),(R u84 (R u82 Z1019 82) 84)⟩,⟨(R u102 Z2049 102),(R (R Z7611 u21 21) u85 85),(R u102 Z2049 102),(R u102 Z2049 102)⟩,(R u57 Z3123 57)⟩,⟨⟨(R Z321 u8 8),Z5174,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u82 Z1347 82),(R (R Z7121 u44 44) u108 108),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u46 Z2437 46),(R (R Z7749 u44 44) u108 108),(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3293⟩,⟨⟨(R Z615 u108 108),(R (R Z6718 u21 21) u85 85),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1529,Z7255,Z1529,Z1529⟩,(R u84 Z2688 84),Z3596⟩,⟨⟨Z758,(R (R Z6865 u44 44) u108 108),Z758,Z758⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7397,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2877,Z3868⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4872 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1109,Z7015,Z1109,Z1109⟩,⟨(R (R Z2164 u108 108) u110 110),(R (R Z7645 u44 44) u108 108),(R (R Z2164 u108 108) u110 110),(R (R Z2164 u108 108) u110 110)⟩,Z3202⟩,⟨⟨(R Z455 u89 89),Z5462,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u27 Z1398 27),Z7165,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2484 u108 108) u110 110),Z7775,(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,Z3326⟩,⟨⟨Z673,Z6748,Z673,Z673⟩,⟨Z1551,Z7290,Z1551,Z1551⟩,Z2762,Z3663⟩,⟨⟨Z777,Z6901,Z777,Z777⟩,⟨Z1801,Z7440,Z1801,Z1801⟩,Z2900,(R (R Z4744 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4902 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1157,Z7043,Z1157,Z1157⟩,⟨(R u46 (R u37 Z2281 37) 46),(R (R Z7672 u44 44) u108 108),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,Z3251⟩,⟨⟨Z508,Z5656,Z508,Z508⟩,⟨(R (R Z1469 u21 21) u25 25),Z7198,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R u82 Z2583 82),Z7811,(R u82 Z2583 82),(R u82 Z2583 82)⟩,Z3385⟩,⟨⟨(R u46 Z690 46),Z6775,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u91 Z1591 91),(R (R Z7329 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2807,Z3749⟩,⟨⟨(R Z824 u72 72),Z6923,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1868 u108 108),Z7487,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R (R Z4774 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u20 20) u36 36),Z5112,(R (R (R Z166 u8 8) u20 20) u36 36),(R (R (R Z166 u8 8) u20 20) u36 36)⟩,⟨Z1205,(R (R Z7095 u21 21) u85 85),Z1205,Z1205⟩,⟨Z2382,(R (R Z7715 u44 44) u108 108),Z2382,Z2382⟩,Z3272⟩,⟨⟨Z560,(R Z5775 u36 36),Z560,Z560⟩,⟨Z1506,(R (R Z7231 u44 44) u108 108),Z1506,Z1506⟩,⟨(R Z2642 u123 123),Z7846,(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3470⟩,⟨⟨Z724,(R (R Z6817 u21 21) u85 85),Z724,Z724⟩,⟨Z1642,Z7357,Z1642,Z1642⟩,Z2859,Z3817⟩,⟨⟨(R u84 (R u82 Z923 82) 84),(R (R Z6961 u21 21) u85 85),(R u84 (R u82 Z923 82) 84),(R u84 (R u82 Z923 82) 84)⟩,⟨(R u37 Z1960 37),(R (R Z7589 u21 21) u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2979 121),(R (R Z4819 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4856 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 (R u82 Z1026 82) 84),Z6998,(R u84 (R u82 Z1026 82) 84),(R u84 (R u82 Z1026 82) 84)⟩,⟨Z2064,(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),Z2064,Z2064⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z5179,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R Z1356 u89 89),Z7136,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2444,(R (R Z7753 u44 44) u108 108),Z2444,Z2444⟩,Z3299⟩,⟨⟨Z640,Z6723,Z640,Z640⟩,⟨Z1536,Z7263,Z1536,Z1536⟩,(R u37 Z2703 37),Z3619⟩,⟨⟨Z763,Z6877,Z763,Z763⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7414 u21 21) u85 85),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2886,Z3882⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4883 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1117 u18 18) u21 21),(R (R Z7020 u44 44) u108 108),(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R (R Z2169 u108 108) u110 110),Z7650,(R (R Z2169 u108 108) u110 110),(R (R Z2169 u108 108) u110 110)⟩,(R Z3209 u110 110)⟩,⟨⟨Z481,Z5490,Z481,Z481⟩,⟨(R u91 Z1421 91),Z7171,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2516 121),(R (R Z7780 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3351⟩,⟨⟨Z677,Z6754,Z677,Z677⟩,⟨(R u27 Z1558 27),Z7296,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2777 u38 38),Z3691⟩,⟨⟨Z790,Z6908,Z790,Z790⟩,⟨(R (R Z1814 u97 97) u103 103),Z7450,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2908,(R (R Z4756 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4928,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1181,Z7052,Z1181,Z1181⟩,⟨(R u46 Z2330 46),Z7682,(R u46 Z2330 46),(R u46 Z2330 46)⟩,(R Z3259 u123 123)⟩,⟨⟨(R u27 Z518 27),Z5703,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1489,(R (R Z7217 u21 21) u85 85),Z1489,Z1489⟩,⟨Z2588,Z7816,Z2588,Z2588⟩,Z3417⟩,⟨⟨Z700,(R (R Z6780 u21 21) u85 85),Z700,Z700⟩,⟨(R u91 Z1598 91),Z7334,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2821,Z3763⟩,⟨⟨(R Z828 u72 72),Z6931,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 Z1880 37),(R (R Z7570 u21 21) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 Z2949 57),(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5117 u36 36),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1225 u8 8),(R (R Z7099 u21 21) u85 85),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2401,Z7729,Z2401,Z2401⟩,Z3276⟩,⟨⟨(R Z588 u44 44),Z5839,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1511,Z7236,Z1511,Z1511⟩,Z2648,Z3531⟩,⟨⟨Z729,Z6830,Z729,Z729⟩,⟨Z1646,Z7361,Z1646,Z1646⟩,Z2865,Z3828⟩,⟨⟨(R u82 Z929 82),(R (R Z6968 u21 21) u85 85),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u37 Z1970 37),(R (R Z7594 u21 21) u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z3052,(R (R Z4827 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 (R u82 Z1030 82) 84),(R (R Z7002 u44 44) u108 108),(R u84 (R u82 Z1030 82) 84),(R u84 (R u82 Z1030 82) 84)⟩,⟨(R u121 Z2106 121),(R (R Z7625 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u46 Z3174 46)⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z5431,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u91 Z1381 91),(R (R Z7145 u44 44) u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u46 Z2451 46),Z7762,(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3304⟩,⟨⟨Z647,Z6730,Z647,Z647⟩,⟨Z1543,(R (R Z7275 u44 44) u108 108),Z1543,Z1543⟩,(R u37 Z2714 37),Z3635⟩,⟨⟨Z768,Z6884,Z768,Z768⟩,⟨(R u102 Z1751 102),(R (R Z7419 u21 21) u85 85),(R u102 Z1751 102),(R u102 Z1751 102)⟩,Z2891,(R (R Z4021 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4887 u8 8) u72 72),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1135,Z7030,Z1135,Z1135⟩,⟨(R (R Z2195 u44 44) u59 59),Z7657,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,Z3231⟩,⟨⟨Z489,Z5591,Z489,Z489⟩,⟨(R u91 (R u84 Z1425 84) 91),Z7177,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨Z2544,Z7793,Z2544,Z2544⟩,Z3372⟩,⟨⟨(R u46 Z681 46),Z6761,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u27 Z1566 27),(R (R Z7320 u21 21) u85 85),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u102 Z2793 102),Z3716⟩,⟨⟨(R Z803 u8 8),Z6913,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1850,Z7467,Z1850,Z1850⟩,(R u57 Z2926 57),(R (R Z4760 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5022,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1193,(R (R Z7061 u44 44) u108 108),Z1193,Z1193⟩,⟨(R u46 Z2341 46),(R (R Z7690 u44 44) u108 108),(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3264⟩,⟨⟨(R u91 Z544 91),Z5736,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z7222 u21 21) u85 85),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R Z2616 u59 59),(R (R Z7826 u44 44) u108 108),(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3437⟩,⟨⟨Z708,(R (R Z6807 u21 21) u85 85),Z708,Z708⟩,⟨Z1621,Z7340,Z1621,Z1621⟩,Z2837,Z3787⟩,⟨⟨(R u84 (R u82 Z910 82) 84),Z6938,(R u84 (R u82 Z910 82) 84),(R u84 (R u82 Z910 82) 84)⟩,⟨(R u102 (R u101 Z1932 101) 102),(R (R Z7575 u21 21) u85 85),(R u102 (R u101 Z1932 101) 102),(R u102 (R u101 Z1932 101) 102)⟩,(R u57 Z2954 57),(R (R Z4805 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z5138 u36 36),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u84 Z1238 84),(R (R Z7105 u21 21) u85 85),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2415,(R (R Z7734 u44 44) u108 108),Z2415,Z2415⟩,Z3280⟩,⟨⟨Z593,Z5850,Z593,Z593⟩,⟨Z1515,Z7243,Z1515,Z1515⟩,(R (R Z2670 u20 20) u36 36),Z3551⟩,⟨⟨Z745,Z6844,Z745,Z745⟩,⟨Z1651,(R (R Z7380 u44 44) u108 108),Z1651,Z1651⟩,Z2869,Z3837⟩,⟨⟨(R u91 (R u84 Z970 84) 91),Z6973,(R u91 (R u84 Z970 84) 91),(R u91 (R u84 Z970 84) 91)⟩,⟨(R u37 Z1974 37),(R (R Z7601 u21 21) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R (R Z3099 u108 108) u123 123),(R (R Z4836 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z4865 u8 8) u36 36) u72 72),Z35,Z35⟩,⟨(R u84 Z1034 84),Z7011,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u46 Z2134 46),(R (R Z7631 u21 21) u85 85),(R u46 Z2134 46),(R u46 Z2134 46)⟩,Z3193⟩,⟨⟨(R u65 Z441 65),Z5443,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7155 u44 44) u108 108),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2471,Z7766,Z2471,Z2471⟩,Z3314⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z6737,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1547,Z7285,Z1547,Z1547⟩,Z2755,Z3642⟩,⟨⟨Z773,Z6890,Z773,Z773⟩,⟨(R Z1786 u36 36),(R (R Z7427 u44 44) u108 108),(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2895,(R (R Z4736 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,(R (R Z4898 u8 8) u72 72),Z88,Z88⟩,⟨(R u82 Z1140 82),Z7037,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7668 u44 44) u108 108),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,Z3239⟩,⟨⟨Z498,Z5604,Z498,Z498⟩,⟨(R u91 (R u84 Z1429 84) 91),Z7187,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R u82 Z2571 82),(R (R Z7802 u44 44) u108 108),(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3378⟩,⟨⟨(R u46 Z686 46),(R (R Z6766 u21 21) u85 85),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u91 Z1584 91),(R (R Z7324 u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u102 Z2798 102),Z3722⟩,⟨⟨Z813,Z6917,Z813,Z813⟩,⟨Z1863,(R (R Z7473 u44 44) u108 108),Z1863,Z1863⟩,(R u121 Z2933 121),(R (R Z4764 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5091,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1197 u85 85),(R (R Z7069 u21 21) u85 85),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u46 (R Z2350 u38 38) 46),Z7701,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,Z3268⟩,⟨⟨(R u91 Z554 91),Z5749,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1502,(R (R Z7226 u21 21) u85 85),Z1502,Z1502⟩,⟨Z2630,(R (R Z7830 u44 44) u108 108),Z2630,Z2630⟩,Z3446⟩,⟨⟨(R Z719 u110 110),(R (R Z6813 u21 21) u85 85),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1628,Z7348,Z1628,Z1628⟩,(R (R Z2853 u103 103) u117 117),Z3810⟩,⟨⟨(R u82 Z918 82),Z6944,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u102 (R u101 Z1938 101) 102),(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),(R u102 (R u101 Z1938 101) 102),(R u102 (R u101 Z1938 101) 102)⟩,(R u121 Z2975 121),(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R Z5153 u36 36),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1330 u25 25),Z7114,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R (R Z2432 u103 103) u109 109),Z7743,(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,Z3284⟩,⟨⟨Z605,Z5870,Z605,Z605⟩,⟨Z1519,Z7248,Z1519,Z1519⟩,(R u84 Z2680 84),Z3574⟩,⟨⟨Z753,Z6851,Z753,Z753⟩,⟨Z1655,Z7391,Z1655,Z1655⟩,Z2873,Z3859⟩,⟨⟨(R u91 Z979 91),Z6982,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z7607 u21 21) u85 85),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R (R Z3103 u108 108) u123 123),(R (R Z4845 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24660 ok24660)
