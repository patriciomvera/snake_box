import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s21933 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116987274916986924) (lf 57349) (lf 57349)) (node (lf 15503581351) (lf 130851279847436) (lf 15503581351) (lf 15503581351)) (lf 5436465167) (lf 974951)) (node (node (lf 1269899) (lf 9150620980841263448104) (lf 1269899) (lf 1269899)) (node (lf 7449468943) (lf 8117306064141126238228) (lf 7449468943) (lf 7449468943)) (lf 68725987057749) (lf 140203773386943)) (node (node (lf 14429642887) (lf 936847139790258212) (lf 14429642887) (lf 14429642887)) (node (lf 16711688377) (lf 8707854084876131860516) (lf 16711688377) (lf 16711688377)) (lf 1053968771944571042) (lf 3195163)) (node (node (lf 34636696870927) (lf 84671522357256) (lf 34636696870927) (lf 34636696870927)) (node (lf 581699) (lf 9445804950002544263272) (lf 581699) (lf 581699)) (lf 139104127590573) (lf 3408231))) (node (node (node (lf 1204363) (lf 1008923973604081750) (lf 1204363) (lf 1204363)) (node (lf 128104447385737) (lf 6936669404126758780942) (lf 128104447385737) (lf 128104447385737)) (lf 16040714383) (lf 8523849851)) (node (node (lf 11745222791) (lf 9372063005305799114848) (lf 11745222791) (lf 11745222791)) (node (lf 434227) (lf 129752305074196) (lf 434227) (lf 434227)) (lf 8265136760400524181660) (lf 70926889394241)) (node (node (lf 50029859676187) (lf 16577593424) (lf 50029859676187) (lf 50029859676187)) (node (lf 33539064504349) (lf 8117504250012521594950) (lf 33539064504349) (lf 33539064504349)) (lf 15906676901) (lf 3178801)) (node (node (lf 1302685) (lf 8560136001704948105224) (lf 1302685) (lf 1302685)) (lf 1035945575865450695) (lf 1076488969238724782) (lf 3359103))) (node (node (node (lf 1155205) (lf 6641602571436743295004) (lf 1155205) (lf 1155205)) (node (lf 368677) (lf 8117459183229922230286) (lf 368677) (lf 368677)) (lf 121510330785941) (lf 70926889361469)) (node (node (lf 10403094675) (lf 1112516660436992008) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 7674737332057157451802) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 122610245099679) (lf 3162371)) (node (node (lf 33537051025429) (lf 15570722920) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115557138605) (lf 120960238452816) (lf 106115557138605) (lf 106115557138605)) (lf 9076843046387410583718) (lf 3522881)) (node (node (lf 319523) (lf 140746616209416) (lf 319523) (lf 319523)) (lf 15638077641) (lf 1056849) (lf 783712106397941788))) (node (node (node (lf 13355835527) (lf 8264916051025648255006) (lf 13355835527) (lf 13355835527)) (node (lf 33538124849165) (lf 8560280120191559106574) (lf 33538124849165) (lf 33538124849165)) (lf 6376104027) (lf 139104664527037)) (node (node (lf 117110136348821) (lf 1071955127001006092) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564839) (lf 9445777885523826507802) (lf 1564839) (lf 1564839)) (lf 141302345490653) (lf 3293453)) (node (node (lf 121506572230797) (lf 8117206978352254140424) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575611) (lf 127558247841886) (lf 12953575611) (lf 12953575611)) (lf 1117020816129425576) (lf 3195229)) (node (node (lf 125906229469349) (lf 81373255860236) (lf 125906229469349) (lf 125906229469349)) (lf 1925339) (lf 8121131093) (lf 1008893187278503966)))) (node (node (node (node (lf 155655) (lf 864786795295408174) (lf 155655) (lf 155655)) (node (lf 3825541157) (lf 9445777877827245113356) (lf 3825541157) (lf 3825541157)) (lf 7449862223) (lf 2023655)) (node (node (lf 147337511141389) (lf 8265105209906579554348) (lf 147337511141389) (lf 147337511141389)) (node (lf 130854635823270) (lf 7305757411287486660628) (lf 130854635823270) (lf 130854635823270)) (lf 12839366271999406669852) (lf 2105473)) (node (node (lf 1261038683667218452) (lf 1044933530847346724) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4228341787) (lf 108864268189756) (lf 4228341787) (lf 4228341787)) (lf 15638241507) (lf 3326235)) (node (node (lf 10671579287) (lf 9445426594857286320136) (lf 10671579287) (lf 10671579287)) (lf 116561924391044) (lf 1135037413930401964) (lf 3285391))) (node (node (node (lf 1089541) (lf 1135043454868357240) (lf 1089541) (lf 1089541)) (node (lf 1044928033423917192) (lf 8559982882616152113166) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 15101206729) (lf 17114833147)) (node (node (lf 1171597) (lf 806225706286743560) (lf 1171597) (lf 1171597)) (node (lf 1482931) (lf 8707854076080038838292) (lf 1482931) (lf 1482931)) (lf 9298167940976408625308) (lf 8657838145)) (node (node (lf 10404224882845128286226) (lf 1062963873282097232) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723839311925) (lf 8781587036667273412678) (lf 68723839311925) (lf 68723839311925)) (lf 61029942616135) (lf 3473719)) (node (node (lf 1843359) (lf 114358336749576) (lf 1843359) (lf 1843359)) (lf 1035945575865442438) (lf 7449976913) (lf 105562444947520))) (node (node (node (lf 1105927) (lf 9150422815860589019164) (lf 1105927) (lf 1105927)) (node (lf 4094009381) (lf 114358739402766) (lf 4094009381) (lf 4094009381)) (lf 134705007206549) (lf 141304224768237)) (node (node (lf 1220629) (lf 1112519958971924488) (lf 1220629) (lf 1220629)) (node (lf 516153) (lf 8117504225823265783834) (lf 516153) (lf 516153)) (lf 9371954918371161194654) (lf 3318163)) (node (node (lf 51131384569883) (lf 15972884590) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100905971885) (lf 130855843250256) (lf 139100905971885) (lf 139100905971885)) (lf 7047274537) (lf 3227975)) (node (node (lf 15235080355) (lf 9445723832432693313544) (lf 15235080355) (lf 15235080355)) (lf 745551) (lf 2007267) (lf 954848892238331932))) (node (node (node (lf 1122313) (lf 6862963506918730334248) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 8707908115977032499214) (lf 130303739076749) (lf 130303739076749)) (lf 8255135771) (lf 9445872513900345131196)) (node (node (lf 7822230220957683957892) (lf 12013649934) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2023591) (lf 8117459195324550135844) (lf 2023591) (lf 2023591)) (lf 17248821471) (lf 3244303)) (node (node (lf 14832345237) (lf 9445372551661757775880) (lf 14832345237) (lf 14832345237)) (node (lf 12819325087) (lf 129757942218856) (lf 12819325087) (lf 12819325087)) (lf 893035) (lf 3211615)) (node (node (lf 8412490009117514285188) (lf 90169349013516) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1712333) (lf 16980582645) (lf 774711504212951080)))) (node (node (node (node (lf 9518817198302440767492) (lf 864793392365174842) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 57727112224777) (lf 7305577264003856629774) (lf 57727112224777) (lf 57727112224777)) (lf 14966989007) (lf 141303956283625)) (node (node (lf 1171471) (lf 9371954890327439704108) (lf 1171471) (lf 1171471)) (node (lf 4362461225) (lf 8191246162823429537812) (lf 4362461225) (lf 4362461225)) (lf 139103053766869) (lf 70927023808577)) (node (node (lf 10268893321) (lf 1044938479656304700) (lf 10268893321) (lf 10268893321)) (node (lf 138001394393243) (lf 120958896275516) (lf 138001394393243) (lf 138001394393243)) (lf 15369789605) (lf 3195173)) (node (node (lf 10671546511) (lf 90169080578056) (lf 10671546511) (lf 10671546511)) (lf 1630279) (lf 7449927727) (lf 3252619))) (node (node (node (lf 1409392645) (lf 8264852999531353325596) (lf 1409392645) (lf 1409392645)) (node (lf 3959808035) (lf 90169483231246) (lf 3959808035) (lf 3959808035)) (lf 14295916691) (lf 17114816747)) (node (node (lf 1712269) (lf 1112479277041090568) (lf 1712269) (lf 1712269)) (node (lf 1482805) (lf 9445777882225291624468) (lf 1482805) (lf 1482805)) (lf 69825498701855) (lf 141304224751841)) (node (node (lf 10404369013426501148690) (lf 1153035862407045200) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 95509714830349899919622172) (lf 127556637229126) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 128108608643271) (lf 3440955)) (node (node (lf 1581209) (lf 8707800026287440527368) (lf 1581209) (lf 1581209)) (lf 57729259986953) (lf 909393) (lf 774702708119928856))) (node (node (node (lf 4764803079) (lf 9371909845535072895004) (lf 4764803079) (lf 4764803079)) (node (lf 7315365933) (lf 8781587005880947834894) (lf 7315365933) (lf 7315365933)) (lf 12618104422856248672278) (lf 139105067180221)) (node (node (lf 83418980840614172431630340) (lf 846775145632071692) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515699) (lf 122056126218266) (lf 1515699) (lf 1515699)) (lf 1843297) (lf 3178761)) (node (node (lf 51131384569869) (lf 1044957167327445086) (lf 51131384569869) (lf 51131384569869)) (node (lf 9298023808194401697948) (lf 8560289163674697580624) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 8121032777) (lf 3342667)) (node (node (lf 88255274414894044227608610) (lf 8781695088973470040072) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 1486246157188972610) (lf 2056419) (lf 1116978478823964700))) (node (node (node (lf 9740205152083657170950) (lf 8264952085320225423400) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 129753983254668) (lf 7674539170375017906196) (lf 129753983254668) (lf 129753983254668)) (lf 14832853147) (lf 115457138711704186634747966)) (node (node (lf 1677910023) (lf 1112518860265586708) (lf 1677910023) (lf 1677910023)) (node (lf 4362543129) (lf 8117504231320823922724) (lf 4362543129) (lf 4362543129)) (lf 17248821457) (lf 3195157)) (node (node (lf 103914386137229) (lf 81372987424776) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325151) (lf 140753327095916) (lf 17114325151) (lf 17114325151)) (lf 15906726115) (lf 3375457)) (node (node (lf 1368103) (lf 114358605185036) (lf 1368103) (lf 1368103)) (lf 1941709) (lf 16980549861) (lf 864783496760524840)))) (node (node (node (node (lf 1335429) (lf 1008911878976176192) (lf 1335429) (lf 1335429)) (node (lf 128104447402149) (lf 8559955861018387841038) (lf 128104447402149) (lf 128104447402149)) (lf 16040714439) (lf 9445854497302812360888)) (node (node (lf 1216014782356905990) (lf 9298276011418640646208) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 368681) (lf 8560226080294565445652) (lf 368681) (lf 368681)) (lf 139103322218709) (lf 70926889590881)) (node (node (lf 828746454143238280) (lf 16577511494) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1126004372998078618) (lf 130854501072956) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16443580645) (lf 3195179)) (node (node (lf 14966841503) (lf 8781388844198808289288) (lf 14966841503) (lf 14966841503)) (lf 98531217821735768159698950) (lf 140203773452463) (lf 3187075))) (node (node (node (lf 11074084997) (lf 7379454319987958022172) (lf 11074084997) (lf 11074084997)) (node (lf 1342130966160048162) (lf 8117414147233648443406) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 981902380739747986) (lf 16846119099)) (node (node (lf 1543675923) (lf 12013600776) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 7674584209669826576410) (lf 103916265447573) (lf 103916265447573)) (lf 105785658228184424664121374) (lf 9482770506747171569856)) (node (node (lf 8043618171440365453450) (lf 16577691740) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399665325) (lf 8560280150977884684358) (lf 103916399665325) (lf 103916399665325)) (lf 131407143526599) (lf 3350935)) (node (node (lf 1335331) (lf 122054918258696) (lf 1335331) (lf 1335331)) (lf 13490512009) (lf 893009) (lf 1008889888743620632))) (node (node (node (lf 9597689991) (lf 9150611967044938924060) (lf 9597689991) (lf 9597689991)) (node (lf 7315234853) (lf 127552879132686) (lf 7315234853) (lf 7315234853)) (lf 1108007568553951382) (lf 141304224653533)) (node (node (lf 117110136283283) (lf 12013633548) (lf 117110136283283) (lf 117110136283283)) (node (lf 2023609) (lf 140747824168986) (lf 2023609) (lf 2023609)) (lf 70925010313297) (lf 3178765)) (node (node (lf 14832345243) (lf 8707493781512778776584) (lf 14832345243) (lf 14832345243)) (node (lf 4362592315) (lf 127558113624156) (lf 4362592315) (lf 4362592315)) (lf 128108608659625) (lf 3260753)) (node (node (lf 95119098552483) (lf 7674485122781442850828) (lf 95119098552483) (lf 95119098552483)) (lf 1679499) (lf 1728691) (lf 774706006654812190))) (node (node (node (lf 13490266249) (lf 8265042157312772997160) (lf 13490266249) (lf 13490266249)) (node (lf 909359) (lf 8781343814799604269076) (lf 909359) (lf 909359)) (lf 14698569883) (lf 141304358887647)) (node (node (lf 10671562903) (lf 10335739930) (lf 10671562903) (lf 10671562903)) (node (lf 12953526453) (lf 127554355527716) (lf 12953526453) (lf 12953526453)) (lf 15369789603) (lf 3424537)) (node (node (lf 8117414155484147122316) (lf 8781316786604770230280) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17248559295) (lf 8707908159957497610334) (lf 17248559295) (lf 17248559295)) (lf 1941613) (lf 3539297)) (node (node (lf 11745435815) (lf 120955675049996) (lf 11745435815) (lf 11745435815)) (lf 15906480269) (lf 16443547829) (lf 900814492802809900))))) (node (node (node (node (node (lf 155653) (lf 1135001673426501676) (lf 155653) (lf 155653)) (node (lf 15503515783) (lf 140746884644876) (lf 15503515783) (lf 15503515783)) (lf 6375989319) (lf 974935)) (node (node (lf 1155085) (lf 6862972516317008347180) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 8191093040436098662420) (lf 131403384938639) (lf 131403384938639)) (lf 53332555767837) (lf 9445881521099734106302)) (node (node (lf 1253401) (lf 11006271524) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 8707863092075386617892) (lf 16711622825) (lf 16711622825)) (lf 1876069) (lf 3244315)) (node (node (lf 52228882915343) (lf 8191047997842755108872) (lf 52228882915343) (lf 52228882915343)) (lf 15369674953) (lf 1135037413930598604) (lf 3457383))) (node (node (node (lf 1335435) (lf 1117015862219309152) (lf 1335435) (lf 1335435)) (node (lf 128105521160329) (lf 7674539167076483022862) (lf 128105521160329) (lf 128105521160329)) (lf 1712209) (lf 8389615675)) (node (node (lf 13892706439) (lf 9150621013826612281444) (lf 13892706439) (lf 13892706439)) (node (lf 483379) (lf 130851816718356) (lf 483379) (lf 483379)) (lf 9298167940976811344028) (lf 8658034785)) (node (node (lf 32437539397651) (lf 999913478498795600) (lf 32437539397651) (lf 32437539397651)) (node (lf 68723570860077) (lf 8191291226307494019142) (lf 68723570860077) (lf 68723570860077)) (lf 16443547813) (lf 3309873)) (node (node (lf 1302681) (lf 7674737322161552801800) (lf 1302681) (lf 1302681)) (lf 963883583378350214) (lf 1144045712696787118) (lf 3383707))) (node (node (node (lf 11074183301) (lf 7084324429206577840156) (lf 11074183301) (lf 11074183301)) (node (lf 499757) (lf 8191246159524894654478) (lf 499757) (lf 499757)) (lf 14295916693) (lf 68727329366077)) (node (node (lf 14161191059) (lf 1062947927477813256) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 108861986488346) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 140202699579551) (lf 3187075)) (node (node (lf 51129237069845) (lf 15839158380) (lf 51129237069845) (lf 51129237069845)) (node (lf 106115557138589) (lf 122059750096976) (lf 106115557138589) (lf 106115557138589)) (lf 1908841) (lf 3547567)) (node (node (lf 811043) (lf 8560280116893024223240) (lf 811043) (lf 811043)) (lf 14027399305) (lf 811091) (lf 837755301926486044))) (node (node (node (lf 13355901063) (lf 9371720695450234617886) (lf 13355901063) (lf 13355901063)) (node (lf 59926403915789) (lf 8707854072781503954958) (lf 59926403915789) (lf 59926403915789)) (lf 6241869851) (lf 139104664395965)) (node (node (lf 6641530511650192507012) (lf 1153019920293822476) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564823) (lf 7305757420083579682852) (lf 1564823) (lf 1564823)) (lf 15101321437) (lf 3326221)) (node (node (lf 121508719730843) (lf 8559928836122088685576) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953575599) (lf 129757271130206) (lf 12953575599) (lf 12953575599)) (lf 1117020815994978472) (lf 3277149)) (node (node (lf 99517413499013) (lf 7674539165976971395084) (lf 99517413499013) (lf 99517413499013)) (lf 1794187) (lf 8389566565) (lf 1116979578335592478)))) (node (node (node (node (lf 286727) (lf 963865987097739310) (lf 286727) (lf 286727)) (node (lf 2751766537) (lf 9445795892225754628108) (lf 2751766537) (lf 2751766537)) (lf 6375989263) (lf 2023639)) (node (node (lf 1206988891270258692) (lf 9371909854331165917228) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 130853629116558) (lf 103364025614356) (lf 130853629116558) (lf 130853629116558)) (lf 12839492374438441861148) (lf 8658083965)) (node (node (lf 1261038683667218440) (lf 12617932860) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 8254873627) (lf 8117459208518689669180) (lf 8254873627) (lf 8254873627)) (lf 128108474425509) (lf 3440927)) (node (node (lf 10671579279) (lf 6936714436824497684488) (lf 10671579279) (lf 10671579279)) (lf 125358017413252) (lf 9298226494919463764140) (lf 3482023))) (node (node (node (lf 872488965) (lf 1144050654123114616) (lf 872488965) (lf 872488965)) (node (lf 1044936279962468488) (lf 6936714440123032567822) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 1008921229322191048) (lf 16980599019)) (node (node (lf 1171593) (lf 1112470480947937288) (lf 1171593) (lf 1171593)) (node (lf 1532083) (lf 8781641052375011262484) (lf 1532083) (lf 1532083)) (lf 1826911) (lf 141304359002361)) (node (node (lf 10404368998033204142098) (lf 1071971072536854608) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723839311901) (lf 9445669823322025230406) (lf 68723839311901) (lf 68723839311901)) (lf 108203214782563847118798886) (lf 3506487)) (node (node (lf 1286297) (lf 8117504215927661133832) (lf 1286297) (lf 1286297)) (lf 1646665) (lf 909421) (lf 702645114081869848))) (node (node (node (lf 1006706695) (lf 9297996768450533867548) (lf 1006706695) (lf 1006706695)) (node (lf 3020201997) (lf 8117504219226196017166) (lf 3020201997) (lf 3020201997)) (lf 16443416725) (lf 141304224768221)) (node (node (lf 29138736029715) (lf 1153019920025387016) (lf 29138736029715) (lf 29138736029715)) (node (lf 466967) (lf 8707800036183045177370) (lf 466967) (lf 466967)) (lf 9371954918371161129118) (lf 3514795)) (node (node (lf 33537050976269) (lf 16577839214) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100905971869) (lf 140751448047696) (lf 139100905971869) (lf 139100905971869)) (lf 8121032805) (lf 3342663)) (node (node (lf 1017911383462019235) (lf 8560289124092278980616) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 876623) (lf 2007219) (lf 1008892087766876188))) (node (node (node (lf 9740061028098481635332) (lf 6641611585233067819048) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304812884109) (lf 9445777878926756741134) (lf 130304812884109) (lf 130304812884109)) (lf 14967087323) (lf 9445872513900345000124)) (node (node (lf 7822230220957885309060) (lf 9530433550) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361316282518) (lf 8191246171619522560036) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 141302345474257) (lf 3260687)) (node (node (lf 12684861581) (lf 5682263782215928414216) (lf 12684861581) (lf 12684861581)) (node (lf 17114325179) (lf 130857453863016) (lf 17114325179) (lf 17114325179)) (lf 909419) (lf 3277151)) (node (node (lf 8412526037914533249156) (lf 7305757406889440149516) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14832771277) (lf 16712114405) (lf 783718703467708456)))) (node (node (node (node (lf 1106053) (lf 1008908580441292858) (lf 1106053) (lf 1106053)) (node (lf 3825541129) (lf 7674512145478718750734) (lf 3825541129) (lf 3825541129)) (lf 16040730831) (lf 136905641238713)) (node (node (lf 25840603750407) (lf 9150593972437638709312) (lf 25840603750407) (lf 25840603750407)) (node (lf 385065) (lf 8560181044298291658772) (lf 385065) (lf 385065)) (lf 121510733455517) (lf 8658083937)) (node (node (lf 10268876937) (lf 936857586157355078) (lf 10268876937) (lf 10268876937)) (node (lf 855787295844221082) (lf 122058407919676) (lf 855787295844221082) (lf 855787295844221082)) (lf 134706081112293) (lf 3227941)) (node (node (lf 14966579351) (lf 8117306057544056471560) (lf 14966579351) (lf 14966579351)) (lf 98531217821735768226848834) (lf 131407411994799) (lf 3424633))) (node (node (node (lf 2483134469) (lf 9371657643955939688476) (lf 2483134469) (lf 2483134469)) (node (lf 7181033507) (lf 8117306060842591354894) (lf 7181033507) (lf 7181033507)) (lf 14698602707) (lf 17114816731)) (node (node (lf 1712265) (lf 846775145363636232) (lf 1712265) (lf 1712265)) (node (lf 31339638464533) (lf 8781713109969049321492) (lf 31339638464533) (lf 31339638464533)) (lf 69825364418591) (lf 141304224751809)) (node (node (lf 6862900449933387776138) (lf 14764703795) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 95509714816837451367415836) (lf 129755660517446) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 131407277777095) (lf 3178813)) (node (node (lf 1843353) (lf 8781587002582412951560) (lf 1843353) (lf 1843353)) (lf 57729796874249) (lf 7315726417) (lf 783709907374686232))) (node (node (node (lf 1543626759) (lf 9150593952646429409308) (lf 1543626759) (lf 1543626759)) (node (lf 7315234829) (lf 9445669792535699652622) (lf 7315234829) (lf 7315234829)) (lf 122609976631495) (lf 139105067049149)) (node (node (lf 83418980840616371454885892) (lf 891811141905858572) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564857) (lf 127553684439066) (lf 1564857) (lf 1564857)) (lf 53332690051153) (lf 3211529)) (node (node (lf 10537361557) (lf 7305541231908302716936) (lf 10537361557) (lf 10537361557)) (node (lf 9298023808194401632412) (lf 9445732879214366670928) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 8121032745) (lf 3178833)) (node (node (lf 88255274378863047984037892) (lf 9445777875628221857800) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1695949) (lf 2056403) (lf 1134992877333479452))) (node (node (node (lf 9740205152083657170948) (lf 7084387486198430908456) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 129754989961356) (lf 84672327663636) (lf 129754989961356) (lf 129754989961356)) (lf 14967070931) (lf 115457138711704186634616894)) (node (node (lf 5838675991) (lf 936847139119169562) (lf 5838675991) (lf 5838675991)) (node (lf 8120705081) (lf 8191291207615796346916) (lf 8120705081) (lf 8120705081)) (lf 1153045214564942032) (lf 3227925)) (node (node (lf 121506572181645) (lf 8117233999950018412552) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581121) (lf 140753461313646) (lf 1581121) (lf 1581121)) (lf 16846266603) (lf 3440993)) (node (node (lf 6912548903) (lf 8117504218126684389388) (lf 6912548903) (lf 6912548903)) (lf 1679501) (lf 16980549845) (lf 783720902490964012)))) (node (node (node (node (lf 1138823) (lf 1116998270033264704) (lf 1138823) (lf 1138823)) (node (lf 128104447402121) (lf 8707529813608332689422) (lf 128104447402121) (lf 128104447402121)) (lf 13893165199) (lf 1153058410315284664)) (node (node (lf 1216014783430647814) (lf 9372062987713613070400) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 532525) (lf 120956211920916) (lf 532525) (lf 532525)) (lf 123709890928797) (lf 70926889590849)) (node (node (lf 1269787) (lf 1044943977214443590) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 140750105870396) (lf 1548349) (lf 1548349)) (lf 15638241445) (lf 3244331)) (node (node (lf 105014032031887) (lf 9445471630853560107016) (lf 105014032031887) (lf 105014032031887)) (lf 127008023060679) (lf 140203773255855) (lf 3219847))) (node (node (node (lf 1122437) (lf 8264898035527627112476) (lf 1122437) (lf 1122437)) (node (lf 1342130966965370924) (lf 8560136005003482988558) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 1744981) (lf 2072701)) (node (node (lf 1812111379) (lf 16577003528) (lf 1812111379) (lf 1812111379)) (node (lf 101716973625493) (lf 90170288537626) (lf 101716973625493) (lf 101716973625493)) (lf 140202833862871) (lf 1157564759124213952)) (node (node (lf 8043618172539877081226) (lf 14899634270) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103916399665309) (lf 8560289158177139441734) (lf 103916399665309) (lf 103916399665309)) (lf 131407143526567) (lf 3375425)) (node (node (lf 2617548835) (lf 127552476479496) (lf 2617548835) (lf 2617548835)) (lf 128107132035271) (lf 8657903697) (lf 711654512359882780))) (node (node (node (lf 13355786375) (lf 9298275991627431346204) (lf 13355786375) (lf 13355786375)) (node (lf 4094009357) (lf 129751902421006) (lf 4094009357) (lf 4094009357)) (lf 1108003719927611542) (lf 141304224653501)) (node (node (lf 99516339658901) (lf 9396215820) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564851) (lf 8560289133987883630618) (lf 1564851) (lf 1564851)) (lf 1585337444088922204) (lf 3195149)) (node (node (lf 86322065875085) (lf 5460875831733246869512) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592287) (lf 129757136912476) (lf 4362592287) (lf 4362592287)) (lf 136904835915977) (lf 3342673)) (node (node (lf 99517413499043) (lf 78074720927756) (lf 99517413499043) (lf 99517413499043)) (lf 1794255) (lf 9224480056518695862450) (lf 783713205909569566))) (node (node (node (lf 7379454317793297612932) (lf 9298059825442386935848) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7449468943) (lf 6936714443421567451156) (lf 7449468943) (lf 7449468943)) (lf 16846119067) (lf 141304358887615)) (node (node (lf 14429659287) (lf 16577151002) (lf 14429659287) (lf 14429659287)) (node (lf 12416622761) (lf 129753378816036) (lf 12416622761) (lf 12416622761)) (lf 15772475619) (lf 3490073)) (node (node (lf 1302559) (lf 9445399573259522048008) (lf 1302559) (lf 1302559)) (node (lf 17248559293) (lf 8781713150650979549278) (lf 17248559293) (lf 17248559293)) (lf 13429788191944845590572) (lf 3391845)) (node (node (lf 15503532199) (lf 122055186694156) (lf 15503532199) (lf 15503532199)) (lf 5436465223) (lf 16443416757) (lf 954857688331354156))))) (node (node (node (node (node (lf 286725) (lf 1144008872681259052) (lf 286725) (lf 286725)) (node (lf 8486285992611741450374) (lf 8707854071681992327180) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7449731143) (lf 2040055)) (node (node (lf 147336437276676) (lf 9297996777246626889772) (lf 147336437276676) (lf 147336437276676)) (node (lf 131404458745999) (lf 8707601874500905631764) (lf 131404458745999) (lf 131404458745999)) (lf 68725987057693) (lf 9445881521099733975230)) (node (node (lf 31337759285257) (lf 12013830180) (lf 31337759285257) (lf 31337759285257)) (node (lf 1531963) (lf 8781713118765142343716) (lf 1531963) (lf 1531963)) (lf 13134604257418583777378) (lf 3277083)) (node (node (lf 52231030431771) (lf 8559982879317617229832) (lf 52231030431771) (lf 52231030431771)) (lf 15369576581) (lf 1135037413930598572) (lf 3539303))) (node (node (node (lf 1335443) (lf 1135030260728823904) (lf 1335443) (lf 1335443)) (node (lf 828755251310133384) (lf 84671925010446) (lf 828755251310133384) (lf 828755251310133384)) (lf 6510223433) (lf 8523833403)) (node (node (lf 11745353871) (lf 9372081032898448162936) (lf 11745353871) (lf 11745353871)) (node (lf 417827) (lf 140747421515796) (lf 417827) (lf 417827)) (lf 9298167940976811278492) (lf 8658034753)) (node (node (lf 50031738724379) (lf 1044949474772582480) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570860061) (lf 8560226107782356140102) (lf 68723570860061) (lf 68723570860061)) (lf 9003074085041039229092) (lf 3359031)) (node (node (lf 15100797081) (lf 108860778528776) (lf 15100797081) (lf 15100797081)) (lf 1035941177416278150) (lf 1144045712428351662) (lf 3441023))) (node (node (node (lf 1220741) (lf 7822194192156302082076) (lf 1220741) (lf 1220741)) (node (lf 368653) (lf 8560181040999756775438) (lf 368653) (lf 368653)) (lf 16443482325) (lf 68726792364093)) (node (node (lf 10403111059) (lf 1112518859460280328) (lf 10403111059) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 8560181047596826542106) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9371954918371161194702) (lf 3195139)) (node (node (lf 33537051025421) (lf 16577822828) (lf 33537051025421) (lf 33537051025421)) (node (lf 139101174472885) (lf 127557308317776) (lf 139101174472885) (lf 139101174472885)) (lf 7047274597) (lf 3162439)) (node (node (lf 11208532131) (lf 8707854069482969071624) (lf 11208532131) (lf 11208532131)) (lf 15638012041) (lf 111830139851395718072385586) (lf 864776899690758172))) (node (node (node (lf 13356032135) (lf 6420241649148895789096) (lf 13356032135) (lf 13356032135)) (node (lf 103915460010125) (lf 8781641049076476379150) (lf 103915460010125) (lf 103915460010125)) (lf 6376087579) (lf 139104127525053)) (node (node (lf 7822122132367603810436) (lf 936847138313863182) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2023615) (lf 103365099356196) (lf 2023615) (lf 2023615)) (lf 141302345490641) (lf 3162383)) (node (node (lf 10537312397) (lf 8707502788712033533960) (lf 10537312397) (lf 10537312397)) (node (lf 17114341567) (lf 130856782774366) (lf 17114341567) (lf 17114341567)) (lf 1925227) (lf 3342685)) (node (node (lf 125906229502117) (lf 84671790792716) (lf 125906229502117) (lf 125906229502117)) (lf 1925259) (lf 8389566549) (lf 1134993976845107230)))) (node (node (node (node (lf 286739) (lf 1008901983371526190) (lf 286739) (lf 286739)) (node (lf 7046766629) (lf 5682263785514463297550) (lf 7046766629) (lf 7046766629)) (lf 7449731087) (lf 13872528070710259515448)) (node (node (lf 11611119757) (lf 9150593961442522431532) (lf 11611119757) (lf 11611119757)) (node (lf 130854635823246) (lf 8560136008302017871892) (lf 130854635823246) (lf 130854635823246)) (lf 12839492372788973043740) (lf 70927023841345)) (node (node (lf 1261038683667202056) (lf 12617441340) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 94905178124558541550665754) (lf 8560181066288524214332) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15906676963) (lf 3490079)) (node (node (lf 12819095707) (lf 7305649318299359805448) (lf 12819095707) (lf 12819095707)) (lf 125358554284164) (lf 1135037413527748780) (lf 3424627))) (node (node (node (lf 1409359877) (lf 6346382606463792283672) (lf 1409359877) (lf 1409359877)) (node (lf 1044936279962452104) (lf 7305649321597894688782) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 14430150867) (lf 16980599003)) (node (node (lf 1712271) (lf 1112473779482869768) (lf 1712271) (lf 1712271)) (node (lf 1466531) (lf 8707863083279293595668) (lf 1466531) (lf 1466531)) (lf 69825498701911) (lf 141304359002337)) (node (node (lf 10404369013426501156891) (lf 1112519963803762768) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 95507501207548606221221916) (lf 120959567364166) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 108203214782563297027211302) (lf 3522871)) (node (node (lf 1581213) (lf 8191291192222633558024) (lf 1581213) (lf 1581213)) (lf 57729796874311) (lf 909417) (lf 711652313336627224))) (node (node (node (lf 1543577607) (lf 9150485866255372320796) (lf 1543577607) (lf 1543577607)) (node (lf 7315234853) (lf 8560226076996030562318) (lf 7315234853) (lf 7315234853)) (lf 1098999269653364884) (lf 141304224768189)) (node (node (lf 46732801155093) (lf 1153057303420731400) (lf 46732801155093) (lf 46732801155093)) (node (lf 516119) (lf 9445669799132769419290) (lf 516119) (lf 516119)) (lf 9371954918370892693662) (lf 3547567)) (node (node (lf 51129237020685) (lf 17180917879) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100905906333) (lf 8707854109065387671632) (lf 139100905906333) (lf 139100905906333)) (lf 7047258185) (lf 3162443)) (node (node (lf 1351717) (lf 8707863076682223829000) (lf 1351717) (lf 1351717)) (lf 876611) (lf 2056439) (lf 1026906486276390940))) (node (node (node (lf 9740205143286557491204) (lf 6862972514117985091624) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103365704188044) (lf 6051225691885624573972) (lf 103365704188044) (lf 103365704188044)) (lf 14832853203) (lf 9335178535360133824700)) (node (node (lf 1237015) (lf 936847138716516372) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 9445624768634053771300) (lf 3825639449) (lf 3825639449)) (lf 15101305041) (lf 3293455)) (node (node (lf 14832345229) (lf 6936642379230459625480) (lf 14832345229) (lf 14832345229)) (node (lf 12819226783) (lf 140753058660456) (lf 12819226783) (lf 12819226783)) (lf 876643) (lf 3318163)) (node (node (lf 8412526040113556504708) (lf 103363488743436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 15906513101) (lf 16712114389) (lf 783718698635870248)))) (node (node (node (node (lf 1138821) (lf 1116994971498381370) (lf 1138821) (lf 1138821)) (node (lf 7046766601) (lf 81373390077966) (lf 7046766601) (lf 7046766601)) (lf 14027448463) (lf 141303956185273)) (node (node (lf 43433863667727) (lf 9298167925027583557696) (lf 43433863667727) (lf 43433863667727)) (node (lf 532527) (lf 114359142055956) (lf 532527) (lf 532527)) (lf 139103053766813) (lf 8658083905)) (node (node (lf 12416393365) (lf 1112503470458011718) (lf 12416393365) (lf 12416393365)) (node (lf 1126004373065261234) (lf 127555966140476) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 15906709733) (lf 3309861)) (node (node (lf 12819095695) (lf 8191093033839028895752) (lf 12819095695) (lf 12819095695)) (lf 98530627489893313900199942) (lf 140203773485231) (lf 3449251))) (node (node (node (lf 2483200005) (lf 6862945485923151052828) (lf 2483200005) (lf 2483200005)) (node (lf 7181131811) (lf 8707601871202370748430) (lf 7181131811) (lf 7181131811)) (lf 14430134419) (lf 17114816699)) (node (node (lf 114358739894408) (lf 936847137911209992) (lf 114358739894408) (lf 114358739894408)) (node (lf 33538661720085) (lf 9445795896623801139220) (lf 33538661720085) (lf 33538661720085)) (lf 105785658228184424664186958) (lf 1157564759124410592)) (node (node (lf 8043492070650799079562) (lf 14765416540) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 95509714830349899516968988) (lf 130855172161606) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 131407277777063) (lf 3277117)) (node (node (lf 1843393) (lf 9445669789237164769288) (lf 1843393) (lf 1843393)) (lf 14027399367) (lf 893033) (lf 837753102903230488))) (node (node (node (lf 2617368583) (lf 9298167905236374257692) (lf 2617368583) (lf 2617368583)) (node (lf 4094009381) (lf 120955809267726) (lf 4094009381) (lf 4094009381)) (lf 118211661586583) (lf 141304224719085)) (node (node (lf 99516071190675) (lf 936847138179645452) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515687) (lf 129752707727386) (lf 1515687) (lf 1515687)) (lf 70925010329693) (lf 3227913)) (node (node (lf 10537361549) (lf 7674476113383164837896) (lf 10537361549) (lf 10537361549)) (node (lf 9298010295745849426076) (lf 9445804936808404729936) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 7047028777) (lf 3211601)) (node (node (lf 88255274414894044026257412) (lf 8781713103371979554824) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1794253) (lf 1859795) (lf 1144000076588236828))) (node (node (node (lf 13490004103) (lf 8264979106917989695528) (lf 13490004103) (lf 13490004103)) (node (lf 1433647) (lf 8559982885914686996500) (lf 1433647) (lf 1433647)) (lf 16846151899) (lf 115457101795695841518534718)) (node (node (lf 5838725143) (lf 10335182874) (lf 5838725143) (lf 5838725143)) (node (lf 3825541145) (lf 120957285662756) (lf 3825541145) (lf 3825541145)) (lf 7181492323) (lf 3277077)) (node (node (lf 121508719730837) (lf 8559955857719852957704) (lf 121508719730837) (lf 121508719730837)) (node (lf 8657575997) (lf 8707908158857985982556) (lf 8657575997) (lf 8657575997)) (lf 16040943843) (lf 3490145)) (node (node (lf 6912598055) (lf 8560226075896518934540) (lf 6912598055) (lf 6912598055)) (lf 15906611405) (lf 16980549813) (lf 837764098019508268)))) (node (node (node (node (lf 1204359) (lf 1135012668542779456) (lf 1204359) (lf 1204359)) (node (lf 101716168319113) (lf 8781316789903305113614) (lf 101716168319113) (lf 101716168319113)) (lf 16040845519) (lf 1121531563521933496)) (node (node (lf 1216014783430770703) (lf 9372081002112122585152) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 532521) (lf 122055723565076) (lf 532521) (lf 532521)) (lf 139103053717661) (lf 8658067553)) (node (node (lf 17044376608787) (lf 1112516664597741638) (lf 17044376608787) (lf 17044376608787)) (node (lf 35738222026805) (lf 8560280145480326545468) (lf 35738222026805) (lf 35738222026805)) (lf 16443613413) (lf 3309867)) (node (node (lf 122608365592719) (lf 103363220307976) (lf 122608365592719) (lf 122608365592719)) (lf 127007083520135) (lf 1144045712696983758) (lf 3416479))) (node (node (node (lf 10000375941) (lf 8412471988117571960860) (lf 10000375941) (lf 10000375941)) (node (lf 1342130966965354530) (lf 7674737325460087685134) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 51132995624981) (lf 68727732019261)) (node (node (lf 1812127763) (lf 1112510063367127048) (lf 1812127763) (lf 1812127763)) (node (lf 103915996881045) (lf 7305757414586021543962) (lf 103915996881045) (lf 103915996881045)) (lf 140202833862815) (lf 1157564758855778496)) (node (node (lf 1286173) (lf 14899142750) (lf 1286173) (lf 1286173)) (node (lf 139100906021045) (lf 8781695123058330501190) (lf 139100906021045) (lf 139100906021045)) (lf 131407143297191) (lf 3440961)) (node (node (lf 303139) (lf 129751499767816) (lf 303139) (lf 303139)) (lf 114912455614601) (lf 1056873) (lf 756690508633669660))) (node (node (node (lf 10134610055) (lf 6862945487022662680606) (lf 10134610055) (lf 10134610055)) (node (lf 7315365933) (lf 130851414065166) (lf 7315365933) (lf 7315365933)) (lf 1108007568553853078) (lf 141304224522429)) (node (node (lf 99516071190661) (lf 16577036300) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466535) (lf 8781650062872800903194) (lf 1466535) (lf 1466535)) (lf 1585337444088922192) (lf 3244301)) (node (node (lf 103914386186389) (lf 7674485120582419595272) (lf 103914386186389) (lf 103914386186389)) (node (lf 8523358271) (lf 130856648556636) (lf 8523358271) (lf 8523358271)) (lf 128108608430249) (lf 3359063)) (node (node (lf 99517413531813) (lf 8707502790911056789516) (lf 99517413531813) (lf 99517413531813)) (lf 1925327) (lf 8389599349) (lf 837756401438113822))) (node (node (node (lf 1155211) (lf 8486529186987256873000) (lf 1155211) (lf 1155211)) (node (lf 3154436111) (lf 7674584206371291693076) (lf 3154436111) (lf 3154436111)) (lf 9224371956933029675162) (lf 141304358756543)) (node (node (lf 14429642899) (lf 1044933530176258074) (lf 14429642899) (lf 14429642899)) (node (lf 12416622745) (lf 130852890460196) (lf 12416622745) (lf 12416622745)) (lf 15504007331) (lf 3522841)) (node (node (lf 17044242358287) (lf 6936669400828223897608) (lf 17044242358287) (lf 17044242358287)) (node (lf 17248559289) (lf 8781713156148537688168) (lf 17248559289) (lf 17248559289)) (lf 139104127639781) (lf 3457381)) (node (node (lf 15503515811) (lf 127552744914956) (lf 15503515811) (lf 15503515811)) (lf 6376005711) (lf 991351) (lf 963864887586111532))))) (node (node (node (node (node (lf 548869) (lf 837765197531136046) (lf 548869) (lf 548869)) (node (lf 1384489) (lf 8707863078881247084556) (lf 1384489) (lf 1384489)) (lf 5302181903) (lf 2089207)) (node (node (lf 147337511018500) (lf 8265006130714777223212) (lf 147337511018500) (lf 147337511018500)) (node (lf 104465350049934) (lf 8781388850795878055956) (lf 104465350049934) (lf 104465350049934)) (lf 12839492374438441861204) (lf 9408965512754617893054)) (node (node (lf 1261021641035644936) (lf 11006828580) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4094124059) (lf 9445795905419894161444) (lf 4094124059) (lf 4094124059)) (lf 130307766132963) (lf 3293467)) (node (node (lf 10551960982613777399830) (lf 8707556831907562078216) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 125358554317000) (lf 1067481769849749676) (lf 3309933))) (node (node (node (lf 729663413244969092) (lf 1144037459983581280) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1044936279962468516) (lf 8191048001141289992206) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 1513262256791076936) (lf 8255266875)) (node (node (lf 7600842271574514024582) (lf 806221308240166920) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 417811) (lf 8560280123490093989908) (lf 417811) (lf 417811)) (lf 9298154428528259072156) (lf 70926620958785)) (node (node (lf 32437673615379) (lf 1112516665268830288) (lf 32437673615379) (lf 32437673615379)) (node (lf 35738221977629) (lf 8707800060372300988486) (lf 35738221977629) (lf 35738221977629)) (lf 1892455) (lf 3424567)) (node (node (lf 1581215) (lf 8560181037701221892104) (lf 1581215) (lf 1581215)) (lf 1035945575462789254) (lf 9372022478413690945710) (lf 94567328669740))) (node (node (node (lf 1351813) (lf 9150359765465805717532) (lf 1351813) (lf 1351813)) (node (lf 892973) (lf 9445624756539425865742) (lf 892973) (lf 892973)) (lf 14832803989) (lf 114852675792889672658419772)) (node (node (lf 14161240211) (lf 1071955126732570632) (lf 14161240211) (lf 14161240211)) (node (lf 9002857884217955877012) (lf 114359544709146) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 8265145767599913156766) (lf 3227907)) (node (node (lf 51129237069837) (lf 15973376110) (lf 51129237069837) (lf 51129237069837)) (node (lf 103915996946589) (lf 129756331606096) (lf 103915996946589) (lf 103915996946589)) (lf 8121032807) (lf 3211591)) (node (node (lf 15235063971) (lf 8781641045777941495816) (lf 15235063971) (lf 15235063971)) (lf 1044949476249747592) (lf 2056437) (lf 900805696709787676))) (node (node (node (lf 7305658333200028598407) (lf 6641602578033813061672) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884133) (lf 8560289127390813863950) (lf 130304812884133) (lf 130304812884133)) (lf 6107586587) (lf 9445872513900345131228)) (node (node (lf 7822230220957885309074) (lf 9529876494) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1368215) (lf 108862657576996) (lf 1368215) (lf 1368215)) (lf 15101321425) (lf 3211535)) (node (node (lf 12684861589) (lf 8781289765007005958152) (lf 12684861589) (lf 12684861589)) (node (lf 12819325103) (lf 140752387571806) (lf 12819325103) (lf 12819325103)) (lf 7449976939) (lf 3162463)) (node (node (lf 8412526040113757855906) (lf 7674584201973245181964) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1053962173398220938) (lf 7852564565) (lf 1144001176099864606)))) (node (node (node (node (lf 548899) (lf 1135002772938129454) (lf 548899) (lf 548899)) (node (lf 31338833158153) (lf 6936642382528994508814) (lf 31338833158153) (lf 31338833158153)) (lf 14027448519) (lf 13872528070710259417144)) (node (node (lf 7527046286980775231620) (lf 9298167914032467279916) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 385069) (lf 108861583835156) (lf 385069) (lf 385069)) (lf 123709890978005) (lf 8658083961)) (node (node (lf 10268893333) (lf 16577429564) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559963) (lf 114361826410556) (lf 105016045559963) (lf 105016045559963)) (lf 130307497681061) (lf 3178789)) (node (node (lf 14966579355) (lf 7674584199774221926408) (lf 14966579355) (lf 14966579355)) (lf 125358554316932) (lf 1957999) (lf 3473779))) (node (node (node (lf 2483101701) (lf 7895918118056491204636) (lf 2483101701) (lf 2483101701)) (node (lf 3959808045) (lf 7674584203072756809742) (lf 3959808045) (lf 3959808045)) (lf 14698586323) (lf 16980598971)) (node (node (lf 1155209) (lf 806234502379896840) (lf 1155209) (lf 1155209)) (node (lf 1466515) (lf 8707908119275567382548) (lf 1466515) (lf 1466515)) (lf 53332690001951) (lf 141304359002305)) (node (node (lf 10404369013426366930962) (lf 1153035865829670992) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 95509714830349899919687724) (lf 122059079008326) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 131407277777123) (lf 3359035)) (node (node (lf 1843357) (lf 8560226073697495678984) (lf 1843357) (lf 1843357)) (lf 44535120453641) (lf 1056879) (lf 756688309610414104))) (node (node (node (lf 2617319431) (lf 8265105201110486532124) (lf 2617319431) (lf 2617319431)) (node (lf 4094009357) (lf 8707800029585975410702) (lf 4094009357) (lf 4094009357)) (lf 1761367) (lf 139105067180253)) (node (node (lf 83417800140907063963435012) (lf 806234502648332300) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93696104730989123072213014) (lf 120956614574106) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 9371950412022486253726) (lf 3383707)) (node (node (lf 51131384569877) (lf 1044957166320730163) (lf 51131384569877) (lf 51131384569877)) (node (lf 7084401006900703232156) (lf 8781641085360360095824) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 7047258153) (lf 3195211)) (node (node (lf 88253503491431971867082756) (lf 8707908112678497615880) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 876635) (lf 2023651) (lf 1035913685531148316))) (node (node (node (lf 9740205152082650513412) (lf 7084360464600666636328) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 129754989961380) (lf 7305604288900155785236) (lf 129754989961380) (lf 129754989961380)) (lf 16846135515) (lf 2089087)) (node (node (lf 2080579607) (lf 12013699092) (lf 2080579607) (lf 2080579607)) (node (lf 4362543145) (lf 114360215797796) (lf 4362543145) (lf 4362543145)) (lf 17248821469) (lf 3326223)) (node (node (lf 14832607389) (lf 7674512142180183867400) (lf 14832607389) (lf 14832607389)) (node (lf 17114325167) (lf 130857722298476) (lf 17114325167) (lf 17114325167)) (lf 16040960235) (lf 3342687)) (node (node (lf 8412526040113757855876) (lf 108861046964236) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1810637) (lf 16712114357) (lf 810740296400142376)))) (node (node (node (node (lf 1204357) (lf 1135009370007896122) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 8117234003248553295886) (lf 92919941079177) (lf 92919941079177)) (lf 14966972615) (lf 1153058410315284712)) (node (node (lf 1215997190170861574) (lf 9371954901322555981888) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 4362444841) (lf 8117504222524730900500) (lf 4362444841) (lf 4362444841)) (lf 123709890928845) (lf 8658067577)) (node (node (lf 12416393353) (lf 13289021510) (lf 12416393353) (lf 12416393353)) (node (lf 1126003273486450842) (lf 129754989428796) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 130307766132901) (lf 3162411)) (node (node (lf 14966579343) (lf 8707601867903835865096) (lf 14966579343) (lf 14966579343)) (lf 98531217785703672605851654) (lf 140203773452495) (lf 3539321))) (node (node (node (lf 10000343173) (lf 7084306414808068325404) (lf 10000343173) (lf 10000343173)) (node (lf 1342104577880981538) (lf 103363622961166) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 14698569875) (lf 16846250171)) (node (node (lf 1204243) (lf 1112503466297262088) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 7305649328194964455450) (lf 103916265447589) (lf 103916265447589)) (lf 105784551419033653416149022) (lf 1157564759124410560)) (node (node (lf 8043618172539944263818) (lf 14764925020) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557187765) (lf 140750776959046) (lf 106115557187765) (lf 106115557187765)) (lf 128108608413863) (lf 3309885)) (node (node (lf 1008911880251736216) (lf 120955406614536) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 15638012103) (lf 1056877) (lf 864774700667502616))) (node (node (node (lf 4764852231) (lf 9371954881531346681884) (lf 4764852231) (lf 4764852231)) (node (lf 3020201997) (lf 122055320911886) (lf 3020201997) (lf 3020201997)) (lf 122609976533143) (lf 141304224719037)) (node (node (lf 99516339626131) (lf 9395658764) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515671) (lf 130852219371546) (lf 1515671) (lf 1515671)) (lf 70925010329681) (lf 3326217)) (node (node (lf 12684861595) (lf 76974940848136) (lf 12684861595) (lf 12684861595)) (node (lf 9298023808193998979228) (lf 122060555403356) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 136904835916005) (lf 3244369)) (node (node (lf 88255274414894044227608580) (lf 9445804897225986129928) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 1925325) (lf 1859763) (lf 756691608145297438))) (node (node (node (lf 11342651529) (lf 7379562412976084877352) (lf 11342651529) (lf 11342651529)) (node (lf 385039) (lf 8707556838504631844884) (lf 385039) (lf 385039)) (lf 14967070875) (lf 141304358985967)) (node (node (lf 10268893331) (lf 12013748250) (lf 10268893331) (lf 10268893331)) (node (lf 8120639513) (lf 122056797306916) (lf 8120639513) (lf 8120639513)) (lf 15504023779) (lf 3375385)) (node (node (lf 121508719730829) (lf 8707529810309797806088) (lf 121508719730829) (lf 121508719730829)) (node (lf 11806492703664705601592) (lf 8781695135152958406748) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16846282987) (lf 3514795)) (node (node (lf 11342766243) (lf 8707800028486463782924) (lf 11342766243) (lf 11342766243)) (lf 14832738445) (lf 16443547861) (lf 864785695783780396)))) (node (node (node (node (lf 1335431) (lf 1135023663659057236) (lf 1335431) (lf 1335431)) (node (lf 128105521160357) (lf 6051225688587089690638) (lf 128105521160357) (lf 128105521160357)) (lf 14966972559) (lf 2056315)) (node (node (lf 9961593105864873598982) (lf 9298276029010826690656) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1369129474180087848) (lf 127553281785876) (lf 1369129474180087848) (lf 1369129474180087848)) (lf 9298167940976811344076) (lf 8658067521)) (node (node (lf 32437673631771) (lf 13960110160) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723839311931) (lf 114362497499206) (lf 68723839311931) (lf 68723839311931)) (lf 134706081079461) (lf 3326251)) (node (node (lf 8191210140077751713934) (lf 8117414143935113560072) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 127008023044231) (lf 1144045712696983726) (lf 3441021))) (node (node (node (lf 11074117765) (lf 9150341751067296202780) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 108861181181966) (lf 1417261) (lf 1417261)) (lf 14832804051) (lf 70926889492541)) (node (node (lf 10134659219) (lf 1044933528968298504) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460773) (lf 103364428267546) (lf 134702859460773) (lf 134702859460773)) (lf 140202699612375) (lf 1157563659344150720)) (node (node (lf 15944730714125) (lf 16577708126) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100906021037) (lf 9445777909713082318918) (lf 139100906021037) (lf 139100906021037)) (lf 9076870068535266394278) (lf 3506497)) (node (node (lf 6644080675) (lf 130851011411976) (lf 6644080675) (lf 6644080675)) (lf 128106595147913) (lf 860241) (lf 774704907143184412))) (node (node (node (lf 11208351879) (lf 7895981169550786134046) (lf 11208351879) (lf 11208351879)) (node (lf 7315234829) (lf 140747018862606) (lf 7315234829) (lf 7315234829)) (lf 1794139) (lf 139104664527069)) (node (node (lf 117110136316053) (lf 1044933529236733964) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466519) (lf 8707908122574102265882) (lf 1466519) (lf 1466519)) (lf 123710025212113) (lf 3260685)) (node (node (lf 121506572230805) (lf 78074452492296) (lf 121506572230805) (lf 121506572230805)) (node (lf 4228243487) (lf 140752253354076) (lf 4228243487) (lf 4228243487)) (lf 128108474212521) (lf 3178845)) (node (node (lf 95119098552453) (lf 7674512144379207122956) (lf 95119098552453) (lf 95119098552453)) (lf 1695883) (lf 8121131109) (lf 864777999202385950))) (node (node (node (lf 1171595) (lf 9150611973642008690728) (lf 1171595) (lf 1171595)) (node (lf 4228243471) (lf 90169885884436) (lf 4228243471) (lf 4228243471)) (lf 1810525) (lf 140204578824415)) (node (node (lf 14429708439) (lf 1112497970618089508) (lf 14429708439) (lf 14429708439)) (node (lf 16711622837) (lf 140748495257636) (lf 16711622837) (lf 16711622837)) (lf 15772442787) (lf 3162395)) (node (node (lf 52228882915351) (lf 7674539163777948139528) (lf 52228882915351) (lf 52228882915351)) (node (lf 1153027620231151800) (lf 9445795942803289505896) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 130307900350637) (lf 3359079)) (node (node (lf 11745419399) (lf 129751768203276) (lf 11745419399) (lf 11745419399)) (lf 7449747535) (lf 1040503) (lf 1008900883859898412))))))
set_option maxRecDepth 524288 in
private def p21933 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c22377c7390ddd0f463cd83d080231e6c00847118f361c423b3c78b0ef91d3e3ce877a8e6f1db439b46c78f221b1a3a4c7910e911ca63cc87288d831e64360474d8f321d9a2e2c78d0b891cae3c785c487a31d3c1e847298e9a0f42167c72b059d1c9e39482ce8d8b1c9c16740118d8a0042363c6c700211b063608010973f101c5cf4bc780760e2a266c07d099920a621a8828851b181c14647258c121c9241bc081106d2f163028bc4970b18145e34137810204da099c081026504e604081388277020409d47a380fe2e12053c07f014d0c661558318862f0aac18b46878c0e1a1a09ac0810269023e03e808e8c3b181430e46198c0a186230bc6050c2d0b0e15482c28a8318242a041fb8c1207ea29fc6090a7d072e15681ca83bf182c0ef44598c16116222ec60b08b91e261ad87a28ed71e243b54c6985d6045415d80e298cf011c1f7844518cb148c1c74c6388320f9a62cc46f18b1318628485190bb5317e1f78c5d878e0e2a36bc7390dad07be0288c1483cf087c175401983de00640f34c5b885e11f262cc46d0bb5088e11182ea8e5b0b3c3a1872c98631aec61886bc8e031e6c3804c5787d20e2262ac6d30db71e6c36d4c53808e0e2a628c02b188d313e31986848dff00ac37f4c4d8cf60a142d14c4b825e003411e4c49885a176a623c2151785311601e815b018203a261fc30712fd1dde1838acc8e1b1ddc38646f187de30fa039c79b0de101c6039800100e1310e1f48c41878210aa5dec04b177930fe24f8445087e30ea5fcc60b17f11bce3c886f2987b02ec097431585560c52602c46b180930ee61c83e697ef182c5fb4c398aee15d42ed4c37832e304a61ac1eb05760baa609c4e918251a0634084ca986719e42d14c318bd219b25e4c3ef179130be2f985da985b18bc18a4c278796309a39ac7890e691b8e39c86e29857051404447618f361d82614c47308b7182c22d4c27860e08ea611c46b0cf2308a612c46b184713842654c218be619a260fc3f30082146c1c54c1d8102030441b4c1b8056021a60cc60b0c0e133a60bc60b0c0e131237fc0850db21b6c3cc879b0dfe1b4c095800900dd184e30985da982b00ac03747058f121c12609c6790995195e01d807a8c9b193432b85da9823016c1dc83a4981f0a1c2d3437986f20df41754c0d855e0ab40134c0b8416073a603c533076e0e92391c76d0e452ff602283ef088e0e223c3c76d0f0d13361f9808e899313341ed84c897c70f741f084c6905303f422c46858c0e1a12412c33f0c5e19a240dcbe310361a7c414482380da1b9637287990da11d766038bfd104a1d744114c098abe160a603c1a90fbe1f9434d87e2980b138c25247518ea20f42601c0871803109c37187390eb5186e302861a97e301fc5f84bff810e2e9e36e806f0dab1e4436a46998d321f423f3c605174d03de011801500360f7c07d80f68fbb14842c5430d85460c323d1c35906ba1f745f087e68f431e8c3d04bfd904a206a5fdc465030604aa5fcc0ff17ef10b422d4bf58e921e443744bf38ece1e643a9472f8f461cba5eac36d050d1a463488804867b020419e8bd48d231fdc348880097e30d8c5f64bef8a0e176a415c82b0d26208a5f6c1f9050d2fae1b785a08df71bec35286a310312fa61b2837e97bb1a8c5ee4a8d82a22a3234cc7cb0d321f4a5f0c36b17c12f9e35287c497cb0aa41a282f90bea0b0a5f1c6970d4a20725f0c081055618d418c48218e7a1e4e3ca87928fc303cc077882109861f825efc5f10cd52f763478826858f0aa4163431381020aac1894bdb868a0d243fb86a70ffd20965ed88250d3620625edc6990d4e20723a0c7ff0d32200a261c37109851b3636687408df31e5437c431386c20c4a261c08100fe03fc26147838f161e0a5ecc6050bde0bfc30c472589ee1502367c6cf0e4a0b3a3bfc7a30efd2e8e1678ba30ded2f5e37c87950e7921ce2fc82c48df7206c35488228d971b2c37d44c38986067a160c2a905810b1615482c490df01f4011801503d607a41a482728ebb1a8441446838f461d72146c6290d050a2e14582e10519081607d8118838b071410246f58f121bd241bc47102690c8641b886f064221ca5eac2ab0c5e0c5a5e9c60b01f610b422c4bd185560c4a5e7c5f30cd92f3630481fd09fa14fa5e5c5c70ba61132181c6590d7e127c18185ed0c392f260b48b83888e1282116c041170508a611482d504592f1e181861c81ef03e407b84c707c6009a5e2c5eb0c2d2f0e1d88baa8e2f1e6438b4bc18dbe1d8e3c48762977f10bc2ed4bbd842a01ba38ec02f042201ba364c6c90e392eee2b783e68e2b1db438a4bb988e6176a5dbc56f0b0d2ed604d8bb3971a08e238cc79b0e312ec613d809a8e1f2e4c3874baf81362e365c68718975b11dc1f34b8b80662e2c0434bab80a201ba361c6d90d861c5c5d4c56b04f208e25d3c5e90c351d163cc8744974b1c443cd86d297471e8c3924ba18e2e1e6436c4b9f80ae026a5cec6e7013512f61b8862909792e6e04d8b99879608e25cbc09b172b1b645c9c7990dc9044608882ea97231e6437f4b8f8e022e363cd86e69717074c5c4c6dd0e271e4438942cd85960b341bb4b878e7e1dd63bb8774897b181c25e86ad0d092e1621080a697070fcc1c548818a8a153c44041fb83f614fa0efc0fb08b107660ec81df004d) (ReplayFast.packedGroup 6 0x10aa6d7c17b098d36b60b38dab86f606da6d4c14708c604aa6d3c14d1b322f065e084889b4b11841fe83d08953015c1cb44a389460f54254483782b220da6d1c057072936862088d9f88ee063c2634c9588c632526cec6e10dda021c00080989b3715a411e4d9980620534042458d80a20e522c2c58507ae16326cbc10b09ba1bf43bc4d9588ee04da316c0ef021518ae315862d07cd364e13c823a9b230efc02d879a97e70fbc1f34b8587ee05b425046718d7a1aec2f48b848c431884338435b86b60dda410cbf309690bce34d82f30c1a20841bb4d8f8ade16226c6c6290d09362e1f6842a9a8b060c2328d450131317e235841d07cd170e0238c5e84c700cc131808688a314ac2e184509a6b34d463b4d8987c2161a6c3c15908e212826c2c4e10989360e01e8173011d36062258c809aff056c63b4d7d88e204e2262c41d0989324e64986d0824b1c6436d856904a60f440448087024a001411e4d7b82a6063c63b4d798c0a15826bbc51518e535d636386dc9ae714545db4d718cb213bc6b7c4a507c2160a6b6cabf027e2a2a6b5c5730ae2111421f85da9ad32e5408b4d67837a00423adc6ef0eb5359636b875a9ac719e42644d6187f6358a62fc52118bd074e0de81d299ef0fec0158cf700a21b4c3a38d609ac7014404286d90dba1d1436a8d61872e15240f74d5f88c60f426aec031010d1c865c987209ab713e427b8027074e0e9420b88289ab3105c1d24d579726351a5d7c247080e2eba6aac56f0b4535163778750843b17e46a24217843a085c0ec80bf817e0baa6a9c3c7045935465d281d29a9f140c1164d4d89ee176a6a5c47508e634ba6a4c5690e51351e02b8407013135160f282c099ff0f1467f4d438cf216726a0c419187534fe13b82369a7b09dc69dc5690471345609c8d1502692ec62068bb09a730b9c1444d37894a12842f9862b0bb534d61b481389a6710b42264d3188f611e4697c50d0a3a176a111c51b03d5086e10d82229a5b10243944d2b85fa0b0a21ac43508b534a606081389a4f1b4c36d8c749a4b017402f82ea8a5310142944d2399ea0f9a690c01f03d5347e2b48253047a2e840444d1d971a027268dc06505d5346604c8b9501092eb62b780811759345e25381391a2b0da43b64d138a4231ca688c2111785343e025806c8f3710643cd4d0d8a2a08b2685c277037a2e6a684c1bd0482073c06586c69a0f0fe4134803f011d34162b78c628deb021437a86de9a07095c0434d018bde337a67fc3f10a2a2f1a67ec40b0306027267dc0e30bf6039267cc4ef094933de36d808699eb15cc2b885da99e70fd42c34cf181c603942fd82c099df18ec22f848c99db02ec09f8bfa99d70e5c13a85270b4133a631d848699cf092c643c56b037a321a672c2450ad6306c371875099c731642ed857307cd337603f84210ade145c66e4ce187e20f9a664c3f1199131c62b78c70998f102c6634cdf85fe186a664c52118a52fd612b820b199207ba075c39717ea2e7a073c0eb002e039a66ec50b199d336e12b820b19b3306c62a8c1499af002c5c54cd58316029a2bec3f10a1a14741c18c59094e15f41f34cd388f2176a668cc55010d333e1fa85830cbe31641f34ccd831632225ffc20b17fd332e6648c50985f10bc6174cc998aa306a663c1830131331636c8cc397263292660c6db011532fe32a85da997b0fd465dc6590b051e4637086d90d922e4c3c84cb98016026a65bc3f1077214845e34cb5806606f4361808a99673294658c6e70db60222657c433097e1162617c62d185d32b631d858299571b640454ca9808e14841c74687972a022a31ac6bf0d7a18a4343436b86d618d43434bef8a262fba653c4f70a7d329613b8b9e97332e646264ca38d5619aa650c63b091932362168458822f10346464111822e044264fc6e3010932762f9866a99371d143684c99807a03a2645c77b0cf2322a64bc6c90471131633c84c4992b02ec0a1812a99272e4c04c4bb38e0a1bac04c409f9766027a648c1bd0471323e29983a0975b10745d64c1380b6009a5cec277173a1c642b4827707a2003c11c4baf84ee2ebc6094c8d80962ec2645c3e10b39142e0e3850a9913054c63b4c87850208e2642c6d90111320e2d384c90a4e0e662278398825b118c0964c818886176a63fc045071d30ce0a98c328a47144429185da98fb11dc3bd45578356195a292c5eb0aae13dc2924c7b8cf21aea634c04318d131e62318c3c8a5314a41cb4c77818204d263ac02b010931ce1f78045088e0e3a638c4190a661682637c04b0131045612f8c1a821f043c08a82ea98db10641d1450b8a1631ae2978500989b012c04d4c37883601840534c3381820392616c46d08de14442ed4c23810e000404d4c138ad209dc11d4c078c6a0dac18a4b9783062fec00480988f3b138c235841d09951e6e29983a48f3301843a1479580962e5a3c8c09b001608e23c7c3ef178d0c0e1fa83028f1b1a2430d478b884231323bec41d18651dee20e8c128d03108461b4603883a1a02296c6010a5914ae300852a88a3180c228460d8bfa1832307c5fd0c1d19ce2ff86728ceb17fc33a46718bfe19c21ccc38107310e4e1c08392872f0e041cb439587020e523b6c2ab18591d0e20c8c068e73107461146fd8e861bf22e2c7950b891b163ca86c48e3f1ce438f47098e72)) (q (ReplayFast.packedGroup 6 0x1e1c36a84810af6140c2da85b714b2297c278842b07560eec51f81ef040e0a740f4886f04e60d0440e448180fe257c0158245010e1b74379807d016a020451282b11016285409f80bb01a612040d784f1036a1f1434f8a5e890310ec31d83e307b201fc24f8a550c8a120451b87ff068e1f2a405c07f057a28dc31d83e307b201fc322863f14aa297c0b48cf88fb700c40198a15057a28c23e4cbe70fa11bd607780bd066f0f2404c431380fa07741364077866e0c4a003c07700fa01fc003811301690bf6125824f15760af455f4297806608161258c028233092c1278119057a28dc0c18b12823328c40c18af681b72c4415e80cf84962bd203bc0070226036c06f810307c60f6403e807f036206cc25080770232276c52a8245019d0466081800702260f8c06d80df07b206cc2508077056201f413b811912ae27e40258205057a27a40de8241041600bc0e78ba500d50816040807d13da0c1c0a487c30f820d9c5e841198206001c08983e301b6037c1ec81b3094201dc0d883df048a033c4db802b0096334403680f7875610aa067c2fd028e1f2c3e28e230f9217d41a482c103ba0a743de4077810201f400d807f144a27944c0802b009609dc70386d90dba2e4c36a8b9f176201ac0368ac315ae08541d5879b15a5001e17e808100fe001c03b8a25034602cc0d98205023203dc17182e715a209dc143880b0fb612bc406407780ee040c158807f0dea001c17e80cf05c60a5a067c00705fa033c14b40f9827e051c54d40cf835601dc003807f05ce0a1c3f380f9027e051c54d8277019e1f6c0c18a9c8deb1bd450a47e784ee1f02067c4df01ed01de03b807d010227944f0800705fa0f8c1ec80cf027a050c4fc84ed094a2f9432e87e70df6280a14bc0b30231033e03e808113ca01fc4ed80070356033c27381a513f6060c3dd40cf835601f404089e500fe276c00382fd07c60f7c05981a3040a1eec26380ce80ef01f404089e513c20bf414b400785fa020403e800713c2279403b8297858627b42e3830702820c5c0d587c280ef01f4040800713ca27841f183d900ee04f40a189f9052e06cc252429780fa001c4f0808113ca01dc0a189f905fa199432e89ff14061f9c1238349100206cc5ed407780fa020400389e513c202ec4f882b10206388403f82771b6627ec0d58e2b036202d41a487c500ee388c14b87bc9c570f8c1ec807d00fe1f0460281a303660a2c4fc87cb0ef6136450140cf830627ea003c2b102063884040800714e62b1c01884011c56021436c86dd17261bcc0678e2f80123842716c6650b1138ae17e8081027a05340a58acf157e06cc04083e307b212942fa86650692197456a8ad90c36094c712cbdb1001001e15881031c421bd454a84011c4a001c714c6e10db21b245c98c23848a09dc092ce11013a002c08f8236800f051c54d8145151610041f283d9048a09dc7038de91846001c53f86e7024a2a8433287dd84ce1f72712ce251c4f09140444e258562040c71086f50db22e5c54e8b930dc21b2454a840107c6329412282771c222a3c04e8c4d001605ec4b88ba9154636443bd8a9f0b7a2a92711c1ab0f7d3886040807d00fe28544ed8a250deb00c405d813f0dea033a40fc25301151f361228cb28bbf1f443e685df0f8a1f4c3e1835905e51f263e48483090a207a3e4c7c909021f4a70fc74b0dde329270ec67d0332132a3b7c76f096d386e0bb8e169c3306f45d44de98066340a331c6630bb502f605e80ef025501360268de89bb3102c6ec4e17807e0994047433186ea0cc26c9c56b1b2534460178d109937016c1d2476f8ede1bbc04c464180a20ec45e18c9b0a510cc632083309c2b0c1c0a4812e818b03140c481349c2701843cd4e1184ee026a28fc51f0a1e176a6c4c3d51b11383e01d838c9c1b108403085390749382e0d78d069b47101c6d144bb877610ac25d8c8e9c130fb433284ed02de162c252851f0a1e3162629c3e918a5381e12280869c0b15bc1fa8c5f189e0f9a701c7a50ce5380628b83f91bff09a45db4ceb80ae2e4c3a28ceb013536be1f483b5070d368e3a28b9300ae368c04c844f1b5d37f602883969bf7097c0434df998b2127a6fbc0ff08b137d628b85849be70fa41da8388993f122c64f87648873031c21c4d1b8be611325e0c65b0b090b2e5e08088821b0edc6294107821a0b2c083406380c6346a6f8c3f3071137be5cb86d89bdb05145cb4deb80820e3a6f4c04f0d9d379e3ac8426980330040424de580c2106c1d14c8f8832323a6f1c0131a4137861f7838e9bbf00940f54ddd880e368a6edc401084d37660c18c6e8c1b0984045417582ea039a2f0c5e10c19199e24c85f30ccd375e1fb8177011d356622d8d5908b137562918dd3808e0e3a649c04b192601ba6e8c5330b420a1c03084590751373e0b48447008a03a26e6c4010135208e200804b1046026a64cc2a9055e32626e5c16f0cba128a5cbcb911726102c5cb4cc18a0e3162001ccfd1b661b9c0018cc092a7012c02b89529b9303f401345a78c12181c2d34bd797ae0dda6e3c3e107b6371630486070b39370e0178dc1809601ba6dfc063074936f602180e29b770f8c16f8db980ce30326dbc3af137536d66da8db7076226a26dbcb1f1b6b0eb41d989a49b6733f45fdcb8f17f502fe02180e701ca0aa405f4db18826) (q (ReplayFast.packedGroup 6 0x8c4200809b0016000402a423187722c7a0f2c3e507be101c6758c84817b0a74095829908ce32cc05e412b8342069c3e240bd8102119c14c82930166070c03f829d024e0a2c2c783e307b20f7c05e812b13022b0c568821509ce132c25d8ad28387000c205898100561a1c626412b856201f418d812b0fee09b413981e519a21b84615412b80ee06b418387c2824f20240d687c0817b006c05980bd16ca26e4597821516c203c61dd879a817b02cc1f1807f09ce02f43bd828b16320dec40440bd817a03c410a85bd138103c65ec8b1516da18fc37d83430d3102f61ec83df1881025e02a81c108ce015404586d917262e44005800d012e060411c82f101e205ec5cb82a507c602f4708840d02561b1439e8126825724f4095894c817b119c02a808b0db22e4c5c8800b001a025c0c080bd04720c141b98689038606f41838907121a079415b82bf0c7e0d1c30d85de83870154152846701161b645c98b910016003404b80f1030202f411c82f106e605ec5cb807d00fe1b1436787270f4a1bdc3c1810b00d2070c118830b022e2e7c33a852d016a0cdc1a387d50f9e1f041b78201050d0cde183846707c60f641ef886f16322c2427384cb0df612ec13ec5ef0de908e604586d917262e44005800d025e0f24708412b8ef6252205ec05501161b642338b97172200340e082f101e20a9405e87f5025e2f8419e8469100a200c2ff868d0d8a380a05ec7bf05e2119c04586d9172601545cb81af0ffe02e405e8127860e0dda05ec00b0e7e1dd426e82311b9902e634486a10d4e200c40085f519bd025e19b812a80ab022c36e86d917261b843648467000e178c05e87b10f4e1efc11c831b0c7e0d0c19d88030fee0a8c1ac862305e202e407880970096015409382b7057e1fdc178810b0dee1b2c367873f0bfa0ddc3c68800824f03c417889071745025e19d87a708ce1b1c0938277012d02e6151831b08ce020447c830d15761cc415e8a730fba1b1c05c86c504fa2e6a3eec05300aa1b12078cb91172603c211cc0bd0f7e001c3d8808b0db22e445c98467035a06bc0d087f70ffe1f643c482f101de08e435087dd172e1cd40858d970dfa1b2c20087790e7e136c1bb84631c5e38523eec63b05e21b645c986e10d920f6404088f5157e0ef418f81171b362b5c6c78ad48473001c3d880ef05e21e9c36c8b930dba119c158808110060cf43fa82a304720ef439ac2770db22e4c37086c917310ef647c8981021602cc37b8ac70d9e100402a8e1084730a8c0778735024e2434363804b1a3d02f60038467011602f41a08313077902f63ee85e301161b645c88b930dc21b24233800701022f9c3d587c505e223ac19c82670f862aec4838903061209dc11c83cb079e384462680bd1a3d2e8e5d1810a91d70c4c003846701160ef61de88ea97cf022c2338007068e0c4c5f388ea9a3f042c02a8ba299a31cdc1f283d9195a0cd25f3c3470626119c00383bd8db22e4c37086c9002a006c13b8cb3046e08e418383cb161231344ce807b077e0ef45878bd78b7e2c52475c6d917261b843648081002a006c13b8cb304722b0c1e58c4d130201ec1df83bd15a616fc56348e78dc21b241838d3e8fbb01f43ee827290df2e5c1838b12903b0bfc161480d834206bc26546f585fe1872078c0f10de91f7603e8341068e09c40ee87bd053a1f122f1c08b0dc21c54158807d039a075428187dd0c7e178c13883e507b2160a2f1c2b101161b8438a81d50fba1efc31f880306861fdc19d83590636178c40082b101161b8438a81d50fba1efc31f8803103a140c0e683d9002a0bfc40682c48bc7178c179481d86861fdc19d83590bc60c6c2f782f310011f7604586e10e2a0ac40ea850307b200543ee87bf103a17ec1c7481d8a0607341ec8015101a0b1a405c2ff0bde0b023eec1cd00fa09b23edc40719d5120624c80e488cf0ac4040807f144a09142338a31037a00cc2408a37028a0c1c04586e10e2a1b2439b81cf046e0a44196448180fe02045128007002a0084240813d027e051c50a8a550c87111c0724481863601fc2338a31006606f41228081144a001c158808b0c7e1b8436c86dd0dbe1c545c88763039e07542818481142a190c21d80e10f561efc3e982f506820ce43e287c3061231cc52a8463091202f43508bd70211190e28183d9002a0e3a240c5030de601fc0408a2505620f6400a80bb01a610ec1c74467848a01fc0408a2507ca0f642338a37057a285409f863f09021f7452d448180fe02045128467146e0af450a813f056202ec3ed824501161b7437980d3087612041ec8015071e0e2428d83c314b216cc524463f86960d243df463d8692129a19dc34706761fd2233c24500fe23ac0408a2511ce0ac41ef8145060e202c52d8c2b1a3e1b64002800d03862e4439a812f025218f432286430c7e1194233817b14aa297c52b85c509c230943b98be109b6204a405c07f010228941838145048a0ac41ec80150a42202c31d833d0e6a1f0c0188a15101b03841c7480b8a420f941ec858b07ca0f64406448187ca0f64240880b0c761624406c1e50b051d063a088009017120403f895f005609140408a2505621cd451b82bd04ce2854401813f06961efa39ac145060e022c19987350dbd120603f807d016a257c015824507b2008c00a83df14b6021c2b486e10dba) (ReplayFast.packedGroup 6 0x792011c09300aa02040118d0100a604ac5678ad90352069c0a681510eba29cc55f834905fa3892029c0231a02024c02a8145028e03e45888b5f057a033c117875d06921f6440081a917b5008e02a84670046014c0a2814701f22c445ab82bd0816033c57a80331c52021a029c0230126015423380070562020447a8acf15a205340a8840b14e62afc17e837b057a367455d8715006606f40e7808704621b645c98099013a012c029827f05220ef43db402380aa04f4233800705620aa41f283e30102008c00a801b07be00842748e1d01b623ec567814d02a229cc55f8cfb01ca0bf41bd82b9057a06dc55d8193006606f417580870dc21c5436481d5190e140c56b84c50cf210b422d87430a7a1bd4280864d0d71036e1ef84e907c63874255868900aa04f42338007055204fc0a2814701f22c4449c8933126e0dec15c82bd036e033c57a8193006606f4175809501b60ce408587b70f52206440884db02461dcc37c8107009635d4043410b83e2046426d88130f720c24178810b0e7a1cec36287a10fc202f441341198ee61de437c86cd059a042c164835902121ed2085c37705e2082413b87b303f21eba06dc0810ffe1fdc1a984db17c20c643b888050c3e1e841ae8672812b0cf41a487ff0f621fdc3fa84db05e20d645c383768127015409e8467000e05ec0858145028e060c049809516ae2c442748daa812b0f8c1ec83df09de06dc252837b0d5e3094589409388ce042c0c18055028e051409f817b027a001c03f8093012a046406d80f882330f7c1f183d909c630140db84cb05f20d145f4409582322a72049cd0108ce042c0c18055028a04fc0bd813d000e024c07c8a8b154a025454e411d89c606da049c46700aa042c090811d023e051c0a2813d03862c4415e8af5006606f404386e10db21b2411b823d079a024a117c1b503c1070e0108015000e190a04ac4e3045d024e04980950d8208cc394410b82f6042c095c12b1a02020456c8467048a09dc0e1823910360d243f9869106de363211cc08100aa04f4003801500422afc0a5815114e6190c56741c3810209146808ad905f206d40f0837f06ca025a095cd0101022b6402a813d000e04ac12281c3045f06dc0f0c341068a1d020e1c4e70b822b1a095c08100aa04f400383e307be2afc0a88acf09c606dc265812785f22fa2085c08102f6015409e8467000e0f8c1ef807f04ee042c56884e90ef606dc265828b00ee0dec3578807157e0c94407410b81020914233805502f604f400383e307b201f4205810b157e054456784ef036e129432c86af04e6201425887fe821702041228055027a001c158807d002a006c03f837b036e134427884ef016a2b1c567814d14e60af455d8033037a340c37086db0e2a1d540e78427040e0eac03d40ef8cba129205ec6250ce5025e5ee882a80ab02f4095812703861ef40d781ad03ca02f4093812b03861ef40d687f103421e2400387af05e21f5c077823f08ce015408586cb0e7e0ddc0f08097000a239c04441e1810223d465883bc80ab02f4095812703861ef40d081ad0fe21e243eb80070f5e08fc02a41c387ca0f6403e81dd062609c41a483470f8e01e46048228824f04ac11781c3024e0bec2fc81e10582059c3e380790abe08a2117c0bd0fd21ef40d6829b0fe1070e15b8127824e04ac05e8467000e020403e807f04be1fe43d887bf011201e40d781ad03421b7405a81e50ffe1fdc3ec86d508460a5417880ef0386365c0158dc0824f0afc00383e507b206b40d08127048a1ec411c87d90fee161c02a89bc838300ac0258d2700dd04ae17782bf03820bbc1178081035a059c095898112e200c4167412b8382059c0b7834b035a0bbc09580bd08ce0204015804b06162b3c5398d990db21b745c986d5022e01ac56b830d15aa094c11c87d900aa1fda186c3d91b1d0c2e01582cf848a0b3a17accc915e9070617782bf05de08bc09581af035a0702167c0070f62025c3fb41c1848a1fdc3ec80070f62119c1f1808107be1e2417a80551302060c18389b90fea2f84265405585e203bc23380810056012c0458055012e1b6415281c111f22e4c167870d030e102c70842f5810226741858abe85df08bc05e82ef06261ef40d782f4861700ac04b42f587560f6403e83df00fe10ac05a42ef845e02f423383470f7a0bec0ee822503f21f9a117c12b0756001c00a801b00d201ec093823f06260c6c31f833906820d1c3e987c30f8a1eac3dd835905e203bc08586cb0e7e1a7c1bb4127824e06bc15f412785f601a4003822f035a09143d882390fee1f643ff80b905e218b437b86fd0d961e843cb873f06ee0c6c09387f5063e200c2fa82c30582038411087fb0dea1784400412781022f8418b88050c3e049a15bc2fb0bf20784162422f800e06dc3df807717e21f0c11787c0825702f40d081a902561ef43e582b705de01a415f80070f560bc411f8313063618fc19c87d30f86188c35083770e7a1cec37c872f020e0c34018809685df02f40d087bd03520eac03e83df00fe0bbc0ee82711b1602d2177c1a1057f09143df42b78f120d641ae81a10faa2f843e142398f7e06b40d087890fed08c617a82ef0f6d07963448d010df5049e2588672817b081c233800700fa005400d807f05320a741498127051602f405a807b0756079404486d91726)))) (q (q (ReplayFast.packedGroup 6 0x71629a81c48b2b03040ae8dbc8b13058409bc471026d157e69b83e68ab3056c05c432f87ee0cba245c463028e122a296c6090c1601841d44529831604da285c145029625aa26ec46308c2260a26dc609075113361fa8ce2898711842b58d2c897b0abc1558138897703040ae8043057a03a225cc47b19a512de1ea83e10b150b062fc82c08953196c6c644838c1235e2240c3f50cca05bc60244698b9e356a07fc24101fd119e1fa8d70879b00ac6b043bd80ae2eba1ccc24519690dfe20e8c8a854300bc150437788c638521bac4e91c390dce1d68db686df0b746dd4367876233da1aec40709510d2e2778dca8693063c63e4347828631e21a2c3f71b050d0e1fb8e1a868301046f8433d87e637aa07dc0fb17ed0cee2ba850a8673182c414433787ea38b2199c6c10da201ba197c47118c50cb6238815909490c9623084b6863f1b1c374431382a6063405c8361036d0c365f5859c861713dc2ac81fa8613138c25042fd8082133217bc15f18390bce1dc8bc685430a941508c0a85df0a941508033039d0b3e2378d2e859b0fec1d78dfc8593063c23b815702690afe2308da685731d943718d98856f149c1cc84c68547105c1f3429b8e261c6a026c04d0e760dda14acc5500e1035606a802685230ff4269842684ff0fdc0b980c108e2345c6bf423d84d2162a11cc70f03a508ce2f6861684631f6c368422f887e123c61d42098782146c62941f18056314462a8dfa83cb0e0423084030e5107860228c5c838711dc6bd419f8cde1672097cc9d0b0504ae1e08d8a824f0fc41e081258a2a0e2a091c48907fa1d8c6f3412187e232a208fc03b07720e2208ccba5039d042e1058241009600bc07f806e8133102c04c4107807a023a07fc6d117261b4c38c8d0a81f3118469640ed876214a206fc5a507ba167a05ec3f9011d02e60608132813b05340a5899e812f16542cd83e6812b17ec06f8d2a80ef03fc0cf405586ce0c62011c24d13d1001e1f283d9010201f403f82b10046276c4f2805500ee04f4003831b060e09dc0498733065a0ccc1b983750c76280c04a86bf05fe17bc30e880b058605a44fc864513fe145c2c14095835e01da049c717172208ec11b83cf001a04ba003c00700aa01dc03e802313da0d1c3d883430fee0bc419d8359027a18fc4018097100217bc17f861b0d120ddc39d87a1010227940b389e1017601fc4ed82770fe60a2c2c78621100a19e46d989fa80ef01dc02a87bf00fa008c03f89db0102279400387ab01261f4c04a89ed06821f1419c87c306b20bc404b87d105fe17bc30d868906ee1cec3d082770f820a2c2c786210faa0a741b78bed0f790256040831b060e1f0c5e883670fcd024e03b805500fa020401189e5067a18fc3e1830713d901de02a807d0102008c4f2807f13b60ac403b863b01260dcc1a289ed060e0cbc3998b930e2e09dc61381248127024c03b807d0102008c4f280950636052418389f903ca0cf402a87f5004601f4501865904e5025619e805500fa020401189e5000e27b41a487b10ffe1fdc3fa82f10172047c1ac8a0306ee1f6432e873d0e7627e437c87a10286120c08487fb01da03cc3fe84c3085a201422c84ab0179024e03b8093012a01dc03e8081004627940038015004205040a489e1090227e204ac33d00aa01f4040802313ca001c4f683490f621fdc3fa82f1023e0d643ec84bd012a280c1bb865b0d6213c439e89ff100227c43c985b30c1d02563448d010d21024e03b807d0102008c4f28007002a00841a28be513da03940a4849913f101de049807d0102008c4f2807f13b6001c03b8a03012a027427784e913f227ec0a1818301f206a43d640f980fa01fc01189db0102279403b8a0309d227ec0c184ef13f2118c26888d711b606a420587df0f120bc41bb873d0df21f7408480f30edd027603e802301022794501809506f627b204ac14909de27e203bc05500fa020401189e50d12340440d8077012a0d044f68307102a1a5c40b409590061a5c400409380aa01f4040802313ca0f8c1ec84a513f205244f68093140634040f081e4812701f4011808113ca0f8c1ec84a513f205244f6807f13b6001c1bd86bb036e09dc0bd83710cde01f4011808113ca050c4f0814913da0af44f4846300aa01fc4ed8093140219e44fd819f081633f417386eb0ed612e42428287101d024e2068d1d190d0156011807d00aa091c4ff4055812608fc1f283d90b12196c680802300fa280c049805513c208fc04089e507ca0f642c48be5069619943e4814313f1024e03e8023048627b202ac07d0046090412189e9057a27b2029cb8903a9008e02a813d07c60f64040802300a613bc252865d012635b40a2814b14e5024e1f1813d07b22e0a029c0230126015409e8d0100a6051404e82450129036e125825315f502761f183d9094a06a40da87e50fbe1f8c3c480978bba0bca04ac055027a008c029813f028a036c04e8569067a17d4680847f0126119c003809706920d143d387d90f6220043fa87f7035217f417b82a306121a941bb80950e7a102c3ee8d44812f00540108b1b0cd22a2c31480e50932025a06dc05500a6051409f8d01004604f400380150042199458d8a8b01ca12640f28127012d02766808007002a008458b8b7115420d2432980e51002199c5ed4053810204ac56c81a9034e) (q (ReplayFast.packedGroup 6 0xc2622383088fcf1b6438f47e5831e20da3f1c01307111f862748c7a8fbf11cc23a83e1083a19e46c785870b3a19546a647dd84d6196c6c747d989ca36c23ebc14718e913f6015808a83fb07f427e85408fab17b469947d3828a052c50646938fa61a4c449869511411a4e34986a911351f4e35286a30d1e225a0f6c043057a07b23e8c7d116be134c5a547d189aa135c5a047cf96ce2d0c26c8b568f9715c428047c98b822c6a3e3cd2f05e51f1623584c517f21ce23e0c0391a4201ea0f4c521008e07a23dfc3f50cb2363a38fc1470109026602580988e131c2438f8c4a8f6f018420d83a4855f0aac157818b02a604ca366c20b0d991c760028ba8827711dc15582af02751b3602580ff1b81186e293837e8aaf186c2b044bd832e30da156c2ad0552010c0f540a182b212f2033c56f07ea317a014c943014200a42ab8091084602d416e82df01221ed403384cd05a21b340e6822505b60a1c45c804b08020aac154824104ee082c70880ff10ca21b443586ed00a609ac3918911063a0a7a366c09108460b7416f871d0f6e233c3da8067099a1b323dbc0910f6e02d238ec8b900960fc43df851507160eac38e47bf81461b362df890881470b74168822b0145155e01485570b7e33fc36689088aaf33fc2df80af11be33fc2df82dd05a2073411380a10802024401482db1bd21b8436c86c91726329448d87ab00b6020414388fd04ee308c3e083b90aad1ee610681d28143028447446cd999201e405144cd87e21332050c029055a0abc03f867d004e0124030894307e2028445c86cd0e3b091466c820701461f122ecc5d90f791b361d583b3071614543df40a3855a0aa429081ea814302843dc88d881430ab4157807f004e0184024867d014202a405188a711a60ebc017820b037a090403786d30da21c643a28ba9059a2384293856f0b41133628a83b7071504ee0c7813a80a70ecc38e4029805200ec0208423016900a601d84cd118600ec02388af0082229c0148045115237a437086c904ae0fc40de8ba9118e1b3413688b300a6140c5db46cd8ade00ec16882dd05b60b7c2df86cd0f7a196c2e088ca82af0aac157818b02ae04ca266c045099a23ba2ecc65b04d913364a18041099a011c467824100760b7416885b111c2089410585d9119e0aa413688d1056a219a2ecc0410ade16fc2e088df11c6196c3de44cd848a011c01480870dba1b5426685d9122e07bc3e2c20b120917662ec83b70f8d176600985d905be379422c86230f8a1f1e2df89408f8b004c16e82db0e860a22266c01308460ecc1d7891712821d0c26642bf89a60afa33ec07f0cf91f0e281820b03a51efe03f82dd05b60b4416f891b075e19f436647bd87e214542c147218e420a7a3ddc04b1c211ec602382670f6116965c685a48f7324143dbc04104d21ec23bac4470ee91ed603e8041181907560de803503a91ece6ab86d88f630ab4154852103d9088e15682a904451e0e1f883b70f051ebe1fa8d048f5b00c460047ab855a0abc60947a982c212f23bac173193119f602c87748a2709ac05e44bd88e212f2266c91f0b62251a188c51309990576060831102b914fe35f86bb0c2a19f417544fb89f614fa3d3c91f0bb51e9628d878c8f4314544de412587e204923cdc51319811e5e290879387e207823c8cbfd18e6146c1e3478d808e0fbc1c54789878e33220b1c3f502c50b3e23682ce81db014407647838a2a0e1a294c3050a511de628181d28eeb00ec606460d806618323b9c13f158d1cf62a6855503a5075615a81d480a7052c15a80530115094612681d2825309440944663827604d40ab831482c719940b146538cba058a072c6530cc5030e22080c301c9142e285897d027e25b22a2c54506b9093e127873c8e7f093c39f468d8822137c346477182a226723b7c11716c91dae060815302710c26235816906111d962b78cac8ebb03040a980e28e830efc1d1473f8496262a39ec24b14551cc633283f50b1506de08781b68bf3149c2fc472f86ca168a393c407083a33aa38dc17b1a8d1c5e5cf859106b91c3606385da8dfb08440e945cf8086173c00f805d1869071602f81c482530c1c6cd800d02511be60a8814515911bd623e83e68d23054c34846e380b60e9a366c8c1117e0baa365c06308ae0ea235cc4ed07d61292358c14b16391a9e5468aa68d431184243434f85520aac1a7469998362642348c0c118d11a362358da28d13052c04546878c0a181c35e4675850219ce3c880868cd3021c37086d90d922e4c65c8d3a8ccf0fac2758db082c711c40b184a48b2b0af42ca464d8b562d2214ac20b052a37a21bfc19706fd190e2dc8b6e81270c1c049413782b204da294c15908e214a2320c2150c8118fe0e38026894705bc251463d9b8e3062316c4e308d6180a312c3071b25188e20f8197014d18862cc856081cf0aec073461f8c16181c26446138b7227fa307c2eb03ce184c2b045fd8a4e0dfa146c6af051903e62b380f883bf10b40ef80e28bf309d406f45e38a7a0ea22f0c1c70a01177e0ad8d288bbb0b8c69c45cf85520ab40f545b38b622dba0aec15d027116962b4824d1921167e2d885bf16f9166e2df8b6882eb0af40ba452d883614b229ac2590ad21b2438a81d30526324213fcc4502b60fdc23883450c7a09fa0cec285033a1e8a0f3c21903cd) (ReplayFast.packedGroup 6 0x128e430814b0946037247cc5b90051128e09f84a30b7e2b4a251c13f11f223dc47d88eb0cca128c6b587bc803f0fbc236846f18c20e1c22283db07c231642988501003e0e9247cc4ef0b822b6247ac13f11d716e456a48e798b210fc61c8bf290c304fc0a68ace8beb352c43041ed84ce07b2161c5f50585238e105802f093923863158c2091bf0b84169822a811f0fdc04744c1898237da46dc3e9070d23662b783ed0c2d04d623b81348247134c230812287ff030468a40dd87fe27b403480a911b203721ffcbd711b22c2403480dd07fe1f5c572890f121616e42d88b1719ba2c623ebc3af17e90ffe1ff83af11b22c221ffc7d708020ffc1fd8a3716322c24030874317ad1f5e58888d900d21f5c06e48d98b7216c42df8b17163220a458a47d791b22c4c0cb841f11be13443eb88db098d237e46c8b1300561eb42138a8b0eaa070c36d871f157d236e584802b089e03f42c687470db6021438f813d026a2afa3ebcb0900d2037446c8b1308ee1f5c55f48d98056134c1228c0291af1d4c5c98e1091a710cc25f847c8faf01441fd87d70db21b6c3a287550b8216c41cb829116362c64293837f1625228e5e5833c913b114c1d4488187da2eda29ec0650a7a0e92249c421092521962f986f1885e113224ec04b1b821b945d8449b878a1e92249c49b09261274378422f888a08ba42dcdf300260e8a42bc051046201ba40ec3e907820e2a38ec2450e3a381a2f7c6ab1b190c06180861885ff17bc40e42c58bde0bfc1624101820237223a8c63b193d10162b584050ea121563ed86d890a700a448f485188c2134c64f484f8d161a3c44e44df87d6137a426cce7171a045a3cac79518351906015864090932e346e648478e323242026c31d0099169613b85a5194920ce13b88e490631d0c00983b7191e0f5c2bb8389071610b463045558a3a21922a8c551107e155442645518aa6154441c44ad906212b442948318d461a7442d482f8c662ee2011c0db004627fa3e8c3f1071d1f3e1f88c7e8647212442d8323108d1b8e1fc85828ceb071c2ed45e38fa21f3a2a3c0650832178a256c697095912ce20685670ce912c637183a308322f32256c85b0d46215222ec45d1102151c4514395872a12b442784b310ad12b625884af10a10e56418882f095a20ca06eca3716120e544ce40d581ba0352468c14d0799233e2bb83e691971394621420387420e8c27b82030bb6329c23d857718c513162038ddd1142113c1f084c491230c346c640eb80ae101c07546178c2e2f142f4858290ff351c43ecddd095e109a401c3b513491bf603f84211775075e017806a83a3075c00281d08deb1bd440189928deb083410589c2813f060c04f45d588960cf22e8c5d50ba211f22a4c02f0df913fe0e585d50ba213fc37a45478a9221fa22ec5530a8e152c43e439f8672009c1cf810108b905c658d830715c1041e0b8810691170b8416982249113060c64946cd805e1b32432cd4b1a45218e0a48307106921862b7841d19c1217e2d1859d04021502403c0451a5e0e2a266c045099915f61ed857c8ff333b45c78dd88f5b05343d647f39b460f843ed44df89be1fc6208842a8f470a143d1410787f209ac08347eb8e3e051c6f74727816a13b421546d78dae0a6414787ea8daf1fa414987f28b2316444448861096622422c8c59110be12b44314591895e12c44454333870201441d78332872b0e543748ca4872b0e544f683af0daa219457285b10b7216fc58c8b171c022c521cac3af072a1b643938806872b00ac1d78c1b0b221b5c1ca4591875e1b5414c81ee872b01441d783fb072a113c16685270dd21d5c5cf8d47084e09d40bd859109a212bc58c8b1317c61fe2393c44f075e0fec36c86db17261d543f88d47084e2c640bd84d1095e2c4c5f18726918f00bc1058baa8f8f0fc43e3430987de0c2203dc03b0772016c03d48c38416200e10a8af884330fd440140a3808e028a0e2c2190389167e2dc859e865f020419743cd87660f32452c4e31149219e1208e188a1f143c43347dd818234d2111c047044518f61fc87dc8c5b06643164435883a18f207ec0fd086923060148928917f10646e84497883a320a117c497045d0c0e34383029167099c70448af87c234da387c247173918c631883e68d9b329438786cc812b110c63040198076146c110838d0032025432b48a98bee1132453cc07099106962388045088e0bdc5e481a5186522962358b849143015c33c841d01d7168c2ce82750a4e03aa36bc04b0e961b5c377806f0526373244bc3c5183d141e017820b00dd0c46283831090df01042664867838e14e43e546cd8d9a082c12083ab1a9e074a432c20b1b8520ae0178d511b8120a63a180130999209e134858690370c3414348198b3a0c34627481789e236c22e4c5d50b921132119cbc5046631fa40ac3c11b61204e0228df290230f045fe467584a619d2407c3a1101736fc646480985a60a1a403c7451bb91a3e35288068d171a3c34a868b1131201e34f88a48e4309dc3908e1084ff111c13f4805830632545c78d468b2711c40af84a089f7164c10084fa82bb11ec0ae48038cb233e2400c33d05fa160425347ff867a160c3fec43b19d11fee697822c8cd3097c13b86688ff310742d042a388ee020415147f784d6375a3facd6b17e51fc637387470e2d))) (q (ReplayFast.packedGroup 6 0xa42d4807d07f60fcc52a842709a22e3c5648a5b0bea15bc0838a278f7a175454643ff8b5216e43ab86d514661d54014816507f60e045318a27020e0ffa513c96511f228d21ffc2fd07e61d8403e826f0ade14543de85d5151a2e3c34383cf08be0ffc5134b8f89a6295a546c41d119e2a34335852f1a85298e6838a5a9467298c4b08e0111f228ca513cda51abe289a062c0c50d212e360b287df0cf20f5c1f085771c2e1dec0d38c30971316944af4b858a360cec55348cf883a233a2d4c5a9170a02bc5c489bc8b532e142d480af137d2e162dc8b8483eb05240fa4b85970a16ca5c4c03d02ca02a468380bd047e2e144df8b879322257c02b8358970b059468380a9170716c45c0cafd075e042c52e401999fe09cc00c4b6799c230bc3de475b8c7608f2384c42107ea15bc37e8dc50e121e6c3ad4b1d938e255a0b9c07d02e5211e4238ca4962715bc65d4a83950a019c541420f8ade083c2108dc496230eac6a74ae599fe29622bfc57f1aa60cf428a8d6b05b30b6417482250905211e1208277108e1b9a570c28701bd2b7e2fc86d0959310746e38c16954f0cf42ea8c80951b107431587f2938f33fc4fe48918a5e1f2a37acaf90846270c37a8b1d005e23e412a81bd0da61c440e981cf0a060ad40f08aa68fe710746e28bb907cd1f162d889c68eb719942c1458b883a0fec0438c030db213443f941ed84ce07b42c5449782f609d424b42498492321a385c26d0b0d1c261fa86fd0f361f1228ccbfb198d124e13b813088cb111428c833c82630c1c232818319fa1b9c3808719092604c211dc23b079e30f2362c26903d11ae666187528abf32943ad829089eb15bc3ef4493801a08da096cbb30259101631c831686bf35ac65e42a798ce0fbc210807f07160e242888493045e157a107c56f07f21bf4210807d00ce1ae43cd852f0dc632f4448844883eb15ac23183070e1210120c3c64b1a2a10fc0128c390bb6318463540f5805e01441c08753054e1d4c07a87450c020b3207ac02f00a20fec1d783810eaa1d4c3ab8b930e8a1b545cf8d47059a163403781f506be03d410786c50e5a1c2c3c2852b09ea0f446d28463030d0d961b286af1b1928de26987ac8bf301445c987451b9a17e4166443988da10fc21c4a2b88d636123e2c26d1b1115f60a58c7482e72ff4223817318e615f43e248499aca0a4235cc56f084201fc1fa86b9199d0d661408849190d01361ac804c8c93192465f4a098ffe0f1a05cc1530171262e05489f0854f0a9415386c09307060c20581471a3125f6040847b1a8124062fb8c4885ef2b1c54a8a49168633b44f8415f82be11c40608d1505ee0fdc0d484a4894310fc2504631989e18c434248f9875e231a42bc02b10ad232e5ad85b9168120be01489008ae7145c2b9425b9612096c4f7477391f2247a365c6290bd2328a194c2df0d950c9e19383288ae715cc3b9462584861892077c16f01dd10161c084049007181c417423d87f208f2258c05b09611a561e188028d1f1a5434748af8822232a086c51b021922862098d8a8fff0fc46b941c585060712180c5e906011c9e1e18726898310cc260453d883214f2146c36505191a1e1fc87fe8a7f1a1c29f47138e2634223efc4071141173e1ea87de80bf017c2e746cb85ae1b2a400c3d7115d00661e280188f8b0fbc40044e189c21f12162c2c51c2e0bfa397c1b5094918661b1872e8a2705ac28945cb85a2172c30c496b880e19a238bcb930e8a1c5a304c60905ca0ba43038c0e929b06f4199c20b066525262df85b11701233e23a88ce8aab0fc42aa41e383b6078c013474180b61d02454c03b07aa11cc5e388a9071125064f189df028627ca194c31d0652212a306c14b0c1924f604084710f5d24de0c78d94926715bc20985a29253145c4fe491b8b822822151c4590546116a48bc40b0f751ace43087250b390ae615c848c86031acc18049118bea0fc41c5470f88161184387490d876e323a132c26505f9242e1e283b90a812426218842f1a29018e03183a8920f085464948f58042005407148b39a4a029a430c59d0402168a403c3f10a42161a3dcc3f1100d1eae1f88388889315bc2ce44418882112461d47738c92160a334c25f04ee19a4002c569000a00045da47278076315a35cc79b0df919d613385848ca331cc5e48c67185907b6328866102421484221867503d90396072813f0d722602077c4ef01dd119e23382188d731ae439387728f1f16fc56f47278e4e23d2234c3ef023e10fc22282f300b60ee401d83db07c611bc25b87ab08d2176a3c6c37b0fc1119e3cd84668e4f04fc0a58abf027a04fc43080310902199467f8727047e099c04386e10e2a1e342818ad30f722aea3c6ccff07ea1e3c1d5878d09a235ba3c6c5bf18060ff456d472791f619942bc802907ea0b3c2538d6b066d1ae609f80e501662602251c3db0d71039609f80e5094602b451244a389461dca072c4a3027e2b1c09e814b027e2184393820911f623dc55f8ad301ca0ed456188b303e22b52072cc67008e1e3462b8511087e31640724727827e2aec430813f00621c9c025825717fd1c9e1d5809100d2020c48383eb0e4d241e209884d15ad039607286b89167199445983e10d71157e21f8c590abd12de305860907410b3e16784b6920b103c1dd8d8a920737ec47ecb951761) (q (ReplayFast.packedGroup 6 0x2424226417d95522ad41488349155904f6633833b0a36239c1c741058e220752073c5b9020a2b542df804102121fdc05480af02da341c08280df01ce04f411a8a1f0232288209eca0d0d9a29b2073c0e7130904162df810902da02a40828d07027a296c0b68d0706862c5c0a082fd047e09dc65283070dce1c0438c823a820b05b417e823f015202bc0be80df030202ec0dd802d020a253451a4105820a2bea0ddc381132e259401a81bd194a015c18f418183ea286a0bec16d05fa00a40578423072215fc14582cd04ca2be428a8cbd04ca170457f4105805a02ec1fd88f904160ccc47186d30da2324c15281bf037601cc3888745030205f41ae86010a561e043c2874f0e5a0acc08281d101a2179c28242cd815202bc0b6895f01760e0402b8ca50dce0f442578af8851700a40b682fd015e02a411f80df05160b341a385b114390d1e08585b1150d0b3606f80410fee01f450a810b04ee2a0c0988a7a851722ac4ba84670b8225ea11ec8e3156507de2d8897883eb25dc0858a84821302bc2dc810903ea2b3a08cc243005a06f408c41f5821207d45ad810903ee08f4020851304ca037c57a812104d202a451c8307048616fc5308e0117960a2c532831704f2220a132c02d0176253211ec0a912c107de0208513017607dc366802d00ae0e0465286e70dd2004436a81b900de081c3628af483ef267c0a185bf0f8a264c70089c283eb037c4b98aa903ea02a450b41f587e6037c3668a810b6214841348bb71555050e01a838100ae211c1e785a8827b037c55041098b7e07dc084814311d6341c70580a903422894683813d024210ec091826907f6015c2d88e110dd21d246ee844f100e15bc5f18adc828708f40a1889709b9050e0a180bb0b7205ac58b824306ee0c1c0fa87070e061c1439b87490dd61d641988ca50522296c4de8b6f16e22d8c30d82cc82d705ac132423d815209a41fd8381047a1b9c65285b1100e15bc52e423d88c61d846af8565047907de1a381f70152289208cc20b11f20ad408c4347821207dc0578347015228c21a3c0bb006a06f4199834a83ef02bc0fb8981046b1b3455d41f7821202bc05d80570b620fec1c083ff0b7232943738b930e02357c3a983470aca08d40fb8011005a27520fbc1f71bb50ffe40280bb00ae16c41fd8381194a1b9c3808d5f068e08d42e08011005a00d44ca899909ea266a1e8c0351acd04262df8108847b341c0908521027a10ec650823c8213042406f8a7307a2037c1ff8d0702d602a45078a191c02287412181f487a3037c2d883d114ea29e470085b914ed0f4606f846307a20ffe2dc8aa087a30fec1c08d070242148409e843b194a1b9c3b083d1091a15943ad41098b7e02bc2dc810907fe16c406f84510b82181c47c8a7e8c0f1b443a282cd0a4e037c50a8aa30bf30dfc55244518152256a1ffc0df14e6037c1ff80a914350ffe06f8a9d08c6037c1fd838109a60a443aa87570ec2357c36a856507fe01444ba85150d0d0ffe06f89710a0e29fa084c0af0b72037c014810907fe1b3454243ff8b62037c1ff802f14fd0ffe06f84510522376c2688aa301be2a7403e83ff159217d21ffc56f07f2037c03e85830b0e09ac020838f0be60ffc54e44518ea61d5c5c986d5173e0a4c6e0410981be25c2079c0f302121bdc3bf868308a116a60a080bb037a0c1c36387031879146602b8518869702a44af43458b82272206fc0df068a0eac5fe43458b720d142d480a914b50d162dc85f900d2037c21183910f2217e406f85a9068a042c13784470696170458345f98b7216a405789bc8b5316a406f8423072202bc1e38bfc8bab16fc4dd45a99aee037a257c8b108ce17044cd40e78af200a445684670b82262206fc0df01ce02bc1b940e78b7e039c06f8165095e2be468385a8895f12bc2d4c5b9015229a2257c165007a108c1c883f9015202f4057823f03c2258c10581bd0a0600bc6a888f881eb06f441540e78b7e03d406f80e707220fcc06f80af0846078408385210de903d62df80af0b52037c07a8af90b3e16a406f855f0d72376c26884d90b7212bc5bf40f58b3e163c07a86b91bb613642dc8b7f139e2de433c8adf11f103d614880f5137516a62df80df007a05940578d07017a2be411f859780ae16a42cb810b06b227422d4c3fb09b21ae42134597821632944e98b9309ea1d4c14889ca81cf16e45ba40bf81ce02fa26ec5b916d112be5c68b7887ff13d4467866a81bf02bc06f41f7852213645b187df16e1037e06f85b9075e26f40dbc3ab1a19037e0fb81070b5215bc1fc80df07fe16e4014816500fa14543de85d5151a06dc2578291137112be2b787550ea61d845c987450fb6351c6ee83db02f631dc26e8687095e26e20dbc07d0b5216e401483f9020e15bc3de85150baa2a3470081b70ea60a443668af6836f16a42b787bd007a14543e881070b7200a40b28b930bf21f6c6a386070c521b2c2cb817b036d07de06f83ff0b7226f42dc85a903ee042c57d41f783ee157c5b141f787e600a403e88cf128a2e1206fc3ff146626dc2d485b90052037c36885a91c0223e457a40df82ca00f4083856f17261d146a38b9f06ba05ec13a85270a2a1f443de80df0c521b2c30381b7954e32742b087cb0cf61abc35681f7036d28ce2dc8b5a87ff0ffc05483af12bd0ffe05483ff0b72) (ReplayFast.packedGroup 6 0x383c21d8bc707ae0f541e9822102860e445508a5b16b6016415f85c10cae2d8c5b880fb0efa19e405284ce897714142cd415d82ba360425d452b8b7e2aba282ccff0a6a157c67f852b0ae2041429084971a26050c28287c9029616fc2e08ab08ae314ac67f85050b7e2d640a18151162915b6353814d0d6107b6090844b088633d41f8852103d9157e2df8b6a8a6b02ac2df8ae4842f04842258059084201fc2b783f10a4200e4315866b1b021e2c0e3863f100e085c06c81ea8a57041428cc56f04ce201a061c113018514163e6814289eb05443e644dd829a1f32257c5bf16e912663328674827b108409e42a780fe0fbc02380e68377099c39841438b7201cc4ff81430ade06ec08280730932145c65e82a6893306ec0a1810500e616fc494891b092f0fd4589445b9b461b44623443d80fe039a152c5bf13f906ee2dc843d03760ebc0a182a5020a01cc4fc89ff0abe15bc09087ff13f61ef4133841d09ea3274228c67f01d510f615285b9028604140398029067627fc4ed88dd0ade048403f842116cd06ee2dc82a50a8606ea152c5bf054910d626986a087ff00b437483ad8daa311a1cbc43f02410e4e23587f486fb005c6ef43778ae217821b9c3f50cb22c4c277851d0a1a0e0c6fc434b87f61b9c3a3875510fd061e21f8d2f0cee1ad435d837d0c3904162df810481df13bc1f7815908e2361c25280ef030d06ee03981ba856f134c230823483270adc2d0416981761462061ca2b0e7205a4061819308b50a2e5db828b0b05002626883fb14aa2e3c20e8679069211245128527072e0e4c004844f1b5205ec264431f96ba134c5b242b39bd21b843648866820b0acc18f8de90dc21b2443382b3063e04141a58b6a86b3140c29a434b869633fc321434b8fae26fa1a3c6db0e321c7218fc1050b622bf2166c5fb08990ace08281438b62050a0ddcb1d13fd050e0398a00820b050c08281bb059a02ac3eb807313760acc2dc89bc859b06ec3eb8033015607d603f89bb136e22e42e089c10b7226f42b783f10f7a18ec32d8655133a2a340a88851137106ee0398af903760acc2dc8afa837702ac1fd899115ea0ebc01585b915f61ffc11f8c1b18061b642e084d30e8a2bfc57b861b1bf9050e082814314621f5c4af8a5919fe07d2082c14300e627f403982cd020a06ec159c57900521c220ddc0730c25041616680ab020a06ec1598073054d0ace18f819700fe0dfc34085b9086a14bc1ea83e108ea11cc01482b30fe63184199c6550b050c7e03989fa837701cc0dd82a78b82280a0ddc0730b7206ec15342cd80e6276a0eac1bd006608dc6488627079e15b464f84890bca10f42e2872b0f3e1d9c323850503a90ace03983fb12b2277450383af11f2065c36885c10e8a282c2fe8dfc854f01cc5028959075e212447c42a580e627f2146c7ff0f7a0a2e332826c84df1b646cc42658ade1df20a1c26502860a2c57c414384ca050c67f826f15f60a2e6628de884df0fec3344265828601cc2dc89fd00e633fc4ff423d80ae2e4c3a2809b092e351a11ac3f10a2a1ef43fe8386837f1d543ab86db0daa306c14c8c14837715bc2ec87fe8287108c0398091016904164f48073815e01cc1d783ab06e6343460f89bd132202a45c440e7884206ec1534073815201cc08280e702c211c40a181050432170452f41bb827a0f1a0a1c07303e9047624c87bc821300944484073820a039c0b0807308e2341c10c80af0b822bfc08589c080e702bc2df80730b7216cc0828c6707ee039c0b080410f5211c41fd8b69128a329428d833b17260e3c3a9843f0bb6109c2e084d101a22dc206fc7e509c6063c6ca80fd114d034632584a480e70414073816105fa037c2dc8109037608ec08280e702c20fdc1c8802d02861f942718c05114a063c6ca80b701fa132421d833f051a2c5c08e81031a1e208c369827b00e62c1415a80d0828708fc02b814316060d645bd41bb950a08f44bb41098b72037c550839100fa04141fb80e70212050c581810b1399050e1fd89bd15f623e4016820b0da21b5464987450eae21f2084c7e518be138c0c780fd17c504160dd85b90212050c08281551a0e2d6a0ddc143020a0eb40dd889716b106ee1d683af0756307c4e14143815e050c1b981be8287041460f83ab037d046602485a8820b02bc08c83af069604641d58041045a0eb41d780df012216e44b88105037614544c0851315f2050c4d041bb837602ec4c3410582aa0bf411f85030f422be44e78ca504d61b9c08289a0837f046407381551a0e02a40df81f58b72296a0dfc5b90232039c0aa8d070b6232945c98753052217045b781551a0e06065b8834916c504662df81f501ce02a40aa80af05fa08fc08c8b83170e259a08cc1f50b72039c05781550152010406f811912c606044b2411981be039c0fa85b9046a0554054804114b6144c0df8a19023228ea11ac1550152010451a818115f107d62dc81f5046a16c40488b80846b07d40578234847716c44ea42358b6226fa0fac5bf046a07d411d86cd160108ee07386b9052217043668b0306922c1a0c0c56f0a26060211ac0e702aa0bf4057809101be07d44e2897704de06ec65280b717260b243a98291139907d6073815505fa08fc057804107e6037c1c88513037e1bd42cb8af8837f15bc0c0c04107e614543de838f0be6))))) (q (q (q (ReplayFast.packedGroup 6 0x140c3c940d5918603cc4d740bf90ee21ec195883880bf071c021807f00be18fc0f580d501ae036405f413d83d607f422e40dd81520372082c33d10ca1b8a07dc83d0a9620fa079c8c3041a263a073c3f9067a1b8c2f9862b0cd50376056809c81972eb4342819b0f460074099409d801227c2039c2e10e4a0c32036c521110100661218b0e801316e403983af0286027400c810508460e440368791019601b401480dd020a344c00485b116b903761c88423020a00643cb8d1307e20484004833b127217046c0857316bd032e0048b5a80db01b401480cb0b66041428d8009024216c42e0894b16ba0d7c5b940cb8b7e01b406585b116f9032e2df80090032041421183910b8616c45bb406d80520024039801902860414211839101ce04f40368b1701f603cc2be406d8b82041428d8009028601cc0158051075e011c1fd838107e215bc3ff8583047e037431d8c1b19b21b8436c86dd040e0a7439b87450daa37f403685270ac20bfc0f581b90d8205740a580cb0669057654d8b13154904f608280e7028601cc01585191c0e03ce082851b005200240a1807300a20ebc023801908460e4436e86d5182a081c24188cb01e6296a07dc0471552286c47880f387de10f2073c5bf00320414211839101cd00260a18073075e02742dc80090b6603ec082814301e6054401480090b62252c0f68b1881f7050c079814d001216c455140f38052002403983af07f6050c23f8051020a0f3463a86d90dba06fc2d885c10e8a1b54213858d1bfa3054268844f0a4e081c5b5851b0ac229745b78b73063e18441bb80fa801316e403983af0286002404ec221047a306a004c0090192163c03983af0286014404e854301e6051c0a880dd037e1704148818115a90376082851b00e60fc409e80dc81e701cc1d783fb028600ac0288c750db21b740df87450daa0a442c68dfd182a01b40f9821301e5027600483910032041421187970b35002603983af07f6050c0288105013a146c0ae814d1b3228dc3d686d90dba1b7c26c8b910e8a1b543b18dfd182a149c10385610012296c5b8837f16c500260398143020a146c1d7847f02420fc42b7843b179617b409e8583057a0024335415d813a0574082851b00e60ebc0a1847f00a2051c0a8817507e204f4545417594ee06fc2e0817c82bb01cc1d783fb0286014463a86d9037e17043a282911bfa149c50a85f9153902761c88073028600640828423013a2344073c78916d10276082814300e6027423f852b02420fc42b7843b100e08fc1338c1b06ce1b7c2b68a190ec60af204ec391075e0fec290852b146e23443d68b7914d2136420f819716fe1dec33c83e10d6501ce2dc810500e60eac66480e680e716e40ae8073013a00640a181050476344c0fb82451aba1b6438b89be82bb16e40398143013a006408285c101ce148424b829316361f34689814b12f5039e00c89bc80e701cc2d88019137d01ce2dc858f003204141fd802901ce109c0ae8073067626f400c810502420fc40ba88bd068a15cc6c0417580320414211839109b20a62039c02900320414211839100e6136414c85bf139d05760a18019048a02740ae80311aba162c36d834b137104f61338bb681cf1ae404ec5b9020a011c00c8029013a0fbc09e809d0052041421183910032170c29083ef0b6217044df8b1302e902760828143003200a404e89c5068a01cc45e89610f8a04841f88543067615cc0fa8d81006225ca04ec029003226f4082812108760fc4290814307f6039c36d8755084e136414786df0ec6006421183910b620a644b8809d137e257c15ec56f0dfa33bc2c1429987e2048429081e10886112c45d89c1137e0cec2b985da851f16e407386db0eaa0414023801900520a6414783ef052604f64b288c500fe16c42df89d5027a273a14cc3fb084e006408284d9137a099c14c428f851e099c4e242998a42201c2c2856f0cb616c44eb42938a421262147c9c5068a14845e040e78b72039a0d2c1471301057600c897081cf00640a1815d1c4e039c58b8151029605144e28977034a2602073c391020a050c00c815d1c4e00a41228d5d01ce344c4db80190ee2050a073c3f1008e108c28588ab12b625b4040815112e6039c0fb415d805200640a1810508460e44149828f12ca23142d8824513aa35744bb8791138a051c4c08ccd02ba0f5419d851103c10a3e01480190286041421183910a420fc413382451aba0a640f681e10ffe0a3a14cc1051992006421183910b6228244bc42939c4e050a147c5b1119108f614c828f03de1b945cf4221828601441d786d90dba2e4c36a8b9f052630520bac969119a337207dc197083e131c40184c880e716fc4e1405987c208f200cc5b90b62016400c85050286041407d849b02ea01cc58b8145034a2b52039c44700e604120bac05702860fec2df8221155d03ee02c8505020a050c0ba83c5057a03ec15f43c5962e05445ad42bf895e050c0828147022616543c7417580b2006402b850502860fec0ba8aa9044300c47088b951c0d05d60a1814d154103ee28d83c504420afa02cc1430f9a006600c850516dd0066282810500b20062039c11302e9016624d859a80331414082807301f60f4c00c805914b50f4e2df80ab14d103ee28281050976146c1e2822101f60af415fc1130f8103ee1e281050a36) (ReplayFast.packedGroup 6 0x7b651781ed15e5066e01b819a8527125c59f42418482090c5714187815e061a0dfc1bf08fa10cc2a3422784da16120c3c3f119fe0a4c0c383b900b6106408f846918da14f425b843f0f5e0c7c240862d04da0b1c14387c705a2089c36b42c78c9e09b46c74187852600ec67f801105f62c944898915030e0b1a17dc919007633fc2bc8029030e0bea195c5bb15d90bee59b85bb1661061e24b837309de196428e81870f550a4e67f83f105260ee402d811f05e631b429e851d085a113417d811305a2089c03d431f97a601ec11382d708b10bee1f882f3023e0ee402d8c6d0a1a106425b8901085a14f401d8cff1796044c03d822705ae0bec22c89111a9619fc40688f485270a4c170c011163d0b1e2de8b2a857b16fc59c429380220a4a14cc5bf15f10a4e67f828f8b7e2cc2109c56f1b8a0fc467085f5042509fe1fe8401148508f63aa87610869088e12181490662024c3994217860e21a2109c4730fa2346c2c1420d81ca1f4c50741098cb61e3205fc28f042d02762b7815908e202740848d14813b0fd40ac84710446160a008c011013a341c700816d017d02de0a489e280230044106809d047a02fc1c880b707f215bc03e841d07ce11cc6e288cf020e00f4054836f17de289a05bc0090022083404e8107161e08f405f83910ade02a4121815d016e084c1828ca504ee1b9c38c8237037a2bba109c0c102ca00f42ac85df03460f6c23d84791b8e0dbc14c8cfb05aa176c2978142816f00245878213135a1b34579409d816e027211dc47b0352322206bc8cf17de2eda008c3f504fe004423886fd02b902ee1fa82c70bf6197c2534011847602dc13f801101520572008c009070227644f3895511aa278c028802f0e1227d462386d3037a090400880d70176277a11dc27f016e08ea13fc0b7057a0a4c00489f100ae101c004838104fe2bbc4d480ff15290afe05789f0857b15bc1fa80b7013a01f462f8009168602dc1fa823d013a00241098b0f0cca09ac6c742138012084c0f6c24303d9084e109828d8482124a109c009042508f605b829283db124c55c417584d60cda07fc02f00d502de00480b7047a07b40ba8a49001215bc2908d1303762c3c07f8a948447197c327870d1a2907e6072814514e105d60f68009149202dc67f8009048a05d20fbc0310d1107b605580b682eb2bbc019800902ea2d120e6ccdd0e11049613687be816f00244d481250012014405b8cdb07622d1205bc125039a02dc0fb80830ade0a32092c0b703ee00241c881250b862bba092c083001215bc3ff87bd0cca09b42b787bd0c9e197c1cb833b12421e9a05bc1ed08fe02dc05f80091bd21b7436a89a90416014460a83ab008a04920f6c47f016e00241118a49057a22dc45a898f03da07e215ec00914920abe015829d998a381a110c22118fd088e004847f017e145405b8aef08fe02fc2b784211b8a01fc19d822307e21ef463f8ce10a320a3c3158c9d08860abc1bf847c84473324147855d04450a66060815319e106660cc8602851f0fc43de8121044318ac6c040ff82961f32035c20b1c2203fc03586e8841b00245a080b7841a02dc05f84dd00121ffc67f823f12de331460d420d8442002411e8a49016e366436f87630dba1b540a680bf0ade002403f8421051e108403f856f04190a3e1f885150f7a338431d845f091a10ec1c389a90756231a106c7bd19c20834577423d99fe02fa09cc8cf0fe502de11e8293013a02fc14c8139016e015c20380090702384437383d10176084e366897e827302fc7008212816f02fc14c8e010ade084c0aa803500ae101c1c08e1104ee09040de86e700221c6405b8237060a0a3c09c406b8e2601aa14cce01001229f4366896e851f145419e842f051d0a4e057809c847b002411e80a914910a3e28a87bd1a360cf211ec0091316276211dc009015602bc4ec421799c21ef4106c865024107de0048b4082fb0524183812d830604b206ec3f1176d02fe0048b4101ba02fc106817d03ee0e4466480af078d08360048925124e015c2038e110f9a1b9c0a8814d0db62c3c54c8de903da2be20fbcaf900121b3405789ae817f08340fb83f100120e4410b8107161e02bc0b283c71b6a08a406a81e105fa20e42c0887b017e12140da8878842f083402081f701ba002405782168443002454a4217842e144c58782550d9a05d401a896e842f015c2038009131e29f41ff8e10841b03740fb820d0139084e0048aee841b015c20380091c221b9c36d8de915dd07de2b781f704d2201a0fbc0dd001202740fb81f989ea2c3a0fbc0dd013a00243d8892103da1f340a68a9483eb15bc2108dc507e21bf46648521024214641e38583085e19f42f982170899074e62a84fc838f02ac52440dd80122d1406e8009149200240558245199626a20dfc47d09fe10dc013417d82fa03744fe81bf0762255a0dfc09d0ade104c1f680eb0fb61b440e985830c52071c35580911c3e0d7429385a1037e11720e3c1c703e7146464e812083a70274209856f0fb61b4429081c793d234444ab41bf83f2050a0cdc0810182009a0c0c6ad1b1905f6059809c82eb083402b84071c221b9c37487110e92074c2a685448287206c2d040dd82860374058815d801229220a1c0dd13b503ce0408d3107cd035e004839112aa27d44f382111a2200bc369871103a6)) (q (ReplayFast.packedGroup 6 0x3604319862b0c72168c14382d306c6187435b84f30bc61a4c10588750b7e05c20c2c419030a18cc31588610b460a1c16983630c3a1adc27986930b7e2db20c5cc710a66056c0ff8142830b10640df415b883214cc22483a90c66234a0a2c15505f90496026857900520292084c14305ce11642a340a5883215bc6e2807d07f2341423c804101e61f4407386e30be6062c226808b02b60092045c4190a7214040e48142809f02a402640258832371423d866b09721e2c29c85010eda168401280a502650136026804f15dd021e12b81bd0e69013e027804d05c1013e4148293048a00cc0438187009a013c019808b01aa0fd4332856f0dc21c5414f408b8066013c0268187161e098408480d5045208d40bf814501161b640c285bd024a294c5cb8b52830b29345cb8b5082ff24f45634109809a2c3c130804f030e03540c3822902fe049403f8067009a2c3c49e83f502120a145e8826d10d216f43bb417f87ea1bf4236846f0a5a01344928d2f0515013e02689f1030e013c05a415787e208842c1404f87e2061c114804d01aa092c02789af1356055c4bf814702fe00cc04586e10e2a0a842de89b482ff0134587818712fe15bc2de82971369055e0c3804d01aa08a4125804f135e22d40e7824b0309013e026804f1681042603f8419186e35540ca8630809f055c0bf81870452013406a8295063600cc04386e10e2a0bbc1f88109054a074415b85bd1262013a15bc5bd1599074601980870dc21c542b7865b03a2160a084c3f10a5a01fc2b785bd021224bc56686170bea160c2c3834d028e03ea152c033010e1b8438a82a10b7a2d4a150c56f0cb60a7e3bc8582852b00cc04386e10e2a0fc42b7826d0b0e0746281854882af061c0bf8229009a03540c28157039f15bc20c852d07e203cc37e85830cc2196c25c86170a7211720c2c033010e1b8438a872307e21bf423d8061083201345878cd504ea0a1418a826d10d20fc42b7829f0b0e140c18e81d082ff01345a2404f84ae306c3708715006606f439e81cf04ae306c36e86d50dc21c8c17d8c15052a05ec0c2817f009e0bb461b86cf04ea1cec14f85bd06b50a5e3c5830704da2f444344293809a27c20c5c3f1031506860258982831703cc19984b8809b15e4014804d0342062c14c428b87ea15bc14542058022061c4d2418b830e00440c58205134908d6033826d0fd1081602685790052061c1028234846f14742c14235830e02d4026818b07ea061c29686fd08de11b42df8579005234bc24b85c113a5062e02685790052061c0c582058e1202d20c5c2a5009a062c2bc802903431c240c380b48317062c00881a107662cc20d0c18b009a0fd400882050dfa16fc0d042058b7e11b423785790052247469785c1052506860d08a4483ab16fc59d418b830e062c05a41cb8ade37141fa83e71c0a1e6c24b418b84ae106403f804d0af200a42b7852d03160eac706802f18361b8438a87c3199d062e12583f50ade0a2c281820b19ae3362026c04d00222b9c0268829053101362df804d031608d20d0c04b19b5062e4148b58809b061c02680b482730ff40198de904ae1b6460183ab0e9a0b24647404d846a013409c85bf08c2134c0c58187137504e6026846109a60ff411a82b70066062c102813883170ff403084190a66384c22483a9075619bc2278821084d04e611a82b7009a118426983fd095601fc2bc813904ea0a0c16383ab1c1a37943db81cb089e37a412b86e10db21b7c2e087150d921d343b182a1096a17fc1cf8045153e05340ea413989a60ff461b817b052e0eac6f2844f064a1da436d8de8809b0adc11a85790052061c2df804d137212f413a813909b2062c299837f138104e601989bb1c260eac6f482570dc2300c36483cb192101362df8235056e15e4014813909b201343cc818b8a5a065c5b683370ef5013626c818b04ea1e6401989511186253c6f48257037a1b8421287230e2a1b2414a8cd9053e073c11b82f10099062e61b8c7102f6062c4618adb084a0bea09cc235056e16fc0d084bd04ea0cc413a852d00fe15e4014856f058e0eac70683f10bea170409c85830caa2db20d0c235056e16fc0d0827516c20cc670983ab058d06860c38c3718e206a40d0818b0452230c56d814710750bee0a384630dfd0b1e01981bd0496306c60182c70dc10b2622784b4858f0f2c64b42b7846a16fc41489fc846b08d40088b2c846b0bec16385790052004415b85bf046a136416487ff165e2cdc084826c859301fc2b7891d16762cfc1f885f502121c2a11ac1870662108403f80110ade0d146f486df0ec60b241d58ce108be08d2164cde90dbe1d8c12b820b0066108403f856f180633641e4800b1716140c1f887bd066a18ec0a68151028e121c21d838f0f9e005c5488a89059229ba1a2c579005200442b7891d16760fc46f485f5175a1b7c5628763195a122a19bc10904da173a15bc2c7030e0cc4008856f066e2cc414b83ab1bd21b7c3b182b6866f134c1fe8033040b0ecc102433599c21ef422f875085f700444f78b2d0022061c4d2856f066a28fc6f486d9172610042e08c4d04ea0bec59743359bd21b6c3aa86df0ec60a442df83ab066a0adc52243359bd20ff436c8b930f750cc600889a4852f134c1fe829680a7014c1d9884885f7099459b41878156061a163c01113dd) (q (ReplayFast.packedGroup 6 0xb4c1b0887306ad01261aa835305f221ca01ec025030e013400c80d5045215bc197807d00ce0fe46828b0f007a25fc4d6804f12ba060c2028c3f10ba09dc4368bd506da01dc2a3403d804a2c3c02680190ade0cbc03e8067009e07b400c856f08320134027807d07f23414197860900920094587846d08de019401e83ab0ff605fc0a088ec80cb00642b7804d00fa0fe4682832f080a00945878025009a00640c380d5045205b441a830702fd01263ba8172808309dc029403d807a05040858a12807b042c5114019809a01f41fc8d05004a006401e826b0c7a019448f80d6807b013400c807d07f2341401e815b00c205c201ec4190ade14cc186807d07f2341423b84790116007616f82dd117d00660c3802513520134092802500322bc4587818701aa08a4026807d07f2341400e8ab902922ae4587840504860c1c065401d803201342bc882f0149006600e804d0082013c024802f004a2c3c0c380d5045201f41fc8d0508be10642b78609080a00644678473007a0eac29e891105b620cc3da88f311da0a1c3f68118807b15bc304804d004a2c3c03581bf021600f200cc04d00fa0fe46828049080a061c027801d004a0354114809b0a06147400c83ab03290066587809d003206f4121882a80332c3c5118019042d027611f80f50079026e4518c5b067900f6046809a803b0134020804f004a106403e856f0c12007401e83ab123e244201ec04d00fa15bc20c8609004a01ac08285f501cd0076026807d07f234140248187009e00f42028041004a2c3c06a8229083215bc04e83ab0a7a0d0411684ff0bee10bc2c0847d028618cc1cf85a307460a1c00e82d306c60b0430e808d01c61adc19081b30bc60c9c438409d809a01f41fc8d050ba200f4202856f0832182411f8025161e01ac0b2809b037a20ac28181568137292c4318a22809300940c380d50452013c0268145047e01f41fc8d0508ee0094587809b05520aac16d82dd10661ed44728923050e0124205872110da0c74435409b814a0132035c10b11c9014e025840b1b821b9404d4025809a01f4008856f0af200a4012806700a601ac107817501762bac5168ae3013a2adc12084928177061c0298011134a0094026806b00a600440db85790052083c28a8497017502762b78025009a01ac0ba85790052061c28a87bd05b2027205dc10b02f901ae14c804d004a15bc0ba8053030e004403585bf134d01ae008804d004a014c03e8067009e01ac2df8b0d16762b141468a4480d70044029804d00fa0094033804f04fe061c2df816108e200bc1148b0d148a012c105815f152602ec15a87ef00d5014e026807d004a019c2bc802907f215bc20c8d0508da014c0328dc50622125a029c299009a00942b78175009a01f42b78025065e061c02980a900ce02f2029c04d004a15bc0ba85bf0ade1064026857900520094027807d07f23414304846d08de014c1d587fa80a7013403e83f91a0a15bc012832f030e15e4014804f080a1064304822908da11bc0338053008234bc6f08497045e082c0858a67145229ac26b830710e9014e0858a3a804b01340088053004a09ac0c281c90ffe2be20e4c63d0655061602680250c7a09ac2bc802907f201f4682818501ae0192012c0530af200a402683f900fa061c008856f004a2ba447f898d15c606140548a2d03922bac20e8bad119e0f9c55b847317de09dc18386e304462a3432a8aec8393012c20088d7036e0a420c5c639062900962bc8029009a0fe40c58bad030a00940b841bf9a5e03720c5c04d0af200a40c2808b804a022c0b8402580fa0fe46828061004a056a0c2c0530531035e1fc856f00fa10741f384731b8a035a029c04d00a60496020851280cb10642b785331031014e0328205009a15e4014805307f215bc03e841d07ce11cc46781251b8a2fbc3718a8d0be60cf20bec5c1148d049602685790052014c03e80650022010409285bf123a05f4488412580220194027818480a7013c032804d030e00445848053024a2904686817d8756042a092c04d002215bc28a8d0d0f7a0cf41d5863b08760494091c23d0521014e15e812304fe07540c2804b00a605f4562412384fe00bc1fc8145047e048c28181850096082c11c8e10830b16fc5224123805e078419e822d08760eac092829102461d5c461814f0daa370450841258216290a065c835011a21a2032c04f009a032c032818707f22eb40b885d48197061c026804f024a05c403280bd817a09542df80ca82e301f41fc8d05083215bc0c5408b80fa0fe4682847908f610642b785331b8a20645f7808b0dc5032e4b189cb09262612045c655011612e205ec5bf1341009603e83f91a0a11e423d852d083215bc638853317de0a146c486e308920c5404680cb00fa0fe4682808d0ade160432a802480cb02f4026807d00ca10642bc80290082084a05ec04d00fa0fe4682804f00ca11cc46784190af200a42b786091a5e022c553403d807a059405e4105883215bc6e2807d07f2341423988cf04ca19e42ce88610a720a1c2ed83630caa1adc2f586e280cb01341fc8125009e01040b8856f00fa341420c81050a3a21bc0c2806502860e740cac6f1068105c620c856f1b8a061c026886f045201f41fc8d05024a174402785790052055c28e84191b8a01042e8807d030a01940a1839d0682) (ReplayFast.packedGroup 6 0x32dc02d84430a1a07ec1d38d5905ce0c7a073c01f01c700445a48001038d03862d8855e800309ec206856b048a0d1c33986e70001032e3d98088813f0b7c16e8db8800300045d8401f8196027c00f80d980122cca065c01f013e032c07183b70682035c2d940cb8196027c00f80e30b620edc1f780e116dd032e071809f01b227fc00f809f1182032c46584610b62039c4a28afb16de10642998831033e04e2073c3b7008e146c1c680d716dd038e00f809f0b35036600f809f0196134c5ad40d1801227ba062c7dd0189027e2dc801e804f016c218842d0962009a00fcb47003e00d2029c33903be03a2024c10513e500d62da8b44803f032c06c803507e601241db822d0682035c029816d087e16ac496892b16aa13bc00f80d118c1014e07380a900a6038c04f40e78b5626ca04fc5ab14a1014e2d58b4e809300d406c80cb009226a404f8791163e0fcc0b68465015205ac587825d183e0eac28d8b4b1242247c5248a9509de0ef413b802d02620c140298ac70b1235f410380ef031a069c1be82c50c69027e58f89a916820144054870f1491012601a80d9019626a407d8aef02da0bf411f84650152039c5958913122a28f4024804b0b562ca40778ac10ad206f413b809e81f7039c07d8b2081cf02a4073815c81f702a451e80e380961c3a01ac03501b202d43cc864c81c31d0c06b87e2806b27c406c80351352038408a86d9172216ac48f892118ce146c6398b49054e038a070c0d91352045436c8b1f01c2032a01ac0d9019600d408380fb163e27c408a86d901c303845a0410792aa268c4c78de900661b6407089ab020e31ca01ac0d9135227c458f81150dba1b541c0805115de2a54105803503ad041e6f483590dc104163348a4a81f72ff41d58aef13e226a458f802b022a082c0288ba681b302bc06c40f58c76053c24640e78b4a2bba06cc0d913e1038e5a5892105ee03bc5a440d9819602ac06c8a4881c315a40f240d9881619a206bc3b70a661064405890c81ab2f2c03c40cb96c616e45a140bf88b20b5c17181910bba22ca052c66d179e3192031c01f0f06106c3fa405f836a007201cc5af0b8200445a4401983162f4404083e68023006402f80390ade0cec21080630af20044065807f1b8a029405f405f80be00e205ec3db1031029610781cc813711ac45440798c16240203ac8d9007101960408202806b00d4389401f876e007a02fc0191c0233fc05a404984fe2c8c2058a3c8073018c00c809b00ca19640fa801919920eac2b780650a42048421d801100c6026c32c8807008e00e4357863b00d60f7c20e80e300be012406b405f8032017c0714049860204f45f280d900ea078a01cc0190072012402fc0791991012600c806500c6026c32c81f501c500e6031809b00ca006401c865903e900e602f856f0032019405280d50022018c04d865b0cb218ec07180e70242332421d83ab01ae00e422e813d03fa01d407a819b01c2009405e85bf009103d62e482c305aa242a073c06500be00f2071c56f0032029406a80b480bf0294031809b00ca196c00c856f0c0a1aac071803901ce10843c588610b3a07f42a081eb00be0bfa073c019014a038c01c806301360194355865504fa18740f582d505a607f457040e380c6026c03286ab0c0a15bc00c80a501aa196c05a84210f1621842ce81fd0a82017c17f804703d5035e59c8b2502462cea06ac3f9104d032e0148912817b27ac55e8147161502761be80d90599026e2b780a50139019e05b809a80cb018c00880bb166d018e00c857900ca02f442984190a661124314856f061a371428b850f00c60ca433c81e70ac234042f48de3113a176a031c4190ade14cc18684491b8a145c638850f1b1a06042f786af0c42019c10f81e708aa018a05ec57910a601942b780190a2e10642998449061a37147008d910a1e02f419486790cfe079c2b08d011bc60ea4229860f038a02d205ec0650ade006428b858307b237d420c853308920c346e28e011b22143c05e8677016a14cc20c8061038a0ea419c81d90ac2185430882eb08aa176a05ec4190a660c3434285d30b8e042420c8533061a01840e283a9117e0ce416b81d90aad019600c8cb700c9028e0d6872e80d7186403540658032029406b826901460fd424b856f037624f42bc80bd05a20b7401488d500ca172c1158583161e24940fc80cb092a0092065c01904d20fd406540bd814a035c051856f017a0fd406a865f0b05035600c826901460fd428780d481af028c2b78cf2817b0b9405e40d598b2032e37e80b4817b10642b782e90a5a0a1c2d340bb8b7a17045a240b78d3a02da051c0190a42028c1fc8dff003102962908018814700642908019196e0fc405a80a500fe1064315856f18c600642878dc503e619540518bbf024102de35186a9113102962b7809d87e2160a04dc09b113e1a9444a409b8d3e1a7434b88928117223c446869b110d01de30584da80cb0b74032406b90c20a1c2d140678d7e19dc65f406585a208ac156404f80922c3a026c37106da168a024c6f9016e27ca01ec67909d21af2012c0fb0aa6153c42c401d8d16213c34786971135006601282e1009a0fe403e856f0832341400c806708da00f42998449061a00740e5403d809a006403e83f91a0a11bc2b7832f007a041c13581770cca1cc402483190092)))) (q (q (ReplayFast.packedGroup 6 0xfcc03e88cf083a05540c7813b08ee24dc60c8135180e0c5406384cf0a46375407e809d00a6237a046c885011a212a061c3430185007e2db801e83330fa440a40bf89ce0fa420e80810386063c09d84771b3e233c60c81990cc6055c00b80bf01f9067e20383810e5215943ed4157882613b40ab40d58a6603520cdc0a102af0fbc0408d87030215d40ab417589da0fac0ba419584b206f4128829b1a7906466c08812831b08c4688418b848a332a08ac02b022a085462a8dc08073104c33c84e50071061e209853307760e842ce8dbf195d06166f68caa8303020423883e6807712fc01d417d8022056c1da8173027a15bc2098dc507da31cc223850d18b2127c32c817e825710bc0be411d8022104c2b7809b023a04aa0bfc6b300e636320becd1b046e1132057c3eb015d029631580a480731f7c26283e10e9600e42654095808a0fa41e0881d012a0e220bbc57708a105d623880810882164a0b9c045024d05c61228794800b103414084b304a6001205fc3b507d237cc05f838a82db11e423d851f1b1105962918c5282c313b41f5842a80ef133403b40a5808e02920a2c5d3028903561da80d4817b0f8405e406d80da004206fc0df1b1d057e06f8d0482bb24cc008415b91420042032c4b700c9055e22288e681e70fc407940c582a603120a2c5cd12f90276218809c82870b5c112414189e2310a07bc0f711c504f628e844b0f9d047e2d5811e81c702cc01340df87da004206ac40f074a203c0098df2815f13ac329409b8782145446d408f806a023c05880b4811f27e401ac0d5006a02c404780d902da341c04d81170dce1c6443380e6813705b4057809a806b00d41d580d5014613b40a28d8b07ba145465e814e807f103c2154035806a050c058803e813704f40a084670b5e038a01fc0d902da038401f8d0702ad00fe070803f0b5e007a047c5ab023100fe0b683f7114a30142f98157007e0d0c047813902b6037c04d818f082e301c612882482b7045c37387190c4a04a20abc8e301cd050e06a81430145053e2d78a02828700d40a189da828b16ac4ff414392ae082447189e8801300244a04141801222d209ec009116d04e60048b0e826300244fb412980122b1a091c0091241047e00489b0823300245a3411380122d0a088c009152d04360048a94821300245a44107801226ca082c009169503ee0048a7081df00245a240e980122c7a073c00915dd038e00489b481c300244d440d98012292201ac0b30069035606a80b101af16b44fe40d5801216b45a240bf8b92035205ac0091681028e00489f0806b0afc004c0090846009a014c3ef08b2130425040098b7200a406c80090052108c008803480c714cc41880d7003d016e10a80e28053018c2cd805b00c600a402985b280c7108c008805b10de038202dc423016a016c03080630e86166a031c5b300b7018c211805a80c7018c0148783076e37942168423002214b420d80be80c702a41f884230022018c08680e080c7108c25e80290b62018c00885bf16d60edc26687b71bca080403b888b0511018e296807f00c6028a071c02d0939035e20e8d4281a31b943dd40c387ee05b460288a509c611ac03e841d182e238406184e08197051c56140c387ee01f462f8575083205b445284e3180a200447084531455028e030841b097a01fc2358bf309f60ea4229852d0aaa33d432f8481044d026e0c7813681130b3c252407b8be231fa03bc3b70f0614543ea856280330c5431b801880a70edc116850906820fcc03e890d01ae233c03c404f9a921b6440f40398dde1c6a01bc1af00a5009e01b8039004d01261e483cf0ce500de01b85c1004d00de5a385b7004f02bc01b8027140600440558a5f00022dca01ac5b11669009e0138037006a15e4014804f0092016e00880e08093016c20b807709d20122027c03501de00de0448035004e013c46080d916e2105c1dc805b0746115c608809b00ee00dc1ba859f0a6e086c088807a811300d404485b916e1022601a8027009e230408980d900b6105c1dc8c1100f60e8c03b8457006e0c2c17983d506ea086c2cf40598b562802027c5b9006b02bc01a4049877e1d040248c9a806b27c407180348093115c22985310a6e0de4324853e806f13a41dc80370a7a044c088809b033100d601a89f0806f364433c805b09d20ee403d8c6d0a7a19c422b8378806b2d2c0558a49006a00045a44035968e01640138035006d00ee1cd859c806f02ac01b837b0fc2197401d403784be0d240558b0f009e01245258a230e7205ec01b8a1303ee1b8436c86c9172204a2024cb0f04be0124044404f961e0d240fc804f006f00dc06140498db22e4437086c904be0d240248b2115821ce40bd812880b32d1c0138059006b364401a4059869202ac02c8a4f164e2b2c0a387cc80b3071c4b58b1e809319e42748407019602240bd86d900b21dea01dcb4d1642292c2038048804f02bc00f80110146034407380270076280a068c0a301a2028c4f840e7822603a2051c01f01ce028c67f801101de00ec4a440ef802216c40048b348147039c00f800919fe028c013828e814733fc008811301d216fc00485b1167900ee23483f119fe13bc32c8219014606ac181807a804f0fc401d8cff0772047c179805b0a3a1134216802707be0e8a074c3f119fe0ee408f82f300f6) (q (ReplayFast.packedGroup 6 0x15bc1f380f30256236a034c0031b321b645c9891680530fa40148049000601a456a87f900ee2d8a034c3e90092000c0258031003e240c03b809280530124664808500521b645c980e5002e000c01881170126056c05e856f035e0054034816d011308a42a8408587da016e02480768053039400b80490006366427e8cc9019d005e024800307d613b402d808501a2029400b817b01321b9c36d802901122b52014c003010a012402d80d1014a005c0bd80990dce1b6c276847102b200a40b182190afa2c642d78b1a80530214068804900b602945b78017031205641f584ed065a0284040800302f6026437487490dce1b6c0148439018e103c59980ed16d21e9457d860d162e16bc0578b70818f2514315816501ee2bea052c4ed0826056c4a2819b15a9005e068808500b613b41f580490006012c052801715aa23f4044c8fb11ee039427e823f018e2afc0b786650111031e3068cc91575005e27683eb01420cb40ac8137106e0dac3178017018e0ce41c580db127e34bc5b140db8c5e0e540a580fb02c60cfc4a2859102ca036a07dcb17121e34ba052cad716de2d940b18159026e20dc58c836b06720292068c08509da0fac02480030062007c068832d0c7637ec37086d90f0e2e4c129809902f620dc00b838b0a0615ec07d8567129503ee1f58837002e0e2c06384ed065a04dc3178d870be602842ed8509028502666378099081a2d92068c01f010a000c02580311206024a042c04909bd016e018813f010a000c08d80490db22e4c08b80d1003e016a068c00300921fe436c8b93022e046c27684df16c6056c049405b89be024a024c05b078201245b4801f000a2daa02dc003075600c410a8dc10da61b6c6cc86d100b6045402483b5128a250c5ad8b3316de1a340ab816916c5024e5b287f915ad012602483ab076a0f04001804b012603ec0838407042a03440f7410b882615bc42b410799b62b9a07dc0930062020c07d8b350a320854584825b1b82052c0e940fb8062101c0688c4681d3104c2b7821510ad024e5988b6b082615bc3ed88570db2230c28c806d162a08fc0a584fc80930eac00183b50782016c5988d691b321f345ac80e5029613b40b18b148007049c0598093024e000c024899d029601f6041899d0f9a1a54664826d07da22e44df841301ba01dc0ba807c8093000c0938093133a052c3e683990d2a33244c8400381d210ec09380930062091413b8003136e053414e804900021a541658193137d000e093809309da12040b189b91302039400140e98126049c04d89bb006203a42d689be81d3026c4dd83ed0b7a270440b829d0d29034e0a682b88127034c074858f012503a6069811901a6007c08440d38166034c2d589bc81a726f4061c01f137d02960a583948127009c08f810680df05340a380fa801b0364005c00b0152028a005c1090b5601fc3b9812302120464052841f0186039c0908393016a009c070802b048a09e4090843b19920eac2908047068e381c36986e10db21b7436486f31752002c00681b900de081c0f481eb04ce0ac409c81510126034c09481c30219030e08488670d921b8412b802718360382052c11302321dcc0918109004e03840618521024209e4122800f016a344c6b581bb021a04e40a584fd0dc21b6436480930149003e122802b081211846728e07001e1b0a061c1090566039a052c1290a52364a046c5af020901f64c889b913021cfc019818480c72bdc4c18aba80a70dbc1da81608047102c0a4812c803f02942bc8053003e020c011808d016601f403140a58af2014c00f8083004602341f480a50cd20ed4205807715ed02964b58ae6811b039c131807d974204ea031c2630d31014e00f8053041225ac2da83e9166216dc1da881716d9014e2bc81230ee625ac07485b7020a018c017c5b501dd007e01780b1005e0fa400f89e9049a04ec36486ed0166255c08587bb0756102c03b89fa805f007c05180e7004e0384017820b02162c440ca401f803e02c400f82090185007e00f847f0af2028c03e83f302d6009c09c824701c2012c3878113083a014c46780a502520c5c0a4808c803f007c10480b1018716d44fe401f8af21dcc05180b50186007a0bac56f1b8a03ca0b6c9bb16c22b4c0d08b588267004408c405788261f6c02b83ab07aa1fc2062c41302e902e6008801f0231013642a8c1a80870c3c02681328033010c040809f0ade3714021815301820c4c062875d19f600640b682bb043a12e405c81db0f9614ec0c48690818b3714062876b180e218207ec0fd1911064e268815a831f0ec422d416981ca05a456a405780ae101c5c987451a8e2e7c0bd82750325050e33485b508162d82093c02701c101de27387f08027049c00982090782026c67f840f120a0e941d1816109ce323429b814300ed05762788d8a827706f469e40bd80220fb42b784f10c2e005609387bd002a004427884e709da104c1f6856f19c218ac09d81b5035e02f4039818f11b501ce008841307da15bc28a8072817b02f42b78011082637141f6853902ba36bc0c7c38b008a04aa0aec51d0b022f7c1a784b91a5e316c219885a827710a400840738d6601cc318409d813a01d2035c36500d504d60d1810f0bae03f625c82ab0265027632a8011082615bc355861d02ba2184404408d8c8a0c1c046405382d6) (ReplayFast.packedGroup 6 0x7c401c4055828216d4014405380aa014c20a80490066104c01780b3001e009a029c055082a014c00c40558016108400f4053883e104400f404d80aa0c641b480a68097027c69740498162007a000c0010419010e000824e808300045124039800228fa01bc001146100ce00089da8063000450a402f80022972014c00114b1009e000895e804700044744021848e04c2006c001001a00bc099400b8016007e00080d88033000452b40158002296a003c00114bd000e52a8001802a000c00f8007000202440478a008007005400089ff0006006400380010122023c4fc8a01082615bc08e89fd0042056c1d583b5078627bc0c689568043000400384ed13f100162b783ed0b06056c1c180048033000c00c80b1000227fc00380010122023c4fc8a01023a15bc29089fd197a008200cc0e7000202c44f44007800e00560588002800f000400389ff002a000402c40158002007c4ff4007800611fc00083ed000e104c2b7801513fa006427380b300ee255c1d583b513de00e402b81770da234444f48519024214840974019800602cc00089fb0002001c4ab8091000600544fe8215009615bc20983ed004e056c1d583b513de1f6c3688bc30a0e01c401689e90206278428c801913da27941838022804f00044fe84f1004316f450140158ade00540cc40078002000c00389fb004e27f4009c3ed078201da003c027000200844f48007081a000c4fe89c7002605cc4ab89ef12a627841c080fe80430004010800704ce009c4948bc1029d009e2d680068043000c0008461000e02cc4ab81170dce1d8406b800113da000c28a8209013605cc113843b01ea2782003c0011401000e00180010145000e0018119004e001c02580e0800f016c003813917621b9c38c86250252016c5d886e70e32001c09c81551a0e092407340078006049408c40038b56016a000c001005200dc00f805b000e000c27380bf004226f44b8815b06121a5402089b6804300dc02d8029000e02fc02183e9003e0084024803115aa2da440b81470065008602d8029000e139c01b80430042056c1d583b5009a2d640748b2c809b00ac02d8029000e139c01b80430822000c2358309153e063c5474021806e007c014800700062d6c1848020806300dc02d8029000e02fc2738043003e00c402485bd16d10126015803700b600a400380bf09ce010c2b7815b07560ed4024821516622b4c02b87e6809300dc02d81c10216032a018c01f16da2b645b88215028e00c40ad404389ce066201bc029006e26fa020c1a50f9900de014800700b6000c55181c309ce0c2456b8b5d028e00dc5b5805b07d200a4003821503820eac3f840378052001c02d84e708220f046c588af16de16dc5b94029800202cc02d40219546007c550401782de19942518d8a800f000400b800716ca102c13b8170800f00ac0018049082601040218007153a24ec568817300522d845ab81470e3e118c36c802102ba056c6648075035e0222010c04908260eac1da819f165d001e02180410092104c01580030816001c53981830fd62a6c08e8161153e0eac4834007808601042b78049082600ac0b9804d19c2008400d80071b9e05b401b80531bb21fac37483ad1659014e1578ac2806f011420983b502b600dc1d1404d808201240b980430ade104c015804b009a11fc4c1816d0ba2014c42f8ac30c660ec442b8c5b04220484031405391ee0f8c0b984130ade37141f483b5032205740ad862b0c6601d402f8ad8809b01140248413012201340298934809b0f8c020804902e6010c209856f1b8a0fa4015802902da17445678dd90dd21b546238b2d076a06440ae815b0c5618cc03a805f16bd010e02480410ade104c1f4818101020f9c23c804308f637140158065027a01a40ba87b901ba0eac1da823f1836013436e8b310daa2ef2034c0c102a6011415482db05ba04d43ae4065808215bc02483e9082602041f381811b8a012c00188ef010a04ac1d5812119b629fa021c1730136346c3de40418092007c015804b00062d8c4a28aa11286010c5ad898315aa01040cc823b0129010600f802b16c6012c0018aa100862d6c4c18ad500922da40328215008101965b48081008a250c4a2841307d20eac1d88c5707162ccc221844b00ca05140c88c39054613e4080404180560102021c40b003e250c4a2804909da03144088bfd0ca22b541d588c3111100ce10a80318756070200bc0c3137a26fc45c800312e226e401489b7006214640b38991002e00cc3f58980806326dc008899d02a201f2014c01109da05f200bc04500220fb42b78413018205d4021838b0b0612a41d580eb0d2900161f5849e800701a400b80030052005c091877300d20014001804b00622ec448186e702321b6c2be813902de119c0464029816a35a46cc400580d200a400b8005023101a600b805b8212012600f81328053005c00880ef0b5a042200bc003009600c400b805b003e00a44818b5c8053016c002805b003e01240018d990b6e2dcc2788029002e0324043807918ae011c0344079803e251c2e48bcb00f2368400f804b0e1e2d92043c05b003e01240018c5300d3021c57e405b802e016c001804900522d6c0648935127202145ae884d05e9016e1f4805b0006366436c8b930052005c02480c900d224ec49f8b630ede02161f680810826))) (q (ReplayFast.packedGroup 5 0x1421d8381003e0004001802f0062003c23083c3002e00540248033029a0084244805309aa0574003402189861d7a00bc01f016200cc07c826e800b007c01180010e4e0044018801f003a007c393800d00a20fa40028dd311b60eac66d8036800b000400f8727001a00b420183810722104c0018461029a001404d81750041001602780148003007c00b800109da0662000c00101c60032000c009002e00a400083e507c600ac00f841309da00ec002809d0cb201ac37d800680030004014403b803e0074012c0570029000600f8001005600e400a8027001a07c400e40018056007c00b8413001215bc6e28ce108da11bc01d83c3005200041c2804a8003007c1f58017082615bc0c080490066125c2c180750cca12542488001024208a4012403b882615bc670866702b601cc24788da802f005c01ac0390057007c27683eb076a00fa00bc02f002e00d4320802a802f007c00b83c10051005e017801f09da00d40418029041216ac00a8515002e089c32c85af000d00ae00f80b30019009e059801e8023000c007c00d009200cc017800f0021004e1da80388023002400c400d80b60382004c00d0012007400680b300b6009c0c5800d002200240098028804f002401c800d0022139c20883b51b1500860158041005200e438f8c55188d004600680b30012009c006802109ce06640048029002200240f88039001a008400883e900120ed43ec80588043004400485ab005d007605880328023002400a400d803e0026056800b015a017c004805d00c2065c3bd8c2909d2358a004c19700fe188c004846b0f3a0fbc04b4009815a017c03f8009008a30340318197015a00443118283033a02ac20f877b09d219e41ea84730c3e13240878dad003a00346c0803b07160dfc01086b480770e0c27c84f702023562006cc7f18c2003200ecbcf00f619b2004c0ad032e02ac008841f001200743bd84e90cf20f541f084c90faa167401083870712011c292402187c2156c01d83c6803b02b402f4009815a017c00e80ad01520194004819700221dec2398d1b007a00841bd81b1035a2f941398841105a2114066810c803b007427486790d6900760568105015a02a40328009003a06d40d684ac803b02b405480650012018c20f804d0022008400e813904e605e419186a510850076031841f00ca013405480ad0022008400e8353035e02dc045401d8c4600742cc80ad01520194031841f009a004413880690a3615840ee8351035e019a034c0ad01750196056834900bd018e23a80ad0d02017a004c00901ca01bc0884021848a008202fc1050b6e04ca02dc0ad004d01662db800680af) (q (ReplayFast.packedGroup 3 0xd400f80b30021000e01a8003000e007c0138013003e104c002856f1b8a000409e80450a86012401983ed19920e2c0ad88170a1a08a40d781a9046615440a38041018203f2003c5ad005d001600f801d0002007c0038003102200a422380050029001e00f80150166016400f800f08260152002c001008a007c3938df300ae0032000c0090032001401c8001002e007c06a801f07d20ed440b80290b7a001a00bc01f0166003a000c0010005001600f8017000a10ec1c88001000600c42308027001a008400384d51b4e0072010c01f0002000c2308031082610ec1f48817028202c41c180290066034c3b28024802f) (ReplayFast.packedGroup 2 0x9000202e40054001815a007c002800302e60002001c029000e009c00280490066000c0068009001e01b411f8cca801f00142b7801f0826000c1c880490066003c11f804301be037432d817e801f000c0248ccb0065001e00380288007000c0148039000a003c2b7801f030e03c400d815e801f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21933 : (runProg 6 (evenMask 217) (s21933,get4 s21933 0) p21933).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h24 h38 h44 h56 h72 h80 h85 h98 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s21933 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4358,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z980 91),(R (R Z7020 u44 44) u108 108),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u37 Z1962 37),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z5409,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1164 21),Z7209,(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2341,Z3257⟩,⟨⟨(R u91 Z558 91),Z6370,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1427 91),Z7554,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2537 u97 97),Z3443⟩,⟨⟨Z738,(R (R Z6772 u44 44) u108 108),Z738,Z738⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7851,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2797,Z3786⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4622,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1031,Z7057,Z1031,Z1031⟩,(R u101 Z2000 101),(R u57 Z3106 57)⟩,⟨⟨(R u72 Z332 72),Z5851,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7275 u44 44) u108 108),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2377,Z3280⟩,⟨⟨Z622,(R (R Z6604 u44 44) u108 108),Z622,Z622⟩,⟨Z1506,Z7770,Z1506,Z1506⟩,(R u98 Z2586 98),Z3545⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z6835,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,(R Z1812 u97 97),(R Z2855 u120 120),Z3880⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z5089,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u24 (R u21 Z1096 21) 24),Z7139,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,Z2150,Z3174⟩,⟨⟨(R u65 Z437 65),Z6016,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1355,Z7362,Z1355,Z1355⟩,Z2421,Z3317⟩,⟨⟨Z677,(R (R Z6638 u44 44) u108 108),Z677,Z677⟩,⟨Z1537,(R (R Z7797 u44 44) u108 108),Z1537,Z1537⟩,Z2644,Z3619⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z6868 u44 44) u108 108),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u98 Z1856 98),(R u56 (R u24 Z2879 24) 56),Z4134⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5215,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1112,Z7159,Z1112,Z1112⟩,(R u37 Z2278 37),Z3202⟩,⟨⟨Z504,Z6094,Z504,Z504⟩,⟨(R u91 Z1387 91),Z7394,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2464,Z3378⟩,⟨⟨Z706,Z6742,Z706,Z706⟩,⟨(R u91 Z1580 91),(R (R Z7823 u44 44) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2695 u120 120),Z3743⟩,⟨⟨Z924,(R (R Z6910 u44 44) u108 108),Z924,Z924⟩,(R u101 Z1901 101),(R u57 Z2949 57),Z4226⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4378,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z1000 24),Z7033,(R u24 Z1000 24),(R u24 Z1000 24)⟩,(R u37 Z1972 37),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z5481,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1196 u85 85) u88 88),Z7239,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,(R Z2351 u38 38),Z3264⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z6386,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u21 Z1461 21),(R (R Z7698 u44 44) u108 108),(R u21 Z1461 21),(R u21 Z1461 21)⟩,(R u98 Z2570 98),Z3449⟩,⟨⟨(R u80 Z751 80),Z6778,(R u80 Z751 80),(R u80 Z751 80)⟩,(R u98 (R Z1760 u97 97) 98),(R Z2803 u120 120),Z3823⟩⟩,⟨⟨⟨Z35,Z4722,Z35,Z35⟩,⟨(R Z1038 u88 88),Z7064,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u72 Z2055 72),(R u121 Z3132 121)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5962,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7280,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2381,(R u56 Z3284 56)⟩,⟨⟨(R Z639 u5 5),Z6618,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1513,Z7774,Z1513,Z1513⟩,Z2600,Z3577⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z6856 u44 44) u108 108),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,(R Z1817 u97 97),(R u56 Z2862 56),Z3931⟩⟩,⟨⟨⟨Z88,Z5135,Z88,Z88⟩,⟨(R u21 Z1100 21),(R (R Z7145 u44 44) u108 108),(R u21 Z1100 21),(R u21 Z1100 21)⟩,Z2162,Z3186⟩,⟨⟨Z459,Z6024,Z459,Z459⟩,⟨(R u27 Z1363 27),Z7371,(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2431,Z3326⟩,⟨⟨Z681,(R (R Z6647 u44 44) u108 108),Z681,Z681⟩,⟨Z1544,(R (R Z7801 u44 44) u108 108),Z1544,Z1544⟩,(R u56 Z2654 56),Z3645⟩,⟨⟨(R u65 Z872 65),Z6873,(R u65 Z872 65),(R u65 Z872 65)⟩,(R u37 Z1879 37),(R u121 Z2932 121),Z4154⟩⟩,⟨⟨⟨Z141,Z5315,Z141,Z141⟩,⟨Z1140,Z7167,Z1140,Z1140⟩,(R u37 Z2296 37),Z3206⟩,⟨⟨Z510,(R (R Z6142 u44 44) u108 108),Z510,Z510⟩,⟨(R u91 Z1391 91),Z7533,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u80 Z2471 80),Z3385⟩,⟨⟨(R u80 Z710 80),Z6747,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u91 Z1591 91),(R (R Z7827 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u37 (R u21 Z2710 21) 37),Z3752⟩,⟨⟨Z932,(R (R Z6952 u44 44) u108 108),Z932,Z932⟩,(R u101 (R u98 Z1932 98) 101),(R u121 Z2973 121),Z4254⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4470,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1005,Z7044,Z1005,Z1005⟩,(R u101 Z1986 101),Z3089⟩,⟨⟨Z300,Z5493,Z300,Z300⟩,⟨(R u24 Z1206 24),Z7260,(R u24 Z1206 24),(R u24 Z1206 24)⟩,Z2361,Z3271⟩,⟨⟨(R u80 Z596 80),Z6518,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1483,(R (R Z7712 u44 44) u108 108),Z1483,Z1483⟩,(R u98 Z2577 98),Z3489⟩,⟨⟨(R u80 Z755 80),(R (R Z6799 u44 44) u108 108),(R u80 Z755 80),(R u80 Z755 80)⟩,Z1765,(R u56 Z2813 56),Z3854⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5066,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 Z1053 21),(R (R Z7088 u44 44) u108 108),(R u21 Z1053 21),(R u21 Z1053 21)⟩,(R u121 Z2100 121),(R u121 Z3142 121)⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z5976,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1307,Z7289,Z1307,Z1307⟩,Z2392,Z3302⟩,⟨⟨(R Z644 u5 5),Z6627,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1524,(R (R Z7778 u44 44) u108 108),Z1524,Z1524⟩,Z2623,Z3593⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z6860,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,Z1828,(R u56 (R u24 Z2869 24) 56),Z4062⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5171,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1104 21),Z7150,(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R Z2193 u44 44),Z3193⟩,⟨⟨Z483,Z6058,Z483,Z483⟩,⟨(R u91 Z1378 91),(R (R Z7378 u44 44) u108 108),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2435,Z3351⟩,⟨⟨Z691,Z6675,Z691,Z691⟩,⟨Z1549,Z7808,Z1549,Z1549⟩,(R u56 Z2664 56),Z3670⟩,⟨⟨Z905,Z6879,Z905,Z905⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u121 Z2939 121),Z4178⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5345,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R Z1144 u85 85) u88 88),Z7180,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,(R u101 Z2311 101),Z3233⟩,⟨⟨(R u27 Z520 27),Z6224,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u27 Z1400 27),Z7540,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u80 Z2481 80),Z3413⟩,⟨⟨Z714,(R (R Z6757 u44 44) u108 108),Z714,Z714⟩,⟨(R u91 Z1598 91),(R (R Z7831 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u101 Z2732 101),Z3758⟩,⟨⟨Z936,(R (R Z7009 u44 44) u108 108),Z936,Z936⟩,(R u101 (R u98 Z1937 98) 101),(R u121 Z2977 121),Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4526,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1019,Z7049,Z1019,Z1019⟩,(R u101 Z1996 101),Z3100⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z5750,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z7268,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,Z2367,Z3276⟩,⟨⟨(R Z615 u108 108),(R (R Z6576 u44 44) u108 108),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1499 u85 85),(R (R Z7716 u44 44) u108 108),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u98 Z2581 98),Z3519⟩,⟨⟨(R u80 Z760 80),Z6804,(R u80 Z760 80),(R u80 Z760 80)⟩,Z1791,Z2850,Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5078,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z7122,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R Z2112 u97 97),(R u121 Z3150 121)⟩,⟨⟨(R u1 Z408 1),(R (R Z6002 u44 44) u108 108),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1345,Z7312,Z1345,Z1345⟩,Z2406,Z3313⟩,⟨⟨Z669,(R (R Z6632 u44 44) u108 108),Z669,Z669⟩,⟨Z1531,Z7783,Z1531,Z1531⟩,Z2632,Z3613⟩,⟨⟨Z830,(R (R Z6864 u44 44) u108 108),Z830,Z830⟩,(R u98 Z1848 98),(R u56 (R u24 Z2875 24) 56),Z4094⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5180,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1108 24),(R (R Z7154 u44 44) u108 108),(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R Z2219 u108 108),Z3198⟩,⟨⟨Z495,(R (R Z6074 u44 44) u108 108),Z495,Z495⟩,⟨(R u91 Z1382 91),(R (R Z7382 u44 44) u108 108),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2449,Z3372⟩,⟨⟨(R u80 Z701 80),Z6728,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u27 Z1554 27),(R (R Z7819 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2677,Z3692⟩,⟨⟨Z910,Z6893,Z910,Z910⟩,(R u101 Z1893 101),(R u121 Z2944 121),Z4194⟩⟩,⟨⟨⟨(R u72 Z186 72),Z5375,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z7186,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,(R u101 Z2320 101),Z3245⟩,⟨⟨(R u91 Z544 91),(R (R Z6267 u44 44) u108 108),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1421 91),(R (R Z7548 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u121 Z2523 121),Z3434⟩,⟨⟨Z722,Z6762,Z722,Z722⟩,⟨(R u80 Z1642 80),Z7843,(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z2753,Z3764⟩,⟨⟨(R u91 Z967 91),(R (R Z7016 u44 44) u108 108),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z1941 101),(R u121 Z2981 121),Z4330⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4362,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z982 91),(R (R Z7021 u44 44) u108 108),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u37 Z1969 37),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z247,Z5419,Z247,Z247⟩,⟨Z1193,Z7210,Z1193,Z1193⟩,Z2342,Z3259⟩,⟨⟨Z565,(R (R Z6373 u44 44) u108 108),Z565,Z565⟩,⟨(R u91 Z1429 91),Z7558,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2541,Z3445⟩,⟨⟨Z739,Z6774,Z739,Z739⟩,(R u98 Z1752 98),(R Z2800 u120 120),Z3789⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4662,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1035,Z7060,Z1035,Z1035⟩,Z2011,(R u57 Z3112 57)⟩,⟨⟨(R u72 Z333 72),Z5854,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7276 u44 44) u108 108),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2378,(R u56 Z3281 56)⟩,⟨⟨Z624,Z6610,Z624,Z624⟩,⟨Z1509,Z7771,Z1509,Z1509⟩,(R u98 Z2587 98),Z3550⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z6848,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,(R Z1813 u97 97),(R Z2856 u120 120),Z3881⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5091,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R u21 Z1097 21) 24),Z7140,(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,(R u98 Z2152 98),Z3176⟩,⟨⟨(R u65 Z441 65),Z6018,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,(R (R Z7363 u44 44) u108 108),Z1356,Z1356⟩,Z2427,Z3318⟩,⟨⟨Z678,(R (R Z6642 u44 44) u108 108),Z678,Z678⟩,⟨Z1538,(R (R Z7798 u44 44) u108 108),Z1538,Z1538⟩,Z2647,Z3620⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z6870,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u98 Z1857 98),(R u57 Z2926 57),Z4142⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5221,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1114,Z7160,Z1114,Z1114⟩,(R u37 Z2285 37),Z3203⟩,⟨⟨Z506,Z6098,Z506,Z506⟩,⟨(R u91 Z1388 91),Z7513,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u80 Z2465 80),Z3380⟩,⟨⟨Z707,Z6744,Z707,Z707⟩,⟨(R u91 Z1584 91),(R (R Z7824 u44 44) u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2699 u120 120),Z3746⟩,⟨⟨Z926,Z6924,Z926,Z926⟩,(R u101 Z1902 101),(R u57 Z2951 57),Z4242⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4390,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u24 Z1001 24),Z7035,(R u24 Z1001 24),(R u24 Z1001 24)⟩,(R u37 Z1973 37),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z5487,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R (R Z1197 u85 85) u88 88),(R (R Z7241 u44 44) u108 108),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,(R Z2353 u38 38),(R u56 Z3266 56)⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z6506 u44 44) u108 108),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u21 Z1467 21),Z7699,(R u21 Z1467 21),(R u21 Z1467 21)⟩,Z2571,Z3463⟩,⟨⟨(R u80 Z752 80),Z6795,(R u80 Z752 80),(R u80 Z752 80)⟩,(R u98 (R Z1761 u97 97) 98),Z2804,Z3830⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4726,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1040 u88 88),Z7084,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R Z2058 u120 120),(R u121 Z3136 121)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5964,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7281,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2382,Z3291⟩,⟨⟨(R Z640 u5 5),Z6622,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1516,Z7775,Z1516,Z1516⟩,Z2616,Z3578⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z6857,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,Z1818,(R u56 (R u24 Z2863 24) 56),Z4050⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5136,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1101 21),Z7146,(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u98 Z2163 98),Z3187⟩,⟨⟨Z462,Z6026,Z462,Z462⟩,⟨(R u27 Z1365 27),Z7374,(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2432,Z3337⟩,⟨⟨Z688,(R (R Z6648 u44 44) u108 108),Z688,Z688⟩,⟨Z1545,(R (R Z7802 u44 44) u108 108),Z1545,Z1545⟩,(R u56 Z2658 56),Z3651⟩,⟨⟨(R Z878 u85 85),Z6874,(R Z878 u85 85),(R Z878 u85 85)⟩,(R u37 Z1880 37),(R u121 Z2934 121),Z4162⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5327,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1141,Z7169,Z1141,Z1141⟩,(R u101 Z2304 101),Z3207⟩,⟨⟨Z511,(R (R Z6143 u44 44) u108 108),Z511,Z511⟩,⟨(R u91 Z1393 91),Z7534,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2475,Z3386⟩,⟨⟨(R u80 Z711 80),Z6748,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u91 Z1592 91),(R (R Z7828 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u37 (R u21 Z2716 21) 37),Z3754⟩,⟨⟨Z933,Z6983,Z933,Z933⟩,(R u101 Z1933 101),(R u121 Z2974 121),Z4258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4486,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1006 24),Z7045,(R u24 Z1006 24),(R u24 Z1006 24)⟩,(R u101 Z1987 101),Z3093⟩,⟨⟨Z317,Z5735,Z317,Z317⟩,⟨(R u56 (R u24 Z1208 24) 56),Z7261,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,Z2362,(R u56 Z3272 56)⟩,⟨⟨(R u80 Z602 80),Z6570,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R Z1494 u85 85),(R (R Z7713 u44 44) u108 108),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2578,Z3491⟩,⟨⟨(R u80 Z757 80),Z6800,(R u80 Z757 80),(R u80 Z757 80)⟩,Z1786,Z2845,Z3860⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5072,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1055 21),Z7089,(R u21 Z1055 21),(R u21 Z1055 21)⟩,(R u121 Z2102 121),(R u121 Z3143 121)⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z5986,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1321,Z7290,Z1321,Z1321⟩,Z2401,Z3303⟩,⟨⟨Z665,(R (R Z6629 u44 44) u108 108),Z665,Z665⟩,⟨Z1525,(R (R Z7779 u44 44) u108 108),Z1525,Z1525⟩,Z2626,Z3598⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z6861,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,Z1837,(R u56 Z2871 56),Z4066⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5175,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1105 21),Z7151,(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2207,Z3194⟩,⟨⟨Z484,Z6066,Z484,Z484⟩,⟨(R u91 Z1379 91),(R (R Z7379 u44 44) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2437,Z3352⟩,⟨⟨(R u80 Z698 80),Z6722,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1550,Z7811,Z1550,Z1550⟩,(R u56 Z2665 56),Z3689⟩,⟨⟨Z906,Z6880,Z906,Z906⟩,(R u101 Z1889 101),(R u121 Z2940 121),Z4182⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5352,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1145 u85 85) u88 88),(R (R Z7181 u44 44) u108 108),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,(R u101 Z2313 101),Z3234⟩,⟨⟨(R u27 Z522 27),Z6262,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1401 27),Z7541,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R Z2482 u108 108),Z3415⟩,⟨⟨Z715,Z6758,Z715,Z715⟩,⟨Z1606,(R (R Z7832 u44 44) u108 108),Z1606,Z1606⟩,(R u101 Z2734 101),Z3760⟩,⟨⟨(R u27 Z945 27),Z7010,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u101 (R u98 Z1938 98) 101),(R u121 Z2978 121),Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4542,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1025,Z7050,Z1025,Z1025⟩,(R u101 Z1997 101),(R Z3101 u108 108)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z5751,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z7272 u44 44) u108 108),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,Z2368,Z3277⟩,⟨⟨Z618,Z6586,Z618,Z618⟩,⟨Z1500,(R (R Z7717 u44 44) u108 108),Z1500,Z1500⟩,(R u98 Z2583 98),Z3521⟩,⟨⟨Z764,Z6805,Z764,Z764⟩,Z1799,Z2852,Z3868⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5081,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z7124,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,Z2117,Z3158⟩,⟨⟨(R u1 Z411 1),(R (R Z6004 u44 44) u108 108),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1347,(R (R Z7313 u44 44) u108 108),Z1347,Z1347⟩,Z2414,(R Z3314 u120 120)⟩,⟨⟨Z670,(R (R Z6634 u44 44) u108 108),Z670,Z670⟩,⟨Z1532,Z7787,Z1532,Z1532⟩,Z2633,Z3614⟩,⟨⟨(R u1 Z833 1),(R (R Z6865 u44 44) u108 108),(R u1 Z833 1),(R u1 Z833 1)⟩,Z1850,(R u56 Z2876 56),Z4122⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5190,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1109 24),(R (R Z7155 u44 44) u108 108),(R u24 Z1109 24),(R u24 Z1109 24)⟩,(R Z2220 u108 108),Z3199⟩,⟨⟨Z497,(R (R Z6075 u44 44) u108 108),Z497,Z497⟩,⟨(R u91 Z1383 91),Z7388,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R (R Z2458 u16 16) u44 44),Z3373⟩,⟨⟨Z702,Z6731,Z702,Z702⟩,⟨(R u27 Z1559 27),(R (R Z7820 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2681,Z3696⟩,⟨⟨Z914,(R (R Z6894 u44 44) u108 108),Z914,Z914⟩,(R u101 Z1895 101),(R u121 Z2945 121),Z4198⟩⟩,⟨⟨⟨Z191,Z5380,Z191,Z191⟩,⟨(R u24 Z1158 24),Z7204,(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u101 Z2322 101),Z3246⟩,⟨⟨(R u91 Z548 91),(R (R Z6268 u44 44) u108 108),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1422 91),(R (R Z7549 u44 44) u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u121 Z2525 121),Z3437⟩,⟨⟨Z724,Z6763,Z724,Z724⟩,⟨(R u80 Z1648 80),Z7846,(R u80 Z1648 80),(R u80 Z1648 80)⟩,(R Z2778 u38 38),Z3776⟩,⟨⟨(R u91 Z971 91),(R (R Z7017 u44 44) u108 108),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u37 Z1959 37),(R u121 Z2982 121),Z4334⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4366,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z985,Z7024,Z985,Z985⟩,(R u37 Z1970 37),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z5452,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1194,Z7212,Z1194,Z1194⟩,Z2345,Z3260⟩,⟨⟨Z579,(R (R Z6374 u44 44) u108 108),Z579,Z579⟩,⟨Z1447,Z7564,Z1447,Z1447⟩,(R Z2562 u34 34),Z3446⟩,⟨⟨Z740,Z6775,Z740,Z740⟩,(R u98 Z1754 98),(R Z2801 u120 120),Z3792⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4666,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1036 u88 88),(R (R Z7061 u44 44) u108 108),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u56 Z2028 56),(R u57 Z3118 57)⟩,⟨⟨(R u72 Z334 72),Z5872,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z7277 u44 44) u108 108),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2379,(R u56 Z3282 56)⟩,⟨⟨Z628,Z6614,Z628,Z628⟩,⟨Z1510,Z7772,Z1510,Z1510⟩,Z2589,Z3572⟩,⟨⟨(R u80 Z810 80),(R (R Z6849 u44 44) u108 108),(R u80 Z810 80),(R u80 Z810 80)⟩,(R Z1814 u97 97),(R Z2857 u120 120),Z3883⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5093,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u24 (R u21 Z1098 21) 24),Z7141,(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,(R u98 Z2160 98),Z3178⟩,⟨⟨(R u65 Z443 65),Z6020,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1357,Z7366,Z1357,Z1357⟩,Z2429,Z3319⟩,⟨⟨Z679,(R (R Z6644 u44 44) u108 108),Z679,Z679⟩,⟨Z1539,(R (R Z7799 u44 44) u108 108),Z1539,Z1539⟩,(R u56 Z2648 56),Z3642⟩,⟨⟨(R u65 Z859 65),Z6871,(R u65 Z859 65),(R u65 Z859 65)⟩,(R u98 Z1860 98),(R u57 Z2929 57),Z4146⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5313,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1138,Z7161,Z1138,Z1138⟩,(R u37 Z2291 37),Z3204⟩,⟨⟨Z507,Z6138,Z507,Z507⟩,⟨(R u91 Z1389 91),(R (R Z7515 u44 44) u108 108),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2469,Z3382⟩,⟨⟨(R u80 Z708 80),Z6745,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u91 Z1586 91),(R (R Z7825 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2700,Z3749⟩,⟨⟨Z927,(R (R Z6925 u44 44) u108 108),Z927,Z927⟩,(R u101 Z1903 101),(R u57 Z2952 57),Z4246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4394,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z1002 24),Z7037,(R u24 Z1002 24),(R u24 Z1002 24)⟩,(R u37 Z1974 37),(R Z3075 u44 44)⟩,⟨⟨(R u72 Z287 72),Z5491,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R (R Z1198 u85 85) u88 88),Z7244,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,(R Z2354 u38 38),Z3268⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z6507 u44 44) u108 108),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1470,Z7701,Z1470,Z1470⟩,(R u98 Z2573 98),Z3465⟩,⟨⟨(R u80 Z753 80),Z6797,(R u80 Z753 80),(R u80 Z753 80)⟩,(R u98 (R Z1762 u97 97) 98),(R Z2805 u120 120),Z3837⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4906,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1041 u88 88),Z7086,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u121 Z2093 121),(R u121 Z3137 121)⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z5968,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7284,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2388,Z3293⟩,⟨⟨(R Z642 u5 5),Z6624,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1521,(R (R Z7776 u44 44) u108 108),Z1521,Z1521⟩,Z2620,Z3579⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z6858,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,Z1824,(R u56 (R u24 Z2866 24) 56),Z4054⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5154,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1102 21),Z7148,(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R Z2166 u108 108),Z3188⟩,⟨⟨Z475,Z6028,Z475,Z475⟩,⟨(R u27 Z1372 27),Z7376,(R u27 Z1372 27),(R u27 Z1372 27)⟩,Z2433,Z3339⟩,⟨⟨Z689,(R (R Z6651 u44 44) u108 108),Z689,Z689⟩,⟨Z1546,Z7805,Z1546,Z1546⟩,(R u56 Z2659 56),Z3661⟩,⟨⟨Z883,Z6875,Z883,Z883⟩,(R u37 Z1883 37),(R u121 Z2935 121),Z4166⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5328,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R Z1142 u85 85) u88 88),Z7174,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,(R u101 Z2307 101),Z3209⟩,⟨⟨Z512,Z6202,Z512,Z512⟩,⟨(R u27 Z1397 27),Z7538,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u80 Z2476 80),Z3388⟩,⟨⟨(R u80 Z712 80),Z6753,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u91 Z1596 91),(R (R Z7829 u44 44) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u37 (R u21 Z2719 21) 37),Z3756⟩,⟨⟨Z934,(R (R Z6985 u44 44) u108 108),Z934,Z934⟩,(R u101 Z1934 101),(R u121 Z2975 121),Z4259⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4502,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1008 24),(R (R Z7046 u44 44) u108 108),(R u24 Z1008 24),(R u24 Z1008 24)⟩,(R u101 Z1988 101),Z3096⟩,⟨⟨Z320,Z5736,Z320,Z320⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R Z7265 u44 44) u108 108),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,Z2365,(R u56 Z3273 56)⟩,⟨⟨(R u80 Z603 80),Z6572,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R Z1495 u85 85),(R (R Z7714 u44 44) u108 108),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u98 Z2579 98),Z3495⟩,⟨⟨(R u80 Z758 80),Z6801,(R u80 Z758 80),(R u80 Z758 80)⟩,Z1787,Z2847,Z3861⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5076,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 Z1060 21),Z7092,(R u21 Z1060 21),(R u21 Z1060 21)⟩,(R u121 Z2106 121),(R u121 Z3144 121)⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z5998,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1324,Z7291,Z1324,Z1324⟩,Z2403,(R Z3311 u120 120)⟩,⟨⟨Z666,(R (R Z6630 u44 44) u108 108),Z666,Z666⟩,⟨Z1526,(R (R Z7780 u44 44) u108 108),Z1526,Z1526⟩,Z2627,Z3602⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z6862,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,(R u98 Z1845 98),(R u56 (R u24 Z2872 24) 56),Z4074⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5176,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1106 24),(R (R Z7152 u44 44) u108 108),(R u24 Z1106 24),(R u24 Z1106 24)⟩,Z2211,Z3195⟩,⟨⟨Z488,Z6070,Z488,Z488⟩,⟨(R u91 Z1380 91),(R (R Z7380 u44 44) u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2438,Z3353⟩,⟨⟨(R u80 Z699 80),Z6723,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1551,Z7817,Z1551,Z1551⟩,(R u56 Z2666 56),Z3690⟩,⟨⟨Z908,Z6881,Z908,Z908⟩,(R u101 Z1891 101),(R u121 Z2942 121),Z4186⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5356,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1148,Z7184,Z1148,Z1148⟩,(R u101 Z2316 101),Z3237⟩,⟨⟨(R u27 Z531 27),(R (R Z6265 u44 44) u108 108),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1402 27),(R (R Z7546 u44 44) u108 108),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u57 Z2499 57),Z3417⟩,⟨⟨Z716,Z6760,Z716,Z716⟩,⟨(R u24 Z1621 24),Z7837,(R u24 Z1621 24),(R u24 Z1621 24)⟩,(R u101 Z2738 101),Z3762⟩,⟨⟨(R u27 Z954 27),Z7012,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u101 Z1939 101),(R u121 Z2979 121),Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4546,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1029,Z7051,Z1029,Z1029⟩,(R u101 Z1998 101),(R Z3102 u108 108)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z5752,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R (R Z7273 u44 44) u108 108),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,Z2374,(R u56 Z3278 56)⟩,⟨⟨Z619,Z6588,Z619,Z619⟩,⟨Z1501,Z7719,Z1501,Z1501⟩,(R u98 Z2584 98),Z3524⟩,⟨⟨Z770,(R (R Z6832 u44 44) u108 108),Z770,Z770⟩,Z1801,(R Z2853 u120 120),Z3875⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5082,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z7137,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,Z2124,Z3167⟩,⟨⟨(R u1 Z417 1),Z6008,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1350,Z7344,Z1350,Z1350⟩,Z2418,(R Z3315 u120 120)⟩,⟨⟨Z671,(R (R Z6635 u44 44) u108 108),Z671,Z671⟩,⟨Z1533,Z7792,Z1533,Z1533⟩,Z2639,Z3616⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z6866 u44 44) u108 108),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1851,(R u56 (R u24 Z2877 24) 56),Z4126⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5196,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1110 24),(R (R Z7156 u44 44) u108 108),(R u24 Z1110 24),(R u24 Z1110 24)⟩,(R Z2221 u108 108),Z3200⟩,⟨⟨Z499,(R (R Z6076 u44 44) u108 108),Z499,Z499⟩,⟨(R u91 Z1384 91),Z7390,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R (R Z2460 u16 16) u44 44),Z3375⟩,⟨⟨Z703,Z6740,Z703,Z703⟩,⟨(R u27 Z1560 27),(R (R Z7821 u44 44) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2683,Z3716⟩,⟨⟨Z920,Z6898,Z920,Z920⟩,(R u101 Z1896 101),(R u57 Z2947 57),Z4206⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z5403,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1160 21),Z7207,(R u21 Z1160 21),(R u21 Z1160 21)⟩,Z2325,Z3247⟩,⟨⟨(R u91 Z554 91),Z6278,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1423 91),(R (R Z7550 u44 44) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u121 Z2529 121),Z3439⟩,⟨⟨Z735,Z6768,Z735,Z735⟩,⟨(R u80 Z1651 80),Z7849,(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z2784,Z3780⟩,⟨⟨(R u91 Z977 91),(R (R Z7018 u44 44) u108 108),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u37 Z1960 37),(R u57 (R u27 Z3003 27) 57),Z4338⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4374,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z989,Z7028,Z989,Z989⟩,(R u37 Z1971 37),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z5457,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1195 u85 85) u88 88),Z7213,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,(R Z2350 u38 38),Z3263⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z6375 u44 44) u108 108),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u21 Z1455 21),Z7565,(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2568,Z3447⟩,⟨⟨(R Z747 u16 16),Z6776,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u98 (R Z1759 u97 97) 98),(R Z2802 u120 120),Z3816⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4670,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1037 u88 88),Z7063,(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R (R Z2033 u8 8) u38 38),(R u57 Z3123 57)⟩,⟨⟨Z352,Z5954,Z352,Z352⟩,⟨(R u57 (R u27 Z1270 27) 57),Z7279,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2380,Z3283⟩,⟨⟨Z630,Z6616,Z630,Z630⟩,⟨Z1512,Z7773,Z1512,Z1512⟩,Z2594,Z3575⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z6852,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,(R Z1815 u97 97),Z2858,Z3915⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5099,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u24 (R u21 Z1099 21) 24),Z7144,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,(R u98 Z2161 98),Z3180⟩,⟨⟨(R u65 Z450 65),Z6022,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1358,(R (R Z7370 u44 44) u108 108),Z1358,Z1358⟩,Z2430,Z3321⟩,⟨⟨Z680,(R (R Z6646 u44 44) u108 108),Z680,Z680⟩,⟨Z1543,(R (R Z7800 u44 44) u108 108),Z1543,Z1543⟩,(R u56 Z2652 56),Z3644⟩,⟨⟨(R u65 Z866 65),Z6872,(R u65 Z866 65),(R u65 Z866 65)⟩,(R Z1869 u108 108),(R u121 Z2931 121),Z4150⟩⟩,⟨⟨⟨Z139,Z5314,Z139,Z139⟩,⟨Z1139,Z7163,Z1139,Z1139⟩,(R u37 Z2294 37),Z3205⟩,⟨⟨Z508,(R (R Z6141 u44 44) u108 108),Z508,Z508⟩,⟨(R u91 Z1390 91),(R (R Z7532 u44 44) u108 108),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u80 Z2470 80),Z3384⟩,⟨⟨(R u80 Z709 80),Z6746,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u91 Z1590 91),(R (R Z7826 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u37 Z2703 37),Z3750⟩,⟨⟨Z931,Z6951,Z931,Z931⟩,(R u101 (R Z1904 u97 97) 101),(R u57 Z2954 57),Z4250⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4414,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1003,Z7042,Z1003,Z1003⟩,(R u101 Z1985 101),(R Z3077 u44 44)⟩,⟨⟨Z298,Z5492,Z298,Z298⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z7258 u44 44) u108 108),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,Z2356,(R u56 Z3269 56)⟩,⟨⟨(R u80 Z592 80),(R (R Z6508 u44 44) u108 108),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1476,(R (R Z7705 u44 44) u108 108),Z1476,Z1476⟩,Z2574,Z3488⟩,⟨⟨(R u80 Z754 80),Z6798,(R u80 Z754 80),(R u80 Z754 80)⟩,(R u98 (R Z1763 u97 97) 98),Z2806,Z3839⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5065,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1044 21),Z7087,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u121 Z2096 121),(R u121 Z3138 121)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5974,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z7287,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2389,Z3294⟩,⟨⟨(R Z643 u5 5),Z6626,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1522,(R (R Z7777 u44 44) u108 108),Z1522,Z1522⟩,Z2621,Z3589⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z6859,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,Z1825,(R u56 (R u24 Z2868 24) 56),Z4058⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5165,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1103 21),Z7149,(R u21 Z1103 21),(R u21 Z1103 21)⟩,Z2170,Z3192⟩,⟨⟨Z480,Z6046,Z480,Z480⟩,⟨(R u27 Z1377 27),(R (R Z7377 u44 44) u108 108),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2434,Z3341⟩,⟨⟨Z690,Z6673,Z690,Z690⟩,⟨Z1547,Z7806,Z1547,Z1547⟩,(R u56 Z2660 56),Z3663⟩,⟨⟨Z904,Z6878,Z904,Z904⟩,(R u37 Z1885 37),(R u121 Z2936 121),Z4170⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5341,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1143 u85 85) u88 88),Z7179,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,(R u101 Z2310 101),Z3211⟩,⟨⟨(R u27 Z518 27),(R (R Z6206 u44 44) u108 108),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1399 27),(R (R Z7539 u44 44) u108 108),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u80 Z2477 80),Z3390⟩,⟨⟨(R u80 Z713 80),Z6756,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u91 Z1597 91),(R (R Z7830 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u101 Z2729 101),Z3757⟩,⟨⟨Z935,(R (R Z7002 u44 44) u108 108),Z935,Z935⟩,(R u101 (R u98 Z1936 98) 101),(R u121 Z2976 121),Z4263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4506,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1018,Z7047,Z1018,Z1018⟩,(R u101 Z1995 101),(R Z3099 u108 108)⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z5737,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u24 Z1212 24),Z7266,(R u24 Z1212 24),(R u24 Z1212 24)⟩,Z2366,(R u56 Z3275 56)⟩,⟨⟨(R u80 Z608 80),(R (R Z6574 u44 44) u108 108),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R Z1498 u85 85),(R (R Z7715 u44 44) u108 108),(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2580,Z3517⟩,⟨⟨(R u80 Z759 80),Z6803,(R u80 Z759 80),(R u80 Z759 80)⟩,Z1788,Z2849,Z3864⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5077,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z7121 u44 44) u108 108),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R u121 Z2109 121),(R u121 Z3149 121)⟩,⟨⟨Z406,Z6000,Z406,Z406⟩,⟨Z1344,Z7311,Z1344,Z1344⟩,Z2404,(R Z3312 u120 120)⟩,⟨⟨Z668,(R (R Z6631 u44 44) u108 108),Z668,Z668⟩,⟨Z1527,(R (R Z7781 u44 44) u108 108),Z1527,Z1527⟩,Z2630,Z3603⟩,⟨⟨(R u80 Z826 80),(R (R Z6863 u44 44) u108 108),(R u80 Z826 80),(R u80 Z826 80)⟩,(R u98 Z1847 98),(R u56 (R u24 Z2874 24) 56),Z4078⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5177,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1107 24),(R (R Z7153 u44 44) u108 108),(R u24 Z1107 24),(R u24 Z1107 24)⟩,Z2214,Z3197⟩,⟨⟨Z491,(R (R Z6073 u44 44) u108 108),Z491,Z491⟩,⟨(R u91 Z1381 91),(R (R Z7381 u44 44) u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2443,Z3359⟩,⟨⟨(R u80 Z700 80),(R (R Z6724 u44 44) u108 108),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1552,(R (R Z7818 u44 44) u108 108),Z1552,Z1552⟩,Z2675,Z3691⟩,⟨⟨Z909,Z6883,Z909,Z909⟩,(R u101 Z1892 101),(R u121 Z2943 121),Z4190⟩⟩,⟨⟨⟨(R u72 Z184 72),Z5363,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z7185,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,(R u101 Z2317 101),Z3239⟩,⟨⟨(R u91 Z541 91),(R (R Z6266 u44 44) u108 108),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1404 27),(R (R Z7547 u44 44) u108 108),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u121 Z2516 121),Z3432⟩,⟨⟨Z717,Z6761,Z717,Z717⟩,⟨(R Z1629 u16 16),Z7838,(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u101 Z2740 101),Z3763⟩,⟨⟨(R u91 Z964 91),Z7013,(R u91 Z964 91),(R u91 Z964 91)⟩,(R u101 Z1940 101),(R u121 Z2980 121),Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4614,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1030,Z7054,Z1030,Z1030⟩,(R u101 Z1999 101),Z3105⟩,⟨⟨(R Z326 u5 5),Z5850,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R (R Z7274 u44 44) u108 108),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,Z2376,(R u56 Z3279 56)⟩,⟨⟨Z621,(R (R Z6602 u44 44) u108 108),Z621,Z621⟩,⟨Z1504,(R (R Z7769 u44 44) u108 108),Z1504,Z1504⟩,Z2585,Z3525⟩,⟨⟨Z776,Z6833,Z776,Z776⟩,Z1811,(R Z2854 u120 120),Z3876⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5085,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,(R (R Z7138 u44 44) u108 108),Z1095,Z1095⟩,(R u98 Z2148 98),Z3173⟩,⟨⟨(R u65 Z434 65),Z6014,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1351,(R (R Z7346 u44 44) u108 108),Z1351,Z1351⟩,Z2420,(R Z3316 u120 120)⟩,⟨⟨Z676,(R (R Z6636 u44 44) u108 108),Z676,Z676⟩,⟨Z1535,Z7793,Z1535,Z1535⟩,Z2642,Z3618⟩,⟨⟨(R u1 Z840 1),(R (R Z6867 u44 44) u108 108),(R u1 Z840 1),(R u1 Z840 1)⟩,Z1854,(R u56 (R u24 Z2878 24) 56),Z4130⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5214,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1111 24),(R (R Z7157 u44 44) u108 108),(R u24 Z1111 24),(R u24 Z1111 24)⟩,Z2276,Z3201⟩,⟨⟨Z501,Z6086,Z501,Z501⟩,⟨(R u91 Z1385 91),Z7392,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2463,Z3376⟩,⟨⟨Z704,(R (R Z6741 u44 44) u108 108),Z704,Z704⟩,⟨(R u27 Z1570 27),(R (R Z7822 u44 44) u108 108),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2689,Z3742⟩,⟨⟨Z921,Z6909,Z921,Z921⟩,(R u101 Z1897 101),(R u57 Z2948 57),Z4210⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z5405,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1162 21),(R (R Z7208 u44 44) u108 108),(R u21 Z1162 21),(R u21 Z1162 21)⟩,Z2329,Z3251⟩,⟨⟨(R u91 Z557 91),Z6368,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1424 91),(R (R Z7551 u44 44) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u121 Z2532 121),Z3441⟩,⟨⟨Z737,Z6771,Z737,Z737⟩,⟨(R Z1654 u88 88),Z7850,(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2786,Z3784⟩,⟨⟨(R u91 Z979 91),(R (R Z7019 u44 44) u108 108),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u37 Z1961 37),(R u57 (R u27 Z3012 27) 57),Z4342⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21933 ok21933)
