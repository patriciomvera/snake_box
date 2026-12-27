import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s20867 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9298276037806919712880) (lf 57349) (lf 57349)) (node (lf 1369155863667154990) (lf 8191147080333092323342) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 15369789605) (lf 9445732873716808532038) (lf 15369789605) (lf 15369789605)) (lf 3440955)) (node (node (lf 97317584773263) (lf 10738073651) (lf 97317584773263) (lf 97317584773263)) (node (lf 16711688377) (lf 1153030366191157318) (lf 16711688377) (lf 16711688377)) (lf 132507192058031) (lf 131952938975299)) (node (node (lf 87421577519247) (lf 1071984262045827123) (lf 87421577519247) (lf 87421577519247)) (node (lf 811075) (lf 96767761317936) (lf 811075) (lf 811075)) (lf 16443416757) (lf 8855401009271242670104)) (node (node (lf 26940786647049) (lf 1071931485487185928) (lf 26940786647049) (lf 26940786647049)) (node (lf 712729) (lf 12617121834) (lf 712729) (lf 712729)) (lf 70926889590881) (lf 1080962878159061044))) (node (node (node (lf 2483101701) (lf 103366106611720) (lf 2483101701) (lf 2483101701)) (node (lf 1482931) (lf 1044913185855504398) (lf 1482931) (lf 1482931)) (node (lf 9076870068535266394310) (lf 1071978764487721054) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3293521)) (node (node (lf 99516071190661) (lf 1112516662316040228) (lf 99516071190661) (lf 99516071190661)) (node (lf 139101174472877) (lf 127554087501928) (lf 139101174472877) (lf 139101174472877)) (lf 70926084202545) (lf 125355869470820)) (node (node (lf 1008911880453079192) (lf 84672328564744) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 860231) (lf 1071965573703647302) (lf 860231) (lf 860231)) (lf 1121531563521933496) (lf 954857690277511208)) (node (node (lf 128105521160357) (lf 891787498379329544) (lf 128105521160357) (lf 128105521160357)) (node (lf 1024097) (lf 999902483181191216) (lf 1024097) (lf 1024097)) (lf 141303956250849) (lf 1117015864433901664))) (node (node (node (lf 13355786375) (lf 98417029267470) (lf 13355786375) (lf 13355786375)) (node (lf 9002839869819446395028) (lf 12617777300) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 7584161833) (lf 3244397)) (node (node (lf 10671546503) (lf 98418102730800) (lf 10671546503) (lf 10671546503)) (node (lf 12953575583) (lf 96767358664752) (lf 12953575583) (lf 12953575583)) (lf 132507124957360) (lf 1144019868133081152)) (node (node (lf 99517145063587) (lf 891797397742075912) (lf 99517145063587) (lf 99517145063587)) (node (lf 7449731143) (lf 891802890870800420) (lf 7449731143) (lf 7449731143)) (lf 141304224719037) (lf 7896044225443127574568)) (node (node (lf 103365905588388) (lf 1071931485487726600) (lf 103365905588388) (lf 103365905588388)) (node (lf 139653010940118) (lf 9445732861622180626480) (lf 139653010940118) (lf 139653010940118)) (lf 3244301) (lf 9150548936441364922432))) (node (node (node (lf 756688309946753158) (lf 12013699180) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 2023575) (lf 140747421515818) (lf 2023575) (lf 2023575)) (lf 7315742763) (lf 3449251)) (node (node (lf 828750302635278472) (lf 1044943977214443590) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106115691323553) (lf 127553684471912) (lf 106115691323553) (lf 106115691323553)) (lf 2056371) (lf 8855193843688383250456)) (node (node (lf 8412526040113556504708) (lf 1071944681372106760) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6376054855) (lf 891802891542118436) (lf 6376054855) (lf 6376054855)) (lf 140203773386943) (lf 8855446054063609479208)) (node (node (lf 131404458762415) (lf 1044919785475604494) (lf 131404458762415) (lf 131404458762415)) (node (lf 17181712606) (lf 1044957171957956702) (lf 17181712606) (lf 17181712606)) (lf 3195179) (lf 8855446079352376918102)))) (node (node (node (node (lf 548871) (lf 16576544819) (lf 548871) (lf 548871)) (node (lf 106114751783081) (lf 891816089842401294) (lf 106114751783081) (lf 106114751783081)) (node (lf 1099005867797004452) (lf 1071965570348187718) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3408193)) (node (node (lf 96767761850510) (lf 127555362619496) (lf 96767761850510) (lf 96767761850510)) (node (lf 9150449853405299277976) (lf 130851816718416) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 131957436235950) (lf 963857191340261406)) (node (node (lf 122608365592719) (lf 130849266565171) (lf 122608365592719) (lf 122608365592719)) (node (lf 1630279) (lf 1071953479075741744) (lf 1630279) (lf 1630279)) (lf 974951) (lf 9298167903037351002136)) (node (node (lf 89464347826477860678582308) (lf 8191147077034557440008) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 6510256153) (lf 108858899480618) (lf 6510256153) (lf 6510256153)) (lf 70926621089889) (lf 1116998272247857216))) (node (node (node (lf 1122437) (lf 98415418146824) (lf 1122437) (lf 1122437)) (node (lf 1482805) (lf 8560289127390813863950) (lf 1482805) (lf 1482805)) (lf 9076870067985174806694) (lf 3162463)) (node (node (lf 954846693886673028) (lf 108863664209962) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1135012671898730676) (lf 792723704705843236) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 62129722695729) (lf 138550009004156)) (node (node (lf 6644129827) (lf 792714907404861448) (lf 6644129827) (lf 6644129827)) (node (lf 663561) (lf 10738303056) (lf 663561) (lf 663561)) (lf 8389615675) (lf 1080958479844114472)) (node (node (lf 128104984289417) (lf 8781541966586139164680) (lf 128104984289417) (lf 128104984289417)) (node (lf 69825498701911) (lf 8191246178216592326704) (lf 69825498701911) (lf 69825498701911)) (lf 9482770506747171700928) (lf 1080990365949755494))) (node (node (node (lf 13355901063) (lf 98415820800014) (lf 13355901063) (lf 13355901063)) (node (lf 1564857) (lf 130852622336110) (lf 1564857) (lf 1564857)) (lf 128108608659625) (lf 3260783)) (node (node (lf 1253401) (lf 1153019922709741616) (lf 1253401) (lf 1253401)) (node (lf 17114325179) (lf 1153018271965904944) (lf 17114325179) (lf 17114325179)) (lf 111830139851395718072385586) (lf 1144031962760986710)) (node (node (lf 125906229436579) (lf 84671523029000) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449731087) (lf 1071946878649974820) (lf 7449731087) (lf 7449731087)) (lf 140754468896956) (lf 9371783751342576058408)) (node (node (lf 103365905588388) (lf 891794099609845774) (lf 103365905588388) (lf 103365905588388)) (node (lf 139652943757470) (lf 1071953475720282160) (lf 139652943757470) (lf 139652943757470)) (lf 3162383) (lf 9371954901322555981888))) (node (node (node (lf 1216014782356905990) (lf 16577200282) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 3825639465) (lf 1044931880506163248) (lf 3825639465) (lf 3825639465)) (lf 1639371844329750628) (lf 3473789)) (node (node (lf 12483518610) (lf 1071965574978715718) (lf 12483518610) (lf 12483518610)) (node (lf 106115557171361) (lf 90170691551268) (lf 106115557171361) (lf 106115557171361)) (lf 9224480056518695862450) (lf 1008900884732313624)) (node (node (lf 6912598055) (lf 738665111048454152) (lf 6912598055) (lf 6912598055)) (node (lf 1108007568553951382) (lf 9445624768634053771300) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2105473) (lf 8855464068462118993960)) (node (node (lf 855780697969049742) (lf 1044923084010487822) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6913040483) (lf 1153049060573184104) (lf 6913040483) (lf 6913040483)) (lf 3440943) (lf 9298194964217533874272)))) (node (node (node (node (lf 1204357) (lf 135800021909512) (lf 1204357) (lf 1204357)) (node (lf 7084346957107568115856) (lf 1153024868230365198) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 131407277777123) (lf 122053039210576) (lf 131407277777123) (lf 131407277777123)) (lf 3162439)) (node (node (lf 10403094675) (lf 130852622098542) (lf 10403094675) (lf 10403094675)) (node (lf 105016045559963) (lf 130851816718444) (lf 105016045559963) (lf 105016045559963)) (lf 1974385) (lf 783718703803252776)) (node (node (lf 123705863954585) (lf 6051171642093026263048) (lf 123705863954585) (lf 123705863954585)) (node (lf 15436792007) (lf 127555966599272) (lf 15436792007) (lf 15436792007)) (lf 2023639) (lf 963864888861179934)) (node (node (lf 128104447402149) (lf 9445525674049088651272) (lf 128104447402149) (lf 128104447402149)) (node (lf 991329) (lf 7248412714) (lf 991329) (lf 991329)) (lf 141304359002353) (lf 1008922876307046484))) (node (node (node (lf 1105927) (lf 1112516660436992008) (lf 1105927) (lf 1105927)) (node (lf 103916265447589) (lf 1152999578523238414) (lf 103916265447589) (lf 103916265447589)) (lf 7584161895) (lf 3342687)) (node (node (lf 954862087250813060) (lf 135805256138794) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362592315) (lf 90170289127460) (lf 4362592315) (lf 4362592315)) (lf 70926084153393) (lf 1116988374764159022)) (node (node (lf 1351717) (lf 1044916486538067976) (lf 1351717) (lf 1351717)) (node (lf 876611) (lf 122056528986206) (lf 876611) (lf 876611)) (lf 17114816699) (lf 6862999535715749363752)) (node (node (lf 8560081976655523119240) (lf 74774039101448) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 69825364418591) (lf 999895880608383024) (lf 69825364418591) (lf 69825364418591)) (lf 9482761497348356702400) (lf 1135043457082949752))) (node (node (node (lf 92918464454791) (lf 1071955127135223822) (lf 92918464454791) (lf 92918464454791)) (node (lf 1564851) (lf 90169886474276) (lf 1564851) (lf 1564851)) (lf 132506789388457) (lf 3375473)) (node (node (lf 88520954929301) (lf 12617932880) (lf 88520954929301) (lf 88520954929301)) (node (lf 9371810785588751483038) (lf 108861986570310) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 2007251) (lf 1144037460319125600)) (node (node (lf 125906229469349) (lf 87970057371656) (lf 125906229469349) (lf 125906229469349)) (node (lf 14295916691) (lf 8560081973902582349860) (lf 14295916691) (lf 14295916691)) (lf 115457138711704186634616894) (lf 9150449844055423057960)) (node (node (lf 61026184060943) (lf 81373390798862) (lf 61026184060943) (lf 61026184060943)) (node (lf 8657838175) (lf 999907981544636486) (lf 8657838175) (lf 8657838175)) (lf 3424537) (lf 9298276011418640646208))) (node (node (node (lf 96217938927759) (lf 108861986889798) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362543129) (lf 12617678928) (lf 4362543129) (lf 4362543129)) (lf 1957999) (lf 3441023)) (node (node (lf 88521357615247) (lf 127555362160720) (lf 88521357615247) (lf 88521357615247)) (node (lf 141300197728417) (lf 108862389141546) (lf 141300197728417) (lf 141300197728417)) (lf 16980582645) (lf 8855220865286147522584)) (node (node (lf 15503532199) (lf 8781388844198808289288) (lf 15503532199) (lf 15503532199)) (node (lf 6510272597) (lf 1071946878650286116) (lf 6510272597) (lf 6510272597)) (lf 70927023841345) (lf 9150666016837537234984)) (node (node (lf 8781505959783715618958) (lf 738668409583337486) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 126459139874978) (lf 999907975236288582) (lf 126459139874978) (lf 126459139874978)) (lf 3391797) (lf 9298276029010826690656)))) (node (node (node (node (lf 1335443) (lf 98415417835528) (lf 1335443) (lf 1335443)) (node (lf 8855301943827363070096) (lf 891790798793261070) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 128108608413863) (lf 1071984262045827152) (lf 128108608413863) (lf 128108608413863)) (lf 3293515)) (node (node (lf 7748434236364146507923) (lf 891811143516471332) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004373065261234) (lf 12617777306) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 62129856946225) (lf 98967590404148)) (node (node (lf 123705863905425) (lf 8190993954647226564616) (lf 123705863905425) (lf 123705863905425)) (node (lf 126458200121478) (lf 108862389223494) (lf 126458200121478) (lf 126458200121478)) (lf 141303956185273) (lf 9150666011339979096094)) (node (node (lf 101716705222821) (lf 1044938476770623496) (lf 101716705222821) (lf 101716705222821)) (node (lf 778331) (lf 130849266565162) (lf 778331) (lf 778331)) (lf 141304224751857) (lf 1117010366875762774))) (node (node (node (lf 4764852231) (lf 1071955126732570632) (lf 4764852231) (lf 4764852231)) (node (lf 103915996881045) (lf 12617728148) (lf 103915996881045) (lf 103915996881045)) (lf 7584161893) (lf 3408231)) (node (node (lf 10671562903) (lf 1112497971423395888) (lf 10671562903) (lf 10671562903)) (node (lf 8523341883) (lf 10335649834) (lf 8523341883) (lf 8523341883)) (lf 141303419363561) (lf 1008911879311720512)) (node (node (lf 10773348921001831055364) (lf 738675010411200520) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6376005711) (lf 1071984265401319528) (lf 6376005711) (lf 6376005711)) (lf 8658067565) (lf 9297969753449839362088)) (node (node (lf 1342130966160039970) (lf 8781650052977196253192) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 105785658228184424395685918) (lf 1153018270220681264) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3547567) (lf 9298167915131978907694))) (node (node (node (lf 6198790635083801870468) (lf 135802974797894) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1564823) (lf 122055723565098) (lf 1564823) (lf 1564823)) (lf 1117020816129425576) (lf 3252619)) (node (node (lf 101715631349909) (lf 108857020432435) (lf 101715631349909) (lf 101715631349909)) (node (lf 1441222253865320504) (lf 127553684439120) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 2023635) (lf 1144046256412147824)) (node (node (lf 6641602578041397330052) (lf 87970057682952) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14295916693) (lf 103365099520036) (lf 14295916693) (lf 14295916693)) (lf 141304358887615) (lf 8265096200508301541416)) (node (node (lf 91277957943850287122137102) (lf 738675010813853710) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1056865) (lf 1153030368875511878) (lf 1056865) (lf 1056865)) (lf 3326245) (lf 9150548947436481200212))) (node (node (node (lf 95668115996815) (lf 98417297850404) (lf 95668115996815) (lf 95668115996815)) (node (lf 12416622745) (lf 999907978860281926) (lf 12416622745) (lf 12416622745)) (lf 110620845065368920025317422) (lf 810740296400142376)) (node (node (lf 122606352326807) (lf 130849266335795) (lf 122606352326807) (lf 122606352326807)) (node (lf 141300197630113) (lf 10738303018) (lf 141300197630113) (lf 141300197630113)) (lf 16980549861) (lf 8265096191712208519192)) (node (node (lf 15503581351) (lf 74772159741960) (lf 15503581351) (lf 15503581351)) (node (lf 794711) (lf 1071946878650515492) (lf 794711) (lf 794711)) (lf 70927023743073) (lf 9372080988917983051816)) (node (node (lf 62126769446959) (lf 78070694625294) (lf 62126769446959) (lf 62126769446959)) (node (lf 13134604255219359170596) (lf 1153030364848586822) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3424567) (lf 9150666049822886068324))))) (node (node (node (node (node (lf 286725) (lf 9372063014101892137072) (lf 286725) (lf 286725)) (node (lf 97318524526761) (lf 8560081961807954444302) (lf 97318524526761) (lf 97318524526761)) (node (lf 16443580645) (lf 1044943972449714246) (lf 16443580645) (lf 16443580645)) (lf 3522875)) (node (node (lf 97317584773257) (lf 12013797456) (lf 97317584773257) (lf 97317584773257)) (node (lf 12416524441) (lf 122055723565136) (lf 12416524441) (lf 12416524441)) (lf 140203907735727) (lf 1080987063388209219)) (node (node (lf 105014032031887) (lf 1071984266676387944) (lf 105014032031887) (lf 105014032031887)) (node (lf 1876181) (lf 999895885037682736) (lf 1876181) (lf 1876181)) (lf 2023543) (lf 9150548914451132366872)) (node (node (lf 57727649128485) (lf 846773496096096264) (lf 57727649128485) (lf 57727649128485)) (node (lf 8120885273) (lf 108857020432426) (lf 8120885273) (lf 8120885273)) (lf 70926889590849) (lf 1135006073687605300))) (node (node (node (lf 303109) (lf 891811141637423112) (lf 303109) (lf 303109)) (node (lf 1532083) (lf 78072573984782) (lf 1532083) (lf 1532083)) (node (lf 9076870068535266394278) (lf 1071984262045859944) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342673)) (node (node (lf 117108257235077) (lf 1071955128611618852) (lf 117108257235077) (lf 117108257235077)) (node (lf 139100905971885) (lf 10738679916) (lf 139100905971885) (lf 139100905971885)) (lf 62129856716849) (lf 126455381098598)) (node (node (lf 1008911880453030032) (lf 87970863448072) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 581641) (lf 1153030366996463686) (lf 581641) (lf 581641)) (lf 1153058410315186360) (lf 963864889532268584)) (node (node (lf 128104447385737) (lf 8191246156226359771144) (lf 128104447385737) (lf 128104447385737)) (node (lf 1024085) (lf 103365905055792) (lf 1024085) (lf 1024085)) (lf 141303956250817) (lf 1135030262943416416))) (node (node (node (lf 10134610055) (lf 98415820488718) (lf 10134610055) (lf 10134610055)) (node (lf 466983) (lf 108862389780550) (lf 466983) (lf 466983)) (lf 8121032745) (lf 3309933)) (node (node (lf 14429708439) (lf 135801498075184) (lf 14429708439) (lf 14429708439)) (node (lf 17114341567) (lf 1044931880908816432) (lf 17114341567) (lf 17114341567)) (lf 140753663541424) (lf 1008923973939626070)) (node (node (lf 125905424130211) (lf 84671522799624) (lf 125905424130211) (lf 125905424130211)) (node (lf 5302181903) (lf 90165322530852) (lf 5302181903) (lf 5302181903)) (lf 140754468946164) (lf 8264979106917989695528)) (node (node (lf 11812577444) (lf 1152996279988355080) (lf 11812577444) (lf 11812577444)) (node (lf 123160269340830) (lf 1044931877821808688) (lf 123160269340830) (lf 123160269340830)) (lf 3260685) (lf 8855446067257749012544))) (node (node (node (lf 756688309946753156) (lf 16577101932) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 9076653869361316282518) (lf 103365905383472) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 7449960491) (lf 3187075)) (node (node (lf 102265185853586) (lf 1112516664597741638) (lf 102265185853586) (lf 102265185853586)) (node (lf 141300197744817) (lf 140747824169068) (lf 141300197744817) (lf 141300197744817)) (lf 1859795) (lf 783720903363379224)) (node (node (lf 8412526040113757855876) (lf 738665108498317320) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 122609976631495) (lf 8191246171619522560036) (lf 122609976631495) (lf 122609976631495)) (lf 9445881521099734106302) (lf 9150593959243499175976)) (node (node (lf 131403519221903) (lf 1153006176532693006) (lf 131403519221903) (lf 131403519221903)) (node (lf 15101313184) (lf 122058408034398) (lf 15101313184) (lf 15101313184)) (lf 3309867) (lf 9150593984532266614870)))) (node (node (node (node (lf 548899) (lf 806222407751811080) (lf 548899) (lf 548899)) (node (lf 132503030849705) (lf 103363623125006) (lf 132503030849705) (lf 132503030849705)) (node (lf 1892455) (lf 1153030364848816198) (lf 1892455) (lf 1892455)) (lf 3440961)) (node (node (lf 96767761850504) (lf 12013797484) (lf 96767761850504) (lf 96767761850504)) (node (lf 1531963) (lf 140747421515856) (lf 1531963) (lf 1531963)) (lf 139654084812974) (lf 1008893187614048286)) (node (node (lf 8191210140627843104918) (lf 666610819303325704) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6912925767) (lf 1153018272368558128) (lf 6912925767) (lf 6912925767)) (lf 2040055) (lf 9150666008041444212760)) (node (node (lf 89464347826477860678582280) (lf 8560081958509419560968) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 991317) (lf 1153030364848504874) (lf 991317) (lf 991317)) (lf 70926621089857) (lf 1135012670757371968))) (node (node (node (lf 11074183301) (lf 74774777298952) (lf 11074183301) (lf 11074183301)) (node (lf 1387139475112869924) (lf 8781650056275731136526) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 1908841) (lf 3211615)) (node (node (lf 954862087250813074) (lf 12013142058) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1135012671898730668) (lf 891802896508174372) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 70926084186193) (lf 810743600102408238)) (node (node (lf 11208532131) (lf 103364026236936) (lf 11208532131) (lf 11208532131)) (node (lf 7047094281) (lf 130852622024784) (lf 7047094281) (lf 7047094281)) (lf 8523833403) (lf 1116987276863143976)) (node (node (lf 128105521160329) (lf 9445624753240890982408) (lf 128105521160329) (lf 128105521160329)) (node (lf 53332690001951) (lf 8560181059691454447664) (lf 53332690001951) (lf 53332690001951)) (lf 9482770506747171569856) (lf 1117024660526923888))) (node (node (node (lf 13356032135) (lf 135799216144398) (lf 13356032135) (lf 13356032135)) (node (lf 1515687) (lf 891802896105521188) (lf 1515687) (lf 1515687)) (lf 132506789404841) (lf 3285391)) (node (node (lf 1677910025) (lf 1153057306105086000) (lf 1677910025) (lf 1677910025)) (node (lf 12819226783) (lf 108864268877894) (lf 12819226783) (lf 12819226783)) (lf 2023669) (lf 1080987065535823968)) (node (node (lf 99517413531813) (lf 1071941382837223432) (lf 99517413531813) (lf 99517413531813)) (node (lf 7584096337) (lf 7305703376888051138596) (lf 7584096337) (lf 7584096337)) (lf 2089087) (lf 7896071247040891846696)) (node (node (lf 1433647) (lf 81373390569486) (lf 1433647) (lf 1433647)) (node (lf 1843297) (lf 1153018270220910640) (lf 1843297) (lf 1843297)) (lf 3211535) (lf 9150666030031676768320))) (node (node (node (lf 1216014783430647814) (lf 12013748266) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 3825639449) (lf 96766956240944) (lf 3825639449) (lf 3825639449)) (lf 1639378441600868458) (lf 3359103)) (node (node (lf 102265185853586) (lf 1112519963132674118) (lf 102265185853586) (lf 102265185853586)) (node (lf 141300197728441) (lf 1044925284241702948) (lf 141300197728441) (lf 141300197728441)) (lf 8121131061) (lf 1080958478770372632)) (node (node (lf 11342766243) (lf 8191093033839028895752) (lf 11342766243) (lf 11342766243)) (node (lf 1108003719927611542) (lf 999889283538616356) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 70927023841401) (lf 9150611973642008690728)) (node (node (lf 1071961176731410598) (lf 87970460565518) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 15504023779) (lf 130854501073004) (lf 15504023779) (lf 15504023779)) (lf 3178801) (lf 9150666047623862812768)))) (node (node (node (node (lf 1335429) (lf 98417029218312) (lf 1335429) (lf 1335429)) (node (lf 8855301943827497320616) (lf 891790796914212878) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 128108608643271) (lf 1071978764487606352) (lf 128108608643271) (lf 128108608643271)) (lf 3211591)) (node (node (lf 14161191059) (lf 140749502152832) (lf 14161191059) (lf 14161191059)) (node (lf 138001394393243) (lf 90170692157476) (lf 138001394393243) (lf 138001394393243)) (lf 62129856946281) (lf 864783497096069160)) (node (node (lf 106113677910161) (lf 846754804398145544) (lf 106113677910161) (lf 106113677910161)) (node (lf 14362927238) (lf 12617777260) (lf 14362927238) (lf 14362927238)) (lf 8658034793) (lf 1008900885134966814)) (node (node (lf 97318121824393) (lf 891816089439748104) (lf 97318121824393) (lf 97318121824393)) (node (lf 794649) (lf 130849266335786) (lf 794649) (lf 794649)) (lf 141304359002337) (lf 1117009267364134996))) (node (node (node (lf 1006706695) (lf 98415418376200) (lf 1006706695) (lf 1006706695)) (node (lf 103916265447573) (lf 10738679956) (lf 103916265447573) (lf 103916265447573)) (lf 8121032807) (lf 3391845)) (node (node (lf 1237015) (lf 130849266098218) (lf 1237015) (lf 1237015)) (node (lf 4362592303) (lf 12617728042) (lf 4362592303) (lf 4362592303)) (lf 62129454063665) (lf 1135002773273673774)) (node (node (lf 55528894308389) (lf 81372988145672) (lf 55528894308389) (lf 55528894308389)) (node (lf 876635) (lf 1071978767843180638) (lf 876635) (lf 876635)) (lf 139654890217658) (lf 7084360464600666636328)) (node (node (lf 8560118009301034123400) (lf 1071931485487497224) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 105785658228184424664186958) (lf 1044931877553176624) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3162371) (lf 1144050656337707128))) (node (node (node (lf 92919001325703) (lf 98417297752100) (lf 92919001325703) (lf 92919001325703)) (node (lf 1466535) (lf 12617678890) (lf 1466535) (lf 1466535)) (lf 136904835899561) (lf 3482023)) (node (node (lf 84122774184073) (lf 16577429584) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581121) (lf 108861986799686) (lf 1581121) (lf 1581121)) (lf 2007219) (lf 1080989264559079524)) (node (node (lf 125905424130181) (lf 792721504474628104) (lf 125905424130181) (lf 125905424130181)) (node (lf 14430134419) (lf 792723701618835492) (lf 14430134419) (lf 14430134419)) (lf 141304358985967) (lf 9298023796645367906344)) (node (node (lf 25841409253391) (lf 1071938084704993294) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510338129) (lf 1044943977818423366) (lf 6510338129) (lf 6510338129)) (lf 3490073) (lf 9372062987713613070400))) (node (node (node (lf 783713206245908614) (lf 12013748304) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8120705081) (lf 12617678956) (lf 8120705081) (lf 8120705081)) (lf 69826572574767) (lf 123154966773827)) (node (node (lf 105014166282395) (lf 135805256138832) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115288670369) (lf 10738073642) (lf 106115288670369) (lf 106115288670369)) (lf 16712114405) (lf 8264952076524132401176)) (node (node (lf 11745419427) (lf 792708304429465608) (lf 11745419427) (lf 11745419427)) (node (lf 712789) (lf 8560289139485441769508) (lf 712789) (lf 712789)) (lf 70927023808625) (lf 9298239969427482083368)) (node (node (lf 1071961176664227982) (lf 8191093037137563779086) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1876069) (lf 1044943972181082182) (lf 1876069) (lf 1876069)) (lf 3424565) (lf 9372063005305799114848)))) (node (node (node (node (lf 89070240841860) (lf 135798813179912) (lf 89070240841860) (lf 89070240841860)) (node (lf 434227) (lf 8781541969884674048014) (lf 434227) (lf 434227)) (node (lf 131407143526599) (lf 1153049056546455632) (lf 131407143526599) (lf 131407143526599)) (lf 3342667)) (node (node (lf 99516071190675) (lf 98417297195044) (lf 99516071190675) (lf 99516071190675)) (node (lf 1126004372998078618) (lf 108862389829702) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 62129856913489) (lf 105564660170816)) (node (node (lf 123708011454617) (lf 8559928836122088685576) (lf 123708011454617) (lf 123708011454617)) (node (lf 663623) (lf 999907979665588294) (lf 663623) (lf 663623)) (lf 1153058410315284712) (lf 9298239963929923944478)) (node (node (lf 97318121808009) (lf 103363220701192) (lf 97318121808009) (lf 97318121808009)) (node (lf 8389402715) (lf 140746079174698) (lf 8389402715) (lf 8389402715)) (lf 141304224751841) (lf 1144031964640034902))) (node (node (node (lf 9597689991) (lf 1112519958971924488) (lf 9597689991) (lf 9597689991)) (node (lf 134702859460773) (lf 108861987127366) (lf 134702859460773) (lf 134702859460773)) (lf 8121032805) (lf 3457383)) (node (node (lf 10268893319) (lf 98418102501424) (lf 10268893319) (lf 10268893319)) (node (lf 8523341871) (lf 140747824169002) (lf 8523341871) (lf 8523341871)) (lf 132507192074417) (lf 1080969473349779520)) (node (node (lf 10773348927598900822020) (lf 84671522488328) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7449747535) (lf 1153049058694135912) (lf 7449747535) (lf 7449747535)) (lf 8389566573) (lf 9371756729744811786280)) (node (node (lf 1342130966965370923) (lf 1044909887589253128) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 140202833862871) (lf 8560289146082511536176) (lf 140202833862871) (lf 140202833862871)) (lf 3227913) (lf 9150666023434607001652))) (node (node (node (lf 684626317392527492) (lf 12013699152) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 2023615) (lf 127553281785898) (lf 2023615) (lf 2023615)) (lf 1117024664621465768) (lf 3375481)) (node (node (lf 101715094446217) (lf 108863664291910) (lf 101715094446217) (lf 101715094446217)) (node (lf 11806492703664705568816) (lf 10335649872) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 2023603) (lf 1135043455203901560)) (node (node (lf 8412526040113757855906) (lf 999887087334047752) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16443416725) (lf 999902482375884836) (lf 16443416725) (lf 16443416725)) (lf 141304358756543) (lf 9150539916047970631720)) (node (node (lf 97318524477583) (lf 792718206342397966) (lf 97318524477583) (lf 97318524477583)) (node (lf 8657838161) (lf 122058407919696) (lf 8657838161) (lf 8657838161)) (lf 3424553) (lf 8855446078252865290324))) (node (node (node (lf 95668115988614) (lf 12013797418) (lf 95668115988614) (lf 95668115988614)) (node (lf 16711622837) (lf 1044943975134068806) (lf 16711622837) (lf 16711622837)) (lf 110621361578709332567638062) (lf 1116985074618228776)) (node (node (lf 105014166282383) (lf 130853897093200) (lf 105014166282383) (lf 105014166282383)) (node (lf 9445602264933327044768) (lf 130852622024746) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16980549845) (lf 8855392002071987912728)) (node (node (lf 15503515783) (lf 999873890375516168) (lf 15503515783) (lf 15503515783)) (node (lf 8120967255) (lf 96762392346666) (lf 8120967255) (lf 8120967255)) (lf 70927023743041) (lf 963865989312331822)) (node (node (lf 62126769446953) (lf 1044913185855193102) (lf 62126769446953) (lf 62126769446953)) (node (lf 13134604257418583777316) (lf 8560289158177139441734) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3473719) (lf 9298240002412830916708))))) (node (node (node (node (node (lf 548869) (lf 9372081028500401651824) (lf 548869) (lf 548869)) (node (lf 97318524526737) (lf 792711606990929934) (lf 97318524526737) (lf 97318524526737)) (node (lf 15638241445) (lf 8781695123058330501190) (lf 15638241445) (lf 15638241445)) (lf 3350935)) (node (node (lf 87970662170760) (lf 10738393168) (lf 87970662170760) (lf 87970662170760)) (node (lf 16711622825) (lf 127553281785936) (lf 16711622825) (lf 16711622825)) (lf 140203773452463) (lf 1117024657037197379)) (node (node (lf 122606218076303) (lf 1112519965414375528) (lf 122606218076303) (lf 122606218076303)) (node (lf 1745029) (lf 1044931881311469616) (lf 1745029) (lf 1745029)) (lf 991351) (lf 8855446045267516456984)) (node (node (lf 57727112224777) (lf 7305703361494888349704) (lf 57727112224777) (lf 57727112224777)) (node (lf 794709) (lf 999907975236206634) (lf 794709) (lf 794709)) (lf 70926889525345) (lf 963875884916981824))) (node (node (node (lf 10000343173) (lf 1112497968739041288) (lf 10000343173) (lf 10000343173)) (node (lf 1466531) (lf 1071934784022380558) (lf 1466531) (lf 1466531)) (node (lf 9076843046387410583718) (lf 1153049056546488424) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3195229)) (node (node (lf 117110136316053) (lf 98418102239274) (lf 117110136316053) (lf 117110136316053)) (node (lf 864795044787683500) (lf 130852622385262) (lf 864795044787683500) (lf 864795044787683500)) (lf 70926084186217) (lf 131952939237488)) (node (node (lf 1335331) (lf 738671711876317192) (lf 1335331) (lf 1335331)) (node (lf 7047012361) (lf 122056528871504) (lf 7047012361) (lf 7047012361)) (lf 8523849851) (lf 1008900885806055464)) (node (node (lf 101716705222793) (lf 8560181037701221892104) (lf 101716705222793) (lf 101716705222793)) (node (lf 1567320846489043028) (lf 1153024870512066608) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 141303419248833) (lf 1144037462198173792))) (node (node (node (lf 11208351879) (lf 806241099852414990) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730989123072213014) (lf 10738630736) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 132506789404901) (lf 3342701)) (node (node (lf 14429642887) (lf 1071953475719815216) (lf 14429642887) (lf 14429642887)) (node (lf 12819325103) (lf 96767358894128) (lf 12819325103) (lf 12819325103)) (lf 140753663492272) (lf 1035945571703898198)) (node (node (lf 99517413499043) (lf 999883788799164424) (lf 99517413499043) (lf 99517413499043)) (node (lf 7449862223) (lf 1044925280483098660) (lf 7449862223) (lf 7449862223)) (lf 140754468946108) (lf 9150422822457658785832)) (node (node (lf 12617908397) (lf 9445804897225986129928) (lf 12617908397) (lf 12617908397)) (node (lf 139653010940062) (lf 8781695110963702595632) (lf 139653010940062) (lf 139653010940062)) (lf 3293453) (lf 9150593972437638709312))) (node (node (node (lf 2195460) (lf 130853897404526) (lf 2195460) (lf 2195460)) (node (lf 1515577) (lf 891809493175287856) (lf 1515577) (lf 1515577)) (lf 8255266859) (lf 3219847)) (node (node (lf 10604470418) (lf 135802974470214) (lf 10604470418) (lf 10604470418)) (node (lf 141300197744801) (lf 90170691239972) (lf 141300197744801) (lf 141300197744801)) (lf 1859763) (lf 954857689203769368)) (node (node (lf 3154452519) (lf 6493992579054663139336) (lf 3154452519) (lf 3154452519)) (node (lf 122609976533143) (lf 891802893421166628) (lf 122609976533143) (lf 122609976533143)) (lf 9445881521099733975230) (lf 9298167911833444024360)) (node (node (lf 131403384938639) (lf 891800696679612430) (lf 131403384938639) (lf 131403384938639)) (node (lf 140752589668512) (lf 1071978769722228830) (lf 140752589668512) (lf 140752589668512)) (lf 3326251) (lf 9150666042126304673878)))) (node (node (node (node (lf 9518817198302440767492) (lf 98416223911944) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 132503030833321) (lf 1044938477173276686) (lf 132503030833321) (lf 132503030833321)) (node (lf 61029942616135) (lf 9445804931310846591046) (lf 61029942616135) (lf 61029942616135)) (lf 3522881)) (node (node (lf 1204243) (lf 130852622024755) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957909034) (lf 1071978767037874270) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1144046262788341934) (lf 1144001176435408926)) (node (node (lf 8191210140627843072142) (lf 693632417067548680) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 98531217821735768159698950) (lf 12617777232) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2089207) (lf 9298239960631389061144)) (node (node (lf 97318121824421) (lf 792708308456046600) (lf 97318121824421) (lf 97318121824421)) (node (lf 696345) (lf 122052099571754) (lf 696345) (lf 696345)) (lf 70926620958785) (lf 1144019870012129344))) (node (node (node (lf 1220741) (lf 135798813491208) (lf 1220741) (lf 1220741)) (node (lf 11363716797751741530148) (lf 1044913186124136462) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 7047274597) (lf 3277151)) (node (node (lf 7822230218758660702340) (lf 16576544810) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1135012671898681516) (lf 90170288898084) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 70926084186161) (lf 1008901983707070510)) (node (node (lf 15235063971) (lf 891794099207192584) (lf 15235063971) (lf 15235063971)) (node (lf 860169) (lf 140748226822224) (lf 860169) (lf 860169)) (lf 17114833147) (lf 1144008874627416104)) (node (node (lf 6789194545579406164104) (lf 999873890375827464) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 69825498701855) (lf 891809490490933296) (lf 69825498701855) (lf 69825498701855)) (lf 9482770506746634698944) (lf 1135039059036438640))) (node (node (node (lf 1122313) (lf 1044933529370951694) (lf 1122313) (lf 1122313)) (node (lf 1515671) (lf 90169886244900) (lf 1515671) (lf 1515671)) (lf 136904835915945) (lf 3309935)) (node (node (lf 3825410057) (lf 108864268189747) (lf 3825410057) (lf 3825410057)) (node (lf 17114325167) (lf 12617728080) (lf 17114325167) (lf 17114325167)) (lf 2056437) (lf 1117015862554853472)) (node (node (lf 95119098552453) (lf 1153006176130039816) (lf 95119098552453) (lf 95119098552453)) (node (lf 1513271053890756686) (lf 792723699739787300) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 70927023726687) (lf 8265006128515753967656)) (node (node (lf 26941189349391) (lf 999880490666934286) (lf 26941189349391) (lf 26941189349391)) (node (lf 794719) (lf 9445804919216218685488) (lf 794719) (lf 794719)) (lf 3326223) (lf 9298239982621621616704))) (node (node (node (lf 1216014783430770703) (lf 98418103107632) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8120639541) (lf 1071953478270435376) (lf 8120639541) (lf 8120639541)) (lf 1639378441399517284) (lf 3383707)) (node (node (lf 1302559) (lf 122057803939920) (lf 1302559) (lf 1302559)) (node (lf 106115557105825) (lf 90170691780644) (lf 106115557105825) (lf 106115557105825)) (lf 8389566565) (lf 1116987275789402136)) (node (node (lf 11745435815) (lf 8560027915313891016712) (lf 11745435815) (lf 11745435815)) (node (lf 1108007568553853078) (lf 1044925280483409956) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 70927023841393) (lf 8855473075661373751336)) (node (node (lf 1071953480082833550) (lf 1071944681774759950) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 15369789603) (lf 140750105870444) (lf 15369789603) (lf 15369789603)) (lf 3211569) (lf 9298240000213807661152)))) (node (node (node (node (lf 1204359) (lf 135800424562696) (lf 1204359) (lf 1204359)) (node (lf 8855234388183685070992) (lf 8191246159524894654478) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 131407277777095) (lf 1153043558988234832) (lf 131407277777095) (lf 131407277777095)) (lf 3162443)) (node (node (lf 10403111059) (lf 806241101328810020) (lf 10403111059) (lf 10403111059)) (node (lf 138001528610971) (lf 10738679850) (lf 138001528610971) (lf 138001528610971)) (lf 70926084202605) (lf 1080956279210246184)) (node (node (lf 123705863954577) (lf 7305550239107557474312) (lf 123705863954577) (lf 123705863954577)) (node (lf 15436669062) (lf 130854501482606) (lf 15436669062) (lf 15436669062)) (lf 113643749955258445950943288) (lf 1116987276192055326)) (node (node (lf 128104984289447) (lf 103363220471816) (lf 128104984289447) (lf 128104984289447)) (node (lf 8120967193) (lf 1044957166320730154) (lf 8120967193) (lf 8120967193)) (lf 141304358969585) (lf 1008923975818674262))) (node (node (node (lf 1543626759) (lf 135798813720584) (lf 1543626759) (lf 1543626759)) (node (lf 134702859493557) (lf 10335977514) (lf 134702859493557) (lf 134702859493557)) (lf 7047274537) (lf 3424613)) (node (node (lf 2080579607) (lf 130853897093162) (lf 2080579607) (lf 2080579607)) (node (lf 4362592287) (lf 108861986488362) (lf 4362592287) (lf 4362592287)) (lf 70926083956785) (lf 1144009972528431150)) (node (node (lf 10773132748219717271556) (lf 1071938084302340104) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1486246157188972610) (lf 1153043561135997022) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 2072701) (lf 8264952085320225423400)) (node (node (lf 8560118009301034107016) (lf 8560289124092278980616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 105784551419033653416149022) (lf 96764271657008) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3318163) (lf 1144052855360962684))) (node (node (node (lf 92919001325701) (lf 98418103058480) (lf 92919001325701) (lf 92919001325701)) (node (lf 1466519) (lf 108861583835178) (lf 1466519) (lf 1466519)) (lf 136905372803241) (lf 3539313)) (node (node (lf 88520954929289) (lf 130854501638254) (lf 88520954929289) (lf 88520954929289)) (node (lf 70922862534705) (lf 1071965573300994118) (lf 70922862534705) (lf 70922862534705)) (lf 2056439) (lf 1117024658647875696)) (node (node (lf 99517413499013) (lf 103364831543304) (lf 99517413499013) (lf 99517413499013)) (node (lf 117661972979858) (lf 8781442902787499622436) (lf 117661972979858) (lf 117661972979858)) (lf 141304358985951) (lf 9371810772940340330536)) (node (node (lf 34637770743823) (lf 1153002877997809678) (lf 34637770743823) (lf 34637770743823)) (node (lf 70925010329681) (lf 108864268501062) (lf 70925010329681) (lf 70925010329681)) (lf 3227941) (lf 9372081002112122585152))) (node (node (node (lf 86871083442310) (lf 16577151056) (lf 86871083442310) (lf 86871083442310)) (node (lf 8120639529) (lf 140750106034304) (lf 8120639529) (lf 8120639529)) (lf 110621361578709332567834702) (lf 131951059927107)) (node (node (lf 122606352326811) (lf 12013371472) (lf 122606352326811) (lf 122606352326811)) (node (lf 141300197695665) (lf 122056528871466) (lf 141300197695665) (lf 141300197695665)) (lf 16712114389) (lf 8265006119719660945432)) (node (node (lf 15503515811) (lf 103363220160520) (lf 15503515811) (lf 15503515811)) (node (lf 8120885333) (lf 999889284478255140) (lf 8120885333) (lf 8120885333)) (lf 70927023808609) (lf 9298275998224501112872)) (node (node (lf 1450033) (lf 8560027918612425900046) (lf 1450033) (lf 1450033)) (node (lf 59930430971941) (lf 108858899562566) (lf 59930430971941) (lf 59930430971941)) (lf 3473717) (lf 8855473108646722584676)))) (node (node (node (node (lf 1089541) (lf 806241099449761800) (lf 1089541) (lf 1089541)) (node (lf 483379) (lf 9445624756539425865742) (lf 483379) (lf 483379)) (node (lf 127008828350631) (lf 130849266565200) (lf 127008828350631) (lf 127008828350631)) (lf 3178833)) (node (node (lf 117108257235091) (lf 135800692539428) (lf 117108257235091) (lf 117108257235091)) (node (lf 103916399665325) (lf 10738679888) (lf 103916399665325) (lf 103916399665325)) (lf 62129856913457) (lf 117659288076374)) (node (node (lf 123708011454609) (lf 639585921125171208) (lf 123708011454609) (lf 123708011454609)) (node (lf 7047094343) (lf 1044943975939375174) (lf 7047094343) (lf 7047094343)) (lf 9445854497302812360888) (lf 810742502201393192)) (node (node (lf 128104984289445) (lf 1071960074534895624) (lf 128104984289445) (lf 128104984289445)) (node (lf 794715) (lf 891816092124102704) (lf 794715) (lf 794715)) (lf 141304224686305) (lf 1026943871886327904))) (node (node (node (lf 10134560903) (lf 1153019920025387016) (lf 10134560903) (lf 10134560903)) (node (lf 9002857885867424759972) (lf 10335977552) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 7047258153) (lf 3178861)) (node (node (lf 14429659287) (lf 999897535378866224) (lf 14429659287) (lf 14429659287)) (node (lf 8523341855) (lf 103365905432624) (lf 8523341855) (lf 8523341855)) (lf 141303419363505) (lf 1116998270368809024)) (node (node (lf 10773348927599102173188) (lf 792718205939744776) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 5436465167) (lf 130852622024812) (lf 5436465167) (lf 5436465167)) (lf 14020102025499227619436) (lf 7084387486198430908456)) (node (node (lf 1342130966965346338) (lf 8781695088973470040072) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 123710025162911) (lf 999895881548021808) (lf 123710025162911) (lf 123710025162911)) (lf 3178765) (lf 9298239976024551850036))) (node (node (node (lf 756683911430455428) (lf 16577101904) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1368215) (lf 9932996650) (lf 1368215) (lf 1368215)) (lf 1117024664621449384) (lf 3408249)) (node (node (lf 101715631349897) (lf 108859637760070) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115691421857) (lf 130852219371600) (lf 106115691421857) (lf 106115691421857)) (lf 2056419) (lf 1144050654458658936)) (node (node (lf 8412490009117514285188) (lf 1044923083607834632) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 134154714497172) (lf 1044938478649671716) (lf 134154714497172) (lf 134154714497172)) (lf 140204578824415) (lf 8265105207707556298792)) (node (node (lf 131403519221927) (lf 891797398144729102) (lf 131403519221927) (lf 131403519221927)) (node (lf 8657838161) (lf 12617351248) (lf 8657838161) (lf 8657838161)) (lf 3457321) (lf 9150593983432754987092))) (node (node (node (lf 88520417992841) (lf 108863664947270) (lf 88520417992841) (lf 88520417992841)) (node (lf 12953526441) (lf 108861584146502) (lf 12953526441) (lf 12953526441)) (lf 110621361578709332299202606) (lf 1134999473396146216)) (node (node (lf 122606352326799) (lf 135805658841168) (lf 122606352326799) (lf 122606352326799)) (node (lf 581699) (lf 103365905481776) (lf 581699) (lf 581699)) (lf 16443547861) (lf 9150539907251877609496)) (node (node (lf 1384489) (lf 1044909887320309768) (lf 1384489) (lf 1384489)) (node (lf 6510272537) (lf 1044931877552914474) (lf 6510272537) (lf 6510272537)) (lf 70927023611969) (lf 1116988376643207214)) (node (node (lf 11216124835161333678120) (lf 7305703364793423233038) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 15638241507) (lf 999907976175927366) (lf 15638241507) (lf 15638241507)) (lf 3359035) (lf 9150666050922397696102))))) (node (node (node (node (node (lf 286727) (lf 9372081032898448162936) (lf 286727) (lf 286727)) (node (lf 132503030849709) (lf 9445525677347623534606) (lf 132503030849709) (lf 132503030849709)) (node (lf 16443547813) (lf 9445777909713082318918) (lf 16443547813) (lf 16443547813)) (lf 3375425)) (node (node (lf 96766755192968) (lf 16577200208) (lf 96766755192968) (lf 96766755192968)) (node (lf 16711622809) (lf 9932996688) (lf 16711622809) (lf 16711622809)) (lf 139654084813030) (lf 94568201715736)) (node (node (lf 122606218043535) (lf 1153049059969204328) (lf 122606218043535) (lf 122606218043535)) (node (lf 15302557828) (lf 96767761547312) (lf 15302557828) (lf 15302557828)) (lf 1040503) (lf 9150593950447406153752)) (node (node (lf 57727649128457) (lf 792708306576998408) (lf 57727649128457) (lf 57727649128457)) (node (lf 8120967253) (lf 1044943972181000234) (lf 8120967253) (lf 8120967253)) (lf 70926889525313) (lf 1008911881190768704))) (node (node (node (lf 11074084997) (lf 74772159815688) (lf 11074084997) (lf 11074084997)) (node (lf 1466515) (lf 1152999578523009038) (lf 1466515) (lf 1466515)) (node (lf 9076870068535266164902) (lf 1153052355081388140) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277149)) (node (node (lf 810731505810817156) (lf 12617932842) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9298023808194401697964) (lf 140748227035264) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 62129722695761) (lf 136350985748600)) (node (node (lf 2885984291) (lf 81372987605000) (lf 2885984291) (lf 2885984291)) (node (lf 860241) (lf 127554087092304) (lf 860241) (lf 860241)) (lf 8389615723) (lf 1026915284315570216)) (node (node (lf 128105521225897) (lf 891787500258377736) (lf 128105521225897) (lf 128105521225897)) (node (lf 1826911) (lf 891809488611885104) (lf 1826911) (lf 1826911)) (lf 9482770506747171700960) (lf 1080989266438127716))) (node (node (node (lf 13355835527) (lf 891811142040076302) (lf 13355835527) (lf 13355835527)) (node (lf 1515699) (lf 127554087452776) (lf 1515699) (lf 1515699)) (lf 136904835916005) (lf 3211631)) (node (node (lf 7895918115861830975622) (lf 1071955129416925232) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819325087) (lf 1071953478673088560) (lf 12819325087) (lf 12819325087)) (lf 958563) (lf 1080981567977685078)) (node (node (lf 125905692565667) (lf 1044919785072951304) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989263) (lf 90167201579044) (lf 6375989263) (lf 6375989263)) (lf 139105000128700) (lf 9297996775047603634216)) (node (node (lf 12617883812) (lf 738671712278970382) (lf 12617883812) (lf 12617883812)) (node (lf 1144037465621446814) (lf 9445777897618454413360) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3326221) (lf 9298167925027583557696))) (node (node (node (lf 1171471) (lf 12013797530) (lf 1171471) (lf 1171471)) (node (lf 4362543157) (lf 96766956011568) (lf 4362543157) (lf 4362543157)) (lf 68727060930661) (lf 3416479)) (node (node (lf 12483543195) (lf 1071965570347876403) (lf 12483543195) (lf 12483543195)) (node (lf 106115557171377) (lf 891802896910827556) (lf 106115557171377) (lf 106115557171377)) (lf 1728691) (lf 963864888458526744)) (node (node (lf 6912548903) (lf 7305649318299359805448) (lf 6912548903) (lf 6912548903)) (node (lf 1108007568553951430) (lf 8781541981979301953572) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9408965512754617893054) (lf 8486529186987256873000)) (node (node (lf 131404458745999) (lf 87970460336142) (lf 131404458745999) (lf 131404458745999)) (node (lf 17181712544) (lf 127555966173288) (lf 17181712544) (lf 17181712544)) (lf 3359023) (lf 9298239994716249522262)))) (node (node (node (node (lf 1106053) (lf 98416626565128) (lf 1106053) (lf 1106053)) (node (lf 132503030833297) (lf 103363623354382) (lf 132503030833297) (lf 132503030833297)) (node (lf 108203214755541699262988326) (lf 1044957166320730192) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3547567)) (node (node (lf 10134659219) (lf 130853897502830) (lf 10134659219) (lf 10134659219)) (node (lf 1414197357364863026) (lf 127553281818728) (lf 1414197357364863026) (lf 1414197357364863026)) (lf 139654017630382) (lf 94569275457576)) (node (node (lf 88521357598865) (lf 720654014831771656) (lf 88521357598865) (lf 88521357598865)) (node (lf 127008023044231) (lf 122058408460382) (lf 127008023044231) (lf 127008023044231)) (lf 2023655) (lf 8855193846986918133790)) (node (node (lf 92919941079177) (lf 8781442887394336833544) (lf 92919941079177) (lf 92919941079177)) (node (lf 8120868889) (lf 127550328799274) (lf 8120868889) (lf 8120868889)) (lf 70926084087873) (lf 963886880033259604))) (node (node (node (lf 1351813) (lf 1044933528968298504) (lf 1351813) (lf 1351813)) (node (lf 1387172460663054386) (lf 1071934784022609934) (lf 1387172460663054386) (lf 1387172460663054386)) (lf 57731273498665) (lf 3318163)) (node (node (lf 954862087049461892) (lf 127555362160682) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564735) (lf 1044925283839049764) (lf 1564735) (lf 1564735)) (lf 62129722499121) (lf 1080959577745129518)) (node (node (lf 1017911383462019235) (lf 81372987916296) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 876623) (lf 1044957170078908510) (lf 876623) (lf 876623)) (lf 16980598971) (lf 6641611585233067819048)) (node (node (lf 8560118009301034123428) (lf 1044909887320621064) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 69825364451359) (lf 9445624775231123537968) (lf 69825364451359) (lf 69825364451359)) (lf 9482770504547611443392) (lf 1144046258291196016))) (node (node (node (lf 9740061028098481635332) (lf 1071934784022142990) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 2023609) (lf 1044925283436396580) (lf 2023609) (lf 2023609)) (lf 136905372803301) (lf 3342703)) (node (node (lf 1261038683667218440) (lf 108864269082694) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 17114325151) (lf 12617728108) (lf 17114325151) (lf 17114325151)) (lf 2007267) (lf 1135030261064368224)) (node (node (lf 125905692598437) (lf 738678308946083848) (lf 125905692598437) (lf 125905692598437)) (node (lf 14430150867) (lf 8191147092427720228900) (lf 14430150867) (lf 14430150867)) (lf 115457138711704186634747966) (lf 8855301938875533361192)) (node (node (lf 61026184060971) (lf 1044916486940721166) (lf 61026184060971) (lf 61026184060971)) (node (lf 6510338129) (lf 108864268271686) (lf 6510338129) (lf 6510338129)) (lf 3408153) (lf 9372026958916594040896))) (node (node (node (lf 9961593105864873598982) (lf 108863664898118) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4362543145) (lf 1153018271563251760) (lf 4362543145) (lf 4362543145)) (lf 1639378441600868452) (lf 3408255)) (node (node (lf 88521357615255) (lf 135804584968272) (lf 88521357615255) (lf 88521357615255)) (node (lf 141300197728433) (lf 1071946882005975076) (lf 141300197728433) (lf 141300197728433)) (lf 8389566517) (lf 8264925054926368129048)) (node (node (lf 11342766215) (lf 738665112927502344) (lf 11342766215) (lf 11342766215)) (node (lf 9076798001593970114710) (lf 90167201890340) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70927023841377) (lf 9150620980841263448104)) (node (node (lf 1071961176731410574) (lf 7305649321597894688782) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 15504007331) (lf 1153052359108067438) (lf 15504007331) (lf 15504007331)) (lf 3309873) (lf 9372026976508780085344)))) (node (node (node (node (lf 1335431) (lf 806234502379896840) (lf 1335431) (lf 1335431)) (node (lf 8855301943827497287824) (lf 8560181040999756775438) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 131407277777063) (lf 127550597431376) (lf 131407277777063) (lf 131407277777063)) (lf 3195211)) (node (node (lf 14161240211) (lf 103366106841124) (lf 14161240211) (lf 14161240211)) (node (lf 855787295844221082) (lf 96767761924144) (lf 855787295844221082) (lf 855787295844221082)) (lf 62129856946257) (lf 95669055520814)) (node (node (lf 106113677861009) (lf 639585919246123016) (lf 106113677861009) (lf 106113677861009)) (node (lf 126458200121478) (lf 140750106132608) (lf 126458200121478) (lf 126458200121478)) (lf 141303956283625) (lf 1144008873956327454)) (node (node (lf 128104447402121) (lf 999902480496836616) (lf 128104447402121) (lf 128104447402121)) (node (lf 991257) (lf 127550597431338) (lf 991257) (lf 991257)) (lf 141304358904001) (lf 1080981569856733270))) (node (node (node (lf 2617368583) (lf 1071931485487259656) (lf 2617368583) (lf 2617368583)) (node (lf 101716973625493) (lf 96767359221808) (lf 101716973625493) (lf 101716973625493)) (lf 66528037642341) (lf 3457381)) (node (node (lf 10268893331) (lf 891811144321777712) (lf 10268893331) (lf 10268893331)) (node (lf 8523358271) (lf 10335420458) (lf 8523358271) (lf 8523358271)) (lf 111225898279995991730552880) (lf 1080962876280012852)) (node (node (lf 10773348927599102173218) (lf 87971266101256) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 5436465223) (lf 127554087125096) (lf 5436465223) (lf 5436465223)) (lf 8389615725) (lf 9150395800859894513704)) (node (node (lf 1342104577880973346) (lf 999873891315466248) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 105785658228184424664121374) (lf 1071953475720052784) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3514795) (lf 8855446057362144362542))) (node (node (node (lf 92919001391241) (lf 12617932948) (lf 92919001391241) (lf 92919001391241)) (node (lf 1564839) (lf 9932767274) (lf 1564839) (lf 1564839)) (lf 1080992019110461608) (lf 3539315)) (node (node (lf 88520954912905) (lf 140750106288256) (lf 88520954912905) (lf 88520954912905)) (node (lf 11806492703664705568816) (lf 122056126218320) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 2023651) (lf 1135039057157390448)) (node (node (lf 125906229436549) (lf 891800696276959240) (lf 125906229436549) (lf 125906229436549)) (node (lf 1744981) (lf 9445525689442251440164) (lf 1744981) (lf 1744981)) (lf 141304358887647) (lf 7896161319033439420456)) (node (node (lf 61026049810447) (lf 87971266150414) (lf 61026049810447) (lf 61026049810447)) (node (lf 794705) (lf 1071965575582695494) (lf 794705) (lf 794705)) (lf 3309861) (lf 8265105231896812109908))) (node (node (node (lf 95667176464518) (lf 130852219371571) (lf 95667176464518) (lf 95667176464518)) (node (lf 12416622761) (lf 108861583917126) (lf 12416622761) (lf 12416622761)) (lf 110621361578709332567834670) (lf 1080947480969371672)) (node (node (lf 88521357582479) (lf 16576774224) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197695649) (lf 127554087092266) (lf 141300197695649) (lf 141300197695649)) (lf 16712114357) (lf 7896161310237346398232)) (node (node (lf 11745419399) (lf 891787497708011528) (lf 11745419399) (lf 11745419399)) (node (lf 5839167513) (lf 8781650068370359042084) (lf 5839167513) (lf 5839167513)) (lf 70927023808577) (lf 9372062974519473537064)) (node (node (lf 62125695688745) (lf 738668411462385678) (lf 62125695688745) (lf 62125695688745)) (node (lf 13134568226422340206628) (lf 1071965570347958342) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3506485) (lf 9150621013826612281444)))) (node (node (node (node (lf 73733) (lf 1112485874110955528) (lf 73733) (lf 73733)) (node (lf 417827) (lf 999877188910710798) (lf 417827) (lf 417827)) (node (lf 131407143297191) (lf 1044957166589247582) (lf 131407143297191) (lf 131407143297191)) (lf 3211601)) (node (node (lf 117110136283283) (lf 1044933530847346724) (lf 117110136283283) (lf 117110136283283)) (node (lf 139100906021037) (lf 122056529363038) (lf 139100906021037) (lf 139100906021037)) (lf 70926084202577) (lf 123156846215264)) (node (node (lf 864779649745617040) (lf 8781289765007005958152) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 5436399625) (lf 108862389452870) (lf 5436399625) (lf 5436399625)) (lf 1153058410315284664) (lf 864785697729937448)) (node (node (lf 101716168319113) (lf 1153024867827712008) (lf 101716168319113) (lf 101716168319113)) (node (lf 1024091) (lf 103365904826416) (lf 1024091) (lf 1024091)) (lf 141304224686273) (lf 1080987067414872160))) (node (node (node (lf 11208302727) (lf 98416223961102) (lf 11208302727) (lf 11208302727)) (node (lf 9002857885867424759956) (lf 10738630698) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 8121098345) (lf 3195245)) (node (node (lf 14429642899) (lf 1044933531652653104) (lf 14429642899) (lf 14429642899)) (node (lf 12953575599) (lf 891809493577941040) (lf 12953575599) (lf 12953575599)) (lf 141303419314353) (lf 1135012668878323776)) (node (node (lf 95119098552483) (lf 103364428890120) (lf 95119098552483) (lf 95119098552483)) (node (lf 6375989319) (lf 1153052357229019246) (lf 6375989319) (lf 6375989319)) (lf 141304224768189) (lf 7822257249148155150376)) (node (node (lf 103915728511141) (lf 9445777875628221857800) (lf 103915728511141) (lf 103915728511141)) (node (lf 140202699579551) (lf 8781650074967428808752) (lf 140202699579551) (lf 140202699579551)) (lf 3195149) (lf 8265105220901695832128))) (node (node (node (lf 756688309476966532) (lf 127555362521192) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 2023591) (lf 130851816718378) (lf 2023591) (lf 2023591)) (lf 7449976939) (lf 3424633)) (node (node (lf 828750302635278484) (lf 135802974240838) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 141300197744829) (lf 140747824169040) (lf 141300197744829) (lf 141300197744829)) (lf 2056403) (lf 774711505085333528)) (node (node (lf 8412526037914533249156) (lf 87970057912328) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1761367) (lf 1153024869706760228) (lf 1761367) (lf 1761367)) (lf 140204578824383) (lf 9150548923247225389096)) (node (node (lf 105015240155279) (lf 84671925452814) (lf 105015240155279) (lf 105015240155279)) (node (lf 141302345490593) (lf 140750105870416) (lf 141302345490593) (lf 141302345490593)) (lf 3162411) (lf 9150666041026793046100))) (node (node (node (lf 97316511015049) (lf 135802974896198) (lf 97316511015049) (lf 97316511015049)) (node (lf 12953526425) (lf 1071965572898340934) (lf 12953526425) (lf 12953526425)) (lf 140203907735783) (lf 123156845822019)) (node (node (lf 122608365609119) (lf 140749501890640) (lf 122608365609119) (lf 122608365609119)) (node (lf 680003) (lf 891809493980594224) (lf 680003) (lf 680003)) (lf 16443547829) (lf 8265105198911463276568)) (node (node (lf 26940786663433) (lf 74774038790152) (lf 26940786663433) (lf 26940786663433)) (node (lf 991319) (lf 108864268189738) (lf 991319) (lf 991319)) (lf 70926889590897) (lf 1008905284121002036)) (node (node (lf 1369155862660497448) (lf 792711605111881742) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 128108474425509) (lf 8781650087062056714310) (lf 128108474425509) (lf 128108474425509)) (lf 3391803) (lf 9298240003512342544486))))))
set_option maxRecDepth 524288 in
private def p20867 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9c0cd80589a0f2b343ae8a709a0b01f467a4ccb81022e7e0f180768c6718cc5cf4cc9882a1222661c995006601a2068c0d101b2098a657c3ff191f10441f84c7f8102078c03c4c5b806601aa5c0c04700f51bde04880a88cdb0194000806a8c6718cc036466788c207340dd466583a230f223dc45f03a211ea331c0471881198620583148caf064c0d282628ca7011c03a4637806616f42e4806a8c6b01ac00381b88c6707345c045518076316a28ac3950ded103e284840e8a0b141428a454f8a0e1542186c5070a9d08ae17e830c8437086c115422d843608b2314c2231985183e66583371991180e30786028b6719842d946058cc218d22f2c6050bc9176630285d88b9b18142e643358cca0cd230cc6530c6d185e33386328bff199c2ff45e78cda179a2fcc6630bf10036331800c8c2b198c31444c98cae132219ac617066917ee30c83348bf3185419a42458bf609122d9c5f9048900362d9800c987b0d0c61e4c738a1e31fa637c353191d1476142851c98d7143c639427584ea31ba3adc50b0eb531862858c608df3142c37c41b58a1e06d214dc2230535159e28685668ac714342b145218a16148228dc50b0a3502661138098847f088411f44258a1e1092214c50f0851108628784209853143c61444238a1e108a097c225025d0656288819486cf14441b3436f8a220dba1b4c51106d10db6288836c89b7136c657464b88a631aa316c64b0c59340e0418d01808233fe0138c4299fb098c06c8237014d33ee0d2819301e633e6077826299ef020c0208cf581ae009402d42098102035c67281a50326324c104811e8c9b076c131462f8c5e19321fec3fd080613a2679c54d08f50b860f184888413324c04082e10412098c021807299e311845c04c97807a325a677c2e103c2085a64bc03f04c5018e0d4806180c2003c03141a1804a325a0b1c1a104c5056e0b1801302b533b602281e500ed335e66b8bf099d704041314ccb99960cfc1a08c1299d306ac13145bf8cca16fa673c545038a1eb2672c03b004a0162671c55903ce122a35cc6c10d7215d435e4ce1851606ea66fc34f09d13376202815e99b70c8c4d84cd9802e057266bc32313593356082875c8c7f18fc332861e8533088c14c4cd38652268a641c5111905334607e8ca8999f0b9413185190b6133360af823704c5332e6648bf7068a2fc2664c33b06722ffa663c561078933162ab848a998714bc14c45c78c0a171a660c4b90aa6122a65fc5ed0401177e2ef86630bd51896332862499530f7c654436b8a220daa65ec07900f600ec0454cbb807601f403a4cb98652269a65bc01f00c932d619782f69967144428683c89963144428683c0995f094c2728422995b067c02f4cab897a122a654c5570789329e014805e994b14fc2a084e89947060c62f4c9f8972105424342f7993e0192108c1bf04210b9617282f704c5328611382250035327e619846a993b037402d4c5d803e061c62e45ef8c5e17ba64dc3d707b20f3460a4c99985e0c5264bc1ab01b6017a64ac05d00b60a0c06f4c9381ee03ec13146438c5e190a648c02f060d323e05f83688acb14342b24c8d86b213a2645c127186119662e384610c0a186e30d83348c47171c30286228a3f142c28f45bb8cb216ea291c50b0a453226332863e990f106c18a428f843a0a3a642c6070cd719b43354c83869e0daa2f9c6610be517f633685fc99030b2c0f44c7f82e2109263ec60d045d147628584530a39128625a84ad09423072166c2cd091108be10d822e98f7143c2228c728bbb194c2ee4c79844614c414d4c778c16197e330865e8c1b17c432e45b98b7218322e8c6610ba118ee329863a98eb142c27b827b0a39173e2f885ce98e70fac21245f18cce17c22edc60b0cc2176a638c41704c5174e06382628b6f16dc2e945498446143429884e8847b088411e424184420902146c21d051907be230846a83db07b412b81ee870f1bb41c386e48a8b1524266854498df09cc136873298db144405e834f06d131ae28584f30df131a626e8408852f088c14b4c638a16318a3acc50b0eb1319e287817507de108a632c4cd09be0d72631c28509ea14823f7c7c90fde162c3f9475f8f9620042b888028ebb024407242f585ea0b8c13145e983b209142f486610bf11bf628582850a45109e05e80e0836b05c421341b18362092c0da46f9850a14821b8c6f90dfa1c0c1b887068eb70a1c2914759850e14823abc7570ebe1d8c1b8875a8eaf1d5c3ae83750eb11d5e1bd83870ead1be637b86ff06ea1be237bc37b070e1bda630c4f30a35317e0118c5d80ca07fc2df86650bd9316e03a807700ba016c06182cb050630ba313c6630bbd178e32586268b6b16d42f14c5981ae029a2ebc62f0bad178633285e098af00e462ac1d100d5314e0358c35986a1782628c16b035d30c60118c3100c9313e23181cf037131360d4805c9897017402d8c49850606ba17dc27f05f518463318610988f12642344c4588c211a2621c19b00b9310620a8314987f177c33185bc987b00e40354c3b8346017261cc5bd0b93198c2e44c3781aa098a61ac6650b9530ce321862f0b8930c609c85c10bab19642ea4c2f8a1e05c413141538286054c00d4c2d80820c52615c50d090a05e42144c2982e2108a0cac0bd06d105360d3819504c504fe09f814d0035) (ReplayFast.packedGroup 6 0x49c23c85e5037111f6023862108fa18bc199847499b3003c66c4e03802e319c18a45e58bca193a210c3eb084117a615985e881df025407780e49c0308e40ac4dff85e20ab26fec08f01a602b26fdc1cd00d511f6310861d0c5e18541db83b301da0d7c03d83190396102c23e4df980f6045403b4df7879e0ce41a64df580520c1a6f9c167081f0fa42074df185421512643c047190d37be19d8497069919c6338854e93a7274c5444d51824e35ca1aac09706a92a3627d835c949303f432949d3865224d419e89d306722a346a58a48951b2a0c19d8a8c809301246a84ded820a03aa6f5c019002602b26f4c7a1071e1e426f3c0470625379612c824901c1378e0078d5a9bc300640af4ddf9ab601626bfc0251afe01626eec4fb0a85376e18a836a8147028c04e801a9bb312bc2558ba49baf0da418c40b7817602dc00d4dd5867a01aa383c0bf00351c0e20d831886f71a7c34e837b0d4d1bfe3838dd50dfe0e443814dd5872e0e4c3f1470786f20dfc1c087069ba70cf40364dd1830e060c4b7450589d614123b7c431087e11043b74dcf86420c9c46d4dcd8a1e14342434dcb80920c5228ac02b014d0df61908327065a26821b8c3710a2a372c1be83770fb9372e3ec83890fc514561c7851507061f5a6c2c02b015602a41108d848ed7372c6e6844108721daa6e6cdcb0ee210f43fc4dcb887e110c21d87689b93325c02f4cab8b7a0192557c45f067617e2527c4af069925b62ab8caa836f2db45278aaf036e0ca44b643b981da0d7c1dc4dc7893211aa6e2c0410625370e1cc83390669370616581ea8183030405c805a96e7016c02e816d18912d7607a83c296a300a42a84b458c460d32575c0db13eb08cc05341b795d61d7404880e9058e0094450889f01ae029c0db8c9704662d720dbc75d01e227d407a8b73068e009404880d701de03a4163828b01da228444f801b024a2d146998b51039a01b42e585e1036d34ce0418d329b7f11840de4dbd890205e421145db88a606ba0b9c01b194205cc13142db8bb60b6a6ddc28701c10aee15d830c9b73003c00b816080f3079c07d80789b6f073c0dd4db580823102631c64b18c60c1a37cc5af0b5a13c437c4c3380460fd461945938a5a164c2a14db38a560a3a6d8c04700ed36be59b8539167536b62b88dab856e0b626d4c4cd09a20eec1b482590ac90ad615a82d89b4f14b42b24da5804601926d1c3f5186117d62fc863d08d517762ee85f4961b2c343ae42f389760bca6d0c489039630f2646c35b191935c62f085bf08c201940018d7101d1367e07a875c9b3b03f403a4d9b894e11841fa84691b3217662ec86449b33049c09c4d97803e30ce2348c3300c9365607e8c7e9b2703f41e24d9183fe01b46c7c5c90bd532b606d8cac9b1b07342e4862718aa362e0038d729b1310641314d87802a017a6c2c08f04c5360e19a862b1b030d841da4d7f802a02b22fdc46108d2190c2fd4d7d88c217e26bdc039068601a26bcc461066935de0e8806c9aeb07340db4d7388c206e26b8c28b0379154602083150aa20c4a62ac34918a9141613685049adf09740f54b0d858e03a2319c633161935b60488d6b803635a60ba83ef025d359e01d807f0c9a195c06d8ce4988f117c6234ce9832e33a26b2c4f90811358e1a285f88c9b01d43268076847f09e411f4d6183ca079c131464d85961932621c027007601fc621460386a60daa0a4c1490035132630184c89abf118c0dc4d5d808601141314ceb820633aa6adc01702bd35662458445091d355e1e483c30aae0f9a6aac0ed00d1354e013805b00be066c0444d518096098a69ec4f71a79018e04180629a9f024405381410035353605385010151352e07e8cba992701f46768c931975352613b823c9a8f10343d44d458396102c24448d388c6049c4694d4388c632dc6a0c5c70c3534fe096841307e134f613d851e9a77024c1aa40b180320572055c0b1002202aa232c465037534e6078807a85e7020463f81e319da03ec07b8c93029a0bcc10b4d3781e21d72314c2c50c5134d62de85c91a5530e661c8c3c9a4700a46914d338cae016231ac5c50b7a16d42e486349a63001c0354c3f987e313a697cc3700c1159e2d885af0a5a159a696c3eb084534ae0e68c3c9a53316c693c32f037118ee1a481d718b5091631d82449a4b0d3c1b44bdd86922f7261bc0dd186d327e2ab8c9e9a47010402d406f80de30d40dc446f8a7212b42374d21824e06e268fc415062134760e5806a89fb13f42044d1b8082006a683c539095a11aa678cc6d0625314e0e68c530b9601aa629c5e108c2073419a800b0371199e0e68c530ccd32be65781b89987325c02c4caf8bca186a5eec03318a92f6e0968cae96b3020c17c811e959b3104007830694e3020c0d48a0b81ae01824cac0830352085a469c1d7037118ce3198a0b1a0e03c456648d180763412319c633068e2f6c68380f5159918ce46888d31a0e18cc65b8a71132a0094032802316b22b3407980ef012233f401f8bcf8256006a319c0ed17ba16f42e4863301da17246618acd19e22f3a68cc2f9097a085a68bc401080e13a2223c4f3088e0fac2044d158aae16b2689c0d50cad34461cf846a9a1f195c0304cfd805633f25e7c08311a2234c07a80f301de2f6c32b83990bf20bf45e78d0d8052342e020805c9a13)) (q (ReplayFast.packedGroup 6 0x9240f94ebd85da048a75dc33b1455177604880a684d30344724422f8a1e142c22d418b84d208bc2ee818a9d730bbc10c4eb7844208940ac4eb5820a01d2666c1851b3100ae0158e5f002e010c6664eb185163ac2759ccd512953ac60938dbe8d9b0bbc10946b98a961ae42bb857d0d99265617c84bf1329085610a89948a8f132c26a850d0a8d3abe07880ea84230bb41084d4188be3502756c4151a3e372c24382cd06d2137c2b24eab868e17e2733c5391ccd3aa62e38cb6862f010418b4cff810633fa753c4df0a853a96418882f04c528460418a109d4714342464ea187320e9274fc23304c5242611c89089ce70ccc1d24cfd812233f2484ce731211399e24a8e66842b085417681c69aeb06fc6ba4e9d839635445c74e938a1614342d74509897e10547498dcb0a12053274dc45f092e11aa74cc45f092e11a274bc1d70c6b18d40324e93897e3a4a698c0650b8a16f42da85c91a6235ca74acc3719853a4e20a8c4108b6372c025851904c614260f085590919141e283850908e9392611c8e489cfb39f41b44e5d86ce0d3c72e4b6d96da36d45b04e91807601f461d4059807601f402c8c929d1f0bc40904e6d811e39b2746c49909523062745c12d00353a262308b8e9d0f295c6a88a4c9cff0cec73f4ce399c6098a742c44b098130ee0138c3a9b83011c18a8db102f23702741c28b0a6a0aa2740c0fd00f539fe22f84789cfb0d3c0544e7b86be03b44624e79846e02aa73bc36b07910f1e288850d078d34be6748d2e80b3009c06e8058884f34942134e75869e06540534e73803214521a0c45f068217e2738c45f06820cd2737c41f063139b6048810a884f213c05780a904f2109a735c12d07e139a60be815e9ccf117c2354e65998213a2299c55d0a65151e2a385a89cc7152c2474d6f84b235ba730c63d0006189c6b94e5f844208940af4e5d804a034c04780a89cb7067c0c782629cb3034c04780c69caf08e46844bc7894e12ac5e34e55894612cc6114d898342362418a4e53858a07aa723c4631c8d382e1898315195a0d947054e518212393e0f38b809c9b213c00d4e4b88c236642ec846c8beb117c24c85f48323079c084807a82c706440b14e49812214526e0c6531b8236c2723c1cf08f139160768b8082af00ec0138ca08293055c0a440b1802202c20b0c221044a05826a7c03b1a9d390e286851101fa0f22326c081008e194c07b864c9c83143c28880470631077e04081df01f601ca672c0d719c9362e19b833913452cd61e783db1669359e716807f1b62077c0ed8653007600946c58ce51942036c6b38df31c7f143c18c4e2d80fe36c40ef86530c5200ec0d481a5062a0c4c26d80c3185d357e0938d5e9ac70e642318d629c430e6456b4059833e016270cc091005608e40574e018c3e37da6fec047062937ce28880c304c53766068811e9b670bd41094cf3868a33ca6c5c0d319c935d611c815a9a9f01fc03b4b1781062c5a27bc56f09ed344e0158d4e8cdb0cf4336447b893211ea306c26d0c19343e1ef8e1895d700945754d09804a37f2637c2b71c41090615c824097db10bc6f94be9857236ca5efc0f51951213e2888c6e8a3b13cc28e421d843a213a480c463037908ee274823b02c123e624c847891cf068c03048c587320ed2333c02b0ccd2236012809119ea035c041805f014e09dc6a781ae906f009406b86f6859b0b34243421d843a23e2330c3eb089230a210ec21d118a2234194831b064e20dc473890101061982484c02b1c0122ce1ed834c8ccf08e45e780d10a29087e2028c90843b2424459833d043a087c33385b5000238b25ecc023174b16d4716421f843a087c6ba4b5f852203cc0714b17962e016c689805c962f00fc01e8c371a1d29d607a80e48aa315445ef4a1181ae34224cfc1d118bd235e143851e8aa338dc4cf8b17064e2fa42a8808306362f64330c041189915465d2832717d2235c2de85c90b8a18bc2a88a11067a38dc4cf8bed1bb20c6c5ec8db50cc1235e71f8e37133e36945af81a311ae38dc4cf8da516be009c58b804100be035c53a45518aa2235e18d8bd88aa338dc4cf88d70052154403e8b1698af01fc01d8c4d805231325f7c61d0b92187c2f081cd1b1637ea330cbef08be074462a8c5708f200c43308bd89c7f0c9c5f44c5b868e072c62d409b8136006a6cdc0211b3538f627a851a9c770bf41cc833f0bf1366e0c28d9a9c7302045244e37865218ca71ac5e11ae538ce1a380689a4f07346938dfa9c630d3c1b34e278732358a314c03b00fe2e7a14fc29f0c511836713860d0a0938be04880e2979f012c5e7423f8a02029411f4e2d8b8a0192715c4ef045d38a622a86fc9c4f13ac1164e2589e2146a711c529051d38862b885250a9d34ce162829a9a5331946ee45b381f203fc69944f7856e17c430482d885b70d3430f861d0b7e172433642418a56153a0a8c27709fe0544120427b89ee09ea01bc035006e16ca137c5bd0b9217142da8d28831309bc16d818884f709ec2904e1f8b76013a70ec00900d5386e27a875883e305e40f84e198ab603fc1e24e178eb61bf40304e158506098a6c0c3991b01384e0ff826f040138461eb834c9c1f049c6274e0d808e006a705c41f04c5363e6c781fe9c1307340ff4db788c636da703c59f024532b60138cac9c0b04bc00d45e588c6) (q (ReplayFast.packedGroup 6 0xcec2388b5b0392369401185c50b7e171c17b86430c3e3a646f783f31bea0c541898c6d0736329c30d8e850d013ba602081a3080a329c773ccf11be93b9644f8dfc97cb2f945f0cbe1064e18ca5f2cbe50fc636d45e88ee3863618ca770c32717c11f8e3f186329dbf138c2044697893a1a5a76ec2cd03d1371e22f8dc69db707446514ed989c6133c1ae4d77869235da6a4cdcb1a49265e020801b194e05046a447e38652265a3efc3bd1a491bee37d83970fbd1f6635286a908ce1a8208fc0d7023d1f5e2a583b2870b1f5c1c2837307161f8a3ebc7d706f20e443ec4c398022005402e4013802e004c02e47dd987236923ebc7d706fe1f72403c8050ebe1f4640288068adb15b43af88051db115b62b9857b0ada1f42403c587100d20162c5857710093b662b9856b0f9920162c1880489cf095427383689b1f363c0354ed7891e12242ab84c49a6307346984e5d8b923152330c041062a198402e4d1587be3452628c4a306760d321f7c17507de10923f9c025162d1f260488d1318a2006a2c7ce5d06d902ee05d858f0f8a15ec3f9458f8af2163c3e940bb8b1616242b987c8817302e405d80749dab38d42e54ed38a720bda768c077059601d26adc0271ab6017a767c52b05193b361a980bf013138ce0198e328d2713d428f46918d2a1a4c0fc86909d5f0c9c7574ecb88c22062757ceaf18b22182757cc5909ee020c6808dcf1c1b0c6c4704c59805e067466e487b804a21ea44fc40b1c8d224e0018c4e8d67088c11386b291170bc415348898062347243ec225044e3832430c25304a2091c12a83291d49210e44f890311a622ba419c067039a210c6da88a88d6320cc43086b109ee21ee110822718b121e6111822701c5214662c885290830ca440b48139d96208c19588e08d6b22fc195881c8d6703d407546b1805220ca356c223044e3aba34bcc4f039e177c0ff44f7911613dc6a3887903ea022c25784f70d2e011c6d883151942072c205801d00ca17142f7862f03fe39fc35684810d4a00bc0e146ad805e3a1a34bc87d063e204a27bc4f70d5a1a5c357c31b108d1a5e19383290d2d13de43c884309ed1ab643c84f7039a21ea355c61f0c3a16fc2e4866c8d2f21346da880a89ef21e427b84af111513de27b85eb0b9217b42df866d108113de43c81f50112094c12881e90d5e08040ff817d09ee1aac43c81f5098a0224129825103d21a5c0e182250442222c420887b1126118419e858d0c6a1ac400e844f02bd1aae43c888b108221ec19e8bef069913de43c81f50112094c12881e904421aac34b81c302621abc709820109ee07fc25c8889030e204c18e80271a3621f227bc4c1098610ac2b4860d0d6216642ca85a10d661ad435684ef09ee08b2421c851039e0744421405580aa014c00d4ecb863a3b261298251048e0954470831f1a8e3a92428c851039a22d2763cc351aa13b1618f88989d6f22a418e88ae9d0f20e40c088a29c9b226418e889e9c0b01040d24833865220ca6bac819065622ba62bc61d1bdd223e193884c90f338144208c571aea21e4193888890f300a40d48cdd10f236942e285b51d0e39344474e879b6a0c6c43e4cdd844a088466e4e4d91a621ea716c19b1d6d381662b807f1aeb0ca44094d67805a006a6a7c31b1045346e11282271a35351e01d81a498af315c633c3291039315e0d28041063622da621c0a904f202ba602c0471bce0c5442784191c092e960238de71c06393253dc005155d24160048aae81d3024414980e891d708145c048b1994a16c42d685190ab6098a450c51905111e7603f8323063625620dac1b50842319c0ae477f833a10146ba4629820a01ea206c497093626ea101c10501c901fe621807e8327000c6b9407f8326080c31488fd1c8223ac03f803b189a0c74482420380fe064c720803b189a1dfc6a5840d04060c9c471440d8a1e144446f88f3081a23ba3bfc1931c82080c43f46418c3e08262df80648407082403f803b189a064c3208209063a008c03f803b189a064c6a788b10396080a320c31d114108260c98e4111be01fc01d8c4d03260c844794193807606943208209032618a403f8b5100763134362c32718091906104819300fe18a45a88bf68bab1764234420983260c6c03f803b189a18a41908c18832700ec0c981a5805232820c9c193041206946b3803b00fe31342ea8327163917560c98209034a359c58c41a5864201fc01d8c4d0349103620683610d89082e2318127195d064e01d819303be00a458b41a586362c9a0c9c19318ae069403f8b51064e29ea0d2c31b0327064c0d2807f16a20c8458c420388c62e9469041a598ae305a0c9cc57032606dc1938ae88327117c62b803b00fe18a43ce81a5032638b40da8e8709260fd42ea84690c7a189c101807319d60c7454d42038396080c1058d211a8e2bc22eace8707ea124c3ce81a5032605f422f803b00fe1dfc0398ceb004611a432085d51b322ada3bfc1cb0efd3a1e3ce8e87007601fc03b849700fe080c10586a49d0f315c542479d805200ec03f805c8eff0fd4249845f08d218f43138e868e4b1dfc39281330f393b0e05e836c9203049c4804ec18c7e3a6275bc0271d6d351e24d8d469baf139c26d8dd683332d14032418d84fe037a058c0b103320634131417784ba092c06f417382e605dc1314ebf8496) (ReplayFast.packedGroup 6 0x884430882e8ffb18cc3fe886185e2220a3fec7fd0ad20884417c7330ea2204e13684ea8ffb168c2cc87528edb06cc26146b5806232820d9c76d0ffa06cc447884883671ad440981cd10c206cc46d8d2b0b9616fc2f088f50327064c03241b38d6a12443b681b3102620bc430c1cd0d620cf42308d31000600040dc885f986a3752417c8f1039a328c44d80271a35204e455876d064e22ba0d9c6b50ffa1db424881b30d6223fc47887f718b906ce35a87fd0eda12440d988f10fee317441441b38eda1ff435a81b3105e213400f833d157906ce248876d0ffa1ad4123825303ea06cc195880b1026298a35ac76d120e217c35a88ba90bf241c3b6849111ea217c757886108c235d2430c86115fb0cac619881690bf23c4455885f1051241e3b68ac91c0a23d43b6890708c23adc45549078eda12f447a8491120e23c461989831135241e7578e4d1866008c7698906959322ec45f8e05063a22da55ecd31115d298e40c8c450c7a19142e486270b8e20ce3f1806490270fcc1298251048e095475283f511c2205a3fecd47106623d43b68a631026207445f88a50ffa366c43e802f1129204e27b876d03c602046d8881290470cac18e882294c720cc47a876d092220a447888ab1176217e00f846100ca30cc2e2889b0c8600bc3198469037e0fcc0b048338eda23d46a384e509a6217c4198409005e21f45318823063a20a2531c3250656236a419c85f048e094c0fa81b3106623860178e5e9067091c12981f5036620cc0e1872707ea226c195881690bf20bc478831f11c221f4016885e930738b40df863291ff1ac4414483397d6094c128824704aa3a940c188168edb12ec3b684b91065211e19188da906723d44198847117623fc4148849003e32dc2e2864313060cbc68349839a6222aa423cc6714c6260c00f831f108e0cf469888a89307202c41180391305298e62080310652260e4058819067a07346fd8d310b96000c71a48338cc620cc46d8851864620a2419c3291a9d1ff645b831f10391db63b687f983462e8a3fbc849039a22aa3b7c63f149d1db66da88f5097212ec24880290ede22ec46d889b1156351c3b688488edf23d43b7803b19411dbe3b385c50b7e16d430f86af067a0d343b7877187ba0c5a3b7c31b113222a44198d508edb07347638d2a8ecf13dc11082271b4a2142364c8db11361f7442446c3807e01721d5c3ab16050b0e16185648d4313641ae412b804e04aa346c5a509891a262c0856f0f6504ae0c7812a8763106418a43ad8d4e10ec35043ab879e2c021d4c3b107561a341d4868887570eac1d686c88d17012c737412b825605722d3c349087f117c74b43b18da21b0c1d8868a887b142c28685a6886310c43b7843308861db2218c76f0ffa10d43b8442d885a10c43fa843f0fed10c621984310ff110b6216843908761ff20edc43d085a1db2050c441087210c43b34073808a076c039409b8142026a0b5c16f02d50aee29585fd0cd60ae40e782ba906f260c55e8afd106e33d45314abd80823b8c5ce45db850a176a4cbc02305ed20de3198ac91616260c53180d700522af441b809106b6265c0534b0b8112260c03e8afc930738dc4c14ac986362e72537c33d17de293a503c5e11af2073c4c8c00b1ae5232e01d8ced00b6017476880b91c2905ae0b5801a827b000c6df4137827a000c09b48c9899a31a21f6c3ed025d1f260108ccc842f1be410b430f909e006c18780c506d917666cc85d91889190607c80ff1cb50c5e5858317178229bc6cf8ac888e7122c243817908490c5e5378ac9062e03b43ae43179772190450388c90b7e187c6fb85bd0c2a17245378ac90122154458583cf06720e6463e8baf00d238cc03688c5076e00c44c8835f08e6009406b8aeb062e2f3402f84150f9123264648b0b14de2b2404888cb18fa2ebc2a88b5f0cce2d5a5e3c0f119751906320899114de23445854641803e2f2c3208bb9079e31f45d78df71bde2f1c3318bcc993b02445af866698af2abc62b4c7d86362ee25abcda516ad31de7608dee900b079c03d479b844209dc13147158e2a1ecc1d8879889d713ac63e85048e2f31dc2824713874e326a388c7110f2a1c4c1d887a48e231e6c38883a90e2d1e6e1d583ad0f351d7e2b6875f100a1f3a64cc0471b623a040454c9380523136020805e97d706040c381b68adb152c2b64be784e20ad25f2c4af1d192f562578e54978f12bc5e3464d9c82193223dc34908f52c360488b0c974700bc66e42b985723b3a5a8cd4716a11f7e01e8e588c0701f467240c381861f7a05fc0bf0c05220e27b888291eb1ac447a4b0f8092326223ec34508f92b3e2e585bf1b49266e4cd8632800f060400f8da5186217040038e1e8bd717ac0ff499b93362c4a539c029080a068c183815b047e329a507c0f10102194a4cdc99b17aa0104567861b079e0ce45398cf51a0a020c5078ba3161e2fac25182db83a20b6a567ca731b3e2b3a5f1c0831899266e194899a97ab0c6c5ea4be181da03925e8c3f50d412e8624b8e7e96b701046c448f988be0d1447c434185fa0d02587c31b064e2f546da8be68fc700040018d268c37186c5f246818076324c03e8c9c8c3718cc77087e31dc62f44020861b174231340418b0e8c3718cc18d87e317a2186c7748be08c372f8c22f87e317a2010431984a303ea)))) (q (q (ReplayFast.packedGroup 6 0x17142da8207036620a2103c1cb03c6357c47d41b39b62211a071c133110606cc103882910921acc476801f0446089c03285bd0b9238cc07680e2840f3abc111822701c603b4194880b102e0cf46d285bd101a172401686b500d106ce4398329101d061e0c38132835b007c0118816830f06b47578186835b061c35884a706563b2c57e4187865a20a2099c187026630b40d6413382662254272825303661fe421241b38366105456441b38266225401384e504a6346c21441ad916e22ec0d6831d117d06b609987f9112904ce09981310385061e40e8329117505862b688070fa904ce09988bf11820fd409884d309ca102403688bb094e1e9a099c8c1117601b4110802300ca1714321816107e6061c0be813308ba1e041a584ab08ce1c9418b859b0f05061e46088bb004601942e286430b6a05842de8131030e3a6c46388a508c235440f781cb09560c5c633806d1b6a22dc2458e3b0aae22f20c3c3f300da094c123853508ce1f6439481ad00a206920b0c4f7114a1184236846902c212ac18b41618446088429a888b106d01b6135825509ee090403681870366082425f81611132225c6d882ed040e09420b0c26b02c2095419d806d030e0824248826d119e36c46fe81cb114e102c2f2426d84d601b40c381b30412095427b84bf05da1ab412882071b6221ba135c31b04ab220c0c386ad10e5094627084d3044608842a182a6848301b462c81b3830e01b40d982098102220a0d9c1870366082427b82411d9206cc0c3820909ee0904036818700fe208a120c255008e29246eb4209830e06cc26d88f1041237f446d420980da061c03f83251051061e0c388490412058403688ab1306226c5ec88d2844b234c61a863a841f18dc65b420982c2061c4248829003e0d2447a843f1155061e0c3806d0412083c62c8840841f08240c381610d62117c03684910d623abc57e81b68413061c0b086b108be06cc248813115fa36942e285b50412210c426420982c21ac40c38da50b7e187c6f784910046117c17b806d036613842698251048e12fc2b1851f04120ca441e42098b0215bc344820f0db9061e0b0806d0922061c70286af00461ac422f806505ee17142de85bf0b6a187c4698def11520e6c1a0418780521ac475787670b8a16f42df86430c3e3a6c6f78d1b07360d0444c416180da06cc27284d311f613dc35881871072020c0b08eaf03520834451890308122f420c3c1b3065223ea0b0c1b311f601b427b80830052017418d804111d101b60d981870412058403642098896136a036c06d117606cc47d818702fa124442481fd83a20d246c781ff000208242f6416180da37f446d8d4710a101b60c3817d03661244129824709ee130c260845108aa01b40d6822502c21ab44074161805e05840e281b30d6207f427b849104da14d42358ea90c8908961948839103a202c0e882410bd501b62b481a30856089411082270052328402a805103861a1c34c86a704d613aa01bc33b08be141c2e481d108f6315403682011c26149415b8905075e00dc33842418d62363440c422d87d218e430b83f8838300e472e4187848207040d9822d11f6216c0c38829004a13046a38ba304e6342c64980d7011109ce42481d10d91061e0c3818111e22e8c44d422d848207040d984910986130435884f7045a219422f885704da14d474d82f70c7a190c0028621155e0e746f7422d89ee2e8c43d8e870d6213dc139826d0a6a08b474d4273912e0604410426d8446088417882a8845b08b435842418366130c45d84f7106e0bc446388bb0d62088c11082a90a6a3a6c116c63d0c8a190c2e3862100ca37bc002839d155d07060d9822304421db40e088c7117613dc358883705e20aa429a8e9b0c7a172445d84f710aa21b4356887b10f2367c422881d01da38cc45e41c18eda06cc33c81c1098107f6230845f11690706111822d03821cf42cf85a50e8e0e843a141c1845a090414681c10b3e16445f48754838308b427b8241051a10ac2b48223044209d4139826d0a0a183432d865d0be207f438f8753055207020fec56903661244178859711aa07f43bc81c10e5907f615c82bb1c1e177c0fe428d885615a4300865f0a0a09d4139c7510b3e09ca13ac5a30b420f5c3a642738ea21dd42d283a10ec5090611087330b3e169439c83a10e6908b62b481b304460884169822d0e620ac41208739055214a446a8273051a17fc337860905b209d439b85950b421cec39a83d318dd09ce12982510442073c0f5872e84830ac42b4859d0b22166439a873b0e6e09cc16c86070cd60f4c120422d85a610ac2b4826707460ac416c860b0c0e17cc32f85fd0a0a08b42c8859917d21dda116c6b10366088c11082a911aa0cec715867d0eea17d42d0839d0ec90706277822d026207021d1c42b044619ec3a3822309ee09541d083a30e861cfc2d083df1a4a1d141bf87408cf7099c2b485910b321c5a33cc76d0ad206cc2488223044223ec47a84c108be10ac3fe82d3105e18cc15485910b3211ac31e867904ce19ec38bc7490e8a1c5c6d5467b84ce0ac416c860b0c0e197c33585050cf61ddc71382408cf3088c11086790e621cdc39d8e2704e636ac6428240905f1ff41698223044214d415486328ffb06cc260842b0eda088c11086330ffa14d441785a3055120be21586330ad2) (ReplayFast.packedGroup 6 0x165e30e8df68483399c31f82408b2732240f7839f1af10b6616c82548663002c19885d5027109d625782748b23191c723458987fa323a2c0c50f1d4515e666a82548ac712bc2518b3c8a93072c6a88af08a8f0c7c578453182ba056c096850109d114760488d66889305c42248c6a8a2f0c9c4da450783ae374a282cdfd08263012220c3e30d9510a61ab8df487230f345f8417b82f61f141bc87c082f70e441bf87be82eb05d40bd801a87ff1dac635843087f710a42d8439d8ab2122a16bc1f905ad0e6e1cd81d1039e27e21cdc9ff03ae2dea185c30b17e50b2628b84e8823712d408d4215897a0852162c57b058901161ff8d3e8057011401542c589221f4214ac50b0a8d091e17e8e70844f04641f3411380ee044c03d420d868606e20b6c4411861055632b8db2828b05140aa801a82a302d4067411b8956127c5e4411181ae0354014801507f60464088811b07be01740b68151060e0d446328ed91bba0d7427a809901ce0b2414882c50792091c1138c290916141c106839c844f06a40d1844b03920e6c2a841518052005402e81510a3a089c04c8ecd09a20f242c982c9055228e2113c25b044e039c04b829505920a4468b81c70a8a0e761ce8550883b0c6c5d543fb81ae0fec07f83c507860b240738ecc87f732c4113801501ae03740148c37162e0fec2bc810f022e0f0c05f8ecd06a60c54025841901ce107426085310a92158c28283071c3613ec2d845058a0a13e42d845799962089c00a80d701aa0374014805d04422c3c72d80bf16ba026426884e306a2102418343fb9962089c06e83c50782043c1fd80be82db089c00a80d501ba00a408c805d185e05b41e48c2d017d15c61a8835c82db035411380dd0052005408c805d185e0f7c06b850d077630dc58b82211cb605b476b85710ac62324183457187860f241ef8c650ac515be07a80e689b7136c6358486886b10d42b787a50ae61e822b7c5790b121eca21ac7ab0f5e15d43cf41db83b61da421a87f48a5301040bd84248a4b07844b64521868e0e6462941fd893207f2283cda9098a122a282c4f307fa14821cacc890c4a0f6c29c83899ce6341a1c3c38707120e543c944ef87ae2c0216bc2b305ad13ae6ae807a85030a0428f42fb822e0bea272c50f02f2098a26dc48702f2122a263c4610b8a16f42da89910bf10fee020805d01822c3a1f7c3ef00350fde257853907b613aa0dcc1cd1a6211840018001037230d46fd43a387ee131c1fd439d87460e72269c3db0ede11ba09ec13d12850e860928e68827b04f449b41a781fa048209ec811101e2524269813d127a069c2558497129a252c2848468834f24fc09e893d09a624844a4877f1272069c4a68539074224ea0d3c93f027a24f42698921034e24fc09e893d09a624843bf893900460f5c26d890d03330cf40cc44db901e193423441a785da08cc06c81a711410e862308996827b134c09e893b07ae136a09ec921127e13bc49c823909a613941788949095e14d41d082a912760a2c282861f0b7e178409e80648a0b37dc6288505128913be49f84d309ca0bc44a484af1b4a16fc30f8df7128a13bc29a83a118a214164a584b91a2913be2578da50b7e187c0118cb51c2113964a4894d07b614e427244eb996a107a272c93b09b72524257846103de29bc17b863d121a000c3138c4f12960c6c331894089a70c9c4a344698636250222ac7eb0fda160c3e1443f968a3692214c47f0b55107e0328623149d0fc62e4845f0bf2002462a43e98a22143c18843af87e2005c18a43a387461e2c2b58788874715dc2b887b0873b1ed43c685830f650e6e2b688070f190d2e14d82a8868312ec0d4808319de088218fc45f067a075c31a80030002217c6b9427388be09ca18ecc470c7a19142e485c718aa000403242df876e072c2a5848a85b302446b842bb80fa2d4211dc02f1a2e08ea15cc327166d09d62598b3684d716f46d2404b8096107c18a425584aa2a5c54e826b1545095613a8937153a0ae454982bb15422a8c01180650b7e187c1eb8def0636095215dc32715390ae654e832714662a843bf8a98854f02dc06f428d85de16a213ac329153909ce2498c3284db1964032426b94662a644348867095e0ca449b826b0c3e18742df8c890bc217240328da5000600145498239152a07bc23087e304a606f429a8539073e370c19a89d7154a0a2c1548aa7153e0cdc01d82df1c162a6a135c32715420f5c18d8c5104ab2a6c6da8aa484a7224c03240b1812a02c2128c4f511ad05ae014816b194d03160628706848f0d3c6ed42418676127c4594221844200fc01e8d2e8443016c02e8197186d085617c8d14841306740ad41b383ae06b6011863481c704cc0718187830e21ec441418790b613dc7578e051b9e38340c381cb035a214c3588bd91aa106b618d88a8830f06a4041806d0429038e0c3813301c606cc35881ad041206dc6d285c50b6a08840e58d51115d088627b80811b623b22104c02f10fa3b220d6c13318b206b40c380e30366082440b80650b8a18bc1108ec4844703c463f422198b213dc04086b1008e36c45cf83150396228c2058ba0841304cc0c380e3036631640d684f70d5a13dc04086b1101e01942e285b510d635440e58db1063e21ba0d9c8f11052007c03288ab041206ca103c223044e37b20d9cc591136)) (q (ReplayFast.packedGroup 6 0x317c0e5832317e2011c6fe8419170237e407b80fb04bd1da66088bb109321da43c1ce9100fa1dda3c0cc1117621d8c3c086630132335a3c0ca1f171a08345f88747882a1d1a3bcc20d17191dde0e186a48ecf380c18747638ece30445d887630ed3287c1a481b917191d8e5d88c0f09522c943b189ad18ba073c5c64763981e0aec3b147678ed2304c60887670a6a2ec460784a911de2c943bb89ad00b2287c3ba8b8c8eef12a400f82f708c22e323bac46103de073473082f68ed3304c60a861b18222ec460787690bb317645b547698ed230445d88c0f09520f8c5c6876f135a0c9462e8bf10396073450f80471bf11dbe4778059143e08345f8804106262a0c427876d81ae18ea3b4cc111762303c2548769164a0bc45c6876d135a0c9462e8bf10396073450f874315ad1db601788ef11da01643b68a1f041a2fc23b6c5ad0ab216c463185828bb30fd40c184a9004617623b4cc110ecf303c5b583f51762060c6458b8c8ec70c845f845d98bb22e322b5c43f16cd15360b0811d0ad510d61f08434893f073c1298cbe88fb23ac32943d58d5631421dcc0470a9a0ce41ea861d093e11f430a81cb08162e041dc83188e73022436546fb84a6191a24fc047093e0f541a2854d0c42187423e862f0c2a102c679831906661ce235ec5690c19163601181988afb10cc3d54387870e1af22bac38d0df502ee05d82c50aea16342be88028aeb0b1405d87cf0aea1f2a3afcc9b07c20b12374c08f0c751b7606b890887ff10ac1ff436f80220dba21ecc610db90266748809882a309c40a841578fee038a02cc15700b10b8e19b82e2806f126401b425f887a333a0b5c03f02d507a612f81e88db30b8c5f88347142507a612d81e90b01135e30b809f09ad1afe09d8b188a2b185c28a436f86a603141b746bd9bd21ba22c5c6d9166a0f44592458380821d440258c3700bd03760cf823105d20374144457f8b0615fc2c3858b0db515fe35e857f0d7d1b7663a86fd02b51b6659a8b2c8ad71b5436c856b0dad16662b685af09ce156461b457b8b6216642d445738ae61d7c2c5857b0db91d7e36a85770db1160e36b86d50b061aea3a4c04b0e911d56766801a8ea703cc3a445858e9a393a22ac4550b0a1fc42c587c68b0b161c2c2857f0f89040e08188048ea3144471f46c18dd61eac1c187968ae71aec35e85730d811d3616782cb091515b62ab83df0b5d0b1605d87ef0fd615dc3e141618ada05843af82c50afe1f4a3a4cdf300920c4a137c127039a09ba3a3c04b0cbd1d165d9832d130d1d0e0238db11a72022a3a0c04719951cfe1be89a48e7b0c9c48d416d804605b239bc3391b4a16f430a87368e770ccc1d9473986be0eca39bc3b306be347a16fc33d0b92185416f8dd28e6b0ca44c2473393462f7c4d547079b6a1c1a398c32713d110e60128d6c82db049c0cc843902d9030601280c10fbd1cbe1938b868e5b0cf44e3472598da1c7e64981af049a0da238bc32717f51c1e6918d0d00963122364c327036d0b8e19c833d1429085e0f0855905c6085a35acd9f13bd1ace0e5848e89a70d8426946af80462932356ca210a26289a33cc31b0cf11a9e062836c8d3334d4032468981e238ba343cd9f158119f607f8cc68cf70c8c4bc46798646261a338c321176519be19189ae8cbf3b7424441db86360c8451040a18142076a32ec65d135e19744c3818312d119765f58bb3030a2d3232dc25718d60b32322c09103ea038c01781bf047218dc74584011b7118fe69b813c8423066c108463d81ae017c16c8cd9038a18ee11c851484a716fc2f082528423020c108463993a2218c02c463781d2323470c462781ae39220aec3cf1d41018e5f1801702ba018a149c29301cd185e0088de08c270b3c402460d87c21b2a2e9cc370ba517fe5758c968bfb2ac46cf8a5085e712ec1794341897607d407181a9005208bc1a042f383c6160417945f99b8638022cbce270b2d136601d807d1da2088226bc50106b90266014803b178e32ec03e8d470d02234407b8ced00b6017426b84d9013204bc02a45f586be1f5a2f9c4b51165074e01184b503a516962de85bf0b923474269c6130c5616921cac3db149e187c269839508530fcc21445a584560ecc20585a48bd735e44b945df9cf236122eac56101fe0f22077c0ef19f9171e0e28a728b4b152c246454983861e7a2a3c44d059a33a21adc35901d20ff216cc0111b0d04ee193813a840b12ac0e9c3dd033104ee18d8a4306362c7c58e83d70652255c2d282d909562c8c2a38b21097606a443f84f702762b9c202859b0efe062e1ad820519b229ca09dc31b163e2c741eb832912ae169403f82d909562c8c2a38b21097606a44f281f510fe13dc6d285c50c86175c2da854906b60fcc578802308c2049c69081d308da30c409d853b03150d6e6fa845706b20d6c2088e6485b30c6c2d2832912ae01fc4f2833d069a290c30f82d915e1151e18d832912ae169403f854713c9169618d85a513ca0cf457f8b1f03722bc22d2c31b15fe2c7c1eb85a506722c6c2bc8a428b4b0c6c257841f149e001430f859315e108fe0df8eb881d70a2c075415d835200a4202815d1bea057c0df823e81d703ac12a45a38a1e142c22c45a1891601c41e2459f87da03122cdc029080a068c61d88e71bea004c6f180a504f20a9a2ccc55707c5) (q (ReplayFast.packedGroup 6 0x4de3198b8311be236c26381cf17ee04365ed863715a103262028829105a00bc4978633128608e404886371c922d7c0968e8b01a205bc0af4007818e004c07d8157021a00b41918b61072232dc1cc85c50b86175c2f1800707e603241ab83a508ce2b4469b80870eed03260168306800f060409b8007045203242ee8ad0821b26844b48da50b7a043471d4157802624bc1918a76821b118433d40d3837225e2063c01312b2018619186be807b162c3654013807a10140d18013005203ec0308e910c7a1e02030c40503462384014825b0b36022401d805f06f6034c522403d8026126407d803d1b6a018415d80c1944a0d1c0634061893236d4595403d8182018401e80d701f6004c08686af00ca16f42e4809909ce29dc19f8361139600e403581f703861c8a060c0fb00260184086809902ae00f406a80d70d5e01942de86110b9205ec0d08a76807b03ec0098061021a02640ab817b018200a402f803d007e00c427381970f1a0d840fc8dc903861c8c0fb81fb0ef60afc3c241f985b22bac3194197813205ec27381570d5e29dc032833f0b7a17243088361139608ac035840b03f207dc22d84570e96100c172828082f7160444e884b11be072c3ee41579092226c46d81570fb9030607d806109ce004c086817b018233a40cb82cb059e1234226844908221bfc6fa8c8d19820f820cbcce90a8e1bfc1f0855903861c541bf83970dcd03060cb809901821f7c08a82a682f7018407d8013021a1abc03285bd02f629da0d0c33f19d2272c1b08039187a08ac0e5840b091a1564545417b8c22172404c89cb068e0d8401c8c3d1a8a08aa086c4990c1e043406b8a88821b1264014805b144a031e0dc8b9280b700ec03e805a80c3018476183e3018e02240e1869d06f21a7a063c0fb0026018412d80c7045e3b0c0148d47007604341bd81fd03f606841f180df04fe0a1c0bd437b845e115c6fa845d082e13d41438ce30a3d07f6014806101f6004c063825b007604346a3822f03fa06860d08d61197a12243a68c7083fb00a408683e31d86037c14383030ead043612e80b707da35a422b40c784b6014c02b8ec300520f8c0638ca103fa098408641fd80523b0c02b83e3018e06ac0cb81fd06f6037c67482cd0e9a10441d4855f19190dee05b80d31db204ba0fec197005207f418340c79a8e232c0e1850b06f5018600980c704b600a4044805b007a0db4030803f07c60a9e37f844d0cbd031e6a3825b005200ec02d805f07c60a9c71886ff0a16113427a8547091201c406387df0ae10a9e014803b00be065c183845307da006c1b7837084b71264595410d84b6143408683a883fb112432f401381f6004c0fe8e91054e035c3c0c9cb0c770d1c0dc8a56854f068c74882d90c760d1c0dc82a714ad18ee4e582a78c7618ca0fec2a703fa1b1e18a8c930d8e31b46e246c780520c1c2238c2c862b0104226831483fb0a9c6e282a71b6a004c01481fd01ae31b4357830707e601942e28643188e2a220fec2a71b6a1b1c01480fb189a05f433b83990d0a0d1c0dc81fd17251a164f88a250f02369233bc677072e1a123dac9cb03fa2a22153c0fb0d8e139c15383610f1b284c36cc6d903722e0a273c4e70f191ece1b087018e020e5c3f246c183861b023c6c0290a223b0c718836d109e0c1c1268259007a0fcc2c78dc9003605f40928c3114991b1e009802901f60aec03e803b00b63b0c46882bb14ee15261b082a783861e5a122c78d0d8d004e01480fb0a9210140d18df508ba09140448c3b11ce004c6f18287014a0a9a122cee900760f8c12286be8f1b0dfc36a4781868a35022a4c0fb079a0f8c2a4424580520f341b087e11d8638c402f8705060e114c2ba40fb81f61e04122832717751e0e0e187288f031e0419380fa8f0303ec3c082450f051e0607d8781048a1ebc18d83270f191ec66b4830e8f1b2fec15d878c8f5f0c9c60f478d94520cf40dc8b948f070ca44da478181f6091438b476980522e9239cc1831b451c5e1938b2e8cdb31b46fa42db86361c5a122c2db01f609145de866d14021e0418d8ba91b6a3ba45df8b4f092e1e9a336c31b17520aec3c04647909e39f223dc4151a92347a16dc0fb05b61da423d80fb05b609143c187390c8e1d1c33647838cc6379c720878b0f0619b23c5c4e7080a32441a78369049a096407b8d6f09d51e0e19d83d7095e10fc20f801f12d519b619489b888f703ec23d82db81f60b6c327c31b17fa36d461084a306763ba43c58b7485b703ec12282db0f05191e0fe817d03a20c741f9845708162e84323864f0b7e173433642db85763ba46da878d067a12bc3d78b7707ae0b6a3d7c3d7095e16323d3c3d70b191e362578a2b13e60cec3c5c3d7087d1e0e07d8245095e0c6c3c1876385c61d8c50a478987c60f5c3654245848a2c0a3c0c329131109161228b308ed30ca44db476383722e1239cc329123111ee18d8cd2848b03ec257825f01f60914045847b1b8204ea23dc6630275091607d84af048a097e1f183d70e71091607d802902763ba428240358932117c0e88349063a07f462a847b0cca35dc709847902ce2fb401a82bd048903ee3b18c15164a1e046098c1108be2ec424c8769135a32dc00f85c50b7a0bdc2da85c90a6a2f7450f80fb16d600bc1918bf11bce37f41878125189e2e3207dc8ed0302) (ReplayFast.packedGroup 6 0x19d419c832907a6293c30f859300a1032658680ee80a3260422f85968027001c009831b06521cfa009c00701f6004c1e58339149e187c2df84af00ca00142c98cb7027a25d440d8819193a249a009c02f000e03ec2578339079e0e646fb86cb0d06107c3cf861f010e007c6bc80471bce213c0a280af124d001e0038b29000e014407d8b6f0046004c5fa80c9150e2344086ca2301a71a645c840c999b62fd2009cb6f019236942e285b5002636d460e8e0f1721004e15d8a230082305c54380d3093a3074025801281a70f345b78c17030636942de86150b8a17bc1a38041073207fc4cf81cb183a0c4c2fa848a81932dbc4d88cb70192288c1378b9081932dbc4d88cb70b8a175c0c08023150e00b46f38dfd061e049409a8229015d01460038051165102861f1830f0f3e06840a38df480a3001c0288bf50646005c4d8405191ea23dc028804515b62a1c31b863280a3305c00b832d1361005e4cd8a870c4e2b6a009c88d15b5001e07d8007002e028402884a9135e07e425489af17ca12a406480130c66011c47988f1005e08e405787030c6e2b62064c4a91509004e5108013171d01460508017021a001c07d80c90c66034c1968050822702bc6f340d3805e20b4414839901a6011c497823912f202bc18c840b026e26cc20d8112826f0d145038590815f213c73a80ae8193001c00b815680a3306c4d78cb70b8a190c2da80c917e62a14319823905e201440a581cb171e11840f78e830375032665b80c90b79028600b810d000e03ec05084a9183612a44d78cb70b7a17240db865d036204dc31982f1028612a44d78cb70b8a16d474e814b8e862b620a1c0871442316c3484137895226bc65b85bd17e603267448e3a8143001c00b865d03621e0a00bc10d000e03ec00b80a109522f94479805900a102865f280c90082012c0508312819312a40db802317e60d8419f8be509520e641e68ad9178e288403280390b490146510834700a1005e086800701f6005c0568041005203246fa8313109e31b46498c63027e1eac1cb86ea819301041898407080201040148511109e054c6868c9318da04643ac8117185a2f3c00d842302f6166438940ad808200a41898c2d109e05d4050c0a1069e00fc6fa40a1832a1c7a028c1b9171d00fe2688ede802f043400380fb007e014400b8df51c6202846ad827b02e1005e07d8007021a00fc0288017080e1d6406b8a850862143c21080590c7604da00bc4010052016c02f82d903f6005c353831d04f60c0c01480ad0f0101460148c6300a23b0c06b80531bea3b64639842d1509014e631814f08921ea43d5879708660c2a028c02918c6014c6fa8e31059610b46398ed90502027c0a58e8b00a20eb2029cc63029e050c22486a7059615f43d4403f8052043400380c91bea014c01f80a181ae386c3b58a84807f38c407d805f05b200fc05084251db205c413d80a682e31dac16540a181f602841bc4053800e0434014822b02fa0a9c06b805300ae31245b9817104b50a9e003802918c603ec0648df51c620b2c2168c7302e23b640d782770503177415340c9800e03ec06484e3099e0fac1b38281057e1d6421883798a922fca15fc00705020324271836707d6043407d82d9063a09ec1f58029057e029c76c431d88620b2e3d98bf2857f00a402d813707e602a453b86af063a01942de85c91b422a2209bc13714410a0606483eb000e00a40868281000e00a463180c909c60d9c36042a78f662b42064c007119200a408684fd0812359426884ff09e60d9c15382bf01ae03242188a8481931084064865b09b6045c08c85b10ac90afe01481fb05b210c40568a84854f1124360828182fa08ac06b805300ae2dcc12dc4890f6908ae01d807d16e601da0fec0f30522039a0fdc52918e6329a0abc37d02ad07e61918bf283ef0c8435f419786fe1c2a09bc3211425043600380fb026e04341e680c6826f001c0868137000e03ec0cb83e3079a068602086cb0f3e02246f3876918da0d3c427804b192604fc3924197826e010401480fb060e30b418983e3061e0f340bdc7db0f3e051c223838b0fd505be01483071a1a1a94330814f0e0d055e3378bf2826f001c09b837d17e62c9c1928958826f001c07d81371c620f341f18b2709521f841b086be826f0f8c00380fb148a0f3409b810d0f3e1f6c0e282391a120db41b987e0826f03ec1e683e303861e7c086c4a9164d032663584490d8503061528632802700cc2904007802603ec00380c10219031e0458440818301141f48405192211ec0648137196e16f409c8087018e030209cc3e9080a324423d878b1bcd04de414892f0c66044e31b89428193022c0648958821b0434003801301f604dc65b85bd0226021c06387470181044e65b85bd0c2a171431785d70c86007c6f38dfd0cc60d7c427840b02262dc40c08a89005a0c3c0928139026a0fcc1148e75060d044e0238499068a117c6e388f908ea14d40e5854b17021d0c0898df901da38842d68c9b076904de003801301f625a46d285bd0c2a171431783cd026e034e48b834701a504de6f38dfd0cc60d7c20589b311f20d140e58e4511890436003801301f6022c4ac80c90096198c20a865e819332dc2de8b2b018f126422f86751c4d001e07d8013018e001c0648cb70646236c46f839914ee18cc09b810d0c1d))))) (q (q (q (ReplayFast.packedGroup 6 0x17bc185430d8d6a272a185cbf711b2237401a42df8026155c1ef82df1b6a18cc178856d1a2a1be42a0875919250b7e5ef8adb17be0b7c13d8ad085bf2f7c6a589de8503035c091427b97be09de1068ab684eb0c9c20e4229867a3aea028c1d10692118c12986350b960142009c007002608a4583423d864e2f0a114c013000e2ed418b827104520ca44c6422994d62b14020802d01ae017c67a80910bba35346898277047a02b46da86c7045109c65da831b175904e61938bc481f70c6c5a54013802609d400380fb0652254a07dc0fb000e09d4009813b07c60f4c1cc8327160a36d4584849704e1004e140827b04ea03ec003801306520f3c193898b0cc604e44c78965054f37bc3118da4854b11840ba80648027038c0438013065224a2009c329005a207c193898b054a125c4c784150096004c16680d0854b0e6419c8df70cea17ac30f428184f609d4003828084f703ec13a82a7000e09ec18b407785e2047c0788603007633b40e181af00ee08cc6ff82a50a7e34ca13dc27b05be010467a830b02e3348c02080291b6a05c418942df81c60af4165427b81c609ec165830b1dd236d436382df092e29b216fc39905be37dc08c861d14da19dc557430b864e29a216fc399079e09c453642cb8636299213dc07d057a04d47748db50d8e08a41e789db15522b1c011827a8453035c1788229022a1d7209ac041005204d405642bd863622e455f816b81ae02442c78b5f15d605ac64b8cf90ba509d613a8007160109d600380fb04ea261c5338745057a27fc56082bf812232dc2de85c917c238ca024c04907610af6533802d057a2e9c09c8504857b0e6400f82fd067e09b45bd4275800e0a9c07d8275057627fc15a8ee91b6a2d345db8da50b8a16d44698b7a856b299c06b80ad1c922b0213acba714ce035c1908bb304ea10140d182391ab509d65d38399067e0bf45a682751b490a9e003883685030c6c39a427b892e066213ac5bd1afa2dea138c68318ad09be2f7862f0b9200d20f4c02703d2097e72d858283db36d460b405180023152009c3111b96191a003c1ed01f6001c009805104be23d419c831b16ca0f3c6d2843f0b7a128c604813b063629f418d88e500521a0450c8399079e0c6c16f80ed0eba2b4a12fc22b0276096e0d18405063629f406b8d5b0472266a115c31b03f70c9c60141ed80a2004c00380b5863632e2050c3270169014607d8007002607b405080511b6a158c1e78ee9067210fc57641ed81420144003801301f60aec6da8ee903f6128c3638a9101ae28bc0e181ed1732073437183970ef908a62d78567059e04820fdcdb501df0ce41e78df7087e187c5bc8253168d014600381fb014203ec13a83cf067237dc310861d0bde185412f80ef00a202b20fdc0a1000e004c47a80fb008207ec2598bd500962a3c4468ae083f70f3c19c81f9933602b41a6861f0576031c089825302bb0c9c5cb41138c3a172430f85e10b7e28bc4198b98818f0d3430e85c90c3e17842df80410626213c3b6863910662972050c1130142001c00981f901f6031c19c839902ba158c68f8c41082a0d7c0188cc9090e072c2a583b30c6217346ea89ea82bb198c2b14113822602840fc8007002603ec25183990652270420a847b090e2b342a584050e6e25ba089c00701f60ce400981f9069a187c31280a10226021c21f815d065225ba0aec6750bf210ac01784050da60c1c1d183570c320574334852709da14f2089c339087e044c09c896e82270d3430f85bf196d0286009899b03f2001c00980fb0142021c089827504bd044e0898339069a08a430e861503f60bc435d83390732096c1154229836208a434a425b826208e435b8267043617c430482b51b560eda115c93306562a3a0fdcc250656270a050c1f9000e028413a80c68143001c00980a1022712cc05ac329137502860fc8007002607ec01680a10472044a050c1b104521d8434a8119022a0474370870f0e9e02d41388be70c16174405041fb800e03ec19c81f9069a187430a86210c5e17bc30f85e10026297419c8dfd113e379c1af8339073203bc46283b3039607ea114cbeb1ba226ea0fdc2bd0402384c15a86070cd60c34295846483f3001c1e980fa837727bc5378b4083430c9c0b7417b89961a820bac0050bf105be50b8a6f170d028619480ce80a3072c6fe8de7005207fc0be8c9307c631b43cf8c91028e0c3a009c0fb000e014400984af06720f3c1cc8df7087e107c30f80051af22b92009c00700a204ec0038051002612bc02080a10112354c678816e8143004c774800700a200a425780fb1bce37f41e980a080a3004c003805101f505c6330866c82971c141cb87ea80a312bc19c831b00a205141e9843f149e107c30f80050b262d020a2c3d30672293c30f841f000a12bc2c9814301ae0c6c55a8e4916fd050e18d8a5480a301441e980ad1b6a0ce4527861f083e00142578593087e0e6462b8b4880a30f4c19c8a4f0c3e107c00284af0b263ba4020802900a2035c6498d13026f2acc09ac239015f02bc1894051864e296a009c0070026022c25787888027001c07d801300a103be6f38e7b1701014619484af06720f4c21f8a4f083e187c00283991af2258a009c013000e03ec028831b095e0ce419483d31bee107c30f80050b2625da028c40502723244043847b095e) (ReplayFast.packedGroup 6 0x16c0298b6f006e0f6415d8a2311ee010447a8029182e02b46518edb03963074189848b009615841dd8c370b060c440a5405b81f600dc02d80530ad2094411540fb806e016c25a80530ad203ec0698d4b07ba183207dc07d01a70c6c50c81d316c9016e029803700b612c460b856904a2014c01b805b0962305c5b78bf509420264511802301a5016e0298bf500a6005c02988f711ea00a401b856916de266c1ec80fb021a088412482dd00b61a4c28f84f31be9016e01b857f0a6a15a436586d7048a016c1dd83e0821b00dc0298569182e144c36a875b1a7a1bf471e8d7f150d03ee011807d021902ce2898bd280b71a94150857280a7016c02980370ad203ec1288837064e29a43138ac280b703ec0298ac114ce189c3194053806e14e401b856901f6016c02980411a1a33d40a8814e80a700dc2b4802901f6094402d80cf00a612b41ee82e5095a0c6c36a851302dd016e02d80370ad203ec1288053095a04c40268115016638941ee813501ae046408b8d29058a37d429684070a8504d60208c9302fa063c0a882390dd204d4055887b09f61d442a18e5b05d21904297852d05a2072c0ff85ed0bde3224310846b065e293a0a8c0411a5237d420381530626150c4278ecd0a5e15ba059c4ad07ba02ca08ac053063601f401b856901f609441ee81a0816715a43f683e1022a047408c871b0f9a1c3416a80b31a7a1ef410d85cf02a102ce400854d07760e0c3f3405b806e12b42b48ce680a700dc29c803701f602cc0a784ad005215a412881c9057600ec6a5805b11a2017464d83e11d861e7c029813f060e0d4454641c9806e15a407d80b304a2385c256837d0da9053e25686d6819f1d6c69e86fd18c2377a059c0370ad203ec03e8633039214d425682511c4a0df43d58df10f960b5405980cf0052346c02082a30f7604c40268c930e16053c09f830706a2086c54685f70ea204d42db864102a21c62059c03700fa15a407d8633039214d4128837d095a38943d58df10f960b5415187bb0262013405980cf82320f643f540b38e16086c2fb85b7019e15d40cb80b31905072601b807d01f614e425680290ad209440e4804106fa20043ad8c63194d0df625685690d5a1dd42898b8e84a3068c202821f08ba34f41288d5a839300a40e488010eb634f46318c611ab5072635681c90eea2e3a0e4c4330876110c3ff87fb08921dca09cc02309560c6c6d285bf040a187c4fe8df71a962ea207dc1c9027200dc2b4877101f60df43648db504822d521bec4ab0a72008c6d28cb5168903ee0e4813901f6072409c80370ad21dc42558023033200dc2b48771063627f403e82e59a9618320e4c139006e0b940e48495094a0df45db42e582722e9c5a6803707b236942e285bd0b7e190c2e48e67176e2b045e389ff068600e403581cb05ca0c545d842e58732134a0e4c139169a36942e28643006e14e41724139874a0aec01b8393095a0e8c01485690a720e041ca81c901ae04e419e89d8874b00dc1c984ad07460c6c01485690a72292c0e480d702722aaa1d1c02307ed0e063968394832f1c041c08196872700dc1c980d707450e4e01b8393074729341cbc3d907150c460148310872700dc25686330ad214e4014813907b22ab41c5c539095a008c6d282f70b8a170c19986430bc60e94214846e839307242a287ac86fb36d45d942e583de2dea16fc2390a2907c63b682390c2e068c5c741399b3e02440748c9b07c235342a187ec82671514074854281f307442518da518be16f40be85c900be00c462a403785be004c01b8317026603e4461831b175a010461683131a1e0d940d2823c81f300dc07c82df002604cc18b8d4b059601043a88c2d0626343c1b281a502720c9c5014139859604cc020875105ca0c4c1b28c2d1a1e069409c831f064e2df201bc0f905be004c01b88f51a960e440f88a3100822e6c0288c27064e0e2a0f8c04106260d9461687511a960b9468781f1034a380c4e88bd507be00a41be832718450e4618d8a7c86fb07443db801b07260444378403785be03e40098d4b006e275400982df01f200dc1bd8d0f00820c4c1b28751185a352c41f81a5064e273a1bdc31b1a96272201bc037067a06e45304143867a06e418d8b8a806f050c01b41a5883233a461b8c92828701043a8833d03720f5c52781a50d560b940e88a5e806f0cf40dc8142806b172418d8037061a21c401a8ad4806f0c6c5eb88cd006e371a1b0ce93116103e616f801306c20c5c1be80d707be0bc409080ff01f23a4c0998d9f06f60dfe18d8abe86fb20dc1b0c2df00260d841be8d9f06fe2b8a1c5cc4118490dfe6cf8d4b13c6367c19e81b915750ba617482dd04c50df606b83df05e2048407f80f91d2621ec6cf8d4b06f20dee0208c9316b60c4c1df86f886f30c6c1a743618aa2266c16f84af00260f7c6cf80d7004a0de40208c9306c2171c63183d702950d8625783df03920d821bcc31b15950d861eb879e869f27745698ab506570cf40dc431d8626380c3aa42c988260b2216fc01305be0c563438a66861b0f7c18642e587be0b94025867d186d0c3653a80f502223a3a172cdb50aae01041ef8c930626012c37c836505c90b7e00982df1516367c56f42df85be004c6a5830d062a2b740288ab6862b367c544805114ad0c4618a8c62861716f42e485c50c5e)) (q (ReplayFast.packedGroup 6 0x14c6a581171396005c52b405980a6352c02c89cb029e01660298d9f1a9605ea029c059026e014c01381a3080a045c06a82cb006e009c02d80d500b204dc02981a3080a045c18d89c900b20c6c01380d501320434327409980b2014c01380d5028a096a02cc137004e00dc02d80d500a6068c20281170856299c0c780591396005e1a1801680b307c452b4053815a009c06a8037092200a402d80590c1e014c04c82ca815b009c06a8137006e1244014805b00b2183c029809900da0af204cc31b0132035c0a983d314f1026604c831b07ae10fc4f740998636054404c8bff01f22d8a04cc31b07a6044c2b54053806e009c02c805b01aa014c5d38bb5169a2edc5d8845f004638ec655405b805201b403e803b0295014e013805901aa01dc02989cb00b616f40e08a8880ef2fd45b08a1306163692029c027026e00dc02c80d500da0bf40298a1f14460e64342405380ee05ac04c85bd00a502662e4866515b901de28188fd11ee227440480ee80b3009c04c80d500b20b8c01b84b907c200a424880c700ed016601b802709720f8404c80d5085600a402c84e714ce035c05640598242272c0a7805882430f8401480c781ae163c056c6ff1c5234f416c80a680ef054c18d83db079e300202ccb6d17ea2fc45fc83d10715009e01b84c1006e131409b806d00ee016406380410626009c42780ad0eda28da063c19f00b3048403b8037098a04dc036849100b2010415d8313004e213c3b680ad02ba1ebc19c83d3018d05760ae8a59065627320aec33907320f3c6fb841f0c3e00146bc8a34815b0104189884f005205bc0ae405982420c6c03b80ad034a216402c41a5815a048418d81a507220dec195872e834b048403b80ad063629f4090831b028a1d8a086c32b170902b603b8137006e131417880d70472189c056807d00f2016408684d5069502b609b807702420c6c313834e80ef04dc01b84c5015a01dc0cfc275024102b60208751015901de090831b006e131409b819f00fa2f1c03b8a3a833f048401b84c50922067c5ef837883430c6c555419f86360b8c0fd82db07a60c6c21f81ba82a70c6c21f8a4a815b30b420d847f00820c4c178802900da02b41ef8363078a329433e874907f60a142c141218242054c15d8bc715a1054e01b84c102a600dc2628121174e01b40cf802702422e9c15a8136833f04840a98ba7006e13140568bdf1581054e01b84c102a6048401b84c500da067c5ef802715a1067e09b8153033e30443b78b8c833f048401b813702a6063c020831300da067c427876d1396295c1a381b915b5067e014862714ee0104189816f109e05765af858282a7067c0908137006e1314178802900da054c1ef855702ba068402083130e0e30b43a8841b06c635a465283c50b56006c087831105b106865fa8b611706049c39c415d806e13142ab83df024204dc178802900da2fcc4798041062630b41b1841b0cfa32940ae8582833f04841d380ad031f284c36c8bf4824300dc26086710242352c5e38ad702422f1c17e833f031e21d402c418f9a962f1c710807d006e131409b849100ee295c5428a870bf60fd45264121826e00dc26281210342067c0c789de83430c340cf418f97be09ec56d41218242063c19f89cb14ae005e0dc8016831f272c0a7c6af0d32295a090c309026e00dc26282f101ae053c0c7819f07be155c09080ed03421db405f83c08343277c6bd8acf1559067e6088779143d063e186862702a730442ec8c0e829f053c0a9417b95b609dc4ef415386422b620a7c137006e01b419083a7061223cc0b5414b91a20174228830702f6136209bc137178e28e4468813681ab36d406a4137826e20da09cc31b02722d2a09bc14f01aa053c09b86331b6a0c9c5064137829e04dc06ac029006e01b426084c302a6324c06a8c2d0a1e11140d283071b8a343c63641378c66053c01b806d092236d42628c2d08fe266c09b832b14a504de4cd804b1b6a0cf40208029111a063c0a5832b026d063e02080d7194e05f40258db5111a02b41ef83c501da36440e68ab282df067c0208313109e1d44025875301c9052e02080d7194e1d440a5415d862216aa0a9c44b1859009e020831306ca343c0134151863630240e883d707a9053e319831b1412266c1958b7e81a7034c605414b8c8232a209ac3390451009e0208751004e097a08bc0d705bd03be0778da4822b138c0974113867a37dc1cc83f10c3904362ce8e0681f71a2c4278bce81df171413785bc80b7369452640539b4a2ab201bc05300b62ed401b856901de094411e40ef806e014c02d8bb507b603bc15d8a0516a6008c11e8db502360662077c05304e2016e01b80fb00b6014c15d856901de094408b803700a6016c07d88f5067a043425a83dd067a0d3431085ef0ad203bc12882bb13360454089805102b904562b4825100820c4c1b287510576012c0f482e90492158429185730176046464981fd02fa382455c410d806e014c07d88f500b60f742b480ef04a212d40fc40ef896a0aec1ee81151b6a03bc09a810d13ed04d62c685fc822b0aec08a8117864e28b208ac3dd096a163436440ef81de1634086c43f067628ba077c0ef16e903ee07d8053002d03ee01b805300b603ec25084b103d903ee0298b6f00b60aec6d285c50b6a288c07d8db5183a07446af8b9081f7) (q (ReplayFast.packedGroup 6 0x194002814f18ae247c19e8009000e0ca425781450c3e16fc032800502950536194814d06760ce44dc8eb313a505360048007095e293c30f8c89029a053e1998d10829b00240038a4f0c3e107c00283290297315c6bc89808143347c20a80a1188104e61948009000e244c537897482431af400940d388c2341a05ac4b90025016e116840e800f02d4194805b12de052c4e08329027200240908329123a310468f8bdb082a087c018835f029a26dc00380d2829b0ca46208031106a1ac420a8121123a0cf40048c9f138617cc499861d191a17242ae86b31ba9052e194800902422474028897e80b70ca4090891d001207d40e98da51386016c4e0813901ef105425c80f70025016e2df861f00b600220a2c009069a314419e891e826f049c34b412180120ca4023897f02262704620813882271bec089411b802615a41f0875f1b4e1152089c33b09463b92069c39901a5001e0fa8491096a001a087cd9f125903e619e83391231028601880a081ef155c25c848681df0cec19c8bbe81cf3b5403540098652002449e895301ce367c49440e7931a2624058815112e503666d88b8101ee043c06c40d59ade011c72081eb049605e406a40d9805a191a06ac319109e05ca069c33d079e37dc03b861c81631244255801281430d7c03bc5c90c2a01ac1d981cb1cc50116248811b0025002619480450636002201bc53b006d002600480e31282264c09d8825010203c41768073125a02445af8dd8801311a418d807700120f6c09d83cf0e65002603b89150276269c05084ab13560cf44128bdf13460e644968091132619144bb896708c235c46d285cb0b7a3aac3ae80091aa9028619e89a7069a24b44c9861f012235c40a74077863626a448a89a7063e25da022c329008a01dc3318741029902666b480d506310116194809901c601dc02289368133038c1948077013201dc071804501a6248a04cc955008b028449a8e39141e020432980ed0c9a02646d8824d1bce0d7c19d8949092e072c125836909c637f4205842317420114324862d016225ec2f2896a8143011c0ef864d1c7203e204cca0f1472092c1268e39008e03640778de680ef038c089812100ee258402980a10132129c4ae40a192be24dc4ae80a1102a253c3228922814330cc230895080ef038c089812100ee0284029813700a6052c25384ab137e039c4da8bdf128d039e2538947106225f407381b70c8a24c2073c46107320cf46d281270b8a16f42da85c91afa06f4004828b00d203b407340a1824220ec48f89c1094e12ac4de89c5028a02844a54145894e26f419e894b13720e640228971126a36943ae85bd01da26042e48069001235f203bc0e3022604840a280530e7a054c09e80771b3e1e9c49241538296054c029851682a737dc30f81511276053e2df8da5029e249a0a8cdf70c3e16fc152414f812235c44b1881b0c89052e0298138828b04840a289b9126a367c4a54145907637dc30f89350b7e36944a5864512e104de48e84a71235048609b812082730c9c4dd413793362674253805313310486489892b127e0cf404883d7069a187c4cd8d7112e9044e0718113024224dc1eb8139008a04dc19d877f028a052a09cc3d7081a04e40a5c75d01da052c1f4864482970cec1a6861d0b92052c2c6850712c505160a58497028904de09b814a8243048409e8d9f02710536193895c8273242c09bc933063e249a090c11307ae04e41eb81130242145c485833b1262126c1a68137124d04861eb81210273011409c814b923a0a9c48841398676051418f8def027225ea0a2c97f12de050e23181b28273187c30e85bf022e36944b14121827a1cf41938120826f045c30e4121867620c44da897d0c8a045c13581b680df117c0eb8127195e002403741178b92075c70e8d628227266c489831f12e904365e780c881a7011c720864501a6147207cc24b049a011c7208de701a203be016884f06d2006c2718359025e08dc6f540d5805a109a069cd691bf9028607a80a0818f14e42a840c381b208cc75e80ab0186379a058c339079e2312022c045080a06742d1821f037e1dfc1048cd918ca0c4c2808cde81430f7c25f8b5d1a1e0f141b28363029a15541fe845d0592115a04cc0a100a7026402940ad840a301a029c3e900a5026625d8d1f082a0fa41b28363090e0b342ae814d07fa115a03bc0f514ea32cc02cc293012e345c0df81fd016229d2029c4bb0a123ab201ec9cf1b3e278201bc5371c460c0417f84c8806b13141f2803c804f30b40208438802f00d40138037080a068c09b8117002e0354165403780a604dc01b802700b2130c18680d5002e0dfc01a4059802e00d401b802709720c5c06a813904e100d600b831500a5005e0298d4b004e035409b8037002e0c6c01a805909860c341a740599a96068c202811709720c6c4e4831b14fa0cf41ca8142806b005c18d8027026e014c06a803700b2130c1868a3b061a0c6c6a580d7034236942df861f006a286c02dc3d718a100d66d285c50c5e17bc32185bd0ad200a40a880f910ee00d202cc02701aa005c18d80531a9600dc24884b901a60c6c02c89ef0746287202cc31b067a0e541eb843f16d1005e0298d4b004e035409b801700b2068c202811714ed016601380d517ea00dc5b0807709720e5c5fc4017826e009c02c81a3080a) (ReplayFast.packedGroup 6 0x4ec01ec0070012026c18d800700120d040fd8035806a0c9c003807f001200f46da809b13d100f609d800700fe00d4193806b00120d0404182ed142e01b44e78281007a0f82036c035000e01fc1938009068227ec230806b066e0bf41768007010601fc1eb806d1452370c31589cf1b0203b408f406d897a0bb410a856d01f215043ac4035864e01ac0038187001202b40cd81bf006a01046da83130ea2340404d8c93185a01b42038759018e089c59d8daf07b61e8c52381331541031e20d84bd05de031c36640b3864e2bda01ac06b015a001c18d8187001204ec1a08034815b0c9c0038009005202b40208db50626026c0db8c2d004636946b482050b8a16d400d80c506a62bdc6a881cb167601040598312815b02b409d40b79b920fb405b40ad80120c6c19e8327000e061c1a081b711c62e1c01184610c6a02b40e584bd00520e7458b40c7890a16bc077857a816712f46628368813701040258313185a106c04d406d80da028a01ac0830052066c0df8211006a1b740f081dd019e037442c8e9480d70c9c003800900d636d40258041062630b420d8b1101370104014808319fe348c097809a80d701ac18d800700122f4c1a0813a80d7129c215831b000e061c0048029018e2dfc0a8861b027601ac04180cf0a8a154405985390db5031e00381c70276020c35284bd0a8a031c35440f985da0f7c09140ef994a0d8c1f1409d802a17fa04dc01b02220c3a035c08303360d0425e82f907be3464658821703ba30dc0914035897a08fa004c009006a001c03f8045802e04ea01ac0090276001c00b831b006a286c604831b000e01ac5b3819b14fe01145eb406b867a0c6c00380231b4a08142de8c0d0b921b145f18889132900d618d80090276001c00b803514320c6c003806b16ca29f450880150eda266a035c31b0676050c5c44035800e002409d8017006a0f5c18d8a09000e37bc30f89c90b7e36944f7819b008b06fc36e403587ae002409d8007002e00a401a8def0c3e0c6c09d8007048231dc022806b063e2dfa035c3f3033604c404181f505da06fc10881b502561a6c34781f30d4610bc0b382af031101162df831b1b4a0c7c5a040359bde18742e4833b000e2f8c0188a7100d6072c4ca824106362a0200ec183026d002600e803500122c1c59e83d718a2187c1298af8806b00740048b3d000e01fc0228135003a00244f58b31079e00d459b849b069a187408b8af8806b001c03f89eb1dd200d2022c045003a002459e4045800e01fc00e8009008a026c0df8b12808b0074004833b000e01fc4f5803595da050c57c401d800e01043a88029002e2f8c0c38083162e33d46868257185a34b46148ed91be900260228009003a02c40448035000d00760038045001202740778ee91672129c00e40ef843a04d4003804113da2ccc4488aef079e0e640118199094e2ce40d48ca701460fcc57d80379b4a17142da86430b7a118409381ad1b7e35f423681d5006d02960208029185a1d9c18940a380823b9a004c0a3013a0024584809d008a026c0df8b148147001c020831306ca30b402280291ad202940448d230cc232540518df4814b0274003804106260d8c1b28c2d09ee01143a889ed15f62bbc19e8461024e369401183d7035a17140cc820502da072c2da8491167e2ce46df80a50832104c0d4828b04c60bd42ad821305a2071c1de8360814b06a4616841308320104189836306ca1d441248ebf0a32055422e81c707fa32942aa828c813b0f5c6f7861f0c3a16fc64480651d360e7c53d409b800e01041898365185a13dc014819b1aa601b41f584051c06108c0ac824b0136037a036c04106260d8c3a880291bea14c40ad80a518c90116004800700fe01b402280ef013a2c24003807f07560d3400983b9160501b6003807f001201b419d8b0880db0024036849708be001c6fe840b00fe01042778def0c4218bc23c81cb0c520952036c00700fe2c24004c00703ea12bc004806d011200d60b884c1006a15a4009409d800e37f46f3804109823a14222866d194d01b600484af00da0cec00e406d801212bc00e845f02262bd41e78175083d007657d815116650026004833d067627b4004833b0af2274a004c00700820c4c1b28c2d095e07d4014801d001215e451f401d8112348c6868661192a3a146fa809d0d4a04fc0e1400987ae11842578a4f0c3e3224235841f000a0e7c19a400786520c6c00380091b16043c194831b12ae00260038339028a0ca400480f90cc6145a004c009000e0cf4194801d1216367c09e401d828a198c194813d1b3e0c9c4984009800e0ce4194895b000e0cf4194890f001207d40458329008e3ad449b400780120c6c1948007003a01b448a81b912ed01b61eb81030012001c25781f5003a021c194814d02960484036800700120ca4257843f029a052c0a783290272258c493881b1939053e0048329000e12bc0dc815112310536194813c8297367c48581b9124d040e00e8009000e0ca448781b912a1007618d8329003a24b431f813a803b0f5c0a58009000e293c30f85bf0bc2107c00e887d095e10fc0a2832903ea04f472080470e86040c0e581e50326249c4b1826912e9052e0038009149e187c2f085bf065207d40458db10396064c4a8410f821e04f20a2c3d7029a00240038329095e051430f85bf1912)))) (q (q (ReplayFast.packedGroup 6 0xe40118da50b8a16f42da85c91af603b40b38127001a36fc04680ea808305e40e9808503ee07ec0b3846102f208744418041026630cc06d81d4808301041898365009608744418cad04c6095402a8068810b019c1f181ed079a0d1c1cc81d7010a19cc0a281fb02ce196465b41d783da0d1c0fd81d703da074c1cc834703f60874441822100a600bc35f813305fa36942de8d7d02cd08860e98027843a220c0bc83210d7e08f412a8055004d028e0208d011a460c4c051803f0329075e0df81b902cd075625281ba836b3204246412d80aa143c0da8c2d041a053202ac091005a18dc11c8e49080204b402a815e8353376c1e4419d864605b20b5c16b02e1066e1fa87c8805f066c25d802e81b701041898365185a25b429284e50cae036c649418b82f6054619681ea8287038c029412b84be0852091c121024e07a208fc2450642056a073c321031d00be3bf859b080a062c128401d86460822001c02f027d000600e81fb02ce0d240eb85a7000600040734113865a06f2088c32302ad0436196817880ef19147248261049e0382010c3f500420614725401d80ce0072004c50f001101b61a3807680d301b45204051867e360200ec01d002e01441a48253041d014609f805102e100ce1968214805f0cb40c3401d803a01a408881f501c600bc0378032805f018c0ce8405005e09040aa821f02260d6409e84d70219044e03181de822301a400e811102260d2422f811f0246007c11e8e97036a19140d64123848204f4322823c823f077c08bc32d044d00ce1a4803303d1044e10a832d042504460418d0102ae284400a876d047901a600e806900c60c8c0ef806f8efe08f2034c309003a01ac041819b0642282c113405980b229d2002c005066100ce0eb820e803b00741388132803b0d24088801d002e050c0b78da50b7a17245ee8170803b044400e806f0692044c0198225196e16f42e4806901da1d740d6411399ee09da037c1f501c601bc11e811302a229c40aa822502d9044e08982fd06460d2409e8d9f03d605c41cc81d70415044e176802d0692035c0418a71023e048c0b980ed079600f40bd83991b0218ac123821480df01bc112832502d901be0168349064205540a68083047a0bb408f803d01da05641cc820900de05b2088c01d022204dc028812a8223044409a8211003e09d2088c11702260d2401280d7010608f4176803d1d7a047c09c83cb01da0e64108845f1a46054c17e8d82803b074c00e8017024207440ef8acf17b9029600b8170803b00740fa80e3024209bc0ea81a9010608f40148c3904422d7c0d9401d814a005c00e8226814b07d40718111014a08940b5c32d02d5029623881b7014a09a40c140a5810602920dbc1570642089a088c1b7065a04d40898471047a0c840a9802900822c5c0fe831c814b34346918e03014a044402a42778692050c0b8427588be0d2474b812a84e30d240a1816684df077c11281e884d309cc0fc425f8642082212dc321018d030633c814e800f001c0604257800e1972129c0070735092e00388268493001c4144245800e3062120c007105908fe0038874847b001c3194233800e2caa116c00711f508ae00388808453001c4424227800e2a1210ec007110d086e003884a842f001c25b4215800e305a109c007136108460038b6e8413001c5fa4205800e30420fdc007165107e60038a8683e7001c5da41f1800e30520f6c007164907ae00389ac83d3001c52b41e1800e2a220efc007125d07760038a8a83ab001c42e41d3800e29120e8c00714cd07360038c128393001c4d941c1800e2ec20dfc007160106f60038ad88377001c59641b5800e22b20d9c007147906b60038ab6834b001c4ef41a3800e2b6a0d0c00715b9067e0038aac8333001c4394193800e2b7a0c7c00715a106260038ac0830f001c5d94183800e26ba0bdc007181d05e60038b2682eb001c60d4173800e23ca0b8c00712f105be0038b7a82db001c5c1416b800e2e3a0b3c00715e5057600389f882b7001c5fb4159800e2fc20abc00714ed055600389a082a7001c5b04151800e2fca0a7c007174d053600388de8297001c5fc4145800e256209fc007130d04ee003882a8273001c5b54137800e2d3209ac00712d104ce0038ae88257001c5a14121800e293208bc0071135044e003889c821f001c4e54103800e289207fc00713cd03e60038a1e81df001c51040dd800e27c2067c0071091031e0038a12817b001c48b40b3800e288a058c007144d027600389fe803b0cb4003898712d200744bc406b800e055a022c1cb195d00d60fa80e3004a00f2004c363194a0bac2d585a9077a0272003c009008a001c6da803500d6005c15c406b8012001c01a801700d601140588db5017a054405940bd806a001c00b8045001201ac6da8716815b30b401480410f620c4a035c035000e005c022800900d636d41938a4719aa2a8204ecdbd170101ae0038045006a005c0048db500d61cc2022c007006a0112035c09d00ce001c01a8017027601ac0048c2d083601043a8831309ee00a40448d53017a325431b8254813b001c01a8017027601043a884f700ce01ac1898d53017a02246868e5b00523254036cb0d153101ae0048007006a005c0448706807b020c176811f01ae03fc04e85b2806b002401a803d000e01ac6da82b880d7) (ReplayFast.packedGroup 6 0xa4041821b019e035c75e803d07c1009600080ff004a0146000810e804b0004098821b004a011404681a48047077c00080bd0046011402880471882060c02d8145000202f4078813c80b700041098241017a09243298b811c9e072c0f181e5027e00cc045823d1946034409a8e49027901460f58399079a084c0aa833f05fa05c46bc862b00a203b43ae813c8047008c0a24049815202ac0478e9e808b00d40878005806a03fc0058035000a011405e4005806a040c02d8d9f01f20d141cc800b019e086c0598323018e08f4322815d01ba0124077849307ea061400285fa809302445af80e9009232341ad8413075d0126048802d0dee310c02480d080b700d40d2404594e233dc12d80ee801700d4081804501fe002c04e4045806a043a005c017017a06946cf80f90016057201ac0350082016c01a804103a6011c020807f046607ec22f802d04aa14740928cd5047a0f8c0f68077079a0e641a281671ad2011418c8101084d011623e8b810cfe011202dc79d0d7d010603f805b0366283c020405b810207d4071807f047a0bb402d8a0f01e238bc14880731bb20904191814c80b708f40fa80e300b601fc037813c80b7020432680c30ca500d601a81bf006a074c02d8d47047a08cc10e8167039e095402a8cd50266070c0f683e3068a0f341cc867f0415016e11e823303f600b424c8145011632dc2e28061026608e402d816680c3060462f8323039636c435f405b839e126432185ef0b6a311c0ff8c4f07e60e8201ac23d002e00d40ef81d103c20184098801f002e06cc0fc845f093232dc17b85c50a7614dc29c86430b6a311c02d819d039e35cc24f8db718ba04a4158828f07f21814300405b996e17143218c470c5e17bc22f801f09320bdc1848743039631740ff82011c2605fc02d847711f20adc2a78c851b5901860e881e1036603c40fc80610396073c5c0819c80c332dc2e285ef093207fc0c08120806b34dc00b813d00c208e401680670646056c0238035015d019e69b81891a6e018411c801f034606b422f8499196e073c24f82f70b8a0b4c29a85b519c20aa2030c0170c7e00b400b8067045a0c8c0ad81a101e23354717829100c1019e0338137196e17142da816f12020a2c344818880cf34dc65b85c50b6a190c0338069033a383c0cf4069838600b400b8e4110fa37f46f38d690832031418782e91932394c15585351b8e068a033c1a3033e09cc0de406181aa1d0a005c01f068a0e646a18065001630fa02cc03702d900361048033029d000e29c814a800300040018059039207840008003001a018401a81cc80c3000c00082bf03410166001800d0002005c0f08a7119ee047a01acd9f034100ce24884ad002500762b480b48007000c006801d0346367c0fc401d800600d4019801d00de003400b8d9f17be030465b85c50c860164256853903de07a202cc32302950076001801d006a00340338033082a012c02c8061031232dc2e286430326034c0d640618972155c0da8ca880b3310400a8a74806700cc0064035803a000c0fa814300b201bc00680f5196608f40068d9f006a15bc65b828b0b8a16d40f481231b7d01660068341004501362688ea6803b013400e81bc809b000c0068d9f044e0076196801c806b03d40fa80e300b10076006801d006a005c0368155041a05c201ac01d00d6000c026823d001a06cc11f8034809b0034001823d01ea32cc01481f501c607f458b401d8006003400e8033802e008e09e8d9f03bd00760068003003a026c09e401d9b3e026c0ef40038046000c00e8033000608141a3847b043e0e641e68211014209aa019c023000600ca011c003001a084c00b8341011204aa001c023000601340348060809b02140118003009a0c8c1a381b902d9013602680c0810b0d1c0118085037202940064085801a01b600b813e80c3003400b81ea8007008c0068017000611ec56683f300c207040f58cb70b8a190c23780f703e1018623d8acd07e6347c10f8c4100620d7c20a800d002e0d1c0308cb7041e16f40e586151992123c24884b90a96365c64d873a80c304d41cc83cd1b4a01b42de4003801a008c00b818b068e008c0068017000606e40b5403788c20bda011c00d03ea038c01b80530682008c0ac832303d5008e006834103ea038c0298041004608f43bf806100df0c8c0c74061996e17142de85b50b9238cc19180ed02a605b47588e2e804700341a081f501c6014c0aa806f026a05c401182fd07320d1c13640418222077a01bc03700c205ec006808902a100de01b8113006e0afc08b4037801a00dc035808300820f840db80d71d7a08f2020c04101ce06f2020c00d005212f40db80850082023606b8b59097a0be4079809101ae020c0fa80e319f6330c10c89f5038d021606b8b5901e60be40fa80e30fe6189c14a4037801a02240c181df027a0e64125824102760d1c00681f501c6021409a817107ea00da044c0830145021601680fb019101a6191815880c305ec1908158808305cc190814c807314e41ec8388801b0004119800d028a00e40208cb70b8a190c0b381bf03f6083423086bf1a0e03dc0dd4041807200340a2888300a6018201cc00d005f04340a2400d801a074c0b381bf00ce02240fd8883041a1afc383823d025a0952006c1d303f6087444180411b6a00bc35f813305fa)) (q (ReplayFast.packedGroup 6 0x460128028801f003c033800f1b3e0142007c04501fa003c008801501ca06ca007ce431b3e0044021801b001e00c4202802b0332058a007c0110086011c007801501fa01e466385d50232320c05440319a96008c66880308037352c008804700d500466ca8d9d1d0207940c88011005a32846688037003604640558d3d009e070c030804904790186288806e809f02ac2ef82390a220714037401b806e00440168ca101fa3a040f28191078e03442ef802d03ca0c1c1e283ed0786121400d80c506a6376a01bccd1002200b465080fd1a96008c01b8e8106b20c0c7218c8d190e00c47458e6b011e121473b401989e2150a008c1b3006e3a040f280fd032236541038bdf01ca025472180110032025c6b08075047a15bc02781c3053a0a7c68b815f05060a140b181a7098a077403081610776065a027c19101fa3a040f28037040e039404a8e4300ea08f46b0809700322f7c6a58d9500f60ab42a18a8d099e13e4278823b010213140d882570e521c74395804f0e4e10dc40940819b3a03f40728663017e0f0c08c806e80f734f413c823504621e6c274835d0b12095c36f872b071e1c8203ac2e9053215ba01bc0fd006e0a4c11e4037836600dc6ce855d1b26046466884e109aa3a040f281911a6e00b40248545052e14ca01bcd9d0aba364c08e811901fa352c27084d509be133401183c919a213746ca8e8103960c0c182835d1a6e01d4262851b090e11cc1b28d6100f60a240be84c5003e01942e285ef032601840b081ff0a6a07cc01b816e80f708dc04f8d6a80eb07943318c83017e093406280a70d2604bc0a0845909021172027c56900c21314394403180ea365400b8323018208240a58153196e007c25681810b8a17042e18c5f0c8616ec2f181cb1d0200c4027838d007101d66ca80fd002e2e046fe8c870cc636f412b81b103861ca4030832d02e9000e0018208802f005c03f802480e70c8c01f40059c820532000c00100090116000804480e300042f4406d8002086a034c00103b1019e00081a480c7000407f405f800203e202ec00101dd016e00080dc80af0004067403f8002031a014c0010179002e00080b2801300040584007807e087c012807f002e05e40148307000e0094005803f043e016c6a3807f002e00ec00484c500ae017c02e807b1dae123c1b686130aa6042c1aa8d1680bb00fc005802500fe005c02d805f0076351c02e8d6080bf009403f80170439015e012807f007e087c0148307002e00ec22483ef18f6017c0bb809104a9002601d80730802351c0148dcd08e6196c72d805f08620ffc61583ef02ee01ec0498e6d0aba345a003c025001600fc10f805b1a8e00a403f801700762d446f38c2d1c82012c20d830700e6015c2c28e5b04c6017c656818d04f2019c1b18d170aba16841f3857b001214bc0e2800680af106c0258025007636f403d80251c8201fc00b803b00ae098c02eccad03a5015e012803b02120b04163884f061e05240a3800680170004012807f001500fe000806900ae00946a3802900760114183803f1ab201c4465806300b900fe0008029004a01fc02281c3060e01a402b8d47007601cc03a803f091e122c0568de7190e394402584c5077a37cc6b2838704fe0fea01fc001004a00a402b804500ea00ec1838073007e232403f81c300d2016c00b84db06d60e141f181050d1a064414d806c80eb00ec03f807103ca312a039c02918c613cc3ac805e80df01bc3738799071e1e3a037c06f0dca0e0c3c9406f86ee0dd43764069804a016c03f81c300d202b41b6802500fe005c1f1806f0ad2004c2ca838480df326c3ca83730f2101a6000802500ae00a4022850d1a8e232c038807f03860c1c167805b002e00ec08283bf0aba155c63c8de700d2017c17d806d07fa34ec06f8279000d01b6012807f1dae0fac20484ff000d01a6012807f19d2112476b40578002009403f800b00520c1c012807f038600ec03d81e507da009401d80290036015c03d880500b6351c03f801700be01a4331806d045e358413f8287017e355c033406d804a00ec03a807b100a01fc00b84b9089e120c1f382fb078a0dbc2c587110f4a1e843c3857703e101a6012803b00f6072c03f8017007e01a42488481090606a40ca806d07c61c42036c1c102f6328c09c4069804a00ec03d8075100a01fc00b8dcd1ac209fc143806700da355a033c02500fe005c009811b0ad2162a02bc025007601ec0f28075100a016c6a3802900fe005c02b83070bb6019c0d5827d007e01a403780130ad201841f2858b0f3d01be012803b00ea01ec03f80171aae00a4183805b00db00fc012807f002e00ec6ed848507d616846b2857b07cd01a6012803b00f6016c03f8017090201a46ed8d5680d30f8c1c3406784c606bc031c4511b99016e0008025005201fc00b825d00c6011402d8107060e167c6ab405b804a018c036802900fe005c05683e300d20dc402d802500c6019a036c0b900ae019a034c25d018a04541b3406784c2097412c824d1a8e00a405b830680c700940318101012a0392031c02500fe005c54c802500fe005c72b8a3280c3018410a84ad030d018625884a503e500960008025002e03fa02dc64b060d00f6000815c804b000407f802501ba340c06381db0002009406e806301fd009600080ff004a000411e810f0002) (q (ReplayFast.packedGroup 5 0x4022801d001100060038015001a004c00280008007004429c8007000611840054015865a0002002c3210009003600c8022800700340014013806e008a000c001044d004600081f8801700040f4400980020772003c00103a500160008156800700bc000c00700121afc0048007002e008c00f800f000a000400e82090016000c02c4009800a00d40224005800a04340028027004500160168009007600040078007000a0054008803100960c3c01f884f025e00a424084850cce004c0128569087a10d2004c01700d5001e0048006801b005c011801f001e00cc17b4009802e006a003c01b004e001c02281fb06ae00ac00481331b4a17142e186430b6a178c01c81bb003a12e466281cb1aa2059a004c021043a220c01e805504a9001600280088017002c006401d80160072019c00b006500fe06c80088027002c009403d8016171a01dc87d001100de5a88008806b198c0044031990e0022017c00b03a100ae00581be8053079c004402580160712010c03b0011006603e80088017002c12a80410011002e11e8009008a088c0048019001600aa00cc04503a600240fa80e303c6390401080470c5201fc03b80990a39002e00481f501c6002c1798044802b37f4004400b8016002401a80090032078c25d848b0012078c25d8581004a0b0c00a82e70479005600481f501c60b842af84170029006600480250b160f9421581f501c601fc022847103c612ec2c08021005e00640188dbb005100c60048025008a078c25d802f003201fc1f2858b03ea038c2c080211a7a00c42388023019608ac11481bb03f614e43dc87c700e205940b48765089a1fa2014c7050dde1bd4014870880330064296848a80530acc2c380288063008c13280cd01c21bd413386f2805f00240fa80e3008a12ec0f18581004200942c583e500fe06ec22a80bb009a369c29683691bca150c27d8370805701fc0354029842e194432a85e70b7201a412182d6804b00240fa80e3008a12f40f18581004a01fc01180290646142435f40298012009403f802e804b00240788c7f00690086004824d04b204042754015801233ac27540119bce0022005c00b002a080c004400b801218a40f180448013018c02280110016003c01080250011002e01e823d00da002c028864500cd002e007805f0022007c02d8065008a002c23081f5002217142de85d71c76066c01f814300b9009600e832d00b900860338063001e15a402883e10122017c1e88025001614e411e80e916be159401080870d3e1b3c36880191be21ae2010c011008a002c11e80510a72015c036864500b600f4010805d00a601ca00dc3230045) (ReplayFast.packedGroup 0 0x18007001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20867 : (runProg 6 (evenMask 217) (s20867,get4 s20867 0) p20867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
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
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6259 := (m.poolC false [12, 34] [58] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h14 h22 h36 h38 h44 h46 h85 h98 h102 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u78 := (R u14 Z671 14)
  have u13 := (R u46 (R u14 (R u6 Z680 6) 14) 46)
  have u16 := (R u46 (R u14 (R u6 Z686 6) 14) 46)
  have u10 := (R u46 (R u14 (R u6 Z689 6) 14) 46)
  have u30 := (R u46 (R u14 (R u6 Z691 6) 14) 46)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u104 := (R u102 (R u101 (R u98 Z1932 98) 101) 102)
  have u110 := (R u102 (R u101 (R u98 Z1936 98) 101) 102)
  have u118 := (R u102 (R u101 (R u98 Z1937 98) 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s20867 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5869,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1225 u8 8) u22 22),Z7113,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u98 Z2577 98),Z7790,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3593⟩,⟨⟨Z387,(R (R Z6317 u16 16) u104 104),Z387,Z387⟩,⟨(R u91 Z1427 91),(R Z7264 u10 10),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2839,(R Z4355 u22 22)⟩,⟨⟨Z761,Z6693,Z761,Z761⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7426 u16 16) u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u121 Z2982 121),Z5032⟩,⟨⟨Z1001,(R Z6816 u85 85),Z1001,Z1001⟩,⟨(R u44 (R u36 Z2232 36) 44),(R (R (R Z7580 u30 30) u85 85) u104 104),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,Z3276,(R Z5439 u22 22)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5986 u30 30),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7148 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2641,(R Z7846 u118 118),Z2641,Z2641⟩,Z3694⟩,⟨⟨Z499,Z6388,Z499,Z499⟩,⟨Z1541,(R (R Z7303 u13 13) u16 16),Z1541,Z1541⟩,Z2868,(R (R Z4807 u8 8) u22 22)⟩,⟨⟨(R Z826 u78 78),(R (R Z6748 u10 10) u13 13),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z7459 u16 16),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,(R Z3102 u108 108),(R Z5318 u22 22)⟩,⟨⟨Z1030,(R Z6848 u104 104),Z1030,Z1030⟩,⟨(R u46 (R u14 Z2345 14) 46),(R Z7638 u30 30),(R u46 (R u14 Z2345 14) 46),(R u46 (R u14 Z2345 14) 46)⟩,Z3307,(R Z5491 u22 22)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6110 u16 16),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1357,(R (R (R Z7191 u10 10) u16 16) u30 30),Z1357,Z1357⟩,(R u36 Z2666 36),Z3813⟩,⟨⟨(R u91 Z555 91),(R Z6482 u118 118),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1585 91),(R (R Z7335 u13 13) u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R Z2908 u104 104) u118 118),(R Z4858 u8 8)⟩,⟨⟨Z911,(R Z6770 u13 13),Z911,Z911⟩,⟨(R u37 Z1970 37),(R Z7492 u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z3197,Z5355⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R Z6881 u118 118),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R (R Z2429 u103 103) u109 109),Z7681,(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,Z3375,Z5729⟩⟩,⟨⟨⟨(R Z192 u100 100),(R (R Z6222 u10 10) u118 118),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u91 Z1392 91),(R (R Z7226 u10 10) u85 85),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u37 Z2710 37),Z3861⟩,⟨⟨(R Z616 u108 108),Z6586,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1640,(R (R Z7392 u13 13) u118 118),Z1640,Z1640⟩,(R u121 Z2941 121),Z4948⟩,⟨⟨Z934,(R Z6791 u16 16),Z934,Z934⟩,⟨(R u44 Z2175 44),(R Z7531 u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3257,Z5399⟩,⟨⟨Z1183,(R Z7064 u13 13),Z1183,Z1183⟩,⟨(R (R (R Z2482 u104 104) u108 108) u110 110),(R Z7723 u30 30),(R (R (R Z2482 u104 104) u108 108) u110 110),(R (R (R Z2482 u104 104) u108 108) u110 110)⟩,Z3519,Z5819⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5922 u104 104),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1232,(R Z7119 u30 30),Z1232,Z1232⟩,⟨(R Z2589 u118 118),(R Z7794 u118 118),(R Z2589 u118 118),(R Z2589 u118 118)⟩,Z3615⟩,⟨⟨(R (R Z403 u70 70) u104 104),(R Z6334 u16 16),(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨Z1446,(R (R Z7270 u10 10) u104 104),Z1446,Z1446⟩,(R (R Z2855 u103 103) u117 117),(R Z4776 u8 8)⟩,⟨⟨Z770,(R Z6701 u118 118),Z770,Z770⟩,⟨Z1765,(R Z7432 u16 16),Z1765,Z1765⟩,(R u57 (R u27 Z3014 27) 57),Z5040⟩,⟨⟨Z1011,Z6824,Z1011,Z1011⟩,⟨(R u44 Z2236 44),(R (R Z7602 u85 85) u118 118),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3281,(R Z5461 u22 22)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z5998 u104 104),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1307,Z7163,Z1307,Z1307⟩,Z2646,Z3750⟩,⟨⟨(R Z507 u78 78),(R Z6414 u85 85),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1549 u78 78),(R Z7308 u13 13),(R Z1549 u78 78),(R Z1549 u78 78)⟩,Z2872,(R (R Z4811 u8 8) u22 22)⟩,⟨⟨(R u1 Z849 1),(R Z6752 u10 10),(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R (R (R Z7465 u16 16) u104 104) u118 118),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,(R u57 Z3112 57),(R Z5323 u22 22)⟩,⟨⟨Z1034,Z6854,Z1034,Z1034⟩,⟨Z2388,Z7655,Z2388,Z2388⟩,Z3312,(R Z5499 u22 22)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6138 u104 104),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1379 91),(R (R Z7200 u10 10) u16 16),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2677,Z3822⟩,⟨⟨Z565,Z6490,Z565,Z565⟩,⟨(R u91 Z1592 91),(R Z7342 u13 13),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u57 Z2929 57),(R Z4882 u8 8)⟩,⟨⟨Z918,(R (R Z6776 u13 13) u118 118),Z918,Z918⟩,⟨(R u37 Z1974 37),(R Z7499 u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R (R Z3210 u110 110) u118 118),Z5362⟩,⟨⟨(R (R Z1147 u70 70) u118 118),(R Z7044 u10 10),(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R (R Z2434 u103 103) u109 109),(R Z7685 u118 118),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3382,Z5737⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z6236 u13 13) u16 16),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z1396 27),(R Z7234 u10 10),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R (R Z2776 u22 22) u38 38),Z3877⟩,⟨⟨(R (R (R Z669 u69 69) u78 78) u109 109),Z6594,(R (R (R Z669 u69 69) u78 78) u109 109),(R (R (R Z669 u69 69) u78 78) u109 109)⟩,⟨Z1644,(R (R Z7403 u16 16) u104 104),Z1644,Z1644⟩,(R u121 Z2945 121),(R Z4959 u22 22)⟩,⟨⟨(R u27 Z954 27),(R Z6798 u104 104),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z2219 u108 108),Z7538,(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3264,Z5404⟩,⟨⟨(R Z1195 u85 85),(R Z7078 u16 16),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u57 Z2490 57),(R Z7729 u30 30),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3539,Z5845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5968 u13 13),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1248,(R Z7127 u30 30),Z1248,Z1248⟩,⟨Z2621,(R (R Z7809 u104 104) u118 118),Z2621,Z2621⟩,Z3642⟩,⟨⟨(R u65 Z437 65),(R Z6343 u16 16),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1476,(R (R Z7290 u10 10) u118 118),Z1476,Z1476⟩,Z2859,(R Z4785 u8 8)⟩,⟨⟨Z810,Z6734,Z810,Z810⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R Z7440 u16 16) u30 30),(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,(R u121 (R u91 Z3041 91) 121),(R Z5214 u22 22)⟩,⟨⟨Z1019,Z6828,Z1019,Z1019⟩,⟨(R u44 (R u36 Z2240 36) 44),(R (R (R Z7609 u85 85) u104 104) u118 118),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,Z3292,(R Z5474 u22 22)⟩⟩,⟨⟨⟨Z88,Z6016,Z88,Z88⟩,⟨Z1344,(R Z7171 u118 118),Z1344,Z1344⟩,(R u36 Z2653 36),Z3757⟩,⟨⟨(R Z511 u78 78),(R Z6436 u85 85),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u27 Z1554 27),(R (R Z7317 u13 13) u118 118),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2877,(R Z4823 u8 8)⟩,⟨⟨Z883,(R Z6760 u10 10),Z883,Z883⟩,⟨(R u37 Z1883 37),(R (R Z7480 u16 16) u118 118),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z3144 121),Z5340⟩,⟨⟨Z1038,(R (R Z6860 u104 104) u118 118),Z1038,Z1038⟩,⟨Z2401,(R Z7662 u104 104),Z2401,Z2401⟩,Z3316,(R Z5506 u22 22)⟩⟩,⟨⟨⟨Z173,Z6162,Z173,Z173⟩,⟨(R u91 Z1383 91),(R (R Z7212 u10 10) u118 118),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2686,Z3826⟩,⟨⟨Z592,(R (R Z6502 u30 30) u104 104),Z592,Z592⟩,⟨Z1603,(R (R Z7362 u13 13) u104 104),Z1603,Z1603⟩,(R u121 Z2933 121),(R Z4888 u8 8)⟩,⟨⟨Z924,(R (R Z6780 u16 16) u85 85),Z924,Z924⟩,⟨(R u121 Z2100 121),Z7508,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3234,Z5370⟩,⟨⟨Z1158,(R (R Z7050 u10 10) u118 118),Z1158,Z1158⟩,⟨(R u46 Z2438 46),(R Z7700 u30 30),(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3434,Z5750⟩⟩,⟨⟨⟨Z334,(R Z6259 u13 13),Z334,Z334⟩,⟨(R u27 Z1400 27),(R (R (R Z7240 u10 10) u30 30) u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2806,Z3883⟩,⟨⟨Z752,(R Z6614 u104 104),Z752,Z752⟩,⟨Z1648,(R (R Z7414 u16 16) u85 85),Z1648,Z1648⟩,(R u121 Z2973 121),Z4975⟩,⟨⟨(R u91 Z971 91),Z6804,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u44 Z2224 44),(R Z7544 u104 104),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3268,Z5412⟩,⟨⟨Z1199,(R Z7087 u104 104),Z1199,Z1199⟩,⟨(R (R Z2537 u97 97) u117 117),(R Z7771 u104 104),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3564,Z5850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5978 u85 85),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1253,(R Z7142 u118 118),Z1253,Z1253⟩,⟨Z2630,(R Z7813 u104 104),Z2630,Z2630⟩,Z3668⟩,⟨⟨Z455,Z6366,Z455,Z455⟩,⟨(R Z1495 u85 85),(R (R (R Z7296 u13 13) u16 16) u30 30),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2863,(R (R Z4800 u8 8) u22 22)⟩,⟨⟨Z821,Z6743,Z821,Z821⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7453 u16 16) u104 104),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z3096,Z5307⟩,⟨⟨Z1026,(R Z6835 u30 30),Z1026,Z1026⟩,⟨(R u46 (R u37 Z2278 37) 46),(R (R Z7630 u85 85) u118 118),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,Z3301,(R Z5485 u22 22)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6022,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1350,(R (R (R Z7177 u10 10) u13 13) u30 30),Z1350,Z1350⟩,(R u36 Z2659 36),Z3786⟩,⟨⟨(R u91 Z544 91),Z6460,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1566 27),(R (R (R Z7329 u13 13) u85 85) u118 118),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2890,(R Z4852 u8 8)⟩,⟨⟨(R Z906 u22 22),(R Z6765 u13 13),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u37 Z1960 37),(R Z7484 u16 16),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u46 Z3172 46),Z5350⟩,⟨⟨(R (R Z1065 u5 5) u22 22),Z6876,(R (R Z1065 u5 5) u22 22),(R (R Z1065 u5 5) u22 22)⟩,⟨Z2407,(R Z7666 u104 104),Z2407,Z2407⟩,Z3339,Z5570⟩⟩,⟨⟨⟨Z188,(R Z6200 u10 10),Z188,Z188⟩,⟨(R u91 Z1388 91),(R (R Z7222 u10 10) u85 85),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R Z2697 u100 100),Z3854⟩,⟨⟨Z603,(R Z6569 u104 104),Z603,Z603⟩,⟨(R (R Z1629 u16 16) u30 30),(R (R Z7373 u13 13) u104 104),(R (R Z1629 u16 16) u30 30),(R (R Z1629 u16 16) u30 30)⟩,(R u121 Z2937 121),(R Z4900 u8 8)⟩,⟨⟨Z930,(R (R Z6785 u16 16) u104 104),Z930,Z930⟩,⟨(R u98 Z2152 98),(R (R Z7514 u30 30) u104 104),(R u98 Z2152 98),(R u98 Z2152 98)⟩,Z3246,Z5383⟩,⟨⟨Z1173,(R Z7054 u13 13),Z1173,Z1173⟩,⟨(R u46 (R u44 Z2447 44) 46),(R Z7704 u30 30),(R u46 (R u44 Z2447 44) 46),(R u46 (R u44 Z2447 44) 46)⟩,Z3496,Z5793⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u103 103),(R Z6294 u16 16),(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨(R u91 Z1423 91),(R Z7260 u10 10),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2829,Z4263⟩,⟨⟨Z757,(R Z6621 u104 104),Z757,Z757⟩,⟨Z1652,(R (R (R Z7420 u16 16) u85 85) u118 118),Z1652,Z1652⟩,(R u121 Z2977 121),Z5022⟩,⟨⟨(R u91 Z980 91),(R (R Z6810 u85 85) u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u44 (R u36 Z2228 36) 44),(R Z7564 u118 118),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,Z3272,Z5417⟩,⟨⟨Z1210,(R (R Z7099 u85 85) u104 104),Z1210,Z1210⟩,⟨(R Z2565 u34 34),(R Z7775 u104 104),(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3575,Z5857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5870,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1228,Z7114,Z1228,Z1228⟩,⟨(R u98 Z2581 98),(R Z7791 u118 118),(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3596⟩,⟨⟨Z396,(R (R Z6318 u16 16) u104 104),Z396,Z396⟩,⟨(R u91 Z1428 91),(R (R Z7267 u10 10) u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2841,Z4659⟩,⟨⟨Z764,Z6694,Z764,Z764⟩,⟨(R u102 (R u98 Z1755 98) 102),(R Z7429 u16 16),(R u102 (R u98 Z1755 98) 102),(R u102 (R u98 Z1755 98) 102)⟩,Z2999,Z5033⟩,⟨⟨Z1002,(R Z6818 u30 30),Z1002,Z1002⟩,⟨(R u44 Z2233 44),(R (R Z7597 u85 85) u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3277,(R Z5441 u22 22)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z5994,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7149 u104 104) u118 118),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2642,(R Z7849 u118 118),Z2642,Z2642⟩,Z3696⟩,⟨⟨Z500,Z6394,Z500,Z500⟩,⟨Z1544,(R (R (R Z7304 u13 13) u16 16) u118 118),Z1544,Z1544⟩,Z2869,(R (R Z4808 u8 8) u22 22)⟩,⟨⟨(R Z829 u78 78),(R (R Z6749 u10 10) u16 16),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z7460 u16 16),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,(R Z3103 u108 108),(R Z5319 u22 22)⟩,⟨⟨Z1031,Z6851,Z1031,Z1031⟩,⟨(R u46 (R u14 Z2348 14) 46),(R (R Z7640 u30 30) u118 118),(R u46 (R u14 Z2348 14) 46),(R u46 (R u14 Z2348 14) 46)⟩,Z3308,(R Z5492 u22 22)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6118 u85 85),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z1364 27),(R (R Z7193 u10 10) u16 16),(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u36 Z2667 36),Z3816⟩,⟨⟨(R u91 Z557 91),(R Z6484 u118 118),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1586 91),(R Z7339 u13 13),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R Z2909 u104 104) u118 118),(R Z4876 u8 8)⟩,⟨⟨Z913,(R (R Z6771 u13 13) u104 104),Z913,Z913⟩,⟨(R u37 Z1971 37),(R (R Z7493 u85 85) u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R (R Z3205 u110 110) u118 118),Z5356⟩,⟨⟨(R (R (R Z1144 u70 70) u85 85) u118 118),(R Z6882 u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,⟨(R (R Z2430 u103 103) u109 109),(R Z7682 u118 118),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,Z3376,Z5734⟩⟩,⟨⟨⟨(R Z193 u100 100),(R (R Z6224 u10 10) u118 118),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u91 Z1393 91),(R (R Z7227 u10 10) u30 30),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u37 Z2716 37),Z3866⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z6588,(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,⟨Z1641,(R (R Z7396 u13 13) u118 118),Z1641,Z1641⟩,(R u121 Z2942 121),(R Z4952 u22 22)⟩,⟨⟨Z935,(R Z6793 u85 85),Z935,Z935⟩,⟨Z2207,Z7534,Z2207,Z2207⟩,Z3259,Z5400⟩,⟨⟨Z1184,(R Z7067 u13 13),Z1184,Z1184⟩,⟨(R (R (R Z2483 u104 104) u108 108) u110 110),(R (R Z7724 u30 30) u118 118),(R (R (R Z2483 u104 104) u108 108) u110 110),(R (R (R Z2483 u104 104) u108 108) u110 110)⟩,Z3524,Z5820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5958,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1234,(R (R Z7120 u30 30) u104 104),Z1234,Z1234⟩,⟨Z2594,(R Z7795 u118 118),Z2594,Z2594⟩,Z3616⟩,⟨⟨(R (R Z405 u70 70) u104 104),(R (R Z6338 u16 16) u118 118),(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨Z1447,(R (R Z7271 u10 10) u104 104),Z1447,Z1447⟩,(R (R Z2856 u103 103) u117 117),(R Z4777 u8 8)⟩,⟨⟨Z773,(R Z6731 u10 10),Z773,Z773⟩,⟨(R u36 Z1773 36),(R Z7433 u16 16),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u121 (R u91 Z3029 91) 121),Z5051⟩,⟨⟨Z1014,Z6825,Z1014,Z1014⟩,⟨(R u44 (R u36 Z2237 36) 44),(R Z7604 u85 85),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,Z3282,(R Z5462 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5999 u104 104),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1328 u10 10) u30 30),Z7165,(R (R Z1328 u10 10) u30 30),(R (R Z1328 u10 10) u30 30)⟩,Z2647,Z3752⟩,⟨⟨(R Z508 u78 78),(R (R Z6418 u85 85) u104 104),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1550 u78 78),(R Z7311 u13 13),(R Z1550 u78 78),(R Z1550 u78 78)⟩,Z2873,(R Z4813 u8 8)⟩,⟨⟨(R u65 Z859 65),(R (R Z6753 u10 10) u30 30),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u36 Z1837 36),(R (R Z7466 u16 16) u104 104),(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u57 Z3118 57),(R Z5324 u22 22)⟩,⟨⟨Z1035,Z6855,Z1035,Z1035⟩,⟨Z2389,Z7656,Z2389,Z2389⟩,Z3313,(R Z5503 u22 22)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6140 u104 104),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1380 91),(R Z7206 u10 10),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2680,Z3823⟩,⟨⟨(R u44 Z574 44),Z6492,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1596 91),(R (R Z7344 u13 13) u30 30),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2930 121),(R Z4885 u8 8)⟩,⟨⟨Z920,(R Z6777 u13 13),Z920,Z920⟩,⟨(R u36 Z2028 36),Z7503,(R u36 Z2028 36),(R u36 Z2028 36)⟩,Z3211,Z5365⟩,⟨⟨Z1148,(R (R Z7045 u10 10) u104 104),Z1148,Z1148⟩,⟨Z2435,(R Z7686 u118 118),Z2435,Z2435⟩,Z3384,Z5747⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z6242 u13 13) u85 85),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u27 Z1397 27),(R (R Z7235 u10 10) u118 118),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R (R Z2777 u22 22) u38 38),Z3880⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z6596,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1645,(R Z7407 u16 16),Z1645,Z1645⟩,(R u57 Z2950 57),(R Z4962 u22 22)⟩,⟨⟨(R u91 Z964 91),Z6801,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z2220 u108 108),(R Z7541 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3265,Z5405⟩,⟨⟨(R Z1196 u85 85),(R (R Z7079 u16 16) u118 118),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2516 121),(R (R Z7730 u30 30) u118 118),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3545,Z5847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5970 u16 16),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1249,(R Z7137 u104 104),Z1249,Z1249⟩,⟨Z2623,(R Z7810 u104 104),Z2623,Z2623⟩,Z3644⟩,⟨⟨(R u65 Z441 65),(R Z6346 u16 16),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1483,(R (R Z7293 u13 13) u16 16),Z1483,Z1483⟩,Z2860,(R Z4788 u8 8)⟩,⟨⟨Z811,(R Z6737 u30 30),Z811,Z811⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z7441 u16 16) u30 30) u118 118),(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,(R u44 Z3069 44),(R Z5215 u22 22)⟩,⟨⟨Z1021,(R Z6830 u30 30),Z1021,Z1021⟩,⟨(R u44 (R u36 Z2241 36) 44),(R (R Z7610 u85 85) u104 104),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,Z3293,(R Z5478 u22 22)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6018 u118 118),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1345,(R (R (R Z7173 u10 10) u13 13) u16 16),Z1345,Z1345⟩,(R u36 Z2655 36),Z3776⟩,⟨⟨Z512,(R Z6441 u85 85),Z512,Z512⟩,⟨(R u27 Z1558 27),(R (R (R Z7321 u13 13) u30 30) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2878,(R Z4824 u8 8)⟩,⟨⟨Z898,(R (R Z6761 u10 10) u118 118),Z898,Z898⟩,⟨(R u37 Z1885 37),(R Z7481 u16 16),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R (R Z3155 u109 109) u117 117),Z5341⟩,⟨⟨Z1040,(R Z6861 u104 104),Z1040,Z1040⟩,⟨Z2403,(R Z7663 u104 104),Z2403,Z2403⟩,Z3317,(R Z5507 u22 22)⟩⟩,⟨⟨⟨Z175,(R Z6178 u10 10),Z175,Z175⟩,⟨(R u91 Z1384 91),(R (R (R Z7216 u10 10) u30 30) u85 85),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2688,Z3830⟩,⟨⟨Z593,(R (R Z6504 u30 30) u104 104),Z593,Z593⟩,⟨Z1606,(R (R Z7367 u13 13) u118 118),Z1606,Z1606⟩,(R u121 Z2934 121),(R Z4890 u8 8)⟩,⟨⟨Z925,(R Z6781 u16 16),Z925,Z925⟩,⟨(R u121 Z2106 121),(R Z7509 u118 118),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3239,Z5371⟩,⟨⟨Z1160,(R Z7051 u10 10),Z1160,Z1160⟩,⟨(R u44 Z2440 44),(R Z7701 u30 30),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3437,Z5751⟩⟩,⟨⟨⟨(R Z347 u69 69),(R (R Z6262 u13 13) u104 104),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u27 Z1401 27),(R (R (R Z7245 u10 10) u30 30) u118 118),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2815,(R Z4023 u8 8)⟩,⟨⟨Z753,(R Z6616 u104 104),Z753,Z753⟩,⟨Z1649,(R (R (R Z7415 u16 16) u85 85) u104 104),Z1649,Z1649⟩,(R u121 Z2974 121),Z4984⟩,⟨⟨(R u91 Z973 91),(R Z6806 u85 85),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u44 (R u36 Z2225 36) 44),Z7557,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,Z3269,Z5413⟩,⟨⟨(R Z1200 u85 85),Z7090,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2541,(R Z7772 u104 104),Z2541,Z2541⟩,Z3566,Z5851⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z5980 u85 85),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7143,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2632,(R Z7814 u104 104),Z2632,Z2632⟩,Z3670⟩,⟨⟨Z488,(R Z6370 u104 104),Z488,Z488⟩,⟨(R Z1499 u85 85),(R (R Z7298 u13 13) u16 16),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2865,(R (R Z4802 u8 8) u22 22)⟩,⟨⟨Z822,Z6744,Z822,Z822⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z7456 u16 16),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,(R Z3099 u108 108),Z5308⟩,⟨⟨Z1027,(R (R Z6836 u30 30) u118 118),Z1027,Z1027⟩,⟨(R u46 Z2332 46),(R (R Z7631 u85 85) u118 118),(R u46 Z2332 46),(R u46 Z2332 46)⟩,Z3302,(R Z5487 u22 22)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6024,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1351,(R (R Z7179 u10 10) u13 13),Z1351,Z1351⟩,(R u36 Z2661 36),Z3789⟩,⟨⟨(R u91 Z546 91),(R Z6462 u104 104),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1571 27),(R (R Z7331 u13 13) u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2892,(R Z4855 u8 8)⟩,⟨⟨(R Z908 u22 22),(R (R Z6766 u13 13) u85 85),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u37 Z1961 37),(R Z7485 u16 16),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u46 Z3175 46),Z5351⟩,⟨⟨(R (R Z1066 u5 5) u22 22),(R Z6878 u118 118),(R (R Z1066 u5 5) u22 22),(R (R Z1066 u5 5) u22 22)⟩,⟨Z2414,Z7678,Z2414,Z2414⟩,Z3353,Z5647⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z6202 u10 10) u104 104),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u91 Z1389 91),(R (R Z7223 u10 10) u85 85),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R Z2698 u100 100),Z3858⟩,⟨⟨Z605,(R Z6570 u104 104),Z605,Z605⟩,⟨(R Z1631 u16 16),(R (R (R Z7374 u13 13) u104 104) u118 118),(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u121 Z2938 121),(R Z4901 u8 8)⟩,⟨⟨Z931,(R Z6788 u16 16),Z931,Z931⟩,⟨(R u98 Z2163 98),(R Z7517 u30 30),(R u98 Z2163 98),(R u98 Z2163 98)⟩,Z3247,Z5387⟩,⟨⟨Z1180,(R Z7056 u13 13),Z1180,Z1180⟩,⟨(R u46 Z2449 46),(R (R Z7707 u30 30) u104 104),(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3510,Z5798⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z6298 u16 16) u85 85),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u91 Z1424 91),(R Z7261 u10 10),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2830,Z4303⟩,⟨⟨Z758,(R Z6622 u104 104),Z758,Z758⟩,⟨Z1657,(R (R Z7421 u16 16) u85 85),Z1657,Z1657⟩,(R u121 Z2978 121),Z5025⟩,⟨⟨(R u91 Z982 91),(R Z6813 u85 85),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u44 Z2229 44),(R (R Z7570 u85 85) u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3273,(R Z5423 u22 22)⟩,⟨⟨Z1219,(R Z7103 u85 85),Z1219,Z1219⟩,⟨(R Z2567 u34 34),Z7787,(R Z2567 u34 34),(R Z2567 u34 34)⟩,Z3577,Z5858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5871,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1230,(R Z7115 u118 118),Z1230,Z1230⟩,⟨(R u98 Z2583 98),Z7792,(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3613⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z6319 u16 16) u104 104),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u91 Z1429 91),(R (R Z7268 u10 10) u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2850,Z4711⟩,⟨⟨Z765,Z6696,Z765,Z765⟩,⟨(R u102 (R u98 Z1756 98) 102),(R Z7430 u16 16),(R u102 (R u98 Z1756 98) 102),(R u102 (R u98 Z1756 98) 102)⟩,(R u57 (R u27 Z3003 27) 57),Z5038⟩,⟨⟨Z1005,Z6820,Z1005,Z1005⟩,⟨(R u44 (R u36 Z2234 36) 44),(R Z7600 u85 85),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,Z3278,(R Z5456 u22 22)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5996,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z7150 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2644,(R Z7850 u118 118),Z2644,Z2644⟩,Z3743⟩,⟨⟨Z501,(R Z6402 u85 85),Z501,Z501⟩,⟨(R Z1547 u78 78),(R (R Z7305 u13 13) u16 16),(R Z1547 u78 78),(R Z1547 u78 78)⟩,Z2870,(R (R Z4809 u8 8) u22 22)⟩,⟨⟨Z830,(R Z6750 u10 10),Z830,Z830⟩,⟨(R u36 Z1828 36),(R (R Z7463 u16 16) u104 104),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u57 Z3106 57),(R Z5320 u22 22)⟩,⟨⟨Z1032,Z6852,Z1032,Z1032⟩,⟨(R u46 (R Z2350 u38 38) 46),(R Z7642 u30 30),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,Z3310,(R Z5493 u22 22)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6122,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z1377 27),(R (R (R Z7194 u10 10) u16 16) u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2674,Z3817⟩,⟨⟨(R u91 Z558 91),Z6485,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1590 91),(R (R Z7340 u13 13) u118 118),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R Z2911 u104 104) u118 118),(R Z4878 u8 8)⟩,⟨⟨Z914,(R Z6774 u13 13),Z914,Z914⟩,⟨(R u37 Z1972 37),(R Z7497 u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R (R Z3208 u110 110) u118 118),Z5360⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u118 118),Z6883,(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨(R (R Z2432 u103 103) u109 109),Z7683,(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,Z3378,Z5735⟩⟩,⟨⟨⟨(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38),(R Z6226 u10 10),(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38),(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨Z1394,(R Z7229 u10 10),Z1394,Z1394⟩,(R u37 Z2720 37),Z3868⟩,⟨⟨(R (R (R Z666 u69 69) u78 78) u109 109),(R Z6592 u118 118),(R (R (R Z666 u69 69) u78 78) u109 109),(R (R (R Z666 u69 69) u78 78) u109 109)⟩,⟨Z1642,(R (R Z7398 u16 16) u85 85),Z1642,Z1642⟩,(R u121 Z2943 121),(R Z4957 u22 22)⟩,⟨⟨(R u27 Z941 27),Z6794,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2214,(R Z7536 u118 118),Z2214,Z2214⟩,Z3260,Z5401⟩,⟨⟨Z1193,(R Z7073 u16 16),Z1193,Z1193⟩,⟨(R (R Z2485 u104 104) u110 110),(R Z7725 u30 30),(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,Z3525,Z5832⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z5962 u10 10),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1240,(R Z7124 u30 30),Z1240,Z1240⟩,⟨Z2600,Z7796,Z2600,Z2600⟩,Z3619⟩,⟨⟨Z406,(R Z6341 u16 16),Z406,Z406⟩,⟨(R Z1469 u30 30),(R Z7285 u10 10),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R Z2857 u103 103),(R Z4783 u8 8)⟩,⟨⟨Z775,(R Z6732 u13 13),Z775,Z775⟩,⟨Z1791,(R (R (R Z7436 u16 16) u30 30) u104 104),Z1791,Z1791⟩,(R u121 (R u91 Z3038 91) 121),Z5052⟩,⟨⟨Z1016,(R Z6826 u118 118),Z1016,Z1016⟩,⟨(R u44 (R u36 Z2238 36) 44),(R (R Z7607 u85 85) u104 104),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,Z3283,(R Z5463 u22 22)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z6000 u104 104),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1329 u30 30),(R Z7167 u118 118),(R Z1329 u30 30),(R Z1329 u30 30)⟩,(R u36 Z2650 36),Z3754⟩,⟨⟨Z509,(R (R Z6420 u85 85) u104 104),Z509,Z509⟩,⟨(R Z1552 u78 78),(R (R Z7312 u13 13) u104 104),(R Z1552 u78 78),(R Z1552 u78 78)⟩,Z2874,(R Z4819 u8 8)⟩,⟨⟨(R u65 Z866 65),(R Z6755 u10 10),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R (R Z7467 u16 16) u104 104),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,(R u121 Z3132 121),(R Z5326 u22 22)⟩,⟨⟨Z1036,(R Z6858 u104 104),Z1036,Z1036⟩,⟨Z2392,(R Z7657 u118 118),Z2392,Z2392⟩,Z3314,(R Z5504 u22 22)⟩⟩,⟨⟨⟨Z141,Z6154,Z141,Z141⟩,⟨(R u91 Z1381 91),(R (R Z7207 u10 10) u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2682,Z3824⟩,⟨⟨(R u44 Z585 44),(R Z6497 u30 30),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1597 91),(R (R (R Z7345 u13 13) u30 30) u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2931 121),(R Z4886 u8 8)⟩,⟨⟨Z921,(R Z6778 u13 13),Z921,Z921⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z7504 u104 104),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z3219,Z5366⟩,⟨⟨Z1151,(R Z7048 u10 10),Z1151,Z1151⟩,⟨(R u46 (R u44 Z2436 44) 46),Z7687,(R u46 (R u44 Z2436 44) 46),(R u46 (R u44 Z2436 44) 46)⟩,Z3390,Z5748⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R Z6246 u13 13),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1398 27),(R Z7236 u10 10),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R (R Z2778 u22 22) u38 38),Z3881⟩,⟨⟨Z724,(R Z6610 u104 104),Z724,Z724⟩,⟨Z1646,(R (R Z7408 u16 16) u118 118),Z1646,Z1646⟩,(R u57 Z2951 57),(R Z4963 u22 22)⟩,⟨⟨(R u91 Z967 91),Z6802,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z2221 u108 108),(R Z7542 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3266,Z5408⟩,⟨⟨(R Z1197 u85 85),(R Z7080 u16 16),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2523 121),(R (R Z7731 u30 30) u118 118),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3546,Z5848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5972 u16 16),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1250,Z7140,Z1250,Z1250⟩,⟨Z2626,(R Z7811 u104 104),Z2626,Z2626⟩,Z3661⟩,⟨⟨(R u65 Z443 65),Z6354,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1489,(R (R (R Z7294 u13 13) u16 16) u85 85),Z1489,Z1489⟩,Z2861,(R Z4795 u8 8)⟩,⟨⟨Z812,Z6739,Z812,Z812⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R Z7442 u16 16) u30 30),(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,Z3074,(R Z5219 u22 22)⟩,⟨⟨Z1022,(R (R Z6831 u30 30) u104 104),Z1022,Z1022⟩,⟨(R u44 Z2242 44),(R Z7623 u85 85),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3295,(R Z5481 u22 22)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6020 u118 118),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1346,(R (R (R Z7175 u10 10) u13 13) u85 85),Z1346,Z1346⟩,(R u36 Z2657 36),Z3778⟩,⟨⟨(R u27 Z518 27),(R Z6442 u85 85),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1559 27),(R (R Z7323 u13 13) u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2879,(R Z4825 u8 8)⟩,⟨⟨(R Z904 u22 22),(R Z6762 u10 10),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z7482 u16 16),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z3158,Z5345⟩,⟨⟨Z1041,Z6874,Z1041,Z1041⟩,⟨Z2404,(R (R Z7664 u104 104) u118 118),Z2404,Z2404⟩,Z3326,(R Z5508 u22 22)⟩⟩,⟨⟨⟨Z181,(R Z6186 u10 10),Z181,Z181⟩,⟨(R u91 Z1385 91),(R (R Z7218 u10 10) u85 85),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2691,Z3832⟩,⟨⟨Z596,(R Z6526 u30 30),Z596,Z596⟩,⟨Z1624,(R Z7368 u13 13),Z1624,Z1624⟩,(R u121 Z2935 121),(R Z4898 u8 8)⟩,⟨⟨Z926,(R (R Z6782 u16 16) u30 30),Z926,Z926⟩,⟨(R (R Z2112 u97 97) u109 109),Z7510,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3240,Z5372⟩,⟨⟨Z1162,(R Z7052 u10 10),Z1162,Z1162⟩,⟨Z2443,(R (R Z7702 u30 30) u118 118),Z2443,Z2443⟩,Z3491,Z5752⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u103 103),(R (R Z6264 u13 13) u104 104),(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨(R u27 Z1403 27),(R (R Z7247 u10 10) u30 30),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2827,(R Z4035 u8 8)⟩,⟨⟨Z754,(R (R Z6618 u104 104) u118 118),Z754,Z754⟩,⟨Z1650,(R (R Z7418 u16 16) u85 85),Z1650,Z1650⟩,(R u121 Z2975 121),Z5005⟩,⟨⟨(R u91 Z977 91),(R (R Z6807 u30 30) u85 85),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u44 Z2226 44),(R Z7558 u118 118),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3270,Z5415⟩,⟨⟨Z1201,Z7091,Z1201,Z1201⟩,⟨Z2554,(R (R Z7773 u104 104) u118 118),Z2554,Z2554⟩,Z3568,Z5853⟩⟩⟩,⟨⟨⟨⟨Z35,Z5982,Z35,Z35⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7144,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2636,(R (R Z7815 u104 104) u118 118),Z2636,Z2636⟩,Z3689⟩,⟨⟨Z489,(R Z6372 u104 104),Z489,Z489⟩,⟨Z1531,(R (R (R Z7299 u13 13) u16 16) u104 104),Z1531,Z1531⟩,Z2866,(R (R Z4805 u8 8) u22 22)⟩,⟨⟨Z823,(R Z6745 u118 118),Z823,Z823⟩,⟨(R u36 Z1824 36),(R Z7457 u16 16),(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z3100,(R Z5314 u22 22)⟩,⟨⟨Z1028,(R Z6837 u30 30),Z1028,Z1028⟩,⟨(R u46 (R u14 Z2333 14) 46),(R Z7634 u30 30),(R u46 (R u14 Z2333 14) 46),(R u46 (R u14 Z2333 14) 46)⟩,Z3304,(R Z5488 u22 22)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6026,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1355,(R (R (R Z7180 u10 10) u13 13) u104 104),Z1355,Z1355⟩,(R u36 Z2663 36),Z3810⟩,⟨⟨(R u91 Z548 91),Z6474,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1572 27),(R (R Z7332 u13 13) u30 30),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2894,(R Z4856 u8 8)⟩,⟨⟨(R Z909 u22 22),(R Z6767 u13 13),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u37 Z1962 37),(R (R Z7486 u16 16) u118 118),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R Z3180 u30 30),Z5352⟩,⟨⟨(R (R Z1067 u5 5) u22 22),Z6879,(R (R Z1067 u5 5) u22 22),(R (R Z1067 u5 5) u22 22)⟩,⟨Z2415,(R Z7679 u118 118),Z2415,Z2415⟩,Z3372,Z5648⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z6204 u10 10) u104 104),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u91 Z1390 91),(R (R (R Z7224 u10 10) u85 85) u118 118),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R Z2699 u100 100),Z3859⟩,⟨⟨Z608,(R Z6571 u104 104),Z608,Z608⟩,⟨Z1635,(R (R Z7375 u13 13) u104 104),Z1635,Z1635⟩,(R u121 Z2939 121),(R Z4902 u8 8)⟩,⟨⟨Z932,(R Z6789 u16 16),Z932,Z932⟩,⟨(R (R Z2166 u108 108) u110 110),(R Z7518 u30 30),(R (R Z2166 u108 108) u110 110),(R (R Z2166 u108 108) u110 110)⟩,Z3251,Z5390⟩,⟨⟨Z1181,(R Z7059 u13 13),Z1181,Z1181⟩,⟨(R u44 Z2452 44),(R (R (R Z7709 u30 30) u104 104) u118 118),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3512,Z5799⟩⟩,⟨⟨⟨Z384,(R Z6314 u16 16),Z384,Z384⟩,⟨(R u91 Z1425 91),(R (R Z7262 u10 10) u118 118),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2831,Z4307⟩,⟨⟨Z759,(R Z6624 u104 104),Z759,Z759⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7423 u16 16) u30 30),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 Z2980 121),Z5026⟩,⟨⟨Z989,(R Z6814 u85 85),Z989,Z989⟩,⟨(R u44 Z2230 44),(R Z7574 u85 85),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3274,(R Z5428 u22 22)⟩,⟨⟨(R Z1223 u22 22),Z7109,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u98 Z2570 98),(R Z7788 u118 118),(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3589,Z5863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5872,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1231,Z7117,Z1231,Z1231⟩,⟨(R u98 Z2587 98),Z7793,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3614⟩,⟨⟨(R (R Z402 u70 70) u104 104),(R (R Z6320 u16 16) u104 104),(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨(R u91 Z1430 91),(R (R (R Z7269 u10 10) u104 104) u118 118),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R (R Z2853 u103 103) u117 117),(R (R Z4736 u8 8) u22 22)⟩,⟨⟨Z768,Z6698,Z768,Z768⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R Z7431 u16 16) u118 118),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,(R u57 (R u27 Z3012 27) 57),Z5039⟩,⟨⟨Z1008,(R Z6821 u104 104),Z1008,Z1008⟩,⟨(R u44 Z2235 44),(R Z7601 u85 85),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3279,(R Z5457 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5997 u104 104),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z7151 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2645,(R Z7852 u118 118),Z2645,Z2645⟩,Z3746⟩,⟨⟨(R Z506 u78 78),(R (R Z6406 u30 30) u85 85),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1548,(R (R Z7306 u13 13) u16 16),Z1548,Z1548⟩,Z2871,(R (R Z4810 u8 8) u22 22)⟩,⟨⟨(R u1 Z836 1),(R (R Z6751 u10 10) u85 85),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u44 (R u36 Z1835 36) 44),(R (R Z7464 u16 16) u104 104),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,(R u57 Z3110 57),(R Z5321 u22 22)⟩,⟨⟨Z1033,(R Z6853 u118 118),Z1033,Z1033⟩,⟨Z2382,(R Z7652 u104 104),Z2382,Z2382⟩,Z3311,(R Z5495 u22 22)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6134,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1378 91),(R (R Z7198 u10 10) u16 16),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2675,Z3820⟩,⟨⟨Z560,Z6486,Z560,Z560⟩,⟨(R u91 Z1591 91),(R Z7341 u13 13),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u57 Z2916 57),(R Z4879 u8 8)⟩,⟨⟨Z916,(R Z6775 u13 13),Z916,Z916⟩,⟨(R u37 Z1973 37),(R (R Z7498 u85 85) u118 118),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R (R Z3209 u110 110) u118 118),Z5361⟩,⟨⟨(R (R (R Z1146 u70 70) u85 85) u118 118),(R Z7039 u10 10),(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,⟨(R Z2433 u103 103),Z7684,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3380,Z5736⟩⟩,⟨⟨⟨Z300,(R (R Z6234 u13 13) u16 16),Z300,Z300⟩,⟨(R u27 Z1395 27),(R (R Z7230 u10 10) u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2764,Z3875⟩,⟨⟨(R (R (R Z668 u69 69) u78 78) u109 109),Z6593,(R (R (R Z668 u69 69) u78 78) u109 109),(R (R (R Z668 u69 69) u78 78) u109 109)⟩,⟨Z1643,(R Z7402 u16 16),Z1643,Z1643⟩,(R u121 Z2944 121),(R Z4958 u22 22)⟩,⟨⟨(R u27 Z945 27),Z6797,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z2217 u108 108),Z7537,(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3263,Z5403⟩,⟨⟨Z1194,(R (R Z7074 u16 16) u104 104),Z1194,Z1194⟩,⟨(R (R (R Z2487 u104 104) u108 108) u110 110),(R (R Z7727 u30 30) u118 118),(R (R (R Z2487 u104 104) u108 108) u110 110),(R (R (R Z2487 u104 104) u108 108) u110 110)⟩,Z3536,Z5833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5966 u13 13),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1243,(R (R Z7125 u30 30) u118 118),Z1243,Z1243⟩,⟨Z2618,(R Z7808 u104 104),Z2618,Z2618⟩,Z3620⟩,⟨⟨(R u65 Z434 65),(R Z6342 u16 16),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1470 u13 13) u30 30),(R (R Z7287 u10 10) u118 118),(R (R Z1470 u13 13) u30 30),(R (R Z1470 u13 13) u30 30)⟩,(R (R Z2858 u103 103) u117 117),(R (R Z4784 u8 8) u22 22)⟩,⟨⟨Z808,(R Z6733 u16 16),Z808,Z808⟩,⟨Z1811,(R (R Z7439 u16 16) u30 30),Z1811,Z1811⟩,(R u121 (R u91 Z3040 91) 121),Z5204⟩,⟨⟨Z1018,Z6827,Z1018,Z1018⟩,⟨(R u44 Z2239 44),(R (R Z7608 u85 85) u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3284,(R Z5473 u22 22)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z6014,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R Z1330 u10 10) u30 30),(R Z7170 u118 118),(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,Z2651,Z3756⟩,⟨⟨(R Z510 u78 78),(R Z6434 u85 85),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1553,(R Z7316 u13 13),Z1553,Z1553⟩,Z2875,(R Z4822 u8 8)⟩,⟨⟨(R Z878 u85 85),(R (R Z6756 u10 10) u104 104),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 Z1880 37),(R Z7479 u16 16),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z3138 121),Z5327⟩,⟨⟨Z1037,(R Z6859 u104 104),Z1037,Z1037⟩,⟨Z2398,Z7659,Z2398,Z2398⟩,Z3315,(R Z5505 u22 22)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z6161,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1382 91),(R Z7211 u10 10),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2684,Z3825⟩,⟨⟨(R (R Z586 u10 10) u16 16),(R Z6498 u30 30),(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨(R u91 Z1598 91),(R (R (R Z7350 u13 13) u30 30) u118 118),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2932 121),(R Z4887 u8 8)⟩,⟨⟨Z922,(R Z6779 u16 16),Z922,Z922⟩,⟨(R u121 Z2093 121),Z7507,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3233,Z5369⟩,⟨⟨Z1152,(R Z7049 u10 10),Z1152,Z1152⟩,⟨(R u46 Z2437 46),(R (R Z7697 u30 30) u104 104),(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3433,Z5749⟩⟩,⟨⟨⟨(R Z326 u5 5),(R Z6258 u13 13),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u27 Z1399 27),(R Z7237 u10 10),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R (R Z2779 u22 22) u38 38),Z3882⟩,⟨⟨Z751,(R Z6612 u104 104),Z751,Z751⟩,⟨Z1647,(R Z7409 u16 16),Z1647,Z1647⟩,(R u57 Z2953 57),Z4972⟩,⟨⟨(R u91 Z970 91),(R Z6803 u118 118),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z2222,(R (R Z7543 u104 104) u118 118),Z2222,Z2222⟩,Z3267,Z5409⟩,⟨⟨(R Z1198 u85 85),Z7086,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u121 Z2529 121),(R Z7732 u30 30),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3550,Z5849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5974,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1252,Z7141,Z1252,Z1252⟩,⟨Z2627,(R (R Z7812 u104 104) u118 118),Z2627,Z2627⟩,Z3663⟩,⟨⟨(R u65 Z450 65),(R Z6358 u30 30),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1494 u85 85),(R (R Z7295 u13 13) u16 16),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2862,(R (R Z4799 u8 8) u22 22)⟩,⟨⟨Z820,(R Z6740 u104 104),Z820,Z820⟩,⟨(R (R Z1815 u97 97) u100 100),(R (R Z7443 u16 16) u30 30),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,Z3089,(R Z5221 u22 22)⟩,⟨⟨Z1025,(R Z6834 u30 30),Z1025,Z1025⟩,⟨(R u44 (R u36 Z2243 36) 44),(R (R Z7627 u85 85) u118 118),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,Z3299,(R Z5484 u22 22)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6021,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1347,(R (R Z7176 u10 10) u13 13),Z1347,Z1347⟩,Z2658,Z3780⟩,⟨⟨(R u91 Z541 91),Z6458,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1560 27),(R (R (R Z7324 u13 13) u85 85) u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2884,(R Z4834 u8 8)⟩,⟨⟨(R Z905 u22 22),(R (R Z6764 u13 13) u16 16),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u37 Z1959 37),(R (R Z7483 u16 16) u118 118),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u46 Z3166 46),Z5349⟩,⟨⟨(R (R Z1063 u5 5) u22 22),(R Z6875 u118 118),(R (R Z1063 u5 5) u22 22),(R (R Z1063 u5 5) u22 22)⟩,⟨Z2406,(R Z7665 u104 104),Z2406,Z2406⟩,Z3337,Z5568⟩⟩,⟨⟨⟨Z184,(R (R Z6190 u10 10) u30 30),Z184,Z184⟩,⟨(R u91 Z1387 91),(R (R (R Z7219 u10 10) u85 85) u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R Z2696 u100 100),Z3841⟩,⟨⟨Z602,(R Z6530 u30 30),Z602,Z602⟩,⟨(R Z1628 u30 30),(R (R Z7372 u13 13) u104 104),(R Z1628 u30 30),(R Z1628 u30 30)⟩,(R u121 Z2936 121),(R Z4899 u8 8)⟩,⟨⟨Z929,(R Z6784 u16 16),Z929,Z929⟩,⟨Z2117,Z7511,Z2117,Z2117⟩,Z3245,Z5382⟩,⟨⟨Z1164,(R (R Z7053 u13 13) u16 16),Z1164,Z1164⟩,⟨(R u46 (R u44 Z2446 44) 46),(R Z7703 u30 30),(R u46 (R u44 Z2446 44) 46),(R u46 (R u44 Z2446 44) 46)⟩,Z3495,Z5789⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u103 103),(R Z6285 u13 13),(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨(R u91 Z1422 91),(R (R Z7257 u10 10) u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2828,Z4107⟩,⟨⟨Z755,(R (R Z6620 u104 104) u118 118),Z755,Z755⟩,⟨Z1651,(R (R Z7419 u16 16) u85 85),Z1651,Z1651⟩,(R u121 Z2976 121),Z5021⟩,⟨⟨(R u91 Z979 91),(R Z6809 u85 85),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u44 Z2227 44),Z7559,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3271,Z5416⟩,⟨⟨Z1208,(R Z7092 u118 118),Z1208,Z1208⟩,⟨(R Z2564 u34 34),(R Z7774 u104 104),(R Z2564 u34 34),(R Z2564 u34 34)⟩,Z3569,Z5854⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z5984,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z7147 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2639,(R Z7843 u118 118),Z2639,Z2639⟩,Z3690⟩,⟨⟨Z495,Z6386,Z495,Z495⟩,⟨Z1535,(R (R Z7302 u13 13) u16 16),Z1535,Z1535⟩,Z2867,(R (R Z4806 u8 8) u22 22)⟩,⟨⟨(R Z824 u78 78),Z6746,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u36 Z1825 36),(R (R Z7458 u16 16) u118 118),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R Z3101 u108 108),(R Z5316 u22 22)⟩,⟨⟨Z1029,(R Z6838 u30 30),Z1029,Z1029⟩,⟨(R u46 (R u14 Z2339 14) 46),(R (R Z7635 u30 30) u104 104),(R u46 (R u14 Z2339 14) 46),(R u46 (R u14 Z2339 14) 46)⟩,Z3305,(R Z5490 u22 22)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6102 u10 10),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1356,(R (R (R Z7189 u10 10) u16 16) u85 85),Z1356,Z1356⟩,(R u36 Z2664 36),Z3811⟩,⟨⟨(R u91 Z554 91),Z6478,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1584 91),(R Z7334 u13 13),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2903,(R Z4857 u8 8)⟩,⟨⟨Z910,(R (R Z6768 u13 13) u30 30),Z910,Z910⟩,⟨(R u37 Z1969 37),(R Z7488 u16 16),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z3188,Z5354⟩,⟨⟨Z1132,Z6880,Z1132,Z1132⟩,⟨Z2427,Z7680,Z2427,Z2427⟩,Z3373,Z5725⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z6218 u10 10),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u91 Z1391 91),(R (R Z7225 u10 10) u85 85),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u37 Z2703 37),Z3860⟩,⟨⟨(R Z614 u108 108),(R Z6572 u104 104),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1636,(R (R Z7376 u13 13) u104 104),Z1636,Z1636⟩,(R u121 Z2940 121),(R Z4937 u22 22)⟩,⟨⟨Z933,(R (R Z6790 u16 16) u118 118),Z933,Z933⟩,⟨Z2170,(R Z7521 u30 30),Z2170,Z2170⟩,Z3252,Z5394⟩,⟨⟨Z1182,(R (R Z7060 u13 13) u104 104),Z1182,Z1182⟩,⟨Z2471,(R (R Z7711 u30 30) u104 104),Z2471,Z2471⟩,Z3517,Z5811⟩⟩,⟨⟨⟨Z385,(R Z6316 u16 16),Z385,Z385⟩,⟨(R u91 Z1426 91),(R Z7263 u10 10),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2837,(R Z4343 u22 22)⟩,⟨⟨Z760,(R Z6626 u104 104),Z760,Z760⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z7425 u16 16),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u121 Z2981 121),Z5029⟩,⟨⟨Z995,(R (R Z6815 u85 85) u118 118),Z995,Z995⟩,⟨(R u44 (R u36 Z2231 36) 44),(R (R Z7579 u30 30) u85 85),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,Z3275,(R Z5436 u22 22)⟩,⟨⟨(R (R Z1224 u8 8) u22 22),(R Z7110 u104 104),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2571,Z7789,Z2571,Z2571⟩,Z3591,Z5864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20867 ok20867)
